import YangMills.TrackVW.Valley
import YangMills.TrackWC.CompareQ

/-!
# Track VW, part 7: the partition function, up to a power of `β`

`Wz N β s`: the integral over the constant modes in the ball of radius `s`, plus the one-loop integral over the rest of the valley.
`Zup_two`: `Zup` and `Wz` agree up to a factor `exp (M/Q)` as soon as `k Q^10 log β ≤ β^(1/5)`. In Track WC the same statement needs
`k Q^28 ≤ log β`, because the valley is only bounded there; here it is computed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackE YangMills.TrackWC YangMills.TrackD YangMills.TrackVL
open scoped ENNReal

namespace YangMills.TrackVW

/-- The coupling is large compared with a power of the box. -/
structure Gx (k Q β : ℝ) : Prop where
  pos : 0 < β
  one : 1 ≤ Real.log β
  box : k * Q ^ 10 * Real.log β ≤ β ^ (1 / 5 : ℝ)

/-- The fifth root. -/
theorem Gx.root {k Q β : ℝ} (h : Gx k Q β) : (β ^ (1 / 5 : ℝ)) ^ 5 = β := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul h.pos.le]; norm_num

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

variable (N) in
/-- The leading term with the valley. -/
def Wz (β s : ℝ) : ℝ≥0∞ := cH ^ 4 * (Gf N β * (Jc N β s + ENNReal.ofReal (kap N / β ^ 3) * Vv N s))

theorem Vv_ne_top {L : ℕ} (hB : Bx L N) {s : ℝ} (hs : 0 < s) : Vv N s ≠ ∞ := by
  have hsp := s0_pos hs
  have hvol : volume (Ub ∩ RR s) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_left)
    unfold Ub Ia
    rw [volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ((s0 s / 36) ^ 2)⁻¹)) hvol) ?_
  rw [← setLIntegral_const]
  refine setLIntegral_mono' (measurableSet_Ub.inter (measurableSet_RR s)) fun θ hθ => ?_
  obtain ⟨h1, μ, hμ⟩ := hθ
  have h2 : s0 s ≤ θ μ ^ 2 := hμ.trans (Real.sin_sq_le_sq)
  have h3 : (fun ν => 2 * θ ν) ≠ 0 := fun h => by
    have : 2 * θ μ = 0 := congrFun h μ
    have : θ μ = 0 := by linarith
    rw [this] at h2; norm_num at h2; linarith
  have h4 := rho_ge hB (two_mem h1) h3
  have h5 : (2 * θ μ) ^ 2 ≤ ∑ ν, (2 * θ ν) ^ 2 := single_le_sum (f := fun ν => (2 * θ ν) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ μ)
  refine ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2))
  refine le_trans ?_ h4
  nlinarith

theorem Gf_ne_top (β : ℝ) : Gf N β ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top cH_ne_top) (gN_ne_top _)
theorem Gf_ne_zero {β : ℝ} (hβ : 0 < β) : Gf N β ≠ 0 := by
  have := Real.sqrt_pos.2 hβ
  exact mul_ne_zero (pow_ne_zero _ cH_pos) (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' AN_ne_zero)

theorem Wz_ne_top {L : ℕ} (hB : Bx L N) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) : Wz N β s ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top cH_ne_top) (ENNReal.mul_ne_top (Gf_ne_top β)
    (ENNReal.add_ne_top.2 ⟨Jc_ne_top hβ.le, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Vv_ne_top hB hs)⟩))

/-! ## Change of the coupling -/

theorem Jc_dn {t β s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 ≤ s) : Jc N (t * β) s ≤ ENNReal.ofReal ((t ^ 3)⁻¹) * Jc N β s := by
  have h1 := Jc_scale (N := N) (β := t * β) (ρ := s) ((one_le_inv₀ ht).2 ht1) hs
  rw [inv_mul_cancel_left₀ ht.ne'] at h1
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have : (t ^ 3)⁻¹ * ((t⁻¹) ^ 3)⁻¹ = 1 := by field_simp
  rw [this, ENNReal.ofReal_one, one_mul]

theorem Jc_gr {t β s : ℝ} (ht : 1 ≤ t) (hs : 0 ≤ s) : Jc N β s ≤ ENNReal.ofReal (t ^ 3) * Jc N (t * β) s := by
  have ht0 : 0 < t := by linarith
  have h1 := Jc_scale (N := N) (β := β) (ρ := s) ht hs
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

theorem Gf_dn {t β : ℝ} (ht : 0 < t) : Gf N (t * β) = ENNReal.ofReal ((√t ^ (3 * nO N))⁻¹) * Gf N β := by
  rw [Gf, gN_mul ht, Gf]; ring

theorem Gf_gr {t β : ℝ} (ht : 0 < t) : Gf N β = ENNReal.ofReal (√t ^ (3 * nO N)) * Gf N (t * β) := by
  have hs := Real.sqrt_pos.2 ht
  rw [Gf_dn ht, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

theorem Wz_up {t β s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 ≤ s) :
    Wz N (t * β) s ≤ ENNReal.ofReal (upf (nO N) t) * Wz N β s := by
  have hst := Real.sqrt_pos.2 ht
  have e : ENNReal.ofReal (kap N / (t * β) ^ 3) = ENNReal.ofReal ((t ^ 3)⁻¹) * ENNReal.ofReal (kap N / β ^ 3) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [mul_pow, div_mul_eq_div_div_swap]; ring
  unfold Wz
  rw [Gf_dn ht, e, upf, ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ cH ^ 4 * (ENNReal.ofReal ((√t ^ (3 * nO N))⁻¹) * Gf N β * (ENNReal.ofReal ((t ^ 3)⁻¹) * Jc N β s +
        ENNReal.ofReal ((t ^ 3)⁻¹) * ENNReal.ofReal (kap N / β ^ 3) * Vv N s)) := by gcongr; exact Jc_dn ht ht1 hs
    _ = _ := by ring

theorem Wz_lo {t β s : ℝ} (ht : 1 ≤ t) (hs : 0 ≤ s) :
    Wz N β s ≤ ENNReal.ofReal (lof (nO N) t) * Wz N (t * β) s := by
  have ht0 : 0 < t := by linarith
  have hst := Real.sqrt_pos.2 ht0
  have e : ENNReal.ofReal (kap N / β ^ 3) = ENNReal.ofReal (t ^ 3) * ENNReal.ofReal (kap N / (t * β) ^ 3) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [mul_pow]; field_simp
  unfold Wz
  rw [Gf_gr (β := β) ht0, e, lof, ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ cH ^ 4 * (ENNReal.ofReal (√t ^ (3 * nO N)) * Gf N (t * β) * (ENNReal.ofReal (t ^ 3) * Jc N (t * β) s +
        ENNReal.ofReal (t ^ 3) * ENNReal.ofReal (kap N / (t * β) ^ 3) * Vv N s)) := by gcongr; exact Jc_gr ht hs
    _ = _ := by ring

/-! ## The size of the terms -/

/-- The logarithm of the core. -/
def Jl (c : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Prop :=
  ∀ β : ℝ, Real.exp 16 ≤ β → ENNReal.ofReal (c * Real.log β / β ^ 3) ≤ Jc N β 1

/-- The core in a small ball. -/
theorem Jc_ge {c β s : ℝ} (hJ : Jl c N) (hc : 0 < c) (hβ : 0 < β) (hs : 0 < s) (h1 : Real.exp 16 ≤ s ^ 4 * β)
    (h2 : Real.log β / 2 ≤ Real.log (s ^ 4 * β)) : ENNReal.ofReal (c / 2 * Real.log β / β ^ 3) ≤ Jc N β s := by
  have h3 := hJ _ h1
  rw [Jc_scaling hs, mul_one] at h3
  have h4 := mul_le_mul_right h3 (ENNReal.ofReal (s ^ 12))
  have e1 : ENNReal.ofReal (s ^ 12) * ENNReal.ofReal ((s ^ 12)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [← mul_assoc, e1, one_mul, ← ENNReal.ofReal_mul (by positivity)] at h4
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h4
  calc c / 2 * Real.log β / β ^ 3 = c * (Real.log β / 2) / β ^ 3 := by ring
    _ ≤ c * Real.log (s ^ 4 * β) / β ^ 3 := by gcongr
    _ = _ := by field_simp

/-- Exponentially small terms, with a power to spare. -/
theorem ex_small : ∃ k : ℝ, 1 ≤ k ∧ ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Q β e : ℝ), Bq Q N → 0 < β →
    1 ≤ Real.log β → k * Q ^ 2 * Real.log β ≤ e → ex (-e) ≤ ENNReal.ofReal (β⁻¹) * (ENNReal.ofReal ((β ^ 3)⁻¹) * Gf N β) := by
  obtain ⟨k, hk, h⟩ := ex_le_Gf
  refine ⟨k + 1, by linarith, fun N _ Q β e hQ hβ hy he => ?_⟩
  have h1 := h N Q β (e - Real.log β) hQ hβ hy (by
    have : Real.log β ≤ Q ^ 2 * Real.log β := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hQ.one)
    linarith)
  rw [show -e = -Real.log β + -(e - Real.log β) by ring, ex_add]
  refine mul_le_mul' (le_of_eq ?_) h1
  rw [ex, Real.exp_neg, Real.exp_log hβ]

/-- The radius of the core. -/
def sq' (Q : ℝ) : ℝ := rq Q / 8

theorem sq_eq {Q : ℝ} (hQ : 1 ≤ Q) : sq' Q = (1024 * Q ^ 3)⁻¹ := by unfold sq' TrackWC.rq; field_simp; norm_num
theorem sq_pos {Q : ℝ} (hQ : 1 ≤ Q) : 0 < sq' Q := by have := rq_pos hQ; unfold sq'; positivity
theorem sq_le {Q : ℝ} (hQ : 1 ≤ Q) : sq' Q ≤ 1 := by have := rq_le hQ; have := rq_pos hQ; unfold sq'; linarith

theorem s0_ge {Q : ℝ} (hQ : 1 ≤ Q) : (2 ^ 21 * Q ^ 6)⁻¹ ≤ s0 (sq' Q) := by
  have h1 := sq_le hQ
  have h0 := sq_pos hQ
  have h2 : sq' Q ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  unfold s0
  calc (2 ^ 21 * Q ^ 6)⁻¹ = sq' Q ^ 2 / 2 := by rw [sq_eq hQ]; field_simp; norm_num
    _ ≤ _ := by gcongr; linarith

/-- The numbers. -/
structure Nm (k Q β x : ℝ) : Prop where
  root : x ^ 5 = β
  big : k * Q ^ 10 * Real.log β ≤ x
  one : 1 ≤ x
  log : 1 ≤ Real.log β

theorem Gx.nm {k Q β : ℝ} (h : Gx k Q β) (hk : 1 ≤ k) (hQ : 1 ≤ Q) : Nm k Q β (β ^ (1 / 5 : ℝ)) where
  root := h.root
  big := h.box
  one := by
    refine le_trans ?_ h.box
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hQ)) h.one
  log := h.one

section nums
variable {k Q β x : ℝ} (h : Nm k Q β x) (hQ : 1 ≤ Q) (hk : 1 ≤ k)
include h hQ hk

theorem Nm.xk {a : ℕ} (ha : a ≤ 10) : k * Q ^ a ≤ x := by
  refine le_trans ?_ h.big
  calc k * Q ^ a ≤ k * Q ^ 10 := by gcongr
    _ ≤ _ := le_mul_of_one_le_right (by positivity) h.log

theorem Nm.xβ : x ≤ β := by rw [← h.root]; exact le_self_pow₀ h.one (by norm_num)
theorem Nm.x2β : x ^ 2 * x ^ 2 ≤ β := by
  rw [← h.root, ← pow_add]; exact pow_le_pow_right₀ h.one (by norm_num)
theorem Nm.pos : 0 < β := by rw [← h.root]; have := h.one; positivity

/-- The radius of the core against the coupling. -/
theorem Nm.core (hk2 : 2 ^ 40 ≤ k) (hk3 : Real.exp 16 ≤ k) : Real.exp 16 ≤ sq' Q ^ 4 * β ∧ Real.log β / 2 ≤ Real.log (sq' Q ^ 4 * β) := by
  have hβ := h.pos hQ hk
  have hx := h.one
  have h1 := h.xk hQ hk (a := 10) le_rfl
  have hs : sq' Q ^ 4 = (2 ^ 40 * Q ^ 12)⁻¹ := by rw [sq_eq hQ]; field_simp; norm_num
  have h2 : 2 ^ 40 * Q ^ 12 ≤ x ^ 2 := by
    have : k * Q ^ 10 * (k * Q ^ 10) ≤ x * x := mul_self_le_mul_self (by positivity) h1
    calc 2 ^ 40 * Q ^ 12 ≤ k * Q ^ 20 := by gcongr; norm_num
      _ ≤ k * (k * Q ^ 20) := le_mul_of_one_le_left (by positivity) hk
      _ = k * Q ^ 10 * (k * Q ^ 10) := by ring
      _ ≤ _ := this.trans_eq (by ring)
  have h3 : x ^ 2 ≤ sq' Q ^ 4 * β := by
    rw [hs, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc _ ≤ x ^ 2 * x ^ 2 := by gcongr
      _ ≤ β := h.x2β hQ hk
  constructor
  · refine le_trans ?_ h3
    have := h.xk hQ hk (a := 0) (by norm_num)
    rw [pow_zero, mul_one] at this
    calc _ ≤ x := hk3.trans this
      _ ≤ _ := le_self_pow₀ hx (by norm_num)
  · have h4 : sq' Q ^ 4 * β ≥ (β / x ^ 3) := by
      refine le_trans (le_of_eq ?_) h3
      rw [← h.root]; field_simp
    have h5 : √β ≤ sq' Q ^ 4 * β := by
      rw [hs, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have h6 : x ^ 2 ≤ √β := Real.le_sqrt_of_sq_le (by have := h.x2β hQ hk; nlinarith)
      calc √β * (2 ^ 40 * Q ^ 12) ≤ √β * √β := by gcongr; exact h2.trans h6
        _ = β := Real.mul_self_sqrt hβ.le
    have h7 := Real.log_le_log (Real.sqrt_pos.2 hβ) h5
    rwa [Real.log_sqrt hβ.le] at h7

end nums

/-! ## Upper bound -/

/-- The core. -/
def Cz (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (β s : ℝ) : ℝ≥0∞ := ∫⁻ h in Set.univ.pi fun _ => Bn s, G0 N β h ∂(Measure.pi fun _ => sig)

theorem Zup_eq (β s : ℝ) : Zup N β = Cz N β s + Out N β s := by
  have hS : MeasurableSet (Set.univ.pi fun _ : Fin 4 => Bn s) := MeasurableSet.univ_pi fun _ => measurableSet_Bn s
  have h := lintegral_inter_add_sdiff (μ := Measure.pi fun _ : Fin 4 => sig) (G0 N β) (Set.univ.pi fun _ : Fin 4 => Up) hS
  rw [Set.inter_eq_right.2 (Set.pi_mono fun _ _ _ hu => hu.1)] at h
  exact h.symm

/-- The core term. -/
def Aw (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (β s : ℝ) : ℝ≥0∞ := cH ^ 4 * (Gf N β * Jc N β s)
/-- The valley term. -/
def Bw (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (β s : ℝ) : ℝ≥0∞ := cH ^ 4 * (Gf N β * (ENNReal.ofReal (kap N / β ^ 3) * Vv N s))
theorem Wz_eq (β s : ℝ) : Wz N β s = Aw N β s + Bw N β s := by unfold Wz Aw Bw; ring

theorem ex_ofReal (x : ℝ) : ex x = ENNReal.ofReal (Real.exp x) := rfl

/-- The errors against the core. -/
theorem err_le {c β s Q r : ℝ} (hc : 0 < c) (hβ : 0 < β) (hy : 1 ≤ Real.log β) (hQ : 0 < Q) (hr : 0 ≤ r)
    (hJ : ENNReal.ofReal (c / 2 * Real.log β / β ^ 3) ≤ Jc N β s) (h : r * (2 / c) / (cH ^ 4).toReal * Q ≤ β) :
    ENNReal.ofReal r * (ENNReal.ofReal (β⁻¹) * (ENNReal.ofReal ((β ^ 3)⁻¹) * Gf N β)) ≤ ENNReal.ofReal (1 / Q) * Aw N β s := by
  have hκt : cH ^ 4 ≠ ∞ := ENNReal.pow_ne_top cH_ne_top
  have hκ0 : 0 < (cH ^ 4).toReal := ENNReal.toReal_pos (pow_ne_zero _ cH_pos) hκt
  set κ := (cH ^ 4).toReal with hκ
  have e : cH ^ 4 = ENNReal.ofReal κ := (ENNReal.ofReal_toReal hκt).symm
  unfold Aw
  rw [e]
  calc _ = ENNReal.ofReal (r * (β⁻¹ * (β ^ 3)⁻¹)) * Gf N β := by
        rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_mul (by positivity)]; ring
    _ ≤ ENNReal.ofReal (1 / Q * (κ * (c / 2 * Real.log β / β ^ 3))) * Gf N β := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h1 : r * Q ≤ β * (κ * (c / 2)) := by
          have h2 : r * (2 / c) / κ * Q = r * Q / (κ * (c / 2)) := by field_simp
          rw [h2, div_le_iff₀ (by positivity)] at h; exact h
        have h3 : β * (κ * (c / 2)) ≤ β * (κ * (c / 2)) * Real.log β := le_mul_of_one_le_right (by positivity) hy
        calc r * (β⁻¹ * (β ^ 3)⁻¹) = r * Q / (Q * β * β ^ 3) := by field_simp
          _ ≤ β * (κ * (c / 2)) * Real.log β / (Q * β * β ^ 3) := div_le_div_of_nonneg_right (h1.trans h3) (by positivity)
          _ = _ := by field_simp
    _ = ENNReal.ofReal (1 / Q) * (ENNReal.ofReal κ * (Gf N β * ENNReal.ofReal (c / 2 * Real.log β / β ^ 3))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hκ0.le]; ring
    _ ≤ _ := by gcongr

section est
variable {k Q β x : ℝ} (h : Nm k Q β x) (hQ : Bq Q N) (hk : 2 ^ 40 ≤ k)
include h hQ hk

theorem le3_le : le3 N β (x ^ 2)⁻¹ ≤ 1 / Q := by
  have hQ1 := hQ.one
  have hx := h.one
  have h1 := h.xk hQ1 (by linarith) (a := 2) (by norm_num)
  have h2 : nP N ≤ Q := by have := hQ.plaq; unfold nP; linarith
  have h3 : le3 N β (x ^ 2)⁻¹ = 154 * nP N / x := by
    unfold le3; rw [← h.root]; field_simp; ring
  rw [h3, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Q), sq_nonneg Q]

theorem lE_ge {η : ℝ} (hη : 0 ≤ η) : η * x / (2 ^ 33 * Q ^ 8) ≤ lE N β (√(η * s0 (sq' Q))) (x ^ 2)⁻¹ := by
  have hQ1 := hQ.one
  have hx := h.one
  have hK := KS_ge_one N
  have h1 := s0_ge hQ1
  have h2 := s0_pos (sq_pos hQ1)
  have h3 : lE N β (√(η * s0 (sq' Q))) (x ^ 2)⁻¹ = η * x * s0 (sq' Q) / (3200 * KS N ^ 2) := by
    unfold lE; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), ← h.root]; field_simp; ring
  have h4 : KS N ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) hQ.ks 2
  rw [h3]
  calc _ ≤ η * x * (2 ^ 21 * Q ^ 6)⁻¹ / (3200 * Q ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (2 ^ 21 * Q ^ 6)⁻¹ * (2 ^ 33 * Q ^ 8) = 4096 * Q ^ 2 := by field_simp; norm_num
        calc _ = η * x * (3200 * Q ^ 2) := by ring
          _ ≤ η * x * (4096 * Q ^ 2) := by gcongr; norm_num
          _ = _ := by rw [← this]; ring
    _ ≤ _ := by gcongr

theorem aE_ge : x / (2 ^ 19 * Q ^ 8) ≤ TrackWC.rq Q ^ 2 / (32 * KS N ^ 2) * β := by
  have hQ1 := hQ.one
  have hx := h.one
  have hK := KS_ge_one N
  have h4 : KS N ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) hQ.ks 2
  have h5 := h.xβ hQ1 (by linarith)
  calc x / (2 ^ 19 * Q ^ 8) ≤ β / (2 ^ 19 * (Q ^ 6 * Q ^ 2)) := by rw [← pow_add]; gcongr
    _ ≤ β / (2 ^ 19 * (Q ^ 6 * KS N ^ 2)) := by have := h.pos hQ1 (by linarith); gcongr
    _ = _ := by unfold TrackWC.rq; field_simp; ring

theorem big_ge {A : ℝ} {a : ℕ} (hAk : A ≤ k) (ha : a ≤ 8) : A * Q ^ 2 * Real.log β ≤ x / Q ^ a := by
  have hQ1 := hQ.one
  have hy := h.log
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h.big
  calc _ = A * Q ^ (2 + a) * Real.log β := by ring
    _ ≤ _ := by gcongr <;> omega

end est

/-- The constant of the boxes. -/
def Bxs (L : ℕ) (c Q : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Prop := Bx L N ∧ Jl c N ∧ Bq Q N

set_option maxHeartbeats 1000000 in
/-- **Upper half.** -/
theorem Zup_hi {c : ℝ} (hc : 0 < c) : ∃ k : ℝ, 1 ≤ k ∧ ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (L : ℕ) (Q β : ℝ),
    Bxs L c Q N → 8 ≤ Q → Gx k Q β → Zup N β ≤ ex (7 / Q) * Wz N β (sq' Q) := by
  obtain ⟨k₁, hk₁, hex⟩ := ex_small
  have hCt : cH ^ 4 * Cf0 ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top cH_ne_top) Cf0_ne_top
  set C1 := (cH ^ 4 * Cf0).toReal with hC1
  have hC10 : 0 ≤ C1 := ENNReal.toReal_nonneg
  have hκ0 : 0 < (cH ^ 4).toReal := ENNReal.toReal_pos (pow_ne_zero _ cH_pos) (ENNReal.pow_ne_top cH_ne_top)
  set M := (1 + C1) * (2 / c) / (cH ^ 4).toReal with hM
  have hM0 : 0 ≤ M := by positivity
  have he16 := Real.exp_pos 16
  refine ⟨2 ^ 40 * k₁ + Real.exp 16 + M, by nlinarith, fun N _ L Q β hN hQ8 hG => ?_⟩
  obtain ⟨hB, hJ, hQ⟩ := hN
  have hQ1 := hQ.one
  set k := 2 ^ 40 * k₁ + Real.exp 16 + M with hkd
  have hk40 : 2 ^ 40 ≤ k := by nlinarith
  have hk1 : 1 ≤ k := by linarith
  have h := hG.nm hk1 hQ1
  set x := β ^ (1 / 5 : ℝ) with hx
  have hβ := hG.pos
  have hy := h.log
  have hx1 := h.one
  set s := sq' Q with hs
  have hs0 : 0 < s := sq_pos hQ1
  obtain ⟨c1, c2⟩ := h.core hQ1 hk1 hk40 (by nlinarith)
  have hJg := Jc_ge hJ hc hβ hs0 c1 c2
  -- the core
  set ρ := TrackWC.rq Q with hρ
  have hρ0 : 0 < ρ := rq_pos hQ1
  have hρ1 : ρ ≤ 1 := rq_le hQ1
  have hsρ : s = ρ / 8 := rfl
  have hu0 : 0 ≤ CL N * ρ := mul_nonneg (CL_nonneg N) hρ0.le
  have hu : CL N * ρ ≤ 1 / Q ^ 2 := (uq_le hQ).trans (by rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg Q]))
  have hu8 : 1 / Q ^ 2 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hS2 : MeasurableSet (Set.univ.pi fun _ : Off N => Bn ρ) := MeasurableSet.univ_pi fun _ => measurableSet_Bn ρ
  have hcz : Cz N β s ≤ ex (6 / Q) * Aw N β s + ex (-(ρ ^ 2 / (32 * KS N ^ 2) * β)) := by
    have h1 : ∀ h ∈ Set.univ.pi fun _ : Fin 4 => Bn s, G0 N β h ≤
        ∫⁻ v in Set.univ.pi fun _ : Off N => Bn ρ, ex (-(β / 2 * En (cfg 1 h v))) ∂(Measure.pi fun _ => sig) +
          ex (-(ρ ^ 2 / (32 * KS N ^ 2) * β)) := fun h hh => by
      rw [G0, ← lintegral_add_compl _ hS2]
      exact add_le_add le_rfl (exp_part hρ0 hρ1 hβ.le hh)
    refine (setLIntegral_mono' (MeasurableSet.univ_pi fun _ => measurableSet_Bn s) h1).trans ?_
    rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    refine add_le_add ?_ (mul_le_of_le_one_right' prob_le_one)
    refine (core_upper (N := N) hβ hs0.le (by rw [hsρ]; linarith) hρ1 (by linarith)).trans ?_
    set t := 1 - CL N * ρ with ht
    have ht0 : 0 < t := by linarith
    have hup : upf (nO N) t ≤ Real.exp (6 / Q) := by
      have hpos : 0 < upf (nO N) t := by unfold upf; have := Real.sqrt_pos.2 ht0; positivity
      rw [← Real.log_le_iff_le_exp hpos]
      exact log_upf_le hQ8 hQ.links hu0 hu
    calc _ = cH ^ 4 * (Gf N (t * β) * Jc N (t * β) s) := by unfold Gf; ring
      _ ≤ cH ^ 4 * (ENNReal.ofReal ((√t ^ (3 * nO N))⁻¹) * Gf N β * (ENNReal.ofReal ((t ^ 3)⁻¹) * Jc N β s)) := by
          rw [Gf_dn ht0]; gcongr; exact Jc_dn ht0 (by linarith) hs0.le
      _ = ENNReal.ofReal (upf (nO N) t) * Aw N β s := by
          rw [upf, ENNReal.ofReal_mul (by have := Real.sqrt_pos.2 ht0; positivity), Aw]; ring
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal hup) _
  -- the valley
  have hδ : 0 < (x ^ 2)⁻¹ := by positivity
  have hδ1 : (x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx1)
  have hov := out_up hB hβ hs0 hδ hδ1
  have hl3 := le3_le h hQ hk40
  have hlE := lE_ge h hQ hk40 (η := 1) zero_le_one
  rw [one_mul, one_mul] at hlE
  -- the errors
  have hsm : ∀ e, x / (2 ^ 33 * Q ^ 8) ≤ e → ex (-e) ≤ ENNReal.ofReal (β⁻¹) * (ENNReal.ofReal ((β ^ 3)⁻¹) * Gf N β) := fun e he => by
    refine hex N Q β e hQ hβ hy (le_trans ?_ he)
    have := big_ge h hQ hk40 (A := 2 ^ 33 * k₁) (a := 8) (by nlinarith) le_rfl
    rw [mul_comm (2 ^ 33) (Q ^ 8), ← div_div, le_div_iff₀ (by norm_num)]
    linarith
  have e1 := hsm _ ((div_le_div_of_nonneg_left (by linarith) (by positivity)
    (by gcongr <;> norm_num : 2 ^ 19 * Q ^ 8 ≤ 2 ^ 33 * Q ^ 8)).trans (aE_ge h hQ hk40))
  have e2 := hsm _ hlE
  have herr : ex (-(ρ ^ 2 / (32 * KS N ^ 2) * β)) + cH ^ 4 * (ex (-lE N β (√(s0 s)) (x ^ 2)⁻¹) * Cf0) ≤
      ENNReal.ofReal (1 / Q) * Aw N β s := by
    refine le_trans ?_ (err_le (r := 1 + C1) hc hβ hy (by linarith) (by positivity) hJg ?_)
    · rw [ENNReal.ofReal_add zero_le_one hC10, ENNReal.ofReal_one, add_mul, one_mul]
      refine add_le_add e1 ?_
      rw [hC1, ENNReal.ofReal_toReal hCt]
      calc _ ≤ cH ^ 4 * (ENNReal.ofReal (β⁻¹) * (ENNReal.ofReal ((β ^ 3)⁻¹) * Gf N β) * Cf0) := by gcongr
        _ = _ := by ring
    · refine le_trans ?_ (h.xβ hQ1 hk1)
      have := h.xk hQ1 hk1 (a := 1) (by norm_num)
      rw [pow_one] at this
      refine le_trans ?_ this
      rw [← hM]; gcongr; nlinarith
  rw [Zup_eq β s, Wz_eq]
  have hx7 : Real.exp (6 / Q) + 1 / Q ≤ Real.exp (7 / Q) := by
    have a1 := Real.add_one_le_exp (1 / Q)
    have a2 : 1 ≤ Real.exp (6 / Q) := Real.one_le_exp (by positivity)
    have a3 : Real.exp (7 / Q) = Real.exp (6 / Q) * Real.exp (1 / Q) := by rw [← Real.exp_add]; congr 1; ring
    have a4 : 0 < 1 / Q := by positivity
    rw [a3]; nlinarith [mul_le_mul_of_nonneg_left a1 (Real.exp_pos (6 / Q)).le]
  calc _ ≤ (ex (6 / Q) * Aw N β s + ex (-(ρ ^ 2 / (32 * KS N ^ 2) * β))) + (ex (1 / Q) * Bw N β s +
        cH ^ 4 * (ex (-lE N β (√(s0 s)) (x ^ 2)⁻¹) * Cf0)) := by
        refine add_le_add hcz (hov.trans (add_le_add ?_ le_rfl))
        have := ex_mono hl3
        calc _ ≤ cH ^ 4 * (Gf N β * (ex (1 / Q) * (ENNReal.ofReal (kap N / β ^ 3) * Vv N s))) := by gcongr
          _ = _ := by unfold Bw; ring
    _ = ex (6 / Q) * Aw N β s + ex (1 / Q) * Bw N β s + (ex (-(ρ ^ 2 / (32 * KS N ^ 2) * β)) +
        cH ^ 4 * (ex (-lE N β (√(s0 s)) (x ^ 2)⁻¹) * Cf0)) := by ring
    _ ≤ ex (6 / Q) * Aw N β s + ex (7 / Q) * Bw N β s + ENNReal.ofReal (1 / Q) * Aw N β s := by
        refine add_le_add (add_le_add le_rfl (mul_le_mul_left (ex_mono ?_) _)) herr
        gcongr; norm_num
    _ = (ENNReal.ofReal (Real.exp (6 / Q) + 1 / Q)) * Aw N β s + ex (7 / Q) * Bw N β s := by
        rw [ENNReal.ofReal_add (Real.exp_pos _).le (by positivity), ex_ofReal (6 / Q)]; ring
    _ ≤ ex (7 / Q) * Aw N β s + ex (7 / Q) * Bw N β s :=
        add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal hx7) _) le_rfl
    _ = _ := by ring

/-! ## Lower bound -/

theorem dn_ge {ρ : ℝ} : ex (-(2 * ρ ^ 2)) ≤ dn ρ := by
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_neg]
  refine inv_anti₀ (by positivity) ?_
  have h := Real.add_one_le_exp (ρ ^ 2)
  calc _ ≤ Real.exp (ρ ^ 2) ^ 2 := by gcongr; linarith
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

theorem ex_pow (x : ℝ) (n : ℕ) : ex x ^ n = ex (n * x) := by
  unfold ex; rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, Real.exp_nat_mul]

theorem ex_mul_neg (x : ℝ) : ex x * ex (-x) = 1 := by rw [← ex_add, add_neg_cancel]; simp [ex]

theorem one_sub_ge {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 2) : Real.exp (-(2 * t)) ≤ 1 - t := by
  have h1 := log_inv_le h0 h
  have h2 : 0 < 1 - t := by linarith
  rw [Real.log_inv] at h1
  rw [← Real.le_log_iff_exp_le h2]; linarith

theorem eight_le (m : ℕ) : (8 : ℝ) ^ m ≤ Real.exp (3 * m) := by
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  calc _ ≤ Real.exp 3 ^ m := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

/-- Moving an exponential to the other side. -/
theorem ex_move {a : ℝ} {X Y : ℝ≥0∞} (h : ex (-a) * X ≤ Y) : X ≤ ex a * Y := by
  calc X = ex a * (ex (-a) * X) := by rw [← mul_assoc, ex_mul_neg, one_mul]
    _ ≤ _ := by gcongr

/-- The Gaussian integral over the core. -/
theorem core_gauss {t s r : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    gN N t * Jc N t s ≤ (∫⁻ h in Rg s, ∫⁻ y in Sm N r, ex (-(t / 2 * Qd h y))) +
      volume (Rg 1) * (ex (-(t * r ^ 2 / (4 * KS N ^ 2))) * gN N (t / 2)) := by
  unfold Jc
  rw [← lintegral_const_mul' _ _ (gN_ne_top _)]
  have e3 : ∀ h ∈ Rg s, gN N t * ex (-(t / 2 * Wh N h)) ≤
      (∫⁻ y in Sm N r, ex (-(t / 2 * Qd h y))) + ex (-(t * r ^ 2 / (4 * KS N ^ 2))) * gN N (t / 2) := fun h _ => by
    rw [mul_comm, gN, ← qd_int ht h, ← lintegral_add_compl _ (measurableSet_Sm r)]
    exact add_le_add le_rfl (tail_q ht h)
  refine (setLIntegral_mono' (measurableSet_Rg s) e3).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm (volume (Rg 1))]
  exact add_le_add le_rfl (mul_le_mul_right (measure_mono (Rg_mono hs hs1)) _)

set_option maxHeartbeats 1000000 in
/-- **Lower half.** -/
theorem Zup_lo {c : ℝ} (hc : 0 < c) : ∃ k : ℝ, 1 ≤ k ∧ ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (L : ℕ) (Q β : ℝ),
    Bxs L c Q N → 8 ≤ Q → Gx k Q β → Wz N β (sq' Q) ≤ ex (9 / Q) * Zup N β := by
  have hvol : volume (Rg 1) ≠ ∞ := by
    rw [Rg_eq_pi, volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => vol_Bl_ne_top 1
  set v := (volume (Rg 1)).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hκt : cH ^ 4 ≠ ∞ := ENNReal.pow_ne_top cH_ne_top
  have hκ0 : 0 < (cH ^ 4).toReal := ENNReal.toReal_pos (pow_ne_zero _ cH_pos) hκt
  set κ := (cH ^ 4).toReal with hκ
  set M := (3 * v * κ) * (2 / c) / κ with hM
  have hM0 : 0 ≤ M := by positivity
  have he16 := Real.exp_pos 16
  refine ⟨2 ^ 40 + Real.exp 16 + M, by linarith, fun N _ L Q β hN hQ8 hG => ?_⟩
  obtain ⟨hB, hJ, hQ⟩ := hN
  have hQ1 := hQ.one
  set k := 2 ^ 40 + Real.exp 16 + M with hkd
  have hk40 : 2 ^ 40 ≤ k := by linarith
  have hk1 : 1 ≤ k := by linarith
  have h := hG.nm hk1 hQ1
  set x := β ^ (1 / 5 : ℝ) with hx
  have hβ := hG.pos
  have hy := h.log
  have hx1 := h.one
  set s := sq' Q with hs
  have hs0 : 0 < s := sq_pos hQ1
  obtain ⟨c1, c2⟩ := h.core hQ1 hk1 hk40 (by linarith)
  have hJg := Jc_ge hJ hc hβ hs0 c1 c2
  have hm := hQ.links
  have hm0 : (0 : ℝ) ≤ nO N := Nat.cast_nonneg _
  have hQi : 1 / Q ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hQ8
  have hQi0 : 0 < 1 / Q := by positivity
  -- the core
  set ρ := TrackWC.rq Q with hρ
  have hρ0 : 0 < ρ := rq_pos hQ1
  have hρ1 : ρ ≤ 1 := rq_le hQ1
  have hsρ : s = ρ / 8 := rfl
  have hu0 : 0 ≤ CL N * ρ := mul_nonneg (CL_nonneg N) hρ0.le
  have hu : CL N * ρ ≤ 1 / Q ^ 2 := (uq_le hQ).trans (by rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg Q]))
  set t := 1 + CL N * ρ with ht
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hlo : ENNReal.ofReal (lof (nO N) t) ≤ ex (6 / Q) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : 0 < lof (nO N) t := by unfold lof; have := Real.sqrt_pos.2 ht0; positivity
    rw [← Real.log_le_iff_le_exp hpos]
    exact log_lof_le hQ8 hm hu0 hu
  have a1 := core_lower (N := N) hβ hs0.le (by rw [hsρ]; linarith : s ≤ ρ / 2) hρ1
  rw [← ht] at a1
  have a2 := core_gauss (N := N) (t := t * β) (s := s) (r := ρ / 2) (by positivity) hs0.le (sq_le hQ1)
  set X := ∫⁻ h in Rg s, ∫⁻ y in Sm N (ρ / 2), ex (-(t * β / 2 * Qd h y)) with hX
  have hic : Ic N β s ρ ≤ Cz N β s := setLIntegral_mono' (MeasurableSet.univ_pi fun _ => measurableSet_Bn s) fun h _ =>
    setLIntegral_le_lintegral _ _
  have a3 : cH ^ 4 * (cH ^ nO N * X) ≤ ex (1 / Q) * Cz N β s := by
    have b1 : ex (-(1 / Q)) ≤ dn ρ ^ 4 * dn ρ ^ nO N := by
      rw [← pow_add]
      refine le_trans ?_ (pow_le_pow_left' dn_ge _)
      rw [ex_pow]
      refine ex_mono ?_
      push_cast
      have : ρ ^ 2 ≤ 1 / (128 * Q ^ 2) := by
        rw [hρ, TrackWC.rq, inv_pow, one_div]
        refine inv_anti₀ (by positivity) ?_
        calc 128 * Q ^ 2 ≤ 128 ^ 2 * Q ^ 6 := by gcongr <;> norm_num
          _ = _ := by ring
      have b2 : (4 + (nO N : ℝ)) * (2 * ρ ^ 2) ≤ 4 * Q * (2 * (1 / (128 * Q ^ 2))) := by gcongr; linarith
      have b3 : 4 * Q * (2 * (1 / (128 * Q ^ 2))) = 1 / 16 * (1 / Q) := by field_simp; norm_num
      linarith
    refine ex_move ((mul_le_mul_left b1 _).trans (le_trans (le_of_eq ?_) (a1.trans hic)))
    ring
  -- the tail of the Gaussian
  have htail : ex (-(t * β * (ρ / 2) ^ 2 / (4 * KS N ^ 2))) * gN N (t * β / 2) ≤
      ENNReal.ofReal (β⁻¹) * (ENNReal.ofReal ((β ^ 3)⁻¹) * gN N β) := by
    refine (mul_le_mul_right ((gN_half (N := N) (t * β)).trans (mul_le_mul_right (gN_anti hβ (le_mul_of_one_le_left hβ.le ht1)) _)) _).trans ?_
    rw [← mul_assoc, ← mul_assoc, ex, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have b0 := (aE_ge h hQ hk40)
    have b1 : ρ ^ 2 / (32 * KS N ^ 2) * β ≤ t * β * (ρ / 2) ^ 2 / (4 * KS N ^ 2) := by
      have hK := KS_ge_one N
      have : t * β * (ρ / 2) ^ 2 / (4 * KS N ^ 2) = 2 * t * (ρ ^ 2 / (32 * KS N ^ 2) * β) := by field_simp; ring
      rw [this]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    have b2 := big_ge h hQ hk40 (A := 2 ^ 19 * 8) (a := 8) (by linarith) le_rfl
    have b3 : 8 * (Q ^ 2 * Real.log β) ≤ x / (2 ^ 19 * Q ^ 8) := by
      rw [mul_comm (2 ^ 19) (Q ^ 8), ← div_div, le_div_iff₀ (by norm_num)]; linarith
    have b4 : Q ≤ Q ^ 2 * Real.log β := by nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg Q)]
    have b5 : Real.log β ≤ Q ^ 2 * Real.log β := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hQ1)
    have b6 : β⁻¹ * (β ^ 3)⁻¹ = Real.exp (-(4 * Real.log β)) := by
      rw [Real.exp_neg, show 4 * Real.log β = ((4 : ℕ) : ℝ) * Real.log β by norm_num, Real.exp_nat_mul, Real.exp_log hβ]; field_simp
    rw [b6]
    calc _ ≤ Real.exp (-(t * β * (ρ / 2) ^ 2 / (4 * KS N ^ 2))) * Real.exp (3 * nO N) := by gcongr; exact eight_le _
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hA : Aw N β s ≤ ex (7 / Q) * Cz N β s + ENNReal.ofReal (1 / Q) * Aw N β s := by
    have b1 : Aw N β s ≤ ENNReal.ofReal (lof (nO N) t) * (cH ^ 4 * (cH ^ nO N * (gN N (t * β) * Jc N (t * β) s))) := by
      have hst := Real.sqrt_pos.2 ht0
      unfold Aw
      rw [Gf_gr (β := β) ht0, lof, ENNReal.ofReal_mul (by positivity)]
      calc _ ≤ cH ^ 4 * (ENNReal.ofReal (√t ^ (3 * nO N)) * Gf N (t * β) * (ENNReal.ofReal (t ^ 3) * Jc N (t * β) s)) := by
            gcongr; exact Jc_gr ht1 hs0.le
        _ = _ := by unfold Gf; ring
    have b2 : ex (6 / Q) ≤ ENNReal.ofReal 3 := by
      refine ENNReal.ofReal_le_ofReal ?_
      refine (Real.exp_le_exp.2 (by rw [show 6 / Q = 6 * (1 / Q) by ring]; linarith : 6 / Q ≤ 1)).trans ?_
      linarith [Real.exp_one_lt_d9]
    have b3 : ENNReal.ofReal (3 * v * κ) * (ENNReal.ofReal (β⁻¹) * (ENNReal.ofReal ((β ^ 3)⁻¹) * Gf N β)) ≤
        ENNReal.ofReal (1 / Q) * Aw N β s := by
      refine err_le hc hβ hy (by linarith) (by positivity) hJg ?_
      refine le_trans ?_ (h.xβ hQ1 hk1)
      have := h.xk hQ1 hk1 (a := 1) (by norm_num)
      rw [pow_one] at this
      refine le_trans ?_ this
      rw [← hκ, ← hM]; gcongr; linarith
    calc _ ≤ ex (6 / Q) * (cH ^ 4 * (cH ^ nO N * (X + volume (Rg 1) * (ENNReal.ofReal (β⁻¹) * (ENNReal.ofReal ((β ^ 3)⁻¹) * gN N β))))) := by
          refine b1.trans (mul_le_mul' hlo ?_)
          gcongr
          exact a2.trans (add_le_add le_rfl (mul_le_mul_right htail _))
      _ = ex (6 / Q) * (cH ^ 4 * (cH ^ nO N * X)) + ex (6 / Q) * (volume (Rg 1) * cH ^ 4 * (ENNReal.ofReal (β⁻¹) *
            (ENNReal.ofReal ((β ^ 3)⁻¹) * Gf N β))) := by unfold Gf; ring
      _ ≤ ex (6 / Q) * (ex (1 / Q) * Cz N β s) + ENNReal.ofReal 3 * (volume (Rg 1) * cH ^ 4 * (ENNReal.ofReal (β⁻¹) *
            (ENNReal.ofReal ((β ^ 3)⁻¹) * Gf N β))) := by gcongr
      _ = ex (7 / Q) * Cz N β s + ENNReal.ofReal (3 * v * κ) * (ENNReal.ofReal (β⁻¹) * (ENNReal.ofReal ((β ^ 3)⁻¹) * Gf N β)) := by
          rw [show 7 / Q = 6 / Q + 1 / Q by ring, ex_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), hv, hκ,
            ENNReal.ofReal_toReal hvol, ENNReal.ofReal_toReal hκt]; ring
      _ ≤ _ := add_le_add le_rfl b3
  have hAt : Aw N β s ≠ ∞ := ENNReal.mul_ne_top hκt (ENNReal.mul_ne_top (Gf_ne_top β) (Jc_ne_top hβ.le))
  have hA2 : Aw N β s ≤ ex (9 / Q) * Cz N β s := by
    refine (absorb hAt hQi0 (by linarith) hA).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [show 9 / Q = 2 * (1 / Q) + 7 / Q by ring, ex_add]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have b1 := one_sub_ge hQi0.le (by linarith)
    have := inv_anti₀ (Real.exp_pos _) b1
    rwa [Real.exp_neg, inv_inv] at this
  -- the valley
  have hδ : 0 < (x ^ 2)⁻¹ := by positivity
  have hδ1 : (x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx1)
  have hl3 := le3_le h hQ hk40
  have hε : 0 < 1 / (4 * Q) := by positivity
  have hεQ : 1 / (4 * Q) = 1 / 4 * (1 / Q) := by field_simp
  have hlE := lE_ge h hQ hk40 (η := 1 / (4 * Q)) hε.le
  have hE : 4 * Q ≤ 1 / 2 * lE N β (√(1 / (4 * Q) * s0 s)) (x ^ 2)⁻¹ := by
    have b1 := h.xk hQ1 hk1 (a := 10) le_rfl
    have b2 : 8 * Q ≤ 1 / (4 * Q) * x / (2 ^ 33 * Q ^ 8) := by
      rw [le_div_iff₀ (by positivity), one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      calc _ = 2 ^ 38 * Q ^ 10 := by ring
        _ ≤ k * Q ^ 10 := by gcongr; linarith
        _ ≤ x := b1
    linarith
  have hτ : ex (-(1 / 2 * lE N β (√(1 / (4 * Q) * s0 s)) (x ^ 2)⁻¹)) * ENNReal.ofReal (8 ^ (nO N + 1)) ≤ ENNReal.ofReal (1 / Q) := by
    rw [ex, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have b1 := eight_le (nO N + 1)
    have b2 : Real.exp (-Q) ≤ 1 / Q := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp Q])
    refine le_trans ?_ b2
    calc _ ≤ Real.exp (-(4 * Q)) * Real.exp (3 * (nO N + 1 : ℕ)) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; push_cast; linarith
  have hol := out_lo hB hβ hs0 hδ hδ1 hε (by rw [hεQ]; linarith) hQi0.le hτ
  have hDn : ex (-(7 / Q)) ≤ Dn N β s (x ^ 2)⁻¹ (1 / (4 * Q)) (1 / Q) := by
    unfold Dn
    have hx2 : 6 * Q ^ 2 ≤ x ^ 2 := by
      have := h.xk hQ1 hk1 (a := 2) (by norm_num)
      calc _ ≤ k * Q ^ 2 := by gcongr; linarith
        _ ≤ x := this
        _ ≤ _ := le_self_pow₀ hx1 (by norm_num)
    have d1 : ex (-(1 / Q)) ≤ dn (x ^ 2)⁻¹ ^ (nO N + 3) := by
      refine le_trans ?_ (pow_le_pow_left' dn_ge _)
      rw [ex_pow]
      refine ex_mono ?_
      push_cast
      have b1 : ((x ^ 2)⁻¹) ^ 2 ≤ 1 / (6 * Q ^ 2) := by
        rw [one_div]
        calc _ ≤ (x ^ 2)⁻¹ := pow_le_of_le_one hδ.le hδ1 two_ne_zero
          _ ≤ _ := inv_anti₀ (by positivity) hx2
      have b2 : ((nO N : ℝ) + 3) * (2 * ((x ^ 2)⁻¹) ^ 2) ≤ 3 * Q * (2 * (1 / (6 * Q ^ 2))) := by gcongr; linarith
      have b3 : 3 * Q * (2 * (1 / (6 * Q ^ 2))) = 1 / Q := by field_simp; norm_num
      linarith
    have d2 : ex (-(1 / Q)) ≤ ex (-le3 N β (x ^ 2)⁻¹) := ex_mono (by linarith)
    have d3 : ex (-(2 * (1 / Q))) ≤ ENNReal.ofReal (1 - 1 / Q) := ENNReal.ofReal_le_ofReal (one_sub_ge hQi0.le (by linarith))
    have d4 : ex (-(3 * (1 / Q))) ≤ ENNReal.ofReal ((1 - 4 * (1 / (4 * Q))) / (1 + 4 * ((x ^ 2)⁻¹) ^ 2 / s0 s)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hsp := s0_pos hs0
      have b0 : 4 * (1 / (4 * Q)) = 1 / Q := by field_simp
      have b1 : 4 * ((x ^ 2)⁻¹) ^ 2 / s0 s ≤ 1 / Q := by
        have b2 := s0_ge hQ1
        have b3 : 2 ^ 23 * Q ^ 7 ≤ (x ^ 2) ^ 2 := by
          have := h.xk hQ1 hk1 (a := 7) (by norm_num)
          calc _ ≤ k * Q ^ 7 := by gcongr; linarith
            _ ≤ x := this
            _ ≤ x ^ 4 := le_self_pow₀ hx1 (by norm_num)
            _ = _ := by ring
        rw [div_le_iff₀ hsp]
        calc 4 * ((x ^ 2)⁻¹) ^ 2 ≤ 4 * (2 ^ 23 * Q ^ 7)⁻¹ := by rw [inv_pow]; gcongr
          _ = 1 / Q * (2 ^ 21 * Q ^ 6)⁻¹ := by field_simp; norm_num
          _ ≤ _ := by gcongr
      have b4 : 0 ≤ 4 * ((x ^ 2)⁻¹) ^ 2 / s0 s := by positivity
      rw [b0, show -(3 * (1 / Q)) = -(2 * (1 / Q)) + -(1 / Q) by ring, Real.exp_add, div_eq_mul_inv (1 - 1 / Q)]
      refine mul_le_mul (one_sub_ge hQi0.le (by linarith)) ?_ (Real.exp_pos _).le (by linarith)
      rw [Real.exp_neg]
      refine inv_anti₀ (by linarith) ?_
      linarith [Real.add_one_le_exp (1 / Q)]
    rw [show -(7 / Q) = -(1 / Q) + (-(1 / Q) + (-(2 * (1 / Q)) + -(3 * (1 / Q)))) by ring, ex_add, ex_add, ex_add]
    exact mul_le_mul' d1 (mul_le_mul' d2 (mul_le_mul' d3 d4))
  have hB2 : Bw N β s ≤ ex (9 / Q) * Out N β s := by
    have b1 : Bw N β s ≤ ex (7 / Q) * Out N β s := by
      refine ex_move ((mul_le_mul_left hDn _).trans (le_trans (le_of_eq ?_) hol))
      unfold Bw; ring
    refine b1.trans (mul_le_mul_left (ex_mono ?_) _)
    gcongr; norm_num
  rw [Zup_eq β s, Wz_eq, mul_add]
  exact add_le_add hA2 hB2

end YangMills.TrackVW
