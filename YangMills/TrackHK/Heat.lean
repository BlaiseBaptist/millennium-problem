import YangMills.TrackCN.Main
import YangMills.TrackIP.Decimate

/-!
# Track HK, part 1: the heat-kernel weight on SU(2)

`hk t = Σ_n (n+1) e^{-t n(n+2)/2} χ_n`, `χ_n` the character of dimension `n + 1`. On paper this is the heat kernel at time `t`, about
`(θ/sin θ) e^{-θ²/2t}` near the identity.

* `hk_conv`: `hk s * hk t = hk (s + t)`. `hk_four`: four factors of `hk t` are `hk (4 t)`.
* `skeleton`: the coarse theory with weight `hk (4 t)` IS the fine theory with `hk t` on the plaquettes inside coarse plaquettes and
  weight `1` on all others. So subdividing coarse plaquettes is exact, and three quarters of the fine plaquettes are missing.
* `hk_drop`, `hk_end`: at `t ≥ 2.7` the box `L ≥ 1024` has defect at most `10⁻³` (Track CN's gauge fixing).

Positivity of `hk t` for small `t` is classical. It is not proved here and not used.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackF YangMills.TrackES YangMills.TrackCN YangMills.TrackC
open Dob.Wilson Dob.Geom Dob.Seed

namespace YangMills.TrackHK

/-- The coefficient of `χ_n`. -/
def hc (t : ℝ) (n : ℕ) : ℝ := (n + 1) * Real.exp (-(t * (n * (n + 2)) / 2))

/-- The heat-kernel weight at time `t`. -/
def hk (t : ℝ) (x : S2) : ℝ := ∑' n, hc t n * chi n x

/-- The value at the identity, term by term. -/
def maj (t : ℝ) (n : ℕ) : ℝ := (n + 1) ^ 2 * Real.exp (-(t * (n * (n + 2)) / 2))

theorem hc_nonneg (t : ℝ) (n : ℕ) : 0 ≤ hc t n := by unfold hc; positivity
theorem maj_nonneg (t : ℝ) (n : ℕ) : 0 ≤ maj t n := by unfold maj; positivity

theorem abs_term_le (t : ℝ) (n : ℕ) (x : S2) : |hc t n * chi n x| ≤ maj t n := by
  rw [abs_mul, abs_of_nonneg (hc_nonneg t n)]
  refine (mul_le_mul_of_nonneg_left (abs_chi_le n x) (hc_nonneg t n)).trans (le_of_eq ?_)
  unfold hc maj; ring

theorem maj_summable {t : ℝ} (ht : 0 < t) : Summable (maj t) := by
  have h : ∀ k : ℕ, Summable fun n : ℕ => (n : ℝ) ^ k * Real.exp (-t * n) := fun k =>
    Real.summable_pow_mul_exp_neg_nat_mul k ht
  have h2 : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * Real.exp (-t * n) := by
    refine (((h 2).add ((h 1).mul_left 2)).add (h 0)).congr fun n => ?_
    ring
  refine h2.of_nonneg_of_le (maj_nonneg t) fun n => ?_
  unfold maj
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have : (0 : ℝ) ≤ t * n ^ 2 := by positivity
  nlinarith

theorem term_summable {t : ℝ} (ht : 0 < t) (x : S2) : Summable fun n => hc t n * chi n x :=
  Summable.of_norm_bounded (maj_summable ht) fun n => abs_term_le t n x

theorem hk_cont {t : ℝ} (ht : 0 < t) : Continuous (hk t) :=
  continuous_tsum (fun n => continuous_const.mul (cont_chi n)) (maj_summable ht) fun n x => abs_term_le t n x

theorem hk_class (t : ℝ) : IsClass (hk t) := fun g u => by
  unfold hk; simp only [chi, ht_conj]

/-! ## The semigroup -/

theorem int_chi_self (n : ℕ) : ∫ u, chi n u * chi n u ∂hS = 1 := by
  have e : ∀ u, chi n u * chi n u = ∑ k ∈ Finset.range (n + 1), chi (2 * k) u := by
    intro u
    simp only [chi]
    rw [← Polynomial.eval_mul, U_mul, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring_nf
  simp only [e]
  rw [integral_finsetSum _ fun k _ => integrable_of_cont _ (cont_chi _), Finset.sum_range_succ',
    Finset.sum_eq_zero fun k _ => integral_chi (by omega)]
  simp [chi_zero]

theorem nu_eq (i : ℕ) : nu i = 1 / (i + 1) := by unfold nu; rw [int_chi_self]

theorem comb_hc (s t : ℝ) (N : ℕ) :
    conv hS (comb (Finset.range N) (hc s)) (comb (Finset.range N) (hc t)) = comb (Finset.range N) (hc (s + t)) := by
  rw [conv_comb]
  congr 1; funext i
  have h : (i : ℝ) + 1 ≠ 0 := by positivity
  have e : Real.exp (-((s + t) * (i * (i + 2)) / 2)) =
      Real.exp (-(s * (i * (i + 2)) / 2)) * Real.exp (-(t * (i * (i + 2)) / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [nu_eq]; unfold hc; rw [e]
  field_simp

theorem tail_le {t : ℝ} (ht : 0 < t) (N : ℕ) (x : S2) :
    |hk t x - comb (Finset.range N) (hc t) x| ≤ ∑' n, maj t (n + N) := by
  have h1 := (term_summable ht x).sum_add_tsum_nat_add N
  have e : hk t x - comb (Finset.range N) (hc t) x = ∑' n, hc t (n + N) * chi (n + N) x := by
    unfold hk comb; linarith
  rw [e, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded ((summable_nat_add_iff N).2 (maj_summable ht)).hasSum fun n => abs_term_le t (n + N) x

theorem comb_le {t : ℝ} (ht : 0 < t) (N : ℕ) (x : S2) : |comb (Finset.range N) (hc t) x| ≤ ∑' n, maj t n :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ => abs_term_le t n x).trans
    ((maj_summable ht).sum_le_tsum _ fun n _ => maj_nonneg t n))

theorem hk_le {t : ℝ} (ht : 0 < t) (x : S2) : |hk t x| ≤ ∑' n, maj t n := by
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (maj_summable ht).hasSum fun n => abs_term_le t n x

theorem comb_tendsto {t : ℝ} (ht : 0 < t) (x : S2) :
    Tendsto (fun N => comb (Finset.range N) (hc t) x) atTop (𝓝 (hk t x)) :=
  (term_summable ht x).hasSum.tendsto_sum_nat

/-- **The convolution semigroup.** -/
theorem hk_conv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : conv hS (hk s) (hk t) = hk (s + t) := by
  funext z
  refine tendsto_nhds_unique (f := fun N => comb (Finset.range N) (hc (s + t)) z) (l := atTop) ?_
    (comb_tendsto (by linarith) z)
  rw [tendsto_iff_dist_tendsto_zero]
  have hA := (tendsto_sum_nat_add (maj t)).const_mul (∑' n, maj s n)
  have hB := (tendsto_sum_nat_add (maj s)).mul_const (∑' n, maj t n)
  have hAB := hA.add hB
  rw [mul_zero, zero_mul, add_zero] at hAB
  refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) hAB
  rw [← comb_hc, dist_comm, Real.dist_eq]
  exact conv_close (hk_cont hs) (cont_comb _ _) (hk_cont ht) (cont_comb _ _) (hk_le hs) (comb_le ht N) (tail_le hs N)
    (tail_le ht N) z

theorem hk_four {t : ℝ} (ht : 0 < t) : convPow hS (hk t) 3 = hk (4 * t) := by
  simp only [convPow]
  rw [hk_conv ht ht, hk_conv (by linarith) ht, hk_conv (by linarith) ht]
  congr 1; ring

/-- **What subdivision gives in four dimensions.** Weight `hk t` on the fine plaquettes that lie in coarse plaquettes (`Recv`), weight `1` on
the others: the partition function is that of the coarse lattice with weight `hk (4 t)`. The fine theory of the chain has `hk t` on
ALL plaquettes; the ones with weight `1` here, three quarters of them, are what is missing. -/
theorem skeleton {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {t : ℝ} (ht : 0 < t)
    {F : Plaquette (QTorus (TrackIP.dN N)) → S2 → ℝ} (h1 : ∀ p, TrackIP.Recv p → F p = hk t)
    (h2 : ∀ p, ¬ TrackIP.Recv p → F p = fun _ => 1) :
    ∫ U, ∏ p, F p (plaquetteHolonomy U p) ∂(haarConfigG UGroup.su2 (Site := QTorus (TrackIP.dN N))) =
      ∫ V, ∏ P, hk (4 * t) (plaquetteHolonomy V P) ∂(haarConfigG UGroup.su2 (Site := QTorus N)) := by
  have h := TrackIP.endpoint (G := UGroup.su2) (hk_cont ht) (hk_class t) h1 h2
  rw [h]
  exact integral_congr_ae (Eventually.of_forall fun V => by
    show ∏ P, convPow hS (hk t) 3 _ = _
    rw [hk_four ht])

/-! ## The strong-coupling end -/

theorem tail_sum {t : ℝ} (ht : 2.7 ≤ t) : ∑' n, maj t (n + 1) ≤ 1 / 14 := by
  have h0 : 0 < t := by linarith
  have e1 : Real.exp (-(1.5 * t)) ≤ 0.0176 := by
    have a := Real.exp_one_gt_d9
    have b := Real.add_one_le_exp (0.05 : ℝ)
    have c : (57 : ℝ) ≤ Real.exp 4.05 := by
      rw [show (4.05 : ℝ) = (4 : ℕ) * 1 + 0.05 by norm_num, Real.exp_add, Real.exp_nat_mul]
      have : (2.718 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      calc (57 : ℝ) ≤ 2.718 ^ 4 * 1.05 := by norm_num
        _ ≤ _ := mul_le_mul this (by linarith) (by norm_num) (by positivity)
    calc Real.exp (-(1.5 * t)) ≤ Real.exp (-4.05) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 4.05)⁻¹ := Real.exp_neg _
      _ ≤ (57 : ℝ)⁻¹ := inv_anti₀ (by norm_num) c
      _ ≤ _ := by norm_num
  have e2 : Real.exp (-(2.5 * t)) ≤ 0.0025 := by
    have a := Real.exp_one_gt_d9
    have c : (400 : ℝ) ≤ Real.exp 6 := by
      rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have : (2.718 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
      exact le_trans (by norm_num) this
    calc Real.exp (-(2.5 * t)) ≤ Real.exp (-6) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 6)⁻¹ := Real.exp_neg _
      _ ≤ (400 : ℝ)⁻¹ := inv_anti₀ (by norm_num) c
      _ = _ := by norm_num
  set q := 9 / 4 * Real.exp (-(2.5 * t)) with hq
  have q0 : 0 ≤ q := by positivity
  have q1 : q ≤ 0.006 := by rw [hq]; linarith
  have g := (hasSum_geometric_of_lt_one q0 (by linarith)).mul_left (4 * Real.exp (-(1.5 * t)))
  have hb : ∀ n : ℕ, maj t (n + 1) ≤ 4 * Real.exp (-(1.5 * t)) * q ^ n := by
    intro n
    have p : ((n : ℝ) + 2) ^ 2 ≤ 4 * (9 / 4) ^ n := by
      have h : ((n : ℝ) + 2) ≤ 2 * (3 / 2) ^ n := by
        induction n with
        | zero => norm_num
        | succ n ih => rw [pow_succ]; push_cast; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
      calc ((n : ℝ) + 2) ^ 2 ≤ (2 * (3 / 2) ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
        _ = 4 * (9 / 4) ^ n := by rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    have r : Real.exp (-(t * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 2)) / 2)) ≤
        Real.exp (-(1.5 * t)) * Real.exp (-(2.5 * t)) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : (n : ℝ) ≤ n ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) n
      push_cast; nlinarith
    calc maj t (n + 1) = ((n : ℝ) + 2) ^ 2 * Real.exp (-(t * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 2)) / 2)) := by
          unfold maj; push_cast; ring
      _ ≤ (4 * (9 / 4) ^ n) * (Real.exp (-(1.5 * t)) * Real.exp (-(2.5 * t)) ^ n) :=
          mul_le_mul p r (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [hq, mul_pow]; ring
  refine (((summable_nat_add_iff 1).2 (maj_summable h0)).tsum_le_tsum hb g.summable).trans ?_
  rw [g.tsum_eq]
  have : (1 - q)⁻¹ ≤ 1.01 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have h1q : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
  calc 4 * Real.exp (-(1.5 * t)) * (1 - q)⁻¹ ≤ 4 * 0.0176 * 1.01 := by gcongr
    _ ≤ _ := by norm_num

theorem hk_two_sided {t : ℝ} (ht : 0 < t) (x : S2) :
    hk t x ≤ hk t 1 ∧ 1 - ∑' n, maj t (n + 1) ≤ hk t x ∧ hk t 1 = 1 + ∑' n, maj t (n + 1) := by
  have e1 : hk t 1 = ∑' n, maj t n := by
    unfold hk; refine tsum_congr fun n => ?_
    rw [chi_at_one]; unfold hc maj; ring
  have e2 : ∑' n, maj t n = 1 + ∑' n, maj t (n + 1) := by
    rw [(maj_summable ht).tsum_eq_zero_add]; simp [maj]
  have h1 := abs_le.1 (hk_le ht x)
  have h2 := abs_le.1 (tail_le ht 1 x)
  have e3 : comb (Finset.range 1) (hc t) x = 1 := by simp [comb, hc, chi_zero]
  rw [e3] at h2
  exact ⟨by rw [e1]; exact h1.2, by linarith [h2.1], by rw [e1, e2]⟩

/-- Track CN's bound from the drop instead of the curvature. -/
theorem drop_bound {f : S2 → ℝ} (hc : Continuous f) (hf : ∀ x, 0 < f x) (cf : IsClass f) (h1f : ∀ x, f x ≤ f 1)
    (hd : ∀ x, (1 - 2 * (1 / 14)) * f 1 ≤ f x) {L : ℕ} (hL : 1024 ≤ L) : |defectW UGroup.su2 f L| ≤ 1 / 1000 := by
  haveI : NeZero L := ⟨by omega⟩
  have hb := bet_pos (κ := 1 / 14) (by norm_num) (by norm_num)
  set b := bet (1 / 14) with hbd
  set h : S2 → ℝ := fun x => (Real.log (f 1) - Real.log (f x)) / b with hh
  have hT : Term (G := UGroup.su2) h := by
    refine ⟨(continuous_const.sub (hc.log fun x => (hf x).ne')).div_const _,
      fun x => div_nonneg (sub_nonneg.2 (Real.log_le_log (hf x) (h1f x))) hb.le, fun x => ?_⟩
    simp only [hh]
    rw [div_le_iff₀ hb]
    have h4 := Real.log_le_log (mul_pos (by norm_num) (hf 1)) (hd x)
    rw [Real.log_mul (by norm_num) (hf 1).ne'] at h4
    rw [hbd]; unfold bet; linarith
  have ch : Cls (G := UGroup.su2) h := fun g u => by simp only [hh, cf g u]
  have he : ∀ x, f x = Real.exp (Real.log (f 1)) * Real.exp (-(b * h x)) := fun x => by
    rw [← Real.exp_add]
    simp only [hh]
    rw [mul_div_cancel₀ _ hb.ne']
    ring_nf
    exact (Real.exp_log (hf x)).symm
  have hS' : ∀ k, 2 * ((L - 1) / 2) + 1 ≤ Ssp L k := by
    intro k; fin_cases k <;> simp [Ssp] <;> omega
  rw [defectW_eq (G := UGroup.su2) hT he L]
  refine (Fh_bound_fix hT ch (s := 27 / 25) (R := (L - 1) / 2) hb.le (by norm_num)
    (by rw [hbd, tanh_bet (by norm_num)]; norm_num) (by omega) (by omega) hS').trans
      (le_trans ?_ (er_le (R := (L - 1) / 2) (by omega)))
  rw [card_plaq_seed]
  set R := (L - 1) / 2 with hR
  have h1 : (L : ℝ) ≤ 2 * ((R : ℝ) + 1) := by exact_mod_cast (by omega : L ≤ 2 * (R + 1))
  have h2 : (2 * (L : ℝ)) ^ 4 ≤ (4 * ((R : ℝ) + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  rw [show ((27 / 25 : ℝ))⁻¹ = 25 / 27 by norm_num]
  have hb' : b ≤ 0.078125 := bet_14
  calc 6 * (2 * (L : ℝ)) ^ 4 * (8 * (25 / 27 : ℝ) ^ (R - 1)) * b
      ≤ 6 * (4 * ((R : ℝ) + 1)) ^ 4 * (8 * (25 / 27 : ℝ) ^ (R - 1)) * 0.078125 := by gcongr
    _ = er R := by unfold er; ring

/-- **Heat kernels at time `t ≥ 2.7` pass** on every box `L ≥ 1024`. -/
theorem hk_end {t : ℝ} (ht : 2.7 ≤ t) {L : ℕ} (hL : 1024 ≤ L) : defectW UGroup.su2 (hk t) L ≤ 1 / 1000 := by
  have h0 : 0 < t := by linarith
  have hS1 := tail_sum ht
  have hS0 : 0 ≤ ∑' n, maj t (n + 1) := tsum_nonneg fun n => maj_nonneg t _
  have h := hk_two_sided h0
  refine (le_abs_self _).trans (drop_bound (hk_cont h0) (fun x => ?_) (hk_class t) (fun x => (h x).1) (fun x => ?_) hL)
  · linarith [(h x).2.1]
  · rw [(h 1).2.2]; linarith [(h x).2.1]

end YangMills.TrackHK

#print axioms YangMills.TrackHK.hk_conv
#print axioms YangMills.TrackHK.skeleton
#print axioms YangMills.TrackHK.hk_end
