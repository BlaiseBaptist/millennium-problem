import YangMills.TrackVL.Valley
import YangMills.TrackWC.Growth

/-!
# Track VL, part 6: from the one-loop law of the valley to `K = c log β`

**`ValleyLaw b L₀` is a hypothesis. It is not proved here.** It says that the defect of the decimated weight `f_n` on the box
`L = b^m L₀` is its one-loop value, with the valley of flat connections integrated with the weight `rho^(-2)`, up to an error
`C L^p β^(-a)`.

`step_power`: `ValleyLaw b L₀` and `Gap b L₀` (proved for `b = 2, 3`, `L₀ ≥ 8`) give the step inequality for all `n, m ≤ c log β`,
that is on boxes up to a small power of `β`. The dependence of the valley on the box is not assumed: it is `valley_compare`.

Such boxes are far below the correlation length `exp (const β)`. This says nothing about the infrared problem.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackD YangMills.TrackF YangMills.TrackWC

namespace YangMills.TrackVL

theorem rho_congr {N N' : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (h : N = N') : rho N = rho N' := by
  subst h; rfl

section
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

instance pow_ne (b m : ℕ) [NeZero b] : ∀ μ, NeZero ((fun μ => b ^ m * N μ) μ) := fun μ =>
  ⟨Nat.mul_ne_zero (pow_ne_zero m (NeZero.ne b)) (NeZero.ne (N μ))⟩

/-- The box part of the valley integral, relative to the box `N`. -/
def Bv (b : ℕ) [NeZero b] (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (m : ℕ) : ℝ := dB N fun μ => b ^ m * N μ

theorem Bv_le {b L : ℕ} [NeZero b] (hB : Bx L N) (m : ℕ) : |Bv b N m| ≤ K4 / (L : ℝ) ^ 2 := by
  haveI : NeZero (b ^ m) := ⟨pow_ne_zero m (NeZero.ne b)⟩
  exact valley_compare (b := b ^ m) hB

/-- One more factor `b` changes the valley integral by `K₄ / L²`, with `L` the size of the smaller box. -/
theorem Bv_step {b L : ℕ} [NeZero b] (hB : Bx L N) (m : ℕ) :
    |Bv b N (m + 1) - Bv b N m| ≤ K4 / ((b ^ m * L : ℕ) : ℝ) ^ 2 := by
  haveI i1 : NeZero (b ^ m) := ⟨pow_ne_zero m (NeZero.ne b)⟩
  haveI i2 : NeZero (b ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (NeZero.ne b)⟩
  haveI i3 : ∀ μ, NeZero ((fun μ => b * (fun μ => b ^ m * N μ) μ) μ) := fun μ =>
    ⟨Nat.mul_ne_zero (NeZero.ne b) (Nat.mul_ne_zero i1.ne (NeZero.ne (N μ)))⟩
  have h := valley_compare (b := b) (hB.scale (b := b ^ m) i1.ne)
  have e : Bv b N (m + 1) - Bv b N m = dB (fun μ => b ^ m * N μ) fun μ => b * (fun μ => b ^ m * N μ) μ := by
    unfold Bv dB
    rw [← integral_sub (dB_integrable (b := b ^ (m + 1)) hB) (dB_integrable (b := b ^ m) hB)]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    have e1 : rho (fun μ => b ^ (m + 1) * N μ) = rho fun μ => b * (fun μ => b ^ m * N μ) μ :=
      rho_congr (funext fun μ => by simp only; ring)
    simp only [e1]; ring
  rw [e]; exact h

end

theorem Bx_one {L : ℕ} (h : 4 ≤ L) : Bx L (bx L (2 * L)) where
  four := h
  lo μ := by rw [bx_eq]; fin_cases μ <;> simp; all_goals omega
  hi μ := by rw [bx_eq]; fin_cases μ <;> simp; all_goals omega

theorem Bx_two {L : ℕ} (h : 4 ≤ L) : Bx L (bx (2 * L) (2 * L)) where
  four := h
  lo μ := by rw [bx_eq]; fin_cases μ <;> simp <;> omega
  hi μ := by rw [bx_eq]; fin_cases μ <;> simp

/-- One-loop value of the defect, up to the term `u` that does not depend on the box. -/
def D1 (b L₀ : ℕ) [NeZero b] [NeZero L₀] [NeZero (2 * L₀)] (l₁ l₂ t₁ t₂ β : ℝ) (m : ℕ) : ℝ :=
  2 * Real.log (Real.log β + l₁ + t₁ * Bv b (bx L₀ (2 * L₀)) m) -
    Real.log (Real.log β + l₂ + t₂ * Bv b (bx (2 * L₀) (2 * L₀)) m)

/-- **HYPOTHESIS (step 2 of the plan, not proved).** One loop along the whole valley of flat connections, with a local error
`C L^p β^(-a)`, for the decimated weights `f_n`, `n ≤ c₀ log β`. The constants may depend on `b` and `L₀`, not on `n`, `m`, `β`. -/
def ValleyLaw (b L₀ : ℕ) [NeZero b] [NeZero L₀] [NeZero (2 * L₀)] : Prop :=
  ∃ (a C c₀ l₁ l₂ t₁ t₂ : ℝ) (p : ℕ) (u : ℝ → ℕ → ℝ), 0 < a ∧ 0 ≤ C ∧ 0 < c₀ ∧ ∀ᶠ β : ℝ in atTop,
    ∀ n : ℕ, (n : ℝ) ≤ c₀ * Real.log β → |u β n - u β (n + 1)| ≤ C * β ^ (-a) ∧
      ∀ (m : ℕ) [NeZero (b ^ m * L₀)], ((b ^ m * L₀ : ℕ) : ℝ) ^ p ≤ β ^ a →
        |defectW UGroup.su2 (decW UGroup.su2 b β n) (b ^ m * L₀) - (hS (b ^ m * L₀) + u β n + D1 b L₀ l₁ l₂ t₁ t₂ β m)| ≤
          C * ((b ^ m * L₀ : ℕ) : ℝ) ^ p * β ^ (-a)

theorem log_near {y l t B B' δ M : ℝ} (hy : 0 < y) (h1 : 2 * (|l| + |t| * M) ≤ y) (hB : |B| ≤ M) (hB' : |B'| ≤ M)
    (h : |B' - B| ≤ δ) : |Real.log (y + l + t * B') - Real.log (y + l + t * B)| ≤ 2 * |t| * δ / y := by
  have pos : ∀ x, |x| ≤ M → y / 2 ≤ y + l + t * x := fun x hx => by
    have h2 : |t * x| ≤ |t| * M := by rw [abs_mul]; gcongr
    linarith [neg_abs_le l, neg_abs_le (t * x)]
  have key : ∀ x x', |x| ≤ M → |x'| ≤ M → |x' - x| ≤ δ →
      Real.log (y + l + t * x') - Real.log (y + l + t * x) ≤ 2 * |t| * δ / y := fun x x' hx hx' hd => by
    have p := pos x hx
    have p' := pos x' hx'
    have hp : 0 < y + l + t * x := by linarith
    have hp' : 0 < y + l + t * x' := by linarith
    rw [← Real.log_div hp'.ne' hp.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hp.ne']
    have h3 : y + l + t * x' - (y + l + t * x) ≤ |t| * δ := by
      calc _ = t * (x' - x) := by ring
        _ ≤ |t * (x' - x)| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; gcongr
    have h4 : 0 ≤ |t| * δ := mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hd)
    calc _ ≤ |t| * δ / (y + l + t * x) := by gcongr
      _ ≤ |t| * δ / (y / 2) := by gcongr
      _ = _ := by field_simp
  rw [abs_le]
  have k1 := key B B' hB hB' h
  have k2 := key B' B hB' hB (by rwa [abs_sub_comm])
  constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- **The step inequality on boxes up to a power of `β`, from the law of the valley.** -/
theorem step_power {b L₀ : ℕ} [NeZero b] [NeZero L₀] [NeZero (2 * L₀)] (hb : 2 ≤ b) (hL₀ : 4 ≤ L₀) (hG : Gap b L₀)
    (hV : ValleyLaw b L₀) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ β : ℝ in atTop, ∀ n m : ℕ, (n : ℝ) ≤ c * Real.log β →
      (m : ℝ) ≤ c * Real.log β →
        defectW UGroup.su2 (decW UGroup.su2 b β n) (b ^ (m + 1) * L₀) <
          defectW UGroup.su2 (decW UGroup.su2 b β (n + 1)) (b ^ m * L₀) := by
  obtain ⟨a, C, c₀, l₁, l₂, t₁, t₂, p, u, ha, hC, hc₀, hlaw⟩ := hV
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlb : 0 < Real.log b := Real.log_pos hb1
  have hL0 : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  set c := min (c₀ / 2) (a / (2 * ((p : ℝ) + 2) * Real.log b)) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hc1 : c ≤ c₀ / 2 := min_le_left _ _
  have hc2 : c * Real.log b * ((p : ℝ) + 2) ≤ a / 2 := by
    calc _ ≤ a / (2 * ((p : ℝ) + 2) * Real.log b) * Real.log b * ((p : ℝ) + 2) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  set M := K4 / (L₀ : ℝ) ^ 2 with hM
  have hK := K4_nonneg
  have hM0 : 0 ≤ M := by positivity
  set R := (4 * |t₁| + 2 * |t₂|) * K4 with hR
  have hR0 : 0 ≤ R := by positivity
  set G := (b : ℝ) ^ p * (L₀ : ℝ) ^ (p + 2) with hGd
  have hG0 : 0 < G := by positivity
  have hpow : Tendsto (fun β : ℝ => β ^ (a / 2)) atTop atTop := tendsto_rpow_atTop (by linarith)
  refine ⟨c, hc0, ?_⟩
  filter_upwards [hlaw, hpow.eventually_ge_atTop (G * (1 + 120 * C)), eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 / c₀ + 2 * (|l₁| + |t₁| * M) + 2 * (|l₂| + |t₂| * M) + 40 * R + 1)]
    with β hβ hβG hβ1 hy n m hn hm
  have hβ0 : 0 < β := by linarith
  set y := Real.log β with hyd
  have q1 : 0 ≤ |l₁| + |t₁| * M := by positivity
  have q2 : 0 ≤ |l₂| + |t₂| * M := by positivity
  have q3 : 0 < 2 / c₀ := by positivity
  have hy0 : 0 < y := by linarith
  have hn1 : (n : ℝ) ≤ c₀ * y := by nlinarith
  have hn2 : ((n + 1 : ℕ) : ℝ) ≤ c₀ * y := by
    have h1 : 1 ≤ c₀ / 2 * y := by
      have : 2 / c₀ ≤ y := by linarith
      rw [div_le_iff₀ hc₀] at this; linarith
    push_cast; nlinarith
  have hbm : b ^ m ≠ 0 := pow_ne_zero m (NeZero.ne b)
  haveI i1 : NeZero (b ^ m * L₀) := ⟨Nat.mul_ne_zero hbm (NeZero.ne L₀)⟩
  haveI i2 : NeZero (b ^ (m + 1) * L₀) := ⟨Nat.mul_ne_zero (pow_ne_zero _ (NeZero.ne b)) (NeZero.ne L₀)⟩
  haveI i3 : NeZero (b * (b ^ m * L₀)) := ⟨Nat.mul_ne_zero (NeZero.ne b) i1.ne⟩
  have eL : b ^ (m + 1) * L₀ = b * (b ^ m * L₀) := by ring
  set L : ℝ := ((b ^ m * L₀ : ℕ) : ℝ) with hL
  have hLe : L = (b : ℝ) ^ m * L₀ := by rw [hL]; push_cast; ring
  have hLe' : ((b ^ (m + 1) * L₀ : ℕ) : ℝ) = b * L := by rw [eL, hL]; push_cast; ring
  have hLp : 0 < L := by rw [hLe]; positivity
  have hL1 : 1 ≤ L := by rw [hL]; exact_mod_cast Nat.pos_of_ne_zero i1.ne
  -- the box against the power of `β`
  have hbmβ : ((b : ℝ) ^ m) ^ (p + 2) ≤ β ^ (a / 2) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_rpow hβ0]
    push_cast
    calc ((p : ℝ) + 2) * (m * Real.log b) ≤ ((p : ℝ) + 2) * (c * y * Real.log b) := by gcongr
      _ = c * Real.log b * ((p : ℝ) + 2) * y := by ring
      _ ≤ _ := by gcongr
  have hbox : (b * L) ^ p * L ^ 2 ≤ G * β ^ (a / 2) := by
    calc (b * L) ^ p * L ^ 2 = G * ((b : ℝ) ^ m) ^ (p + 2) := by rw [hLe, hGd]; ring
      _ ≤ _ := by gcongr
  have hββ : β ^ a = β ^ (a / 2) * β ^ (a / 2) := by rw [← Real.rpow_add hβ0]; congr 1; ring
  have hβh : 0 < β ^ (a / 2) := Real.rpow_pos_of_pos hβ0 _
  have hbig : (b * L) ^ p * L ^ 2 * (1 + 120 * C) ≤ β ^ a := by
    rw [hββ]
    calc _ ≤ G * β ^ (a / 2) * (1 + 120 * C) := by gcongr
      _ = G * (1 + 120 * C) * β ^ (a / 2) := by ring
      _ ≤ _ := by gcongr
  have hbL : 1 ≤ b * L := by nlinarith
  have hbLp : 1 ≤ (b * L) ^ p := one_le_pow₀ hbL
  have hLL : L ^ p ≤ (b * L) ^ p := pow_le_pow_left₀ hLp.le (le_mul_of_one_le_left hLp.le hb1.le) p
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hsm : (b * L) ^ p ≤ β ^ a := by
    refine le_trans ?_ hbig
    have : 1 ≤ L ^ 2 * (1 + 120 * C) := by nlinarith
    calc (b * L) ^ p = (b * L) ^ p * 1 := (mul_one _).symm
      _ ≤ (b * L) ^ p * (L ^ 2 * (1 + 120 * C)) := by gcongr
      _ = _ := by ring
  have herr : C * (b * L) ^ p * β ^ (-a) < 1 / (120 * L ^ 2) := by
    rw [Real.rpow_neg hβ0.le, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 < (b * L) ^ p * L ^ 2 := by positivity
    calc C * (b * L) ^ p * (120 * L ^ 2) < (b * L) ^ p * L ^ 2 + C * (b * L) ^ p * (120 * L ^ 2) := lt_add_of_pos_left _ h0
      _ = (b * L) ^ p * L ^ 2 * (1 + 120 * C) := by ring
      _ ≤ _ := by rw [one_mul]; exact hbig
  have hβa : 0 < β ^ (-a) := Real.rpow_pos_of_pos hβ0 _
  have err1 : C * L ^ p * β ^ (-a) ≤ C * (b * L) ^ p * β ^ (-a) := by gcongr
  have err2 : C * β ^ (-a) ≤ C * (b * L) ^ p * β ^ (-a) := by
    calc _ = C * 1 * β ^ (-a) := by ring
      _ ≤ _ := by gcongr
  -- the law on the two boxes
  obtain ⟨r1, r2⟩ := hβ n hn1
  have r3 := (hβ (n + 1) hn2).2 m (by rw [← hL]; exact hLL.trans hsm)
  have r4 := r2 (m + 1) (by rw [hLe']; exact hsm)
  rw [hLe'] at r4
  rw [← hL] at r3
  -- the constants
  have hgap : hS (b ^ (m + 1) * L₀) + 1 / (20 * L ^ 2) ≤ hS (b ^ m * L₀) := by
    have := hG (b ^ m * L₀) (Nat.le_mul_of_pos_left L₀ (Nat.pos_of_ne_zero hbm)) i1 i3
    simp only [eL]
    exact this
  -- the valley
  have v1 := Bv_step (b := b) (Bx_one hL₀) m
  have v2 := Bv_step (b := b) (Bx_two hL₀) m
  rw [← hL] at v1 v2
  have w1 := log_near (l := l₁) (t := t₁) hy0 (by linarith) (Bv_le (b := b) (Bx_one hL₀) m) (Bv_le (b := b) (Bx_one hL₀) (m + 1)) v1
  have w2 := log_near (l := l₂) (t := t₂) hy0 (by linarith) (Bv_le (b := b) (Bx_two hL₀) m) (Bv_le (b := b) (Bx_two hL₀) (m + 1)) v2
  have w3 : 2 * (2 * |t₁| * (K4 / L ^ 2) / y) + 2 * |t₂| * (K4 / L ^ 2) / y ≤ 1 / (40 * L ^ 2) := by
    have e : 2 * (2 * |t₁| * (K4 / L ^ 2) / y) + 2 * |t₂| * (K4 / L ^ 2) / y = R / (L ^ 2 * y) := by rw [hR]; field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 40 * R ≤ y := by linarith
    calc R * (40 * L ^ 2) = 40 * R * L ^ 2 := by ring
      _ ≤ y * L ^ 2 := by gcongr
      _ = _ := by ring
  have e1 : 1 / (20 * L ^ 2) = 6 * (1 / (120 * L ^ 2)) := by field_simp; norm_num
  have e2 : 1 / (40 * L ^ 2) = 3 * (1 / (120 * L ^ 2)) := by field_simp; norm_num
  rw [e1] at hgap
  rw [e2] at w3
  unfold D1 at r3 r4
  have s1 := (abs_le.1 w1).2
  have s2 := (abs_le.1 w2).1
  have s3 := (abs_le.1 r3).1
  have s4 := (abs_le.1 r4).2
  have s5 := (abs_le.1 r1).2
  clear r1 r2 r3 r4 w1 w2 v1 v2 hβ hG hbox hbig hsm hbmβ hββ hpow e1 e2 q1 q2 hy hβG hc2
  generalize Real.log (y + l₁ + t₁ * Bv b (bx L₀ (2 * L₀)) (m + 1)) = x1 at *
  generalize Real.log (y + l₁ + t₁ * Bv b (bx L₀ (2 * L₀)) m) = x2 at *
  generalize Real.log (y + l₂ + t₂ * Bv b (bx (2 * L₀) (2 * L₀)) (m + 1)) = x3 at *
  generalize Real.log (y + l₂ + t₂ * Bv b (bx (2 * L₀) (2 * L₀)) m) = x4 at *
  linarith only [s1, s2, s3, s4, s5, w3, hgap, herr, err1, err2]

/-- Scale factor 3, every `L₀ ≥ 8`. -/
theorem step_power_three {L₀ : ℕ} [NeZero L₀] [NeZero (2 * L₀)] (hL₀ : 8 ≤ L₀) (hV : ValleyLaw 3 L₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ β : ℝ in atTop, ∀ n m : ℕ, (n : ℝ) ≤ c * Real.log β → (m : ℝ) ≤ c * Real.log β →
      defectW UGroup.su2 (decW UGroup.su2 3 β n) (3 ^ (m + 1) * L₀) <
        defectW UGroup.su2 (decW UGroup.su2 3 β (n + 1)) (3 ^ m * L₀) :=
  step_power (by norm_num) (by omega) (fun L h => gap_three L (hL₀.trans h)) hV

/-- Scale factor 2, every `L₀ ≥ 8`. -/
theorem step_power_two {L₀ : ℕ} [NeZero L₀] [NeZero (2 * L₀)] (hL₀ : 8 ≤ L₀) (hV : ValleyLaw 2 L₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ β : ℝ in atTop, ∀ n m : ℕ, (n : ℝ) ≤ c * Real.log β → (m : ℝ) ≤ c * Real.log β →
      defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 ^ (m + 1) * L₀) <
        defectW UGroup.su2 (decW UGroup.su2 2 β (n + 1)) (2 ^ m * L₀) :=
  step_power le_rfl (by omega) (fun L h => gap_two L (hL₀.trans h)) hV

end YangMills.TrackVL
