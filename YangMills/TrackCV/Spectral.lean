import YangMills.TrackA.Gap
import YangMills.TrackJ.Wilson

/-!
# Track CV, part 1: the gap of one slice and the defects of all slabs over it

`slab G β T n = 2 log Z(T × n³) - log Z(2T × n³)`; `defect G β L = slab G β L (2L)`.

* `slab_shift`: a gap `m` on `(ℤ/n)³` and the slab defect at a shorter time `T₀` bound it at `T`.
* `slab_two_le`: the bound that needs no hypothesis, `slab G β 2 n ≤ 48 β n³`.
* `slab_elongated`: so `slab G β T n ≤ 2 exp(48 β n³ - m (T - 2))`; small once `T ≫ n³ / m`.
* `hasGap_iff_slab`: this family of bounds is **equivalent** to the gap `m`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackCV

open YangMillsMassGap MeasureTheory YangMills.TrackA

variable {d : ℕ} {G : G5A.UGroup d}

variable (G) in
/-- `2 log Z(T × n³) - log Z(2T × n³)`. -/
def slab (β : ℝ) (T n : ℕ) : ℝ := 2 * R5.FwG G β T n n n - R5.FwG G β (2 * T) n n n

theorem defect_eq_slab (β : ℝ) (L : ℕ) : defect G β L = slab G β L (2 * L) := rfl

/-- Excited ratios of the slice: the data used below. -/
theorem ratios {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) [NeZero n] :
    ∃ (ι : Type) (r : ι → ℝ), (∀ i, 0 ≤ r i) ∧ (∀ i, r i ≤ 1) ∧
      (∀ t, 2 ≤ t → Summable fun i => r i ^ t) ∧
      (∀ T, 2 ≤ T → slab G β T n =
        2 * Real.log (1 + RPrime.X r T) - Real.log (1 + RPrime.X r (2 * T))) ∧
      ∀ m : ℝ, HasGap G hβ n m ↔ ∀ i, r i ≤ Real.exp (-m) := by
  obtain ⟨ι, B, μ, j0, e, c, h0, hmax, hj0, hpos, hB, hZ, he1, hep, he, hc, hbj⟩ :=
    spectral_data (G := G) (S := fun _ => n) hβ
  have key : ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (R5.ZqG G β ![t, n, n, n]) := by
    intro t ht
    have e1 : (![t, n, n, n] : Fin 4 → ℕ) = Fin.cons t (fun _ => n) := by
      funext i; fin_cases i <;> rfl
    rw [e1]; exact hZ t ht
  have hr : ∀ j, 0 ≤ R5.exRatio μ j0 j := fun j => by
    unfold R5.exRatio; split_ifs
    · exact le_rfl
    · exact div_nonneg (h0 j) hpos.le
  have hs : ∀ t, 2 ≤ t → Summable (fun j => R5.exRatio μ j0 j ^ t) := by
    intro t ht
    refine Summable.of_nonneg_of_le (fun j => pow_nonneg (hr j) t) (fun j => ?_)
      ((key t ht).summable.div_const (μ j0 ^ t))
    unfold R5.exRatio; split_ifs
    · rw [zero_pow (by omega)]; exact div_nonneg (pow_nonneg (h0 j) t) (pow_pos hpos t).le
    · rw [div_pow]
  have hspec : ∀ t, 2 ≤ t → R5.FwG G β t n n n =
      t * Real.log (μ j0) + Real.log (1 + RPrime.X (R5.exRatio μ j0) t) := by
    intro t ht
    unfold R5.FwG
    rw [← (key t ht).tsum_eq]
    exact R5.log_tsum_eq_spectral h0 hpos (by omega) (key t ht).summable
  refine ⟨ι, R5.exRatio μ j0, hr, fun j => ?_, hs, fun T hT => ?_, fun m => ⟨?_, fun H => ?_⟩⟩
  · unfold R5.exRatio; split_ifs
    · exact zero_le_one
    · exact (div_le_one hpos).2 (hmax j)
  · unfold slab
    rw [hspec T hT, hspec (2 * T) (by omega)]; push_cast; ring
  · rintro ⟨-, e', he1', -, he', hgap⟩ i
    unfold R5.exRatio; split_ifs with hi
    · exact (Real.exp_pos _).le
    · rw [div_le_iff₀ hpos, hj0]
      -- `e'` is a multiple of the simple top eigenvector, so `B i ⊥ e'`
      obtain ⟨e₂, -, -, hsimple⟩ :=
        R5.transferOp_top_eigen_simple (G := G) (S := fun _ => n) hβ
      have h1 := hsimple e' he'
      have h2 := hsimple (B j0) (by rw [hB j0, hj0])
      have hne : inner ℂ e₂ (B j0) ≠ (0 : ℂ) := by
        intro h
        rw [h, zero_smul] at h2
        have := B.orthonormal.1 j0
        rw [h2, norm_zero] at this
        exact zero_ne_one this
      have h3 : inner ℂ (B j0) (B i) = (0 : ℂ) := B.orthonormal.2 (Ne.symm hi)
      rw [h2, inner_smul_left] at h3
      have h4 : inner ℂ e₂ (B i) = (0 : ℂ) :=
        (mul_eq_zero.1 h3).resolve_left ((map_ne_zero _).2 hne)
      have h5 := hgap (B i) (by rw [h1, inner_smul_left, h4, mul_zero])
      rwa [hB i, norm_smul, B.orthonormal.1 i, mul_one, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (h0 i)] at h5
  · refine ⟨hj0 ▸ hpos, e, he1, hep, he, fun f hf => ?_⟩
    refine norm_le_of_eigenbasis _ (R5.transferOp_isSymmetric hβ) B μ h0 hB j0
      (by positivity) (fun i hij => ?_) (by rw [hbj, inner_smul_left, hf, mul_zero])
    have h2 := H i
    unfold R5.exRatio at h2
    rw [if_neg hij, div_le_iff₀ hpos] at h2
    rwa [← hj0]

/-- `log(1 + X(T)) ≤ slab ≤ 2 X(T)`. -/
theorem slab_bounds {ι : Type} {r : ι → ℝ} (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i ≤ 1)
    (hs : ∀ t, 2 ≤ t → Summable fun i => r i ^ t) {T : ℕ} (hT : 2 ≤ T) :
    Real.log (1 + RPrime.X r T) ≤
        2 * Real.log (1 + RPrime.X r T) - Real.log (1 + RPrime.X r (2 * T)) ∧
      2 * Real.log (1 + RPrime.X r T) - Real.log (1 + RPrime.X r (2 * T)) ≤ 2 * RPrime.X r T := by
  have a := RPrime.X_nonneg h0 T
  have b := RPrime.X_nonneg h0 (2 * T)
  have c := RPrime.X_double_le h0 h1 (hs T hT) (hs (2 * T) (by omega))
  have l1 : Real.log (1 + RPrime.X r (2 * T)) ≤ Real.log (1 + RPrime.X r T) :=
    Real.log_le_log (by linarith) (by linarith)
  have l2 := Real.log_nonneg (by linarith : 1 ≤ 1 + RPrime.X r (2 * T))
  have l3 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + RPrime.X r T)
  constructor <;> linarith

theorem slab_nonneg {β : ℝ} (hβ : 0 ≤ β) {T n : ℕ} (hT : 2 ≤ T) (hn : n ≠ 0) :
    0 ≤ slab G β T n := by
  haveI : NeZero n := ⟨hn⟩
  obtain ⟨ι, r, h0, h1, hs, hsl, -⟩ := ratios (G := G) hβ n
  rw [hsl T hT]
  exact (Real.log_nonneg (by linarith [RPrime.X_nonneg h0 T])).trans (slab_bounds h0 h1 hs hT).1

/-- **Gap and a shorter slab.** With a gap `m` on `(ℤ/n)³`, for `2 ≤ T₀ ≤ T`,
`slab(T) ≤ 2 (exp(slab(T₀)) - 1) exp(-m (T - T₀))`. -/
theorem slab_shift {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} [NeZero n] {m : ℝ} (hg : HasGap G hβ n m)
    {T₀ T : ℕ} (h2 : 2 ≤ T₀) (hT : T₀ ≤ T) :
    slab G β T n ≤ 2 * (Real.exp (slab G β T₀ n) - 1) * Real.exp (-(m * ((T : ℝ) - T₀))) := by
  obtain ⟨ι, r, h0, h1, hs, hsl, hgap⟩ := ratios (G := G) hβ n
  have hr := (hgap m).1 hg
  have hx : RPrime.X r T ≤ RPrime.X r T₀ * Real.exp (-(m * ((T : ℝ) - T₀))) := by
    unfold RPrime.X
    rw [← tsum_mul_right]
    refine (hs T (h2.trans hT)).tsum_le_tsum (fun i => ?_) ((hs T₀ h2).mul_right _)
    have e : Real.exp (-(m * ((T : ℝ) - T₀))) = Real.exp (-m) ^ (T - T₀) := by
      rw [← Real.exp_nat_mul, Nat.cast_sub hT]; congr 1; ring
    rw [e]
    calc r i ^ T = r i ^ T₀ * r i ^ (T - T₀) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 i) (hr i) _) (pow_nonneg (h0 i) _)
  have hx0 : RPrime.X r T₀ ≤ Real.exp (slab G β T₀ n) - 1 := by
    have a := RPrime.X_nonneg h0 T₀
    have b := Real.exp_le_exp.2 (slab_bounds h0 h1 hs h2).1
    rw [← hsl T₀ h2, Real.exp_log (by linarith)] at b
    linarith
  have := (slab_bounds h0 h1 hs (h2.trans hT)).2
  rw [← hsl T (h2.trans hT)] at this
  have := mul_le_mul_of_nonneg_right hx0 (Real.exp_pos (-(m * ((T : ℝ) - T₀)))).le
  nlinarith

/-- **The bound that needs no hypothesis**: it grows like the volume of the slice. -/
theorem slab_two_le {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : slab G β 2 n ≤ 48 * β * (n : ℝ) ^ 3 := by
  have h1 := ((TrackJ.wilson_wilsonLike G).elementary 2 n n n).2.2.1 β hβ
  have h2 := ((TrackJ.wilson_wilsonLike G).elementary 4 n n n).2.2.1 β hβ
  have p1 := ((TrackJ.wilson_wilsonLike G).elementary 2 n n n).2.1 β
  have p2 := ((TrackJ.wilson_wilsonLike G).elementary 4 n n n).2.1 β
  have a : R5.FwG G β 2 n n n ≤ 0 := Real.log_nonpos p1.le h1.1
  have b : -(β * (12 * ((4 * n * n * n : ℕ) : ℝ))) ≤ R5.FwG G β 4 n n n :=
    (Real.le_log_iff_exp_le p2).2 h2.2
  push_cast at b
  unfold slab
  norm_num
  nlinarith

/-- **With no ultraviolet hypothesis**: the gap makes slabs of time extent `T ≫ n³ / m` trivial. -/
theorem slab_elongated {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} [NeZero n] {m : ℝ} (hg : HasGap G hβ n m)
    {T : ℕ} (hT : 2 ≤ T) :
    slab G β T n ≤ 2 * Real.exp (48 * β * (n : ℝ) ^ 3 - m * ((T : ℝ) - 2)) := by
  have h := slab_shift hβ hg le_rfl hT
  have h2 := Real.exp_le_exp.2 (slab_two_le (G := G) hβ n)
  rw [sub_eq_add_neg, Real.exp_add]
  have := mul_le_mul_of_nonneg_right (by linarith : Real.exp (slab G β 2 n) - 1 ≤
    Real.exp (48 * β * (n : ℝ) ^ 3)) (Real.exp_pos (-(m * ((T : ℝ) - 2)))).le
  push_cast at h
  linarith

/-- Exponential decay of the slab defects at fixed `n`, with any prefactor, gives the gap. -/
theorem hasGap_of_slab {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} [NeZero n] {m C : ℝ}
    (h : ∀ T : ℕ, 2 ≤ T → slab G β T n ≤ C * Real.exp (-(m * T))) : HasGap G hβ n m := by
  obtain ⟨ι, r, h0, h1, hs, hsl, hgap⟩ := ratios (G := G) hβ n
  refine (hgap m).2 fun i => ?_
  have key : ∀ T : ℕ, 2 ≤ T → (r i * Real.exp m) ^ T ≤ 2 * C := by
    intro T hT
    have a : r i ^ T ≤ RPrime.X r T :=
      (hs T hT).le_tsum i fun j _ => pow_nonneg (h0 j) T
    have p0 := pow_nonneg (h0 i) T
    have p1 : r i ^ T ≤ 1 := pow_le_one₀ (h0 i) (h1 i)
    have b := (slab_bounds h0 h1 hs hT).1
    rw [← hsl T hT] at b
    have c : Real.log (1 + r i ^ T) ≤ Real.log (1 + RPrime.X r T) :=
      Real.log_le_log (by linarith) (by linarith)
    have e : r i ^ T / 2 ≤ Real.log (1 + r i ^ T) := by
      have := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + r i ^ T)
      refine le_trans ?_ this
      have e2 : 1 - (1 + r i ^ T)⁻¹ = r i ^ T / (1 + r i ^ T) := by field_simp; ring
      rw [e2]
      exact div_le_div_of_nonneg_left p0 (by linarith) (by linarith)
    have f : r i ^ T ≤ 2 * C * Real.exp (-(m * T)) := by linarith [h T hT]
    have g : Real.exp m ^ T = Real.exp (m * T) := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [mul_pow, g]
    calc _ ≤ 2 * C * Real.exp (-(m * T)) * Real.exp (m * T) :=
          mul_le_mul_of_nonneg_right f (Real.exp_pos _).le
      _ = 2 * C := by rw [mul_assoc, ← Real.exp_add]; simp
  have hle : r i * Real.exp m ≤ 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * C) hc
    have h2 := key (N + 2) (by omega)
    have h3 : (r i * Real.exp m) ^ N ≤ (r i * Real.exp m) ^ (N + 2) :=
      pow_le_pow_right₀ hc.le (by omega)
    linarith
  rw [Real.exp_neg, ← one_div]
  exact (le_div_iff₀ (Real.exp_pos m)).2 hle

/-- **A gap `m` on `(ℤ/n)³` is exactly a bound on the slab defects of all time extents**, with
the prefactor `exp(48 β n³)`. Every gauge group, every `β ≥ 0`, no hypothesis. -/
theorem hasGap_iff_slab {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} [NeZero n] {m : ℝ} :
    HasGap G hβ n m ↔ ∀ T : ℕ, 2 ≤ T →
      slab G β T n ≤ 2 * Real.exp (48 * β * (n : ℝ) ^ 3 - m * ((T : ℝ) - 2)) := by
  refine ⟨fun h T hT => slab_elongated hβ h hT, fun h => hasGap_of_slab hβ
    (C := 2 * Real.exp (48 * β * (n : ℝ) ^ 3 + 2 * m)) fun T hT => (h T hT).trans (le_of_eq ?_)⟩
  rw [mul_assoc (2 : ℝ) (Real.exp _), ← Real.exp_add]
  congr 2; ring

end YangMills.TrackCV

#print axioms YangMills.TrackCV.slab_shift
#print axioms YangMills.TrackCV.slab_elongated
#print axioms YangMills.TrackCV.hasGap_iff_slab
