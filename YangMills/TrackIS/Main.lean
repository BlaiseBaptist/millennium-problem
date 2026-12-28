import YangMills.TrackIS.Torus

/-! # Track IS: the step inequality for the 2D Ising model at small coupling, all boxes -/

namespace YangMills.TrackIS

/-- The defect `2 log Z(L × 2L) - log Z(2L × 2L)`. -/
noncomputable def defect (K : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  2 * Real.log (Zis K L (2 * L)) - Real.log (Zis K (2 * L) (2 * L))

/-- Migdal-Kadanoff, `b = 2`: `artanh (tanh² (2K))`. -/
noncomputable def mk (K : ℝ) : ℝ :=
  1 / 2 * Real.log ((1 + Real.tanh (2 * K) ^ 2) / (1 - Real.tanh (2 * K) ^ 2))

lemma tanh_mk (K : ℝ) : Real.tanh (mk K) = Real.tanh (2 * K) ^ 2 := by
  have h1 : Real.tanh (2 * K) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (Real.abs_tanh_lt_one _)
  have h0 := sq_nonneg (Real.tanh (2 * K))
  set y := Real.tanh (2 * K) ^ 2
  have hz : 0 < (1 + y) / (1 - y) := div_pos (by linarith) (by linarith)
  have h2 : Real.exp (mk K) ^ 2 = (1 + y) / (1 - y) := by
    rw [← Real.exp_nat_mul, mk]; push_cast
    rw [show (2 : ℝ) * (1 / 2 * Real.log ((1 + y) / (1 - y))) = Real.log ((1 + y) / (1 - y)) by ring, Real.exp_log hz]
  have hp := Real.exp_pos (mk K)
  have h3 : (1 - y) ≠ 0 := by linarith
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  rw [eq_div_iff h3] at h2
  field_simp
  nlinarith

theorem defect_nonneg {K : ℝ} (hK : 0 ≤ K) (L : ℕ) [NeZero L] : 0 ≤ defect K L := by
  have h := Ztw_le_Z2 (tlT (M := L) (N := 2 * L)) hdT seamT K hK
  rw [Ztw_eq, Z2_eq] at h
  have := Real.log_le_log (Zis_pos K) h
  rw [Real.log_pow] at this; push_cast at this
  unfold defect; linarith

/-- Comparison of defects from a comparison of excesses. -/
lemma defect_le {K K' p : ℝ} {L L' : ℕ} [NeZero L] [NeZero L']
    (h : Zis K L (2 * L) ^ 2 - Zis K (2 * L) (2 * L) ≤ p * Zis K L (2 * L) ^ 2)
    (h' : p * Zis K' L' (2 * L') ^ 2 ≤ Zis K' L' (2 * L') ^ 2 - Zis K' (2 * L') (2 * L')) :
    defect K L ≤ defect K' L' := by
  have a := Zis_pos (M := L) (N := 2 * L) K
  have b := Zis_pos (M := 2 * L) (N := 2 * L) K
  have a' := Zis_pos (M := L') (N := 2 * L') K'
  have b' := Zis_pos (M := 2 * L') (N := 2 * L') K'
  have hp : 0 < 1 - p := by
    by_contra hc
    nlinarith [pow_pos a' 2]
  have h1 : Real.log ((1 - p) * Zis K L (2 * L) ^ 2) ≤ Real.log (Zis K (2 * L) (2 * L)) :=
    Real.log_le_log (by positivity) (by linarith)
  have h2 : Real.log (Zis K' (2 * L') (2 * L')) ≤ Real.log ((1 - p) * Zis K' L' (2 * L') ^ 2) :=
    Real.log_le_log b' (by linarith)
  rw [Real.log_mul hp.ne' (by positivity), Real.log_pow] at h1 h2
  push_cast at h1 h2
  unfold defect; linarith

lemma sinh_le {x : ℝ} : Real.sinh x ≤ x * Real.exp x := by
  have h1 := Real.add_one_le_exp (-(2 * x))
  have h2 : Real.exp (-x) = Real.exp x * Real.exp (-(2 * x)) := by rw [← Real.exp_add]; ring_nf
  rw [Real.sinh_eq, h2]
  nlinarith [Real.exp_pos x]

lemma exp_le_inv {x : ℝ} (h : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h1 := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h1
  rw [le_div_iff₀ (by linarith)]
  have := Real.exp_pos x
  calc Real.exp x * (1 - x) ≤ Real.exp x * (Real.exp x)⁻¹ := by gcongr; linarith
    _ = 1 := mul_inv_cancel₀ this.ne'

lemma q_le {K : ℝ} (hK : 0 ≤ K) (hK1 : K ≤ 1 / 400) :
    Real.sinh (2 * K) / 2 * Real.exp (16 * K) ≤ 21 / 20 * K := by
  have h1 : Real.sinh (2 * K) ≤ 2 * K * Real.exp (2 * K) := sinh_le
  have h2 : Real.exp (18 * K) ≤ 21 / 20 :=
    (exp_le_inv (by linarith)).trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  calc Real.sinh (2 * K) / 2 * Real.exp (16 * K) ≤ (2 * K * Real.exp (2 * K)) / 2 * Real.exp (16 * K) := by gcongr
    _ = K * Real.exp (18 * K) := by rw [show 18 * K = 2 * K + 16 * K by ring, Real.exp_add]; ring
    _ ≤ _ := by nlinarith

lemma mk_ge {K : ℝ} (hK : 0 ≤ K) (hK1 : K ≤ 1 / 400) :
    0 ≤ mk K ∧ 39 / 10 * K ^ 2 ≤ Real.sinh (2 * mk K) / 2 * Real.exp (-(16 * mk K)) := by
  have hc := Real.cosh_pos (2 * K)
  have hs : 0 ≤ Real.sinh (2 * K) := Real.sinh_nonneg_iff.2 (by linarith)
  have hs1 : 2 * K ≤ Real.sinh (2 * K) := Real.self_le_sinh_iff.2 (by linarith)
  have hc1 := Real.one_le_cosh (2 * K)
  have hsq := Real.cosh_sq (2 * K)
  have hs2 : Real.sinh (2 * K) ≤ 21 / 10 * K := by
    have h1 := q_le hK hK1
    have h2 := Real.one_le_exp (by linarith : 0 ≤ 16 * K)
    nlinarith
  set y := Real.tanh (2 * K) ^ 2 with hy
  have hyv : y * Real.cosh (2 * K) ^ 2 = Real.sinh (2 * K) ^ 2 := by
    rw [hy, Real.tanh_eq_sinh_div_cosh]; field_simp
  have hy0 : 0 ≤ y := sq_nonneg _
  have hS : Real.sinh (2 * K) ^ 2 ≤ 1 / 30000 := by nlinarith
  have hyu : y ≤ 1 / 30000 := by nlinarith [sq_nonneg (Real.sinh (2 * K))]
  have hyl : 399 / 100 * K ^ 2 ≤ y := by
    rw [hsq] at hyv
    nlinarith [mul_nonneg hy0 (sub_nonneg.2 hS), mul_self_le_mul_self (by linarith) hs1]
  have hz : 0 < (1 + y) / (1 - y) := div_pos (by linarith) (by linarith)
  have hl : y / (1 + y) ≤ mk K := by
    have h1 := Real.one_sub_inv_le_log_of_pos hz
    have h2 : 1 - ((1 + y) / (1 - y))⁻¹ = 2 * (y / (1 + y)) := by
      have : 1 + y ≠ 0 := by linarith
      rw [inv_div]; field_simp; ring
    rw [h2] at h1; unfold mk; linarith
  have hu : mk K ≤ 1 / 20000 := by
    have h1 := Real.log_le_sub_one_of_pos hz
    have h2 : (1 + y) / (1 - y) ≤ 1 + 1 / 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
    unfold mk; linarith
  have h0 : 0 ≤ mk K := le_trans (by positivity) hl
  refine ⟨h0, ?_⟩
  have e1 : 2 * mk K ≤ Real.sinh (2 * mk K) := Real.self_le_sinh_iff.2 (by linarith)
  have e2 : 999 / 1000 ≤ Real.exp (-(16 * mk K)) := by
    have := Real.add_one_le_exp (-(16 * mk K)); linarith
  have e3 : 999 / 1000 * y ≤ mk K := by
    refine le_trans ?_ hl
    rw [le_div_iff₀ (by linarith)]; nlinarith
  calc 39 / 10 * K ^ 2 ≤ (999 / 1000 * y) * (999 / 1000) := by nlinarith
    _ ≤ Real.sinh (2 * mk K) / 2 * Real.exp (-(16 * mk K)) := by
      apply mul_le_mul _ e2 (by norm_num) (by linarith)
      linarith

lemma count (L : ℕ) (hL : 2 ≤ L) : 116 / 25 * (L : ℝ) * (121 / 100) ^ L ≤ (39 / 10) ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (0 : ℝ) < (121 / 100) ^ n := by positivity
    push_cast
    rw [pow_succ, pow_succ]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < n) h3]

instance (L : ℕ) [NeZero L] : NeZero (2 * L) := inferInstance

/-- **The step inequality for the 2D Ising model, every `0 ≤ K ≤ 1/400` and every `L ≥ 2`.** No error term. -/
theorem step {K : ℝ} (hK : 0 ≤ K) (hK1 : K ≤ 1 / 400) (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    defect K (2 * L) ≤ defect (mk K) L := by
  obtain ⟨hk0, hk⟩ := mk_ge hK hK1
  set q := Real.sinh (2 * K) / 2 * Real.exp (16 * K) with hq
  have hq0 : 0 ≤ q := by
    have : 0 ≤ Real.sinh (2 * K) := Real.sinh_nonneg_iff.2 (by linarith)
    positivity
  have hq1 : q ≤ 21 / 20 * K := q_le hK hK1
  have hq2 : q ≤ 21 / 8000 := by linarith
  set s := 1 / 8 + 8 * q ^ 2 + 2 * q with hs
  have hsu : s ≤ 163 / 1250 := by nlinarith
  have hs0 : 0 ≤ s := by positivity
  have hA : 8 * q * s ≤ 11 / 10 * K := by
    have : 8 * s ≤ 652 / 625 := by linarith
    calc 8 * q * s = q * (8 * s) := by ring
      _ ≤ 21 / 20 * K * (652 / 625) := by gcongr
      _ ≤ _ := by nlinarith
  have up := upperT (M := 2 * L) (N := 2 * (2 * L)) hK hq hs (by linarith)
  have lo := lowerT (M := L) (N := 2 * L) hk0
  refine defect_le up (le_trans ?_ lo)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : (8 * q) ^ (2 * L) * s ^ (2 * L) ≤ (121 / 100) ^ L * (K ^ 2) ^ L := by
    rw [← mul_pow, ← mul_pow, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ L
    calc (8 * q * s) ^ 2 ≤ (11 / 10 * K) ^ 2 := pow_le_pow_left₀ (by positivity) hA 2
      _ = _ := by ring
  have h2 : (8 * q) ^ (2 * L) * s ^ (2 * L) / (1 - s) ≤ 29 / 25 * ((121 / 100) ^ L * (K ^ 2) ^ L) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ (121 / 100 : ℝ) ^ L * (K ^ 2) ^ L := by positivity
    nlinarith
  have h3 := count L hL
  have h4 : (0 : ℝ) ≤ (K ^ 2) ^ L := by positivity
  calc 2 * ((2 * (2 * L) : ℕ) : ℝ) * ((8 * q) ^ (2 * L) * s ^ (2 * L) / (1 - s))
      ≤ 2 * ((2 * (2 * L) : ℕ) : ℝ) * (29 / 25 * ((121 / 100) ^ L * (K ^ 2) ^ L)) := by gcongr
    _ = 2 * (116 / 25 * (L : ℝ) * (121 / 100) ^ L) * (K ^ 2) ^ L := by push_cast; ring
    _ ≤ 2 * (39 / 10) ^ L * (K ^ 2) ^ L := by gcongr
    _ = 2 * (39 / 10 * K ^ 2) ^ L := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

end YangMills.TrackIS

#print axioms YangMills.TrackIS.step
#print axioms YangMills.TrackIS.excess
#print axioms YangMills.TrackIS.tanh_mk
#print axioms YangMills.TrackIS.defect_nonneg
