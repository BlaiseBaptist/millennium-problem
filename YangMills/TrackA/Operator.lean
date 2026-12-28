import YangMillsMassGap.R5_Wilson

/-!
# Track A, part 2: from the eigenvalue family to the transfer operator itself

`HasGap G hβ n m` is a statement about the actual operator `R5.transferOpG` on
`L²(slice (ℤ/n)³)`: it has a normalized, a.e. positive ground state `e`, and it contracts
the orthogonal complement of `e` by `exp(-m)` relative to its norm.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackA

open YangMillsMassGap MeasureTheory

/-- If `T` is diagonal in the Hilbert basis `b` with eigenvalues in `[0, ρ]` away from `j0`,
then `‖T f‖ ≤ ρ ‖f‖` for `f ⊥ b j0`. -/
theorem norm_le_of_eigenbasis {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (hT : T.IsSymmetric) (b : HilbertBasis ι ℂ E) (μ : ι → ℝ)
    (h0 : ∀ i, 0 ≤ μ i) (hb : ∀ i, T (b i) = (μ i : ℂ) • b i) (j0 : ι) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hle : ∀ i, i ≠ j0 → μ i ≤ ρ) {f : E} (hf : inner ℂ (b j0) f = 0) :
    ‖T f‖ ≤ ρ * ‖f‖ := by
  have par : ∀ g : E, HasSum (fun i => ‖inner ℂ (b i) g‖ ^ 2) (‖g‖ ^ 2) := by
    intro g
    have h := Complex.hasSum_re (b.hasSum_inner_mul_inner g g)
    have e1 : (inner ℂ g g : ℂ).re = ‖g‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) g
    rw [e1] at h
    refine h.congr_fun ?_ |> fun h => h
    intro i
    rw [← inner_conj_symm g (b i), ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hc : ∀ i, inner ℂ (b i) (T f) = (μ i : ℂ) * inner ℂ (b i) f := by
    intro i
    have h1 : inner ℂ (T (b i)) f = inner ℂ (b i) (T f) := hT (b i) f
    rw [← h1, hb i, inner_smul_left, Complex.conj_ofReal]
  have hsq : ‖T f‖ ^ 2 ≤ ρ ^ 2 * ‖f‖ ^ 2 := by
    refine hasSum_le (fun i => ?_) (par (T f)) ((par f).mul_left (ρ ^ 2))
    rw [hc i, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    by_cases hi : i = j0
    · subst hi; simp [hf]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (hle i hi) 2) (sq_nonneg _)
  rw [← mul_pow] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

variable {d : ℕ} {G : G5A.UGroup d}

section slice
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- An eigenbasis of the transfer operator, its trace formula, and the ground state, together. -/
theorem spectral_data {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (R5.SliceHilbertG G S)) (μ : ι → ℝ) (j0 : ι)
      (e : R5.SliceHilbertG G S) (c : ℂ),
      (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ μ j0 = ‖R5.transferOpG G (S := S) hβ‖ ∧ 0 < μ j0 ∧
      (∀ i, R5.transferOpG G hβ (b i) = (μ i : ℂ) • b i) ∧
      (∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (R5.ZqG G β (Fin.cons t S))) ∧
      ‖e‖ = 1 ∧ (∀ᵐ V ∂(R5.sHaarG G (S := S)), 0 < (e V).re ∧ (e V).im = 0) ∧
      R5.transferOpG G hβ e = (‖R5.transferOpG G (S := S) hβ‖ : ℂ) • e ∧
      c ≠ 0 ∧ b j0 = c • e := by
  obtain ⟨ι, b, μ, h0, hle, hb⟩ := EigenBasis.exists_pos_eigen_hilbertBasis
    (R5.transferOpG G (S := S) hβ) (R5.transferOp_isCompactOperator hβ) (R5.transferOp_isPositive hβ)
  obtain ⟨hlam, e', he1', he', -, -⟩ := R5.transferOp_spectral_gap (G := G) (S := S) hβ
  have he0' : e' ≠ 0 := by
    intro h; rw [h, norm_zero] at he1'; exact zero_ne_one he1'
  obtain ⟨j0, hj0⟩ := EigenBasis.exists_index_of_eigen _ (R5.transferOp_isSymmetric hβ) b μ hb he0' he'
  obtain ⟨e, he1, hpos, hsimple⟩ := R5.transferOp_top_eigen_simple (G := G) (S := S) hβ
  have hbj := hsimple (b j0) (by rw [hb j0, hj0])
  have hc : inner ℂ e (b j0) ≠ (0 : ℂ) := by
    intro h
    rw [h, zero_smul] at hbj
    have := b.orthonormal.1 j0
    rw [hbj, norm_zero] at this
    exact zero_ne_one this
  refine ⟨ι, b, μ, j0, e, inner ℂ e (b j0), h0, fun i => hj0 ▸ hle i, hj0, hj0 ▸ hlam, hb,
    fun t ht => ?_, he1, hpos, ?_, hc, hbj⟩
  · obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
    rw [← R5.partition_rtorus_eq_Zq, R5.partition_eq_trace (n := m + 1) hβ]
    have hs := R5.hasSum_trace_transferOp_pow hβ b m
    have hf : (fun i => inner ℂ (b i) (((R5.transferOpG G (S := S) hβ) ^ (m + 2)) (b i))) =
        fun i => ((μ i ^ (m + 2) : ℝ) : ℂ) := by
      funext i
      rw [EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right, inner_self_eq_norm_sq_to_K,
        b.orthonormal.1 i]
      push_cast; simp
    rw [hf] at hs
    exact Complex.hasSum_ofReal.1 hs
  · have h1 := hb j0
    rw [hj0] at h1
    have h2 : e = (inner ℂ e (b j0))⁻¹ • b j0 := by
      conv_rhs => rw [hbj]
      rw [inner_smul_right, R5.inner_self_one he1, mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [h2, map_smul, h1, smul_comm]

end slice

variable (G) in
/-- **A spectral gap `≥ m` (in lattice units) of the transfer operator on the spatial torus
`(ℤ/n)³`.** With `T = R5.transferOpG`, there is a unit vector `e`, positive a.e., with
`T e = ‖T‖ e`, `‖T‖ > 0`, and `‖T f‖ ≤ exp(-m) ‖T‖ ‖f‖` for every `f ⊥ e`. -/
def HasGap {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) [NeZero n] (m : ℝ) : Prop :=
  0 < ‖R5.transferOpG G (S := fun _ => n) hβ‖ ∧
  ∃ e : R5.SliceHilbertG G (fun _ => n), ‖e‖ = 1 ∧
    (∀ᵐ V ∂(R5.sHaarG G (S := fun _ => n)), 0 < (e V).re ∧ (e V).im = 0) ∧
    R5.transferOpG G hβ e = (‖R5.transferOpG G (S := fun _ => n) hβ‖ : ℂ) • e ∧
    ∀ f : R5.SliceHilbertG G (fun _ => n), inner ℂ e f = 0 →
      ‖R5.transferOpG G hβ f‖ ≤ Real.exp (-m) * ‖R5.transferOpG G (S := fun _ => n) hβ‖ * ‖f‖

theorem HasGap.mono {β : ℝ} {hβ : 0 ≤ β} {n : ℕ} [NeZero n] {m m' : ℝ} (h : HasGap G hβ n m)
    (hm : m' ≤ m) : HasGap G hβ n m' := by
  obtain ⟨h0, e, h1, h2, h3, h4⟩ := h
  refine ⟨h0, e, h1, h2, h3, fun f hf => (h4 f hf).trans ?_⟩
  gcongr

/-- At fixed volume there is always some gap (Jentzsch); no control in `n`. -/
theorem hasGap_finite {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) [NeZero n] : ∃ m : ℝ, 0 < m ∧ HasGap G hβ n m := by
  obtain ⟨ι, b, μ, j0, e, c, h0, -, hj0, hpos, hb, -, he1, hep, he, hc, hbj⟩ :=
    spectral_data (G := G) (S := fun _ => n) hβ
  obtain ⟨-, e', he1', he', -, lam, hlam0, hlt, hq⟩ :=
    R5.transferOp_spectral_gap (G := G) (S := fun _ => n) hβ
  set N := ‖R5.transferOpG G (S := fun _ => n) hβ‖ with hN
  have hNpos : 0 < N := hj0 ▸ hpos
  -- `e'` is a multiple of `b j0`
  obtain ⟨e₂, -, -, hs⟩ := R5.transferOp_top_eigen_simple (G := G) (S := fun _ => n) hβ
  have hbound : ∀ i, i ≠ j0 → μ i ≤ lam := by
    intro i hi
    have h1 := hs e' he'
    have h2 := hs (b j0) (by rw [hb j0, hj0])
    have hne : inner ℂ e₂ (b j0) ≠ (0 : ℂ) := by
      intro h
      rw [h, zero_smul] at h2
      have := b.orthonormal.1 j0
      rw [h2, norm_zero] at this
      exact zero_ne_one this
    have h3 : inner ℂ (b j0) (b i) = (0 : ℂ) := b.orthonormal.2 (Ne.symm hi)
    rw [h2, inner_smul_left] at h3
    have h4 : inner ℂ e₂ (b i) = (0 : ℂ) :=
      (mul_eq_zero.1 h3).resolve_left ((map_ne_zero _).2 hne)
    have h5 := hq (b i) (by rw [h1, inner_smul_left, h4, mul_zero])
    rw [hb i, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex, inner_self_eq_norm_sq, b.orthonormal.1 i] at h5
    simpa using h5
  set ρ := (lam + N) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρN : ρ < N := by rw [hρ]; linarith
  refine ⟨Real.log (N / ρ), Real.log_pos ((one_lt_div hρ0).2 hρN), hNpos, e, he1, hep, he,
    fun f hf => ?_⟩
  have e1 : Real.exp (-Real.log (N / ρ)) * N = ρ := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  rw [← hN, e1]
  exact norm_le_of_eigenbasis _ (R5.transferOp_isSymmetric hβ) b μ h0 hb j0 hρ0.le
    (fun i hi => (hbound i hi).trans (by rw [hρ]; linarith))
    (by rw [hbj, inner_smul_left, hf, mul_zero])

end YangMills.TrackA

#print axioms YangMills.TrackA.hasGap_finite
