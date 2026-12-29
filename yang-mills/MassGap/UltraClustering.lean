import MassGap.UltraThermal
import MassGap.TransferClustering
import MassGap.OtherGroups

/-! # Clustering from the thermal excess at length `P` only

**The mass gap is not proved.** `PeriodGap` bounds one partition function, that of the hypercubic torus, by the top eigenvalue of its
transfer operator. `LatticeGap` asks for the same bound at every time length above `3 P / 4`. The weaker form is enough for the
clustering of words (`gapToClustering`), hence for `LocalDecay` (`localDecay_of_periodGap`). The proofs follow `TransferSpectral`,
`TransferMoment` and `TransferClustering`; only the one-point step `one_point` is new. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Ultra
open MeasureTheory Filter Function Set TopologicalSpace BoxBridge
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.Transfer YangMills.Transfer.Slab Clustering
open scoped InnerProductSpace ComplexConjugate Topology ContDiff

/-- The thermal bound at time length `l` on the torus of side `l`. -/
def PeriodGap (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (l : ℕ+) (r : ℝ) : Prop :=
  ∀ hβ : 0 ≤ β, partitionFunction g haar β (fun _ => l) ≤ (1 + r ^ (l : ℕ)) * ‖Tr g l hβ‖ ^ (l : ℕ)

section Spectral
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {b : HilbertBasis ι ℂ E} {K : E →L[ℂ] E} {w : ι → ℝ} {i₀ : ι} {ρ : ℝ}

/-- The one-point trace, with the thermal excess at the full period only. -/
theorem one_point (h : Gapped b K w i₀ 1 ρ) (A : E →L[ℂ] E) {n J D : ℕ} (hDn : D ≤ n) {Z θ : ℝ}
    (hZ : HasSum (fun i => w i ^ (n + 2 * J)) Z) (hθ : Z ≤ 1 + θ) {PD e : ℂ}
    (he : HasSum (fun i => ⟪b i, (K ^ (n + J) * A) (b i)⟫_ℂ) (Z * e))
    (sD : HasSum (fun i => w i ^ (n - D) * (⟪A (b i), (K ^ D) (A (b i))⟫_ℂ).re) (Z * PD.re)) :
    ∃ y : ℂ, (Z : ℂ) * e = ⟪b i₀, A (b i₀)⟫_ℂ + y ∧ ‖y‖ ≤ √θ * √(Z * PD.re) := by
  classical
  have e0 : ∀ i, ⟪b i, (K ^ (n + J) * A) (b i)⟫_ℂ = ((w i ^ (n + J) : ℝ) : ℂ) * ⟪b i, A (b i)⟫_ℂ := fun i =>
    h.inner_pow _ _ _
  simp_rw [e0] at he
  have en : ∀ i, ‖((w i ^ (n + J) : ℝ) : ℂ) * ⟪b i, A (b i)⟫_ℂ‖ = w i ^ (n + J) * ‖⟪b i, A (b i)⟫_ℂ‖ := fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (h.nonneg i) _)]
  have hT : HasSum (fun i => w i ^ (n + J) * ‖⟪b i, A (b i)⟫_ℂ‖) (∑' i, w i ^ (n + J) * ‖⟪b i, A (b i)⟫_ℂ‖) :=
    (he.summable.norm.congr en).hasSum
  obtain ⟨-, t⟩ := thermal_cs h (fun i => norm_nonneg ⟪b i, A (b i)⟫_ℂ) (l := n + 2 * J) (q := n) (k := n + J) (by omega)
    (fun i => by
      have h1 := mul_le_mul_of_nonneg_left (heat_ge h D (A (b i)) i).2 (pow_nonneg (h.nonneg i) (n - D))
      rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hDn] at h1) sD hZ hT
  have w0 : w i₀ = 1 := h.top
  have hu := he.update i₀ 0
  have hv := hT.update i₀ 0
  rw [w0, one_pow, Complex.ofReal_one, one_mul] at hu
  rw [w0, one_pow, one_mul] at hv
  refine ⟨_, (show (Z : ℂ) * e = ⟪b i₀, A (b i₀)⟫_ℂ + (0 - ⟪b i₀, A (b i₀)⟫_ℂ + Z * e) by ring), ?_⟩
  have hle : ‖0 - ⟪b i₀, A (b i₀)⟫_ℂ + Z * e‖ ≤ 0 - ‖⟪b i₀, A (b i₀)⟫_ℂ‖ + ∑' i, w i ^ (n + J) * ‖⟪b i, A (b i)⟫_ℂ‖ := by
    rw [← hu.tsum_eq, ← hv.tsum_eq]
    have hc : ∀ i, ‖Function.update (fun i => ((w i ^ (n + J) : ℝ) : ℂ) * ⟪b i, A (b i)⟫_ℂ) i₀ 0 i‖ =
        Function.update (fun i => w i ^ (n + J) * ‖⟪b i, A (b i)⟫_ℂ‖) i₀ 0 i := fun i => by
      by_cases hi : i = i₀
      · subst hi; simp
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact en i
    refine (norm_tsum_le_tsum_norm (hv.summable.congr fun i => (hc i).symm)).trans (le_of_eq (tsum_congr hc))
  refine hle.trans ((le_of_eq (by ring)).trans (t.trans ?_))
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)

set_option maxHeartbeats 1000000 in
/-- **Clustering of a periodic trace, with convergent moments only.** -/
theorem paired_sub_single_le (h : Gapped b K w i₀ 1 ρ) (A : E →L[ℂ] E) {n J S D u v : ℕ}
    (hDS : D ≤ S) (hSn : S ≤ n) (huv : u + v + 2 * S + 2 * J = n)
    (hs : Summable fun i => w i ^ n) {Z θ : ℝ} (hZ : HasSum (fun i => w i ^ (n + 2 * J)) Z)
    (hθ : Z ≤ 1 + θ) (hθ1 : θ ≤ 1) {PS PD e M : ℂ}
    (hS : HasSum (fun i => ⟪b i, (K ^ (n - S) * A.adjoint * K ^ S * A) (b i)⟫_ℂ) (Z * PS))
    (hD : HasSum (fun i => ⟪b i, (K ^ (n - D) * A.adjoint * K ^ D * A) (b i)⟫_ℂ) (Z * PD))
    (he : HasSum (fun i => ⟪b i, (K ^ (n + J) * A) (b i)⟫_ℂ) (Z * e))
    (hM : HasSum (fun i => ((w i ^ u : ℝ) : ℂ) * ⟪(A.adjoint * K ^ S * A) (b i),
      (K ^ v) ((A.adjoint * K ^ S * A) (b i))⟫_ℂ) (Z * M)) :
    ‖PS - star e * e‖ ≤ ρ ^ (S - D) * ‖PD‖ + (4 * √θ * ‖PD‖ + √θ * √‖M‖) := by
  have le_pow : ∀ {p q : ℕ}, p ≤ q → ∀ i, w i ^ q ≤ w i ^ p := fun hpq i =>
    pow_le_pow_of_le_one (h.nonneg i) (h.le_one i) hpq
  have summ : ∀ {q : ℕ}, n ≤ q → Summable fun i => w i ^ q := fun hq =>
    Summable.of_nonneg_of_le (fun i => pow_nonneg (h.nonneg i) _) (le_pow hq) hs
  have hZ1 : 1 ≤ Z := by
    have := one_le_Z (b := b) (Nat.zero_le _) (summ (by omega : n ≤ n + 2 * J)) h
    rwa [hZ.tsum_eq] at this
  have hZ0 : 0 < Z := by linarith
  have hDn : D ≤ n := hDS.trans hSn
  -- traces of the paired words are real sums
  have word : ∀ {t : ℕ} {P : ℂ}, HasSum (fun i => ⟪b i, (K ^ (n - t) * A.adjoint * K ^ t * A)
      (b i)⟫_ℂ) (Z * P) → HasSum (fun i => w i ^ (n - t) *
        (⟪A (b i), (K ^ t) (A (b i))⟫_ℂ).re) (Z * P.re) ∧ P.im = 0 ∧ 0 ≤ P.re := by
    intro t P hP
    simp_rw [inner_adjoint_word h] at hP
    have h1 := Complex.hasSum_re hP
    have h2 := Complex.hasSum_im hP
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h1 h2
    have h3 : Z * P.im = 0 := h2.unique (by
      simp only [(heat_ge h t _ i₀).1, mul_zero]; exact hasSum_zero)
    refine ⟨h1, (mul_eq_zero.1 h3).resolve_left hZ0.ne', ?_⟩
    have h4 := h1.nonneg fun i => mul_nonneg (pow_nonneg (h.nonneg i) _)
      ((mul_nonneg (pow_nonneg (h.nonneg i₀) t) (sq_nonneg _)).trans (heat_ge h t _ i₀).2)
    exact nonneg_of_mul_nonneg_right h4 hZ0
  obtain ⟨sS, iS, pS⟩ := word hS
  obtain ⟨sD, iD, pD⟩ := word hD
  have nPD : ‖PD‖ = PD.re := by
    rw [← Complex.re_add_im PD, iD]; simp [abs_of_nonneg pD]
  set x := A (b i₀) with hx
  set a := ⟪b i₀, x⟫_ℂ with ha
  -- the top state
  have top : (⟪x, (K ^ D) x⟫_ℂ).re ≤ Z * PD.re := by
    have := le_hasSum sD i₀ fun i _ => mul_nonneg (pow_nonneg (h.nonneg i) _)
      ((mul_nonneg (pow_nonneg (h.nonneg i₀) D) (sq_nonneg _)).trans (heat_ge h D _ i₀).2)
    rwa [h.top, one_pow, one_mul] at this
  have aD : ‖a‖ ^ 2 ≤ Z * PD.re := by
    have := (heat_ge h D x i₀).2
    rw [h.top, one_pow, one_mul] at this
    exact this.trans top
  have aS : 0 ≤ (⟪x, (K ^ S) x⟫_ℂ).re - ‖a‖ ^ 2 := by
    have := (heat_ge h S x i₀).2
    rw [h.top, one_pow, one_mul] at this
    linarith
  have decay : (⟪x, (K ^ S) x⟫_ℂ).re - ‖a‖ ^ 2 ≤ ρ ^ (S - D) * (Z * PD.re) := by
    have := vacuum_refinement h x D (S - D)
    rw [Nat.add_sub_cancel' hDS] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg h.rate_nonneg _))
    linarith [sq_nonneg ‖a‖]
  -- the one-point function
  obtain ⟨y, hy, hyn⟩ := one_point h A hDn hZ hθ he sD
  -- the thermal part
  have sM : HasSum (fun i => w i ^ u * (⟪(A.adjoint * K ^ S * A) (b i),
      (K ^ v) ((A.adjoint * K ^ S * A) (b i))⟫_ℂ).re) (Z * M.re) := by
    have := Complex.hasSum_re hM
    simpa only [Complex.re_ofReal_mul] using this
  have bn : ∀ i, 0 ≤ (⟪A (b i), (K ^ S) (A (b i))⟫_ℂ).re := fun i =>
    (mul_nonneg (pow_nonneg (h.nonneg i₀) S) (sq_nonneg _)).trans (heat_ge h S _ i₀).2
  obtain ⟨t0, t1⟩ := thermal_cs h bn (l := n + 2 * J) (q := u + v) (k := n - S) (by omega)
    (fun i => by
      have h1 := (heat_ge h v ((A.adjoint * K ^ S * A) (b i)) i).2
      have h2 : ⟪b i, (A.adjoint * K ^ S * A) (b i)⟫_ℂ = ⟪A (b i), (K ^ S) (A (b i))⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
      rw [h2] at h1
      have h3 : (⟪A (b i), (K ^ S) (A (b i))⟫_ℂ).re ^ 2 ≤
          ‖⟪A (b i), (K ^ S) (A (b i))⟫_ℂ‖ ^ 2 :=
        pow_le_pow_left₀ (bn i) (Complex.re_le_norm _) 2
      rw [pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3
        (pow_nonneg (h.nonneg i) v)).trans h1) (pow_nonneg (h.nonneg i) u)) sM hZ sS
  have M0 : 0 ≤ M.re := by
    refine nonneg_of_mul_nonneg_right (sM.nonneg fun i => mul_nonneg (pow_nonneg (h.nonneg i) _)
      ((mul_nonneg (pow_nonneg (h.nonneg i₀) v) (sq_nonneg _)).trans (heat_ge h v _ i₀).2)) hZ0
  have t2 : (Z * PS.re - (⟪x, (K ^ S) x⟫_ℂ).re) / Z ≤ √θ * √‖M‖ := by
    rw [div_le_iff₀ hZ0]
    refine t1.trans ?_
    have z1 : √(Z * M.re) ≤ √‖M‖ * Z := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (norm_nonneg _)]
      have := Complex.re_le_norm M
      nlinarith [mul_le_mul_of_nonneg_left this hZ0.le, norm_nonneg M,
        mul_nonneg (norm_nonneg M) (mul_nonneg hZ0.le (sub_nonneg.2 hZ1))]
    calc √(Z - 1) * √(Z * M.re) ≤ √θ * (√‖M‖ * Z) :=
          mul_le_mul (Real.sqrt_le_sqrt (by linarith)) z1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have fin := scalar_end hZ1 (by linarith) hθ1 pD aD hyn hy aS t0
    (show Z * PS.re = _ by ring)
  have e1 : PS - star e * e = ((PS.re - ‖e‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : star e * e = ((‖e‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [h1, Complex.ofReal_sub]
    congr 1
    exact Complex.ext rfl (by simp [iS])
  rw [e1, Complex.norm_real, Real.norm_eq_abs, nPD]
  refine fin.trans ?_
  have v1 : ((⟪x, (K ^ S) x⟫_ℂ).re - ‖a‖ ^ 2) / Z ≤ ρ ^ (S - D) * PD.re := by
    rw [div_le_iff₀ hZ0]; linarith
  linarith

end Spectral

section Moment
variable {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

/-- The bound at length `l` gives the gap of the transfer operator. -/
theorem exists_gapped {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hl2 : 2 ≤ (l : ℕ)) (hG : PeriodGap g haar β l r) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (Slice g l)) (w : ι → ℝ) (i₀ : ι) (μ : ℝ), 0 < μ ∧
      Gapped b (((μ⁻¹ : ℝ) : ℂ) • Tr g l hβ) w i₀ 1 r ∧
      (∀ n : ℕ+, 2 ≤ (n : ℕ) → HasSum (fun i => w i ^ (n : ℕ)) (partitionFunction g haar β (slab n l) / μ ^ (n : ℕ))) ∧
      partitionFunction g haar β (slab l l) / μ ^ (l : ℕ) ≤ 1 + r ^ (l : ℕ) := by
  obtain ⟨ι, b, μ, h0, hle, hb⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis
    (Tr g l hβ) (transferOp_isCompactOperator hβ) (transferOp_isPositive hβ)
  obtain ⟨hlam, e, he1, he, -, -⟩ := transferOp_spectral_gap (G := toUGroup g) (S := Sl l) hβ
  have he0 : e ≠ 0 := by
    intro h; rw [h, norm_zero] at he1; exact zero_ne_one he1
  obtain ⟨j, hj⟩ := YangMillsMassGap.EigenBasis.exists_index_of_eigen _ (transferOp_isSymmetric hβ)
    b μ hb he0 he
  have hj0 : 0 < μ j := hj ▸ hlam
  have hjmax : ∀ i, μ i ≤ μ j := fun i => hj ▸ hle i
  have hs : ∀ n : ℕ+, 2 ≤ (n : ℕ) →
      HasSum (fun i => μ i ^ (n : ℕ)) (partitionFunction g haar β (slab n l)) := fun n hn => by
    have h1 := hasSum_trace_pow haar hβ b n hn
    refine Complex.hasSum_ofReal.1 (h1.cast' (fun i => ?_) rfl)
    rw [YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hμ : μ j = ‖Tr g l hβ‖ := hj
  have hw : ∀ n : ℕ+, 2 ≤ (n : ℕ) → HasSum (fun i => (μ i / μ j) ^ (n : ℕ))
      (partitionFunction g haar β (slab n l) / μ j ^ (n : ℕ)) := fun n hn => by
    simp_rw [div_pow]
    exact (hs n hn).div_const _
  have hbd : partitionFunction g haar β (slab l l) / μ j ^ (l : ℕ) ≤ 1 + r ^ (l : ℕ) := by
    rw [div_le_iff₀ (by positivity), slab_self l, hμ]
    exact hG hβ
  refine ⟨ι, b, fun i => μ i / μ j, j, μ j, hj0, ⟨fun i => ?_, fun i => div_nonneg (h0 i) hj0.le,
    div_self hj0.ne', one_pos, fun i hi => ?_, hr0, hr1⟩, hw, hbd⟩
  · show (((μ j)⁻¹ : ℝ) : ℂ) • (Tr g l hβ (b i)) = _
    rw [hb i, smul_smul]
    congr 1
    push_cast; ring
  · classical
    have h1 := (sum_le_hasSum {j, i} (fun k _ => pow_nonneg (div_nonneg (h0 k) hj0.le) _) (hw l hl2)).trans hbd
    rw [Finset.sum_pair (Ne.symm hi), div_self hj0.ne', one_pow] at h1
    rw [mul_one]
    exact le_of_pow_le_pow_left₀ l.ne_zero hr0 (by linarith)

/-- `paired_sub_single_le` before normalization: `L` is the period, `J` the width of `A`. -/
theorem paired_scaled {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {b : HilbertBasis ι ℂ E} {T : E →L[ℂ] E} {w : ι → ℝ} {i₀ : ι} {ρ μ : ℝ}
    (hK : Gapped b (((μ⁻¹ : ℝ) : ℂ) • T) w i₀ 1 ρ) (A : E →L[ℂ] E) {L J S D u v : ℕ}
    (hDS : D ≤ S) (hL : L = u + v + 2 * S + 4 * J)
    (hs : Summable fun i => w i ^ (L - 2 * J)) {Z θ : ℝ}
    (hZ : HasSum (fun i => w i ^ L) (Z / μ ^ L)) (hθ : Z / μ ^ L ≤ 1 + θ)
    (hθ1 : θ ≤ 1) {PS PD e M : ℂ}
    (hS : HasSum (fun i => ⟪b i, (T ^ (L - 2 * J - S) * A.adjoint * T ^ S * A) (b i)⟫_ℂ) (Z * PS))
    (hD : HasSum (fun i => ⟪b i, (T ^ (L - 2 * J - D) * A.adjoint * T ^ D * A) (b i)⟫_ℂ) (Z * PD))
    (he : HasSum (fun i => ⟪b i, (T ^ (L - J) * A) (b i)⟫_ℂ) (Z * e))
    (hM : HasSum (fun i => ⟪b i, (T ^ u * (A.adjoint * T ^ S * A).adjoint * T ^ v *
      (A.adjoint * T ^ S * A)) (b i)⟫_ℂ) (Z * M)) :
    ‖PS - star e * e‖ ≤ ρ ^ (S - D) * ‖PD‖ + (4 * √θ * ‖PD‖ + √θ * √‖M‖) := by
  have hc : ∀ x : ℂ, ((μ⁻¹ ^ L : ℝ) : ℂ) * ((Z : ℂ) * x) = ((Z / μ ^ L : ℝ) : ℂ) * x := fun x => by
    push_cast; rw [inv_pow]; ring
  have e1 : (((μ⁻¹ ^ J : ℝ) : ℂ) • A).adjoint * (((μ⁻¹ : ℝ) : ℂ) • T) ^ S *
      (((μ⁻¹ ^ J : ℝ) : ℂ) • A) =
        ((μ⁻¹ ^ (S + 2 * J) : ℝ) : ℂ) • (A.adjoint * T ^ S * A) := by
    have := smul_word T A μ⁻¹ (μ⁻¹ ^ J) 0 S
    simp only [pow_zero, one_mul, zero_add] at this
    rw [this]
    congr 2
    rw [← pow_mul, ← pow_add]; congr 1; omega
  refine paired_sub_single_le hK (((μ⁻¹ ^ J : ℝ) : ℂ) • A) (n := L - 2 * J) (J := J) (u := u)
    (v := v) (Z := Z / μ ^ L) hDS (by omega) (by omega) hs
    (by rwa [show L - 2 * J + 2 * J = L by omega]) hθ hθ1 ?_ ?_ ?_ ?_
  · exact (hS.mul_left _).cast' (fun i => inner_smul_word T A _ (by omega) _) (hc _).symm
  · exact (hD.mul_left _).cast' (fun i => inner_smul_word T A _ (by omega) _) (hc _).symm
  · rw [show L - 2 * J + J = L - J by omega]
    exact (he.mul_left _).cast' (fun i => inner_smul_word₁ T A _ (by omega) _) (hc _).symm
  · refine (hM.mul_left _).cast' (fun i => ?_) (hc _).symm
    rw [← inner_adjoint_word hK, e1]
    exact inner_smul_word T _ _ (by omega) _

/-- **Clustering of Wilson moments.** `W` reads the window `0, …, m + 1` of a torus of side `l`
whose transfer ratio is `ρ`; `S ≥ D` are time distances. The last moment is the reflected pair at
distance `S`, paired again with its own reflection on the same torus. -/
theorem moment_clustering {β ρ θ : ℝ} (hβ : 0 ≤ β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hG : PeriodGap g haar β l ρ) {m : ℕ} {F : SlabObs (toUGroup g) (Sl l) m → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) {W : Configuration g l → ℂ}
    (hW : ∀ V, W V = F (read m 0 V)) {S D u v : ℕ} (hD : 1 ≤ D) (hDS : D ≤ S) (hu : 1 ≤ u)
    (hv : 1 ≤ v) (hl : l.val = u + v + 2 * S + 4 * (m + 1)) {a a' : ZMod l.val}
    (ha : a + a' = ((v + 2 * (m + 1) : ℕ) : ZMod l.val))
    (hθ : ρ ^ (l.val - (m + 1)) ≤ θ) (hθ1 : θ ≤ 1) :
    ‖∫ V, refl2 W (S : ℕ) V ∂wilsonLaw g l β haar -
        star (∫ V, W V ∂wilsonLaw g l β haar) * ∫ V, W V ∂wilsonLaw g l β haar‖ ≤
      ρ ^ (S - D) * ‖∫ V, refl2 W (D : ℕ) V ∂wilsonLaw g l β haar‖ +
        (4 * √θ * ‖∫ V, refl2 W (D : ℕ) V ∂wilsonLaw g l β haar‖ +
          √θ * √‖∫ V, conj (refl2 W (S : ℕ) (translate (timeStep l a) (timeMirrorLinks V))) *
            refl2 W (S : ℕ) (translate (timeStep l a') V) ∂wilsonLaw g l β haar‖) := by
  obtain ⟨ι, b, w, i₀, μ, hμ, hK, hsum, hbd⟩ := exists_gapped haar hβ hρ0 hρ1 (by omega) hG
  obtain ⟨s, rfl⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
  have hZl := hsum l (by omega)
  have hZb := hbd
  rw [slab_self l] at hZl hZb
  have pn : ∀ {q : ℕ}, 0 < q → ∃ n : ℕ+, (n : ℕ) = q := fun h => ⟨⟨_, h⟩, rfl⟩
  obtain ⟨n1, hn1⟩ := pn (show 0 < l.val - 2 * (m + 1) by omega)
  have s1 := (hsum n1 (by omega)).summable
  rw [hn1] at s1
  have r1 : ρ ^ l.val ≤ θ := (pow_le_pow_of_le_one hρ0 hρ1 (Nat.sub_le _ _)).trans hθ
  have p1 := trace_refl2 haar hβ hF hC hW b (S := s + 1) (u := l.val - 2 * (m + 1) - (s + 1))
    (by omega) (by omega) (by omega)
  have p2 := trace_refl2 haar hβ hF hC hW b (S := D) (u := l.val - 2 * (m + 1) - D)
    hD (by omega) (by omega)
  have p3 := trace_one haar hβ hF hC hW b (by omega)
  have p4 := trace_four haar hβ hF hC hW b hu hv hl ha
  exact paired_scaled hK (slabOpC hβ hF hC) (L := l.val) hDS hl s1 hZl
    (hZb.trans (by linarith)) hθ1 p1 p2 p3 p4

end Moment

section Torus
variable {g : GaugeGroup} {C : WilsonFamily g} {N p : ℕ}

/-- The inequality on one torus, in terms of smears. -/
theorem smear_clustering (reg : WilsonRegularity C) (hβ : 0 ≤ C.beta N p)
    {star' : C.Token → C.Token} {n : ℕ} {v : Fin n → C.Token}
    (lv : ∀ i, LawsAt C star' N p (v i)) (lq : ∀ i, LawsAt C star' N p (pairTokens star' v i))
    {f : WilsonFamily.SeparatedTest n} (hf : PosTime f) {s c R₁ R₂ R₃ : ℕ} (hs : 1 ≤ s)
    (hg : PosTime (lateTest (pairTest f hf s) c))
    (h1 : Inside f R₁) (h2 : Inside (pairTest f hf s) R₂)
    (h3 : Inside (lateTest (pairTest f hf s) c) R₃) (hc : R₁ + 1 ≤ c)
    (p1 : 2 * (R₁ + s) ≤ (C.period p : ℕ)) (p2 : 2 * (R₂ + c) ≤ (C.period p : ℕ))
    (p3 : 2 * (R₃ + 1) ≤ (C.period p : ℕ))
    (p4 : 2 * c + 2 * s + 2 * R₁ + 4 ≤ (C.period p : ℕ))
    {k : ℕ} (hk : ∀ i, ∀ (x : Site (side C N p)) (U V : Configuration g (side C N p)),
      (∀ e : Site (side C N p) × Axis, (∃ z : ℤ, |z| ≤ k ∧ e.1 timeAxis = (z : ZMod _) +
        x timeAxis) → U e = V e) → C.insertion N p (v i) x U = C.insertion N p (v i) x V)
    {ε : ℝ} (hε : ∀ z, f z ≠ 0 → ∀ i, ε ≤ time (z i))
    (k1 : k ≤ ε * (C.denominator N : ℕ)) (k2 : k ≤ (C.denominator N : ℕ))
    {m : ℝ} (hm : 0 < m) (gap : PeriodGap g C.haar (C.beta N p) (side C N p)
      (Real.exp (-(m * C.mesh N)))) {θ : ℝ}
    (hθ : Real.exp (-(m * ((C.period p : ℕ) - (R₁ + 1)))) ≤ θ) (hθ1 : θ ≤ 1) :
    ‖C.smear N p (pairTokens star' v) (pairTest f hf s) -
        star (C.smear N p v f) * C.smear N p v f‖ ≤
      Real.exp (-(m * ((s : ℝ) - 1))) * ‖C.smear N p (pairTokens star' v) (pairTest f hf 1)‖ +
        (4 * √θ * ‖C.smear N p (pairTokens star' v) (pairTest f hf 1)‖ +
          √θ * √‖C.smear N p (pairTokens star' (pairTokens star' v))
            (pairTest (lateTest (pairTest f hf s) c) hg 1)‖) := by
  haveI := C.probability; haveI := C.invariantHaar
  have hD := (C.denominator N).pos
  obtain ⟨m', hm'⟩ : ∃ m', m' + 1 = (R₁ + 1) * (C.denominator N : ℕ) :=
    ⟨(R₁ + 1) * (C.denominator N : ℕ) - 1, Nat.sub_add_cancel (Nat.mul_pos (by omega) hD)⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, 2 * c + 1 = v₀ + 2 * (R₁ + 1) := ⟨2 * c + 1 - 2 * (R₁ + 1), by omega⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, (C.period p : ℕ) = u₀ + (2 * c + 1) + 2 * s + 2 * (R₁ + 1) :=
    ⟨(C.period p : ℕ) - ((2 * c + 1) + 2 * s + 2 * (R₁ + 1)), by omega⟩
  have hside : (side C N p).val = C.period p * C.denominator N := PNat.mul_coe _ _
  have hle : (R₁ + 1) * (C.denominator N : ℕ) ≤ (side C N p : ℕ) := by
    rw [PNat.mul_coe]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨F, K, hF, hK, hW⟩ := window_of_local m' (continuous_word (N := N) (p := p) reg v f)
    (word_local hk (ε := ε) (R := R₁) (fun z hz i => ⟨hε z hz i, (abs_lt.1 (h1 z hz i)).2⟩) k1 k2
      hle hm')
  have hmesh := mesh_pos (C := C) (N := N)
  have h := moment_clustering C.haar (l := side C N p) (θ := θ) hβ (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hm hmesh).le)) gap hF hK hW
    (S := s * C.denominator N) (D := 1 * C.denominator N) (u := u₀ * C.denominator N)
    (v := v₀ * C.denominator N) (a := ((c * C.denominator N : ℕ) : ZMod (side C N p).val))
    (a' := (((c + 1) * C.denominator N : ℕ) : ZMod (side C N p).val))
    (by omega) (Nat.mul_le_mul_right _ hs) (Nat.mul_pos (by omega) hD) (Nat.mul_pos (by omega) hD)
    (by rw [hm', hside, hu₀, hv₀]; ring)
    (by rw [hm', ← Nat.cast_add]
        congr 1
        calc c * (C.denominator N : ℕ) + (c + 1) * C.denominator N =
              (2 * c + 1) * C.denominator N := by ring
          _ = _ := by rw [hv₀]; ring)
    (by refine le_trans (le_of_eq ?_) hθ
        rw [← Real.exp_nat_mul, hm', hside, ← Nat.sub_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
        congr 1
        have := mesh_mul (C := C) (N := N) 1
        push_cast at this ⊢
        rw [one_mul] at this
        linear_combination (-(m * (((C.period p : ℕ) : ℝ) - (R₁ + 1)))) * this) hθ1
  have hrate : Real.exp (-(m * C.mesh N)) ^ (s * (C.denominator N : ℕ) - 1 * C.denominator N) =
      Real.exp (-(m * ((s : ℝ) - 1))) := by
    rw [← Real.exp_nat_mul, ← Nat.sub_mul, Nat.cast_mul, Nat.cast_sub hs]
    congr 1
    have := mesh_mul (C := C) (N := N) 1
    push_cast at this ⊢
    rw [one_mul] at this
    linear_combination (-(m * ((s : ℝ) - 1))) * this
  have pair : ∀ s' : ℕ, 2 * (R₁ + s') ≤ (C.period p : ℕ) →
      C.smear N p (pairTokens star' v) (pairTest f hf s') =
        ∫ V, refl2 (word C N p v f) ((s' * C.denominator N : ℕ) : ZMod (side C N p).val) V
          ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := fun s' hs' => by
    rw [smear_eq_word reg hβ]
    congr 1
    funext U
    exact word_pair (fun i => (lv i).1) (fun i => (lv i).2) h1 s' (by exact_mod_cast hs') U
  have four : C.smear N p (pairTokens star' (pairTokens star' v))
      (pairTest (lateTest (pairTest f hf s) c) hg 1) = _ :=
    (smear_eq_word reg hβ _ _).trans (congrArg (fun q : Configuration g (side C N p) → ℂ =>
      ∫ U, q U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar)
      (funext fun U => word_four lv lq hf h1 h2 h3 p1 p2 p3 U))
  rw [pair s p1, pair 1 (by omega), four, smear_eq_word reg hβ v f, ← hrate]
  exact h

end Torus

/-- `GapToClustering` with the weaker gap. -/
def PeriodToClustering : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (star' : C.Token → C.Token) (order : ℕ → ℕ)
    (S : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ), WilsonRegularity C → TokenLaws C star' →
    StrictMono order → C.Converges order S → ∀ m : ℝ, 0 < m →
    ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n) (hf : PosTime f)
      (s : ℕ), 1 ≤ s → ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      PeriodGap g C.haar (C.beta N (order k)) (C.period (order k) * C.denominator N)
        (Real.exp (-(m * C.mesh N))) →
      ‖C.smear N (order k) (pairTokens star' v) (pairTest f hf s) -
          star (C.smear N (order k) v f) * C.smear N (order k) v f‖ ≤
        Real.exp (-(m * ((s : ℝ) - 1))) *
          ‖C.smear N (order k) (pairTokens star' v) (pairTest f hf 1)‖ + η

/-- **Interface P.** -/
theorem gapToClustering : PeriodToClustering := by
  intro g C star' order S reg tok ho conv m hm n v f hf s hs η hη
  -- supports
  obtain ⟨R₁, hR₁⟩ := exists_time_bound f
  obtain ⟨R₂, hR₂⟩ := exists_time_bound (pairTest f hf s)
  obtain ⟨ε, hε, hε'⟩ := exists_time_pos hf
  have hg : PosTime (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ)) :=
    posTime_late hf s hR₁ (Nat.le_succ _)
  obtain ⟨R₃, hR₃⟩ := exists_time_bound (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ))
  obtain ⟨k₀, hk₀⟩ := exists_stencil reg v
  have ins : ∀ {n : ℕ} {t : WilsonFamily.SeparatedTest n} {R : ℕ},
      (∀ z ∈ tsupport t, ∀ i, |time (z i)| < R) → Inside t R :=
    fun h z hz => h z (subset_tsupport _ hz)
  -- the two moments are bounded
  obtain ⟨B₁, hB₁, b₁⟩ := exists_smear_bound conv (pairTokens star' v) (pairTest f hf 1)
  obtain ⟨B₂, -, b₂⟩ := exists_smear_bound conv (pairTokens star' (pairTokens star' v))
    (pairTest (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ)) hg 1)
  -- the thermal factor vanishes
  have hper : Tendsto (fun k => (C.period (order k) : ℕ)) atTop atTop :=
    C.periodStrict.tendsto_atTop.comp ho.tendsto_atTop
  let θ : ℕ → ℝ := fun k => Real.exp (-(m * (((C.period (order k) : ℕ) : ℝ) - (R₁ + 1))))
  have hθ : Tendsto θ atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hm ?_)
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hper)
  have herr : Tendsto (fun k => 4 * √(θ k) * B₁ + √(θ k) * √B₂) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => √(θ k)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hθ
      rwa [Real.sqrt_zero] at h
    simpa using ((h1.const_mul 4).mul_const B₁).add (h1.mul_const √B₂)
  have hlaws : ∀ w : C.Token, ∀ᶠ N in atTop, ∀ p, LawsAt C star' N p w := fun w => by
    filter_upwards [tok.translate w, tok.reflection w] with N h1 h2 p
    exact ⟨h1 p, h2 p⟩
  have hden : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  filter_upwards [b₁, b₂, hθ.eventually_le_const one_pos, herr.eventually_le_const hη,
    hper.eventually_ge_atTop (2 * (R₁ + s) + 2 * (R₂ + (R₁ + 1)) + 2 * (R₃ + 1) +
      (2 * (R₁ + 1) + 2 * s + 2 * R₁ + 4))] with k c1 c2 hθ1 hη' hP
  filter_upwards [c1, c2, reg.eventually_beta_pos, eventually_all.2 fun i => hlaws (v i),
    eventually_all.2 fun i => hlaws (pairTokens star' v i),
    (hden.const_mul_atTop hε).eventually_ge_atTop (k₀ : ℝ),
    hden.eventually_ge_atTop (k₀ : ℝ)] with N d1 d2 hβ lv lq k1 k2 gap
  refine (smear_clustering reg (hβ (order k)).le (fun i => lv i _) (fun i => lq i _) hf hs hg
    (ins hR₁) (ins hR₂) (ins hR₃) le_rfl (by omega) (by omega) (by omega) (by omega)
    (fun i => hk₀ i N (order k)) (fun z hz => hε' z (subset_tsupport _ hz)) k1
    (by exact_mod_cast k2) hm gap (θ := θ k) le_rfl hθ1).trans ?_
  refine add_le_add_right (le_trans (add_le_add ?_ ?_) hη') _
  · exact mul_le_mul_of_nonneg_left d1 (by positivity)
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt d2) (Real.sqrt_nonneg _)

/-- `PhysicalGap` with the weaker gap. -/
def PhysicalPeriodGap {g : GaugeGroup} (C : WilsonFamily g) (m : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, PeriodGap g C.haar (C.beta N p)
    (C.period p * C.denominator N) (Real.exp (-(m * C.mesh N)))

/-- **Interface Q, proved.** Clustering passes through the mesh limit and then the volume
limit, along any strictly increasing sequence of periods. -/
theorem clusteringLimit {g : GaugeGroup} {C : WilsonFamily g}
    {star' : C.Token → C.Token} (reg : WilsonRegularity C) (tok : TokenLaws C star') {m : ℝ}
    (hm : 0 < m) (gap : PhysicalPeriodGap C m) {order : ℕ → ℕ} (ho : StrictMono order)
    (T : Hierarchy C) (conv : C.Converges order fun v => T.correlation none (T.project ∘ v)) :
    T.Clusters star' m := by
  intro n v f hf s hs
  obtain ⟨r1, a1, b1⟩ := conv.iterated (pairTokens star' v) (pairTest f hf s)
  obtain ⟨r2, a2, b2⟩ := conv.iterated v f
  obtain ⟨r3, a3, b3⟩ := conv.iterated (pairTokens star' v) (pairTest f hf 1)
  refine le_of_forall_pos_le_add fun η hη => ?_
  let F : Set (ℂ × ℂ × ℂ) := {q | ‖q.1 - star q.2.1 * q.2.1‖ ≤
      Real.exp (-(m * ((s : ℝ) - 1))) * ‖q.2.2‖ + η}
  have hF : IsClosed F := isClosed_le (by fun_prop) (by fun_prop)
  refine mem_of_iterated_limit (F := F) hF
    (x := (T.paired star' none v f s, T.single none v f, T.paired star' none v f 1))
    (a := fun k N => (C.smear N (order k) (pairTokens star' v) (pairTest f hf s),
      C.smear N (order k) v f, C.smear N (order k) (pairTokens star' v) (pairTest f hf 1)))
    (row := fun k => (r1 k, r2 k, r3 k)) ?_ (b1.prodMk_nhds (b2.prodMk_nhds b3)) ?_
  · filter_upwards [a1, a2, a3] with k h1 h2 h3
    exact h1.prodMk_nhds (h2.prodMk_nhds h3)
  · filter_upwards [gapToClustering g C star' order _ reg tok ho conv m hm n v f hf s hs η hη,
      ho.tendsto_atTop.eventually gap] with k h1 h2
    exact (h2.and_eventually h1).mono fun N h => h.2 h.1

/-- **Local decay from the thermal excess at length `P`.** -/
theorem localDecay_of_periodGap {g : GaugeGroup} {C : WilsonFamily g} (h : Upstream.Realizes C) {m : ℝ} (hm : 0 < m)
    (gap : PhysicalPeriodGap C m) : C.LocalDecay m :=
  localDecay_of_clusters h fun _ tok _ T ho props => clusteringLimit h.construction.1 tok hm gap ho T props.wilson

end YangMills.Ultra

#print axioms YangMills.Ultra.localDecay_of_periodGap
