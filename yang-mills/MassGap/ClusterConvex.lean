import MassGap.TransferClustering

/-! # Correlations of a word with its own mirror image are log-convex in the distance

**The mass gap is not proved.** On one torus let `I S` be the moment of `conj (W ∘ Θ)` and `W` moved by `S` lattice steps.

* `refl2_nonneg`: `I S` is real and nonnegative;
* `refl2_convex`: `(I (S + k))² ≤ I S * I (S + 2k)`;
* `le_geom_of_logConvex`: a log-convex sequence below a geometric one at both ends is below it in between. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab
open scoped InnerProductSpace ComplexConjugate

/-- Log-convex and below `B * ρ ^ j` at both ends: below it everywhere. -/
theorem le_geom_of_logConvex {u : ℕ → ℝ} {n : ℕ} {B ρ : ℝ} (hB : 0 < B) (hρ : 0 < ρ) (h0 : ∀ j, j ≤ n → 0 ≤ u j)
    (conv : ∀ j, j + 2 ≤ n → u (j + 1) ^ 2 ≤ u j * u (j + 2)) (a : u 0 ≤ B) (b : u n ≤ B * ρ ^ n) :
    ∀ j, j ≤ n → u j ≤ B * ρ ^ j := by
  classical
  by_contra hne
  push Not at hne
  have hex : ∃ j, j ≤ n ∧ B * ρ ^ j < u j := hne
  obtain ⟨hj, hlt⟩ := Nat.find_spec hex
  have hmin := fun i (hi : i < Nat.find hex) => Nat.find_min hex hi
  set j := Nat.find hex
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := by
    refine ⟨j - 1, (Nat.succ_pred_eq_of_ne_zero fun h => ?_).symm⟩
    rw [h, pow_zero, mul_one] at hlt; exact absurd a (not_le.2 hlt)
  have hprev : u i ≤ B * ρ ^ i := by
    by_contra h
    exact hmin i (by omega) ⟨by omega, not_le.1 h⟩
  have grow : ∀ k, i + 1 + k ≤ n → ρ * u (i + k) < u (i + 1 + k) ∧ B * ρ ^ (i + 1 + k) < u (i + 1 + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hi] at hlt
      refine ⟨?_, hlt⟩
      calc ρ * u (i + 0) ≤ ρ * (B * ρ ^ i) := mul_le_mul_of_nonneg_left hprev hρ.le
        _ = B * ρ ^ (i + 1) := by ring
        _ < _ := hlt
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have c := conv (i + k) (by omega)
      rw [show i + k + 1 = i + 1 + k by ring, show i + k + 2 = i + 1 + (k + 1) by ring] at c
      have u0 := h0 (i + k) (by omega)
      have u1 : 0 < u (i + 1 + k) := lt_trans (by positivity) h2
      have u2 : 0 < u (i + k) := by
        refine lt_of_le_of_ne u0 fun h => ?_
        rw [← h, zero_mul] at c; nlinarith
      have h3 : ρ * u (i + 1 + k) < u (i + 1 + (k + 1)) := by
        by_contra h
        rw [not_lt] at h
        nlinarith [mul_le_mul_of_nonneg_left h u0, mul_lt_mul_of_pos_right h1 u1]
      refine ⟨by rw [show i + (k + 1) = i + 1 + k by ring]; exact h3, ?_⟩
      calc B * ρ ^ (i + 1 + (k + 1)) = ρ * (B * ρ ^ (i + 1 + k)) := by ring
        _ < ρ * u (i + 1 + k) := mul_lt_mul_of_pos_left h2 hρ
        _ < _ := h3
  have := (grow (n - (i + 1)) (by omega)).2
  rw [show i + 1 + (n - (i + 1)) = n by omega] at this
  exact absurd b (not_le.2 this)

section Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem inner_pow_comm {T : E →L[ℂ] E} (sym : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (n : ℕ) (x y : E) :
    ⟪(T ^ n) x, y⟫_ℂ = ⟪x, (T ^ n) y⟫_ℂ := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [pow_succ]
    conv_rhs => rw [pow_succ']
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ih, sym]

/-- Powers of a positive operator are positive. -/
theorem inner_pow_nonneg {T : E →L[ℂ] E} (sym : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ)
    (pos : ∀ x, 0 ≤ (⟪x, T x⟫_ℂ).re) (n : ℕ) (x : E) : 0 ≤ (⟪x, (T ^ n) x⟫_ℂ).re := by
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [two_mul, pow_add, mul_apply_eq_comp, ← inner_pow_comm sym]
    exact inner_self_nonneg (𝕜 := ℂ)
  · rw [show 2 * a + 1 = a + (1 + a) by ring, pow_add, pow_add, pow_one, mul_apply_eq_comp,
      mul_apply_eq_comp, ← inner_pow_comm sym]
    exact pos _

theorem inner_pow_real {T : E →L[ℂ] E} (sym : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (n : ℕ) (x : E) :
    ⟪x, (T ^ n) x⟫_ℂ = (((⟪x, (T ^ n) x⟫_ℂ).re : ℝ) : ℂ) := by
  refine (Complex.conj_eq_iff_re.1 ?_).symm
  rw [inner_conj_symm, inner_pow_comm sym]

/-- One diagonal entry of `T^u A† T^S A` in an eigenbasis. -/
theorem entry_eq {T : E →L[ℂ] E} (sym : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (A : E →L[ℂ] E) {e : E} {μ : ℝ}
    (he : T e = (μ : ℂ) • e) (u S : ℕ) :
    ⟪e, (T ^ u * A.adjoint * T ^ S * A) e⟫_ℂ = ((μ ^ u * (⟪A e, (T ^ S) (A e)⟫_ℂ).re : ℝ) : ℂ) := by
  have hp : (T ^ u) e = ((μ ^ u : ℝ) : ℂ) • e := by
    induction u with
    | zero => simp
    | succ u ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul]; congr 1; push_cast; ring
  rw [mul_assoc, mul_assoc, mul_apply_eq_comp, ← inner_pow_comm sym, hp, inner_smul_left,
    mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right, mul_apply_eq_comp,
    inner_pow_real sym, Complex.conj_ofReal, Complex.ofReal_re]
  push_cast; ring

/-- The quadratic form behind the convexity. -/
theorem entry_quadratic {T : E →L[ℂ] E} (sym : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ)
    (pos : ∀ x, 0 ≤ (⟪x, T x⟫_ℂ).re) (v : E) {μ : ℝ} (hμ : 0 ≤ μ) (u S k : ℕ) (x : ℝ) :
    0 ≤ μ ^ (u + 2 * k) * (⟪v, (T ^ S) v⟫_ℂ).re - 2 * x * (μ ^ (u + k) * (⟪v, (T ^ (S + k)) v⟫_ℂ).re) +
      x ^ 2 * (μ ^ u * (⟪v, (T ^ (S + 2 * k)) v⟫_ℂ).re) := by
  have h := inner_pow_nonneg sym pos S (((μ ^ k : ℝ) : ℂ) • v - (x : ℂ) • (T ^ k) v)
  have e1 : ⟪v, (T ^ S) ((T ^ k) v)⟫_ℂ = ⟪v, (T ^ (S + k)) v⟫_ℂ := by
    rw [← mul_apply_eq_comp, ← pow_add]
  have e2 : ⟪(T ^ k) v, (T ^ S) v⟫_ℂ = ⟪v, (T ^ (S + k)) v⟫_ℂ := by
    rw [inner_pow_comm sym, ← mul_apply_eq_comp, ← pow_add, add_comm]
  have e3 : ⟪(T ^ k) v, (T ^ S) ((T ^ k) v)⟫_ℂ = ⟪v, (T ^ (S + 2 * k)) v⟫_ℂ := by
    rw [inner_pow_comm sym, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add]
    congr 3; ring
  rw [map_sub, map_smul, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, e1, e2, e3,
    inner_pow_real sym S, inner_pow_real sym (S + k), inner_pow_real sym (S + 2 * k)] at h
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re] at h
  calc 0 ≤ μ ^ u * _ := mul_nonneg (pow_nonneg hμ u) h
    _ = _ := by ring

end Operator

variable {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

/-- The moment of the mirror image of `W` and of `W` moved by `S` lattice steps. -/
def mirrorMoment (β : ℝ) (W : Configuration g l → ℂ) (S : ℕ) : ℂ :=
  ∫ V, refl2 W ((S : ℕ) : ZMod l.val) V ∂wilsonLaw g l β haar

section Moment
variable {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs (toUGroup g) (Sl l) m → ℂ} (hF : Measurable F) {C : ℝ}
  (hC : ∀ x, ‖F x‖ ≤ C) {W : Configuration g l → ℂ} (hW : ∀ V, W V = F (read m 0 V))
include hβ hF hC hW

/-- The moments at all distances as sums over one eigenbasis. -/
theorem exists_entries : ∃ (ι : Type) (μ : ι → ℝ) (r : ι → ℕ → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ i S, 0 ≤ r i S) ∧
    (∀ i u S k, ∀ x : ℝ, 0 ≤ μ i ^ (u + 2 * k) * r i S - 2 * x * (μ i ^ (u + k) * r i (S + k)) +
      x ^ 2 * (μ i ^ u * r i (S + 2 * k))) ∧
    ∀ S u : ℕ, 1 ≤ S → 1 ≤ u → l.val = u + (S + 2 * (m + 1)) →
      HasSum (fun i => ((μ i ^ u * r i S : ℝ) : ℂ)) ((Zl g l haar β : ℂ) * mirrorMoment haar β W S) := by
  obtain ⟨ι, b, μ, h0, -, hb⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis (Tr g l hβ)
    (transferOp_isCompactOperator hβ) (transferOp_isPositive hβ)
  have sym : ∀ x y, ⟪Tr g l hβ x, y⟫_ℂ = ⟪x, Tr g l hβ y⟫_ℂ := fun x y => transferOp_isSymmetric hβ x y
  have pos : ∀ x, 0 ≤ (⟪x, Tr g l hβ x⟫_ℂ).re := fun x => (transferOp_isPositive hβ).re_inner_nonneg_right x
  refine ⟨ι, μ, fun i S => (⟪slabOpC hβ hF hC (b i), (Tr g l hβ ^ S) (slabOpC hβ hF hC (b i))⟫_ℂ).re, h0,
    fun i S => inner_pow_nonneg sym pos S _, fun i u S k x => entry_quadratic sym pos _ (h0 i) u S k x,
    fun S u hS hu hl => ?_⟩
  have h := trace_refl2 haar hβ hF hC hW b hS hu hl
  simp_rw [fun i => entry_eq sym (slabOpC hβ hF hC) (hb i) u S] at h
  exact h

/-- The moment is real and nonnegative. -/
theorem refl2_nonneg (hZ : 0 < Zl g l haar β) {S : ℕ} (hS : 1 ≤ S) (hl : S + 2 * (m + 1) < l.val) :
    mirrorMoment haar β W S = (((mirrorMoment haar β W S).re : ℝ) : ℂ) ∧ 0 ≤ (mirrorMoment haar β W S).re := by
  obtain ⟨ι, μ, r, h0, h1, -, h3⟩ := exists_entries haar hβ hF hC hW
  have h := h3 S (l.val - (S + 2 * (m + 1))) hS (by omega) (by omega)
  have hre := Complex.hasSum_re h
  have him := Complex.hasSum_im h
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero] at hre him
  have e : (mirrorMoment haar β W S).im = 0 := by
    have := him.unique hasSum_zero
    exact (mul_eq_zero.1 this).resolve_left hZ.ne'
  refine ⟨Complex.ext rfl (by rw [e, Complex.ofReal_im]), ?_⟩
  exact nonneg_of_mul_nonneg_right (hre.nonneg fun i => mul_nonneg (pow_nonneg (h0 i) _) (h1 i _)) hZ

/-- **Log-convexity in the distance.** -/
theorem refl2_convex (hZ : 0 < Zl g l haar β) {S k : ℕ} (hS : 1 ≤ S) (hl : S + 2 * k + 2 * (m + 1) < l.val) :
    (mirrorMoment haar β W (S + k)).re ^ 2 ≤
      (mirrorMoment haar β W S).re * (mirrorMoment haar β W (S + 2 * k)).re := by
  obtain ⟨ι, μ, r, h0, h1, h2, h3⟩ := exists_entries haar hβ hF hC hW
  obtain ⟨u, hu⟩ : ∃ u, l.val = u + (S + 2 * k + 2 * (m + 1)) := ⟨_, (Nat.sub_add_cancel hl.le).symm⟩
  have a : ∀ S' u', 1 ≤ S' → 1 ≤ u' → l.val = u' + (S' + 2 * (m + 1)) →
      HasSum (fun i => μ i ^ u' * r i S') (Zl g l haar β * (mirrorMoment haar β W S').re) := fun S' u' x y z => by
    have h := Complex.hasSum_re (h3 S' u' x y z)
    simp only [Complex.ofReal_re, Complex.re_ofReal_mul] at h
    exact h
  have a1 := a S (u + 2 * k) hS (by omega) (by omega)
  have a2 := a (S + k) (u + k) (by omega) (by omega) (by omega)
  have a3 := a (S + 2 * k) u (by omega) (by omega) (by omega)
  set c1 := (mirrorMoment haar β W S).re
  set c2 := (mirrorMoment haar β W (S + k)).re
  set c3 := (mirrorMoment haar β W (S + 2 * k)).re
  have q : ∀ x : ℝ, 0 ≤ c3 * (x * x) + (-(2 * c2)) * x + c1 := fun x => by
    have h := ((a1.sub (a2.mul_left (2 * x))).add (a3.mul_left (x ^ 2))).nonneg fun i => h2 i u S k x
    have : 0 ≤ Zl g l haar β * (c3 * (x * x) + (-(2 * c2)) * x + c1) := h.trans_eq (by ring)
    exact nonneg_of_mul_nonneg_right this hZ
  have := discrim_le_zero q
  unfold discrim at this
  nlinarith

end Moment

end YangMills.LocalBox
