import MassGap.GradedDefectThermal
import MassGap.LocalBoxWord

/-! # Clustering of words block by block, on one torus

**The mass gap is not proved.** In each block the reflected moments converge to the square of the block mean (`block_clustering`).
The moments of a block are nonnegative, so their sum over the blocks is bounded by the full moment. Blocks of small probability
contribute little. So the full moments settle as the time distance grows (`settle`). They need not settle to the square of
the full mean. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace YangMills.Defect
open MeasureTheory Filter Finset YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox YangMills.Ultra Clustering
open scoped InnerProductSpace ComplexConjugate

attribute [local irreducible] cutOp block

section Torus
variable {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  {A : Set (SConfigG (toUGroup g) (Sl l))}

/-- The integral over a block. -/
def part (β : ℝ) (A : Set (SConfigG (toUGroup g) (Sl l))) (f : Configuration g l → ℂ) : ℂ :=
  ∫ V in allIn A, f V ∂wilsonLaw g l β haar

theorem part_eq (β : ℝ) (hA : MeasurableSet A) (f : Configuration g l → ℂ) :
    ∫ V, (allIn A).indicator (fun _ => (1 : ℂ)) V * f V ∂wilsonLaw g l β haar = part haar β A f := by
  rw [part, ← integral_indicator (measurableSet_allIn hA)]
  congr 1; funext V
  by_cases hV : V ∈ allIn (g := g) (l := l) A <;> simp [hV]

section Traces
variable {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) {m : ℕ} {F : SlabObs (toUGroup g) (Sl l) m → ℂ}
  (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) {W : Configuration g l → ℂ}
  (hW : ∀ V, W V = F (read m 0 V)) {ι : Type} (b : HilbertBasis ι ℂ (Slice g l)) {μ : ι → ℝ}
  (hb : ∀ i, block (G := toUGroup g) hβ hA (b i) = (μ i : ℂ) • b i)

theorem cutOp_pairObs (s : ℕ) :
    cutOp hβ hA (measurable_pairObs hF s) (norm_pairObs_le hC s) =
      (cutOp hβ hA hF hC).adjoint * block hβ hA ^ (s + 1) * cutOp hβ hA hF hC := by
  rw [← cutOp_adjoint hβ hA hF hC, block_pow hβ hA s, mul_assoc,
    cutOp_mul hβ hA (measurable_const : Measurable fun _ : SlabObs (toUGroup g) (Sl l) s => (1 : ℂ)) hF (C := 1) (fun _ => by simp) hC,
    cutOp_mul hβ hA ((Complex.continuous_conj.measurable.comp hF).comp (measurable_thetaObs m)) (measurable_prodObsC
      (measurable_const : Measurable fun _ : SlabObs (toUGroup g) (Sl l) s => (1 : ℂ)) hF) (norm_reflect_le hC)
      (norm_prodObsC_le (C := 1) (fun _ => by simp) hC)]
  rfl

set_option maxHeartbeats 2000000 in
include hb in
theorem trace_pair_cut {S u : ℕ} (hS : 1 ≤ S) (hu : 2 ≤ u) (hl : l.val = u + (S + 2 * (m + 1))) {a a' : ZMod l.val}
    (ha : a + a' = (S : ℕ)) :
    HasSum (fun i => ⟪b i, (block hβ hA ^ u * (cutOp hβ hA hF hC).adjoint * block hβ hA ^ S * cutOp hβ hA hF hC) (b i)⟫_ℂ)
      ((Zl g l haar β : ℂ) * part haar β A fun V => conj (F (read m a (timeMirrorLinks V))) * F (read m a' V)) := by
  obtain ⟨s, rfl⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, u = r + 1 := ⟨u - 1, by omega⟩
  have h := hasSum_trace_cut haar hβ hA (r := r) (m := m + ((s + (m + 1)) + 1)) (by omega) (by omega)
    (measurable_pairObs hF s) (norm_pairObs_le hC s) (-a - ((m + 1 : ℕ) : ZMod l.val)) b hb
  rw [cutOp_pairObs hβ hA hF hC, part_eq haar β hA] at h
  have e : (fun V : Configuration g l => pairObs F s (read _ (-a - ((m + 1 : ℕ) : ZMod l.val)) V)) =
      fun V => conj (F (read m a (timeMirrorLinks V))) * F (read m a' V) := funext fun V => by
    rw [pairObs_read, show -(-a - ((m + 1 : ℕ) : ZMod l.val)) - ((m + 1 : ℕ) : ZMod l.val) = a
      by ring, show -a - ((m + 1 : ℕ) : ZMod l.val) + ((m + 1 : ℕ) : ZMod l.val) +
        ((s + 1 : ℕ) : ZMod l.val) = a' by rw [← ha]; ring]
  rw [e] at h
  exact h.congr_fun fun i => by simp only [mul_assoc]

include hW hb in
theorem trace_one_cut (hl : m + 3 ≤ l.val) :
    HasSum (fun i => ⟪b i, (block hβ hA ^ (l.val - (m + 1)) * cutOp hβ hA hF hC) (b i)⟫_ℂ)
      ((Zl g l haar β : ℂ) * part haar β A W) := by
  obtain ⟨r, hr⟩ : ∃ r, l.val = r + (m + 2) := ⟨l.val - (m + 2), by omega⟩
  have h := hasSum_trace_cut haar hβ hA (by omega) hr hF hC 0 b hb
  rw [part_eq haar β hA, show (fun V : Configuration g l => F (read m 0 V)) = W from funext fun V => (hW V).symm] at h
  rw [show l.val - (m + 1) = r + 1 by omega]
  exact h

set_option maxHeartbeats 2000000 in
include hW hb in
theorem trace_refl2_cut {S u : ℕ} (hS : 1 ≤ S) (hu : 2 ≤ u) (hl : l.val = u + (S + 2 * (m + 1))) :
    HasSum (fun i => ⟪b i, (block hβ hA ^ u * (cutOp hβ hA hF hC).adjoint * block hβ hA ^ S * cutOp hβ hA hF hC) (b i)⟫_ℂ)
      ((Zl g l haar β : ℂ) * part haar β A (refl2 W (S : ℕ))) := by
  have h := trace_pair_cut haar hβ hA hF hC b hb hS hu hl (a := 0) (a' := (S : ℕ)) (zero_add _)
  have e : (fun V => conj (F (read m 0 (timeMirrorLinks V))) * F (read m (S : ℕ) V)) = refl2 W (S : ℕ) := funext fun V => by
    rw [refl2, hW, window_translate hW]
  rw [e] at h
  exact h

/-- The pair of a pair. -/
def refl4 (W : Configuration g l → ℂ) (S : ℕ) (a a' : ZMod l.val) (V : Configuration g l) : ℂ :=
  conj (refl2 W (S : ZMod l.val) (translate (timeStep l a) (timeMirrorLinks V))) * refl2 W (S : ZMod l.val) (translate (timeStep l a') V)

set_option maxHeartbeats 2000000 in
include hW hb in
theorem trace_four_cut {S u v : ℕ} (hS : 1 ≤ S) (hu : 2 ≤ u) (hv : 1 ≤ v) (hl : l.val = u + v + 2 * S + 4 * (m + 1))
    {a a' : ZMod l.val} (ha : a + a' = ((v + 2 * (m + 1) : ℕ) : ZMod l.val)) :
    HasSum (fun i => ⟪b i, (block hβ hA ^ u * ((cutOp hβ hA hF hC).adjoint * block hβ hA ^ S * cutOp hβ hA hF hC).adjoint *
        block hβ hA ^ v * ((cutOp hβ hA hF hC).adjoint * block hβ hA ^ S * cutOp hβ hA hF hC)) (b i)⟫_ℂ)
      ((Zl g l haar β : ℂ) * part haar β A (refl4 W S a a')) := by
  obtain ⟨s, rfl⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
  have h := trace_pair_cut haar hβ hA (measurable_pairObs hF s) (norm_pairObs_le hC s) b hb hv hu
    (by omega) (a := a - ((m + 1 : ℕ) : ZMod l.val)) (a' := a' - ((m + 1 : ℕ) : ZMod l.val))
    (by rw [show a - ((m + 1 : ℕ) : ZMod l.val) + (a' - ((m + 1 : ℕ) : ZMod l.val)) =
          a + a' - 2 * ((m + 1 : ℕ) : ZMod l.val) by ring, ha]
        push_cast; ring)
  rw [cutOp_pairObs hβ hA hF hC] at h
  have e : (fun V => conj (pairObs F s (read _ (a - ((m + 1 : ℕ) : ZMod l.val)) (timeMirrorLinks V))) *
      pairObs F s (read _ (a' - ((m + 1 : ℕ) : ZMod l.val)) V)) = refl4 W (s + 1) a a' := funext fun V => by
    rw [pairObs_eq_refl2 hW, pairObs_eq_refl2 hW]; rfl
  rw [e] at h
  exact h

end Traces

/-- **Reflected pairs are nonnegative in every block.** -/
theorem part_pair_nonneg {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) {m : ℕ} {F : SlabObs (toUGroup g) (Sl l) m → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) {S u : ℕ} (hS : 1 ≤ S) (hu : 2 ≤ u) (hl : l.val = u + (S + 2 * (m + 1)))
    {a a' : ZMod l.val} (ha : a + a' = (S : ℕ)) :
    ((‖part haar β A fun V => conj (F (read m a (timeMirrorLinks V))) * F (read m a' V)‖ : ℝ) : ℂ) =
      part haar β A fun V => conj (F (read m a (timeMirrorLinks V))) * F (read m a' V) := by
  obtain ⟨ι, b, μ, h0, -, hb⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis
    (block (G := toUGroup g) hβ hA) (block_isCompact hβ hA) (block_isPositive hβ hA)
  have Z0 : 0 < Zl g l haar β := partitionFunction_pos haar hβ _
  have t := trace_pair_cut haar hβ hA hF hC b hb hS hu hl ha
  have sym : ∀ x y, ⟪block (G := toUGroup g) hβ hA x, y⟫_ℂ = ⟪x, block (G := toUGroup g) hβ hA y⟫_ℂ := fun x y =>
    (block_isPositive hβ hA).isSymmetric x y
  have pos : ∀ x, 0 ≤ (⟪x, block (G := toUGroup g) hβ hA x⟫_ℂ).re := fun x => (block_isPositive hβ hA).re_inner_nonneg_right x
  set B := cutOp hβ hA hF hC
  simp_rw [fun i => entry_eq sym B (hb i) u S] at t
  set q := part haar β A fun V => conj (F (read m a (timeMirrorLinks V))) * F (read m a' V)
  have t1 := Complex.hasSum_re t
  have t2 := Complex.hasSum_im t
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at t1 t2
  have r1 : 0 ≤ q.re := nonneg_of_mul_nonneg_right (t1.nonneg fun i => mul_nonneg (pow_nonneg (h0 i) _) (inner_pow_nonneg sym pos _ _)) Z0
  have r2 : q.im = 0 := (mul_eq_zero.1 (t2.unique hasSum_zero)).resolve_left Z0.ne'
  have e : q = (q.re : ℂ) := Complex.ext rfl (by rw [r2, Complex.ofReal_im])
  rw [e, Complex.norm_real, Real.norm_of_nonneg r1]

theorem part_refl2_nonneg {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) {m : ℕ} {F : SlabObs (toUGroup g) (Sl l) m → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) {W : Configuration g l → ℂ} (hW : ∀ V, W V = F (read m 0 V))
    {S u : ℕ} (hS : 1 ≤ S) (hu : 2 ≤ u) (hl : l.val = u + (S + 2 * (m + 1))) :
    ((‖part haar β A (refl2 W (S : ℕ))‖ : ℝ) : ℂ) = part haar β A (refl2 W (S : ℕ)) := by
  have h := part_pair_nonneg haar hβ hA hF hC hS hu hl (a := 0) (a' := (S : ℕ)) (zero_add _)
  have e : (fun V => conj (F (read m 0 (timeMirrorLinks V))) * F (read m (S : ℕ) V)) = refl2 W (S : ℕ) := funext fun V => by
    rw [refl2, hW, window_translate hW]
  rwa [e] at h

theorem part_refl4_nonneg {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) {m : ℕ} {F : SlabObs (toUGroup g) (Sl l) m → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) {W : Configuration g l → ℂ} (hW : ∀ V, W V = F (read m 0 V))
    {S u v : ℕ} (hS : 1 ≤ S) (hu : 2 ≤ u) (hv : 1 ≤ v) (hl : l.val = u + v + 2 * S + 4 * (m + 1))
    {a a' : ZMod l.val} (ha : a + a' = ((v + 2 * (m + 1) : ℕ) : ZMod l.val)) :
    ((‖part haar β A (refl4 W S a a')‖ : ℝ) : ℂ) = part haar β A (refl4 W S a a') := by
  obtain ⟨s, rfl⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
  have h := part_pair_nonneg haar hβ hA (measurable_pairObs hF s) (norm_pairObs_le hC s) hv hu
    (by omega) (a := a - ((m + 1 : ℕ) : ZMod l.val)) (a' := a' - ((m + 1 : ℕ) : ZMod l.val))
    (by rw [show a - ((m + 1 : ℕ) : ZMod l.val) + (a' - ((m + 1 : ℕ) : ZMod l.val)) =
          a + a' - 2 * ((m + 1 : ℕ) : ZMod l.val) by ring, ha]
        push_cast; ring)
  have e : (fun V => conj (pairObs F s (read _ (a - ((m + 1 : ℕ) : ZMod l.val)) (timeMirrorLinks V))) *
      pairObs F s (read _ (a' - ((m + 1 : ℕ) : ZMod l.val)) V)) = refl4 W (s + 1) a a' := funext fun V => by
    rw [pairObs_eq_refl2 hW, pairObs_eq_refl2 hW]; rfl
  rwa [e] at h

set_option maxHeartbeats 2000000 in
/-- **Clustering in one block.** The limit is the square of the block mean, times the probability of the block. -/
theorem block_clustering {β ρ θ : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) (pA : 0 < mass haar β A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (tr : Zl g l haar β * mass haar β A ≤ (1 + ρ ^ l.val) * ‖block (G := toUGroup g) hβ hA‖ ^ l.val)
    {m : ℕ} {F : SlabObs (toUGroup g) (Sl l) m → ℂ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C)
    {W : Configuration g l → ℂ} (hW : ∀ V, W V = F (read m 0 V)) {S D u v : ℕ} (hD : 1 ≤ D) (hDS : D ≤ S) (hu : 2 ≤ u)
    (hv : 1 ≤ v) (hl : l.val = u + v + 2 * S + 4 * (m + 1)) {a a' : ZMod l.val}
    (ha : a + a' = ((v + 2 * (m + 1) : ℕ) : ZMod l.val)) (hθ : ρ ^ l.val ≤ θ) (hθ1 : θ ≤ 1) :
    ‖part haar β A (refl2 W (S : ℕ)) - (mass haar β A : ℂ) * (star ((mass haar β A : ℂ)⁻¹ * part haar β A W) *
        ((mass haar β A : ℂ)⁻¹ * part haar β A W))‖ ≤
      ρ ^ (S - D) * ‖part haar β A (refl2 W (D : ℕ))‖ + (4 * √θ * ‖part haar β A (refl2 W (D : ℕ))‖ +
        √θ * √‖part haar β A (refl4 W S a a')‖) := by
  haveI := YangMills.Sanity.wilsonLaw_isProbability l β haar
  obtain ⟨ι, b, w, i₀, μ, hμ, hK, hb, hZl, hbd⟩ := exists_gapped_block haar hβ hA pA (by omega) hρ0 hρ1 tr
  set p := mass haar β A with hp
  have p1 : p ≤ 1 := measureReal_le_one
  have pc : (p : ℂ) ≠ 0 := by exact_mod_cast pA.ne'
  have key : ∀ x : ℂ, (Zl g l haar β : ℂ) * x = ((Zl g l haar β * p : ℝ) : ℂ) * ((p : ℂ)⁻¹ * x) := fun x => by
    push_cast; field_simp
  -- summability of the lower power
  have s1 : Summable fun i => w i ^ (l.val - 2 * (m + 1)) := by
    have t := hasSum_inner_kOp b (measurable_slabKer β (measurable_winR (G := toUGroup g) hA 0))
      (measurable_slabKer β (measurable_winR (G := toUGroup g) hA 0)) (abs_slabKer_le hβ (abs_winR_le 0)) (abs_slabKer_le hβ (abs_winR_le 0))
    have e : ∀ i, ⟪block (G := toUGroup g) hβ hA (b i), block (G := toUGroup g) hβ hA (b i)⟫_ℂ = (((μ * w i) ^ 2 : ℝ) : ℂ) := fun i => by
      rw [hb i, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i, Complex.conj_ofReal]
      push_cast; ring
    have b1 : block (G := toUGroup g) hβ hA = slabOp hβ (measurable_winR hA 0) (abs_winR_le 0) := (pow_one _).symm.trans (block_pow_real hβ hA 0)
    have t' : Summable fun i => (((μ * w i) ^ 2 : ℝ) : ℂ) := by
      refine t.summable.congr fun i => ?_
      rw [← e i, b1]; rfl
    have t2 : Summable fun i => w i ^ 2 := by
      have := (Complex.summable_ofReal.1 t').mul_left (μ ^ 2)⁻¹
      refine this.congr fun i => ?_
      field_simp
    exact Summable.of_nonneg_of_le (fun i => pow_nonneg (hK.nonneg i) _) (fun i =>
      pow_le_pow_of_le_one (hK.nonneg i) (hK.le_one i) (by omega)) t2
  have q1 := trace_refl2_cut haar hβ hA hF hC hW b hb (S := S) (u := l.val - 2 * (m + 1) - S) (by omega) (by omega) (by omega)
  have q2 := trace_refl2_cut haar hβ hA hF hC hW b hb (S := D) (u := l.val - 2 * (m + 1) - D) hD (by omega) (by omega)
  have q3 := trace_one_cut haar hβ hA hF hC hW b hb (by omega)
  have q4 := trace_four_cut haar hβ hA hF hC hW b hb (by omega) hu hv hl ha
  rw [key] at q1 q2 q3 q4
  have fin := paired_scaled hK (cutOp hβ hA hF hC) (L := l.val) hDS hl s1 hZl (hbd.trans (by linarith)) hθ1 q1 q2 q3 q4
  set X := part haar β A (refl2 W (S : ℕ))
  set Y := part haar β A (refl2 W (D : ℕ))
  set M := part haar β A (refl4 W S a a')
  have n1 : ∀ x : ℂ, p * ‖(p : ℂ)⁻¹ * x‖ = ‖x‖ := fun x => by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg pA.le, mul_inv_cancel_left₀ pA.ne']
  have n2 : p * √‖(p : ℂ)⁻¹ * M‖ ≤ √‖M‖ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _), ← n1 M, pow_two, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) p1
  have e : X - (p : ℂ) * (star ((p : ℂ)⁻¹ * part haar β A W) * ((p : ℂ)⁻¹ * part haar β A W)) =
      (p : ℂ) * ((p : ℂ)⁻¹ * X - star ((p : ℂ)⁻¹ * part haar β A W) * ((p : ℂ)⁻¹ * part haar β A W)) := by
    rw [mul_sub, mul_inv_cancel_left₀ pc]
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg pA.le]
  refine (mul_le_mul_of_nonneg_left fin pA.le).trans ?_
  have g1 := mul_le_mul_of_nonneg_left n2 (Real.sqrt_nonneg θ)
  calc _ = ρ ^ (S - D) * (p * ‖(p : ℂ)⁻¹ * Y‖) + (4 * √θ * (p * ‖(p : ℂ)⁻¹ * Y‖) + √θ * (p * √‖(p : ℂ)⁻¹ * M‖)) := by ring
    _ ≤ _ := by rw [n1]; linarith

/-! ## All blocks -/

variable {J : Type*} [Fintype J] {B : J → Set (SConfigG (toUGroup g) (Sl l))}

theorem allIn_disjoint (dis : Pairwise fun i j => Disjoint (B i) (B j)) :
    Pairwise fun i j => Disjoint (allIn (g := g) (l := l) (B i)) (allIn (B j)) := fun i j h =>
  Set.disjoint_left.2 fun V h1 h2 => Set.disjoint_left.1 (dis h) (h1 0) (h2 0)

/-- The blocks together give the full integral, up to the weight they leave out. -/
theorem sum_part {β : ℝ} (hβ : 0 ≤ β) (hB : ∀ j, MeasurableSet (B j)) (dis : Pairwise fun i j => Disjoint (B i) (B j))
    {f : Configuration g l → ℂ} (mf : Measurable f) {c : ℝ} (hc : ∀ V, ‖f V‖ ≤ c) :
    ‖(∫ V, f V ∂wilsonLaw g l β haar) - ∑ j, part haar β (B j) f‖ ≤ c * (1 - ∑ j, mass haar β (B j)) := by
  haveI := YangMills.Sanity.wilsonLaw_isProbability l β haar
  set ν := wilsonLaw g l β haar
  have int : Integrable f ν := Integrable.of_bound mf.aestronglyMeasurable c (Eventually.of_forall hc)
  have mU : MeasurableSet (⋃ j, allIn (g := g) (l := l) (B j)) := MeasurableSet.iUnion fun j => measurableSet_allIn (hB j)
  have e1 : ∑ j, part haar β (B j) f = ∫ V in ⋃ j, allIn (B j), f V ∂ν :=
    (integral_iUnion_fintype (fun j => measurableSet_allIn (hB j)) (allIn_disjoint dis) fun j => int.integrableOn).symm
  have e2 : ν.real (⋃ j, allIn (g := g) (l := l) (B j)) = ∑ j, mass haar β (B j) :=
    measureReal_iUnion_fintype (allIn_disjoint dis) fun j => measurableSet_allIn (hB j)
  have e3 : (∫ V, f V ∂ν) - ∫ V in ⋃ j, allIn (B j), f V ∂ν = ∫ V in (⋃ j, allIn (B j))ᶜ, f V ∂ν := by
    rw [← integral_add_compl mU int]; ring
  rw [e1, e3]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun V _ => hc V).trans (le_of_eq ?_)
  rw [probReal_compl_eq_one_sub mU, e2]

theorem norm_part_le {β : ℝ} (hβ : 0 ≤ β) {f : Configuration g l → ℂ} {c : ℝ} (hc : ∀ V, ‖f V‖ ≤ c) :
    ‖part haar β A f‖ ≤ c * mass haar β A := by
  haveI := YangMills.Sanity.wilsonLaw_isProbability l β haar
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun V _ => hc V

/-- Blocks with nonnegative parts. -/
theorem sum_norm_part {β : ℝ} (hβ : 0 ≤ β) (hB : ∀ j, MeasurableSet (B j)) (dis : Pairwise fun i j => Disjoint (B i) (B j))
    {f : Configuration g l → ℂ} (mf : Measurable f) {c : ℝ} (hc : ∀ V, ‖f V‖ ≤ c)
    (pos : ∀ j, ((‖part haar β (B j) f‖ : ℝ) : ℂ) = part haar β (B j) f) :
    ∑ j, ‖part haar β (B j) f‖ ≤ ‖∫ V, f V ∂wilsonLaw g l β haar‖ + c * (1 - ∑ j, mass haar β (B j)) := by
  have e : ((∑ j, ‖part haar β (B j) f‖ : ℝ) : ℂ) = ∑ j, part haar β (B j) f := by push_cast; exact sum_congr rfl fun j _ => pos j
  have h := sum_part haar hβ hB dis mf hc
  have h2 : ‖∑ j, part haar β (B j) f‖ = ∑ j, ‖part haar β (B j) f‖ := by
    rw [← e, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun j _ => norm_nonneg _)]
  rw [← h2]
  have := norm_sub_norm_le (∑ j, part haar β (B j) f) (∫ V, f V ∂wilsonLaw g l β haar)
  rw [norm_sub_rev] at this
  linarith

set_option maxHeartbeats 1000000 in
/-- **The moments settle.** `κ` is the least probability of a block that needs the thermal bound. No block mean is compared
with another. -/
theorem settle {β ρ θ κ : ℝ} (hβ : 0 ≤ β) (hB : ∀ j, MeasurableSet (B j)) (dis : Pairwise fun i j => Disjoint (B i) (B j))
    (hκ : 0 < κ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (tr : ∀ j, κ ≤ mass haar β (B j) →
      Zl g l haar β * mass haar β (B j) ≤ (1 + ρ ^ l.val) * ‖block (G := toUGroup g) hβ (hB j)‖ ^ l.val)
    {m : ℕ} {F : SlabObs (toUGroup g) (Sl l) m → ℂ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C)
    {W : Configuration g l → ℂ} (mW : Measurable W) {c : ℝ} (hc : ∀ V, ‖W V‖ ≤ c) (hW : ∀ V, W V = F (read m 0 V))
    {S S' D u v u' v' : ℕ} (hD : 1 ≤ D) (hDS : D ≤ S) (hSS : S ≤ S') (hu : 2 ≤ u) (hv : 1 ≤ v) (hu' : 2 ≤ u') (hv' : 1 ≤ v')
    (hl : l.val = u + v + 2 * S + 4 * (m + 1)) (hl' : l.val = u' + v' + 2 * S' + 4 * (m + 1)) {a a' d d' : ZMod l.val}
    (ha : a + a' = ((v + 2 * (m + 1) : ℕ) : ZMod l.val)) (hd : d + d' = ((v' + 2 * (m + 1) : ℕ) : ZMod l.val))
    (hθ : ρ ^ l.val ≤ θ) (hθ1 : θ ≤ 1) {ε : ℝ} (he : c ^ 4 * (1 - ∑ j, mass haar β (B j)) ≤ ε) (he2 : c ^ 2 * (1 - ∑ j, mass haar β (B j)) ≤ ε) :
    ‖(∫ V, refl2 W (S : ℕ) V ∂wilsonLaw g l β haar) - ∫ V, refl2 W (S' : ℕ) V ∂wilsonLaw g l β haar‖ ≤
      (2 * ρ ^ (S - D) + 8 * √θ) * (‖∫ V, refl2 W (D : ℕ) V ∂wilsonLaw g l β haar‖ + ε) +
        √θ * (Fintype.card J * (√(‖∫ V, refl4 W S a a' V ∂wilsonLaw g l β haar‖ + ε) +
          √(‖∫ V, refl4 W S' d d' V ∂wilsonLaw g l β haar‖ + ε))) + Fintype.card J * (2 * c ^ 2 * κ) + 2 * ε := by
  classical
  haveI := YangMills.Sanity.wilsonLaw_isProbability l β haar
  have c0 : 0 ≤ c := (norm_nonneg _).trans (hc fun _ => 1)
  have mT : ∀ b : Site l, Measurable (translate (g := g) b) := fun b => measurable_pi_lambda _ fun e => measurable_pi_apply _
  have mM : Measurable (timeMirrorLinks (g := g) (l := l)) := (LocalBox.measurePreserving_mirror haar).measurable
  have m2 : ∀ s : ZMod l.val, Measurable (refl2 W s) := fun s =>
    (Complex.continuous_conj.measurable.comp (mW.comp mM)).mul (mW.comp (mT _))
  have c2 : ∀ s V, ‖refl2 W s V‖ ≤ c ^ 2 := fun s V => by
    rw [refl2, norm_mul, RCLike.norm_conj, pow_two]; exact mul_le_mul (hc _) (hc _) (norm_nonneg _) c0
  have m4 : ∀ s a a', Measurable (refl4 W s a a') := fun s a a' =>
    (Complex.continuous_conj.measurable.comp ((m2 _).comp ((mT _).comp mM))).mul ((m2 _).comp (mT _))
  have c4 : ∀ s a a' V, ‖refl4 W s a a' V‖ ≤ c ^ 4 := fun s a a' V => by
    rw [refl4, norm_mul, RCLike.norm_conj, show c ^ 4 = c ^ 2 * c ^ 2 by ring]
    exact mul_le_mul (c2 _ _) (c2 _ _) (norm_nonneg _) (by positivity)
  set τ := 1 - ∑ j, mass haar β (B j) with hτ
  let R : J → ℕ → ℂ := fun j s => part haar β (B j) (refl2 W (s : ZMod l.val))
  set y := ‖∫ V, refl2 W (D : ℕ) V ∂wilsonLaw g l β haar‖ + ε with hy
  have sy : ∑ j, ‖R j D‖ ≤ y := (sum_norm_part haar hβ hB dis (m2 _) (c2 _) fun j =>
    part_refl2_nonneg haar hβ (hB j) hF hC hW hD (u := l.val - 2 * (m + 1) - D) (by omega) (by omega)).trans (add_le_add_right he2 _)
  have four : ∀ (j : J) {S u v : ℕ} (_ : 1 ≤ S) (_ : 2 ≤ u) (_ : 1 ≤ v) (_ : l.val = u + v + 2 * S + 4 * (m + 1)) {a a' : ZMod l.val}
      (_ : a + a' = ((v + 2 * (m + 1) : ℕ) : ZMod l.val)), ‖part haar β (B j) (refl4 W S a a')‖ ≤
        ‖∫ V, refl4 W S a a' V ∂wilsonLaw g l β haar‖ + ε := fun j S u v h1 h2 h3 h4 a a' h5 =>
    (single_le_sum (f := fun j => ‖part haar β (B j) (refl4 W S a a')‖) (fun j _ => norm_nonneg _) (mem_univ j)).trans
      ((sum_norm_part haar hβ hB dis (m4 _ _ _) (c4 _ _ _) fun j => part_refl4_nonneg haar hβ (hB j) hF hC hW h1 h2 h3 h4 h5).trans
        (add_le_add_right he _))
  set N := √(‖∫ V, refl4 W S a a' V ∂wilsonLaw g l β haar‖ + ε) + √(‖∫ V, refl4 W S' d d' V ∂wilsonLaw g l β haar‖ + ε) with hN
  have N0 : 0 ≤ N := by positivity
  have hr : ρ ^ (S' - D) ≤ ρ ^ (S - D) := pow_le_pow_of_le_one hρ0 hρ1 (by omega)
  have each : ∀ j, ‖R j S - R j S'‖ ≤ (2 * ρ ^ (S - D) + 8 * √θ) * ‖R j D‖ + √θ * N + 2 * c ^ 2 * κ := fun j => by
    by_cases hj : κ ≤ mass haar β (B j)
    · have pj := hκ.trans_le hj
      have h1 := block_clustering haar hβ (hB j) pj hρ0 hρ1 (tr j hj) hF hC hW hD hDS hu hv hl ha hθ hθ1
      have h2 := block_clustering haar hβ (hB j) pj hρ0 hρ1 (tr j hj) hF hC hW hD (hDS.trans hSS) hu' hv' hl' hd hθ hθ1
      have f1 := Real.sqrt_le_sqrt (four j (hD.trans hDS) hu hv hl ha)
      have f2 := Real.sqrt_le_sqrt (four j ((hD.trans hDS).trans hSS) hu' hv' hl' hd)
      set Q := (mass haar β (B j) : ℂ) *
        (star ((mass haar β (B j) : ℂ)⁻¹ * part haar β (B j) W) * ((mass haar β (B j) : ℂ)⁻¹ * part haar β (B j) W))
      have h3 : ‖R j S - R j S'‖ ≤ ‖R j S - Q‖ + ‖R j S' - Q‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (R j S) Q (R j S')
        rwa [norm_sub_rev Q (R j S')] at this
      have h4 := mul_le_mul_of_nonneg_right hr (norm_nonneg (R j D))
      have h5 := mul_le_mul_of_nonneg_left (add_le_add f1 f2) (Real.sqrt_nonneg θ)
      have h6 : 0 ≤ 2 * c ^ 2 * κ := by positivity
      have h1' : ‖R j S - Q‖ ≤ _ := h1
      have h2' : ‖R j S' - Q‖ ≤ _ := h2
      rw [mul_add] at h5
      calc _ ≤ _ := h3.trans (add_le_add h1' h2')
        _ ≤ _ := by
          show ρ ^ (S - D) * ‖R j D‖ + (4 * √θ * ‖R j D‖ + _) + (ρ ^ (S' - D) * ‖R j D‖ + (4 * √θ * ‖R j D‖ + _)) ≤ _
          linarith
    · have b1 : ∀ s, ‖R j s‖ ≤ c ^ 2 * κ := fun s => (norm_part_le haar hβ (c2 _)).trans
        (mul_le_mul_of_nonneg_left (not_le.1 hj).le (by positivity))
      have h3 := norm_sub_le (R j S) (R j S')
      have h4 : 0 ≤ (2 * ρ ^ (S - D) + 8 * √θ) * ‖R j D‖ + √θ * N := by positivity
      linarith [b1 S, b1 S']
  have o1 := (sum_part haar hβ hB dis (m2 ((S : ℕ) : ZMod l.val)) (c2 _)).trans he2
  have o2 := (sum_part haar hβ hB dis (m2 ((S' : ℕ) : ZMod l.val)) (c2 _)).trans he2
  have mid : ‖∑ j, R j S - ∑ j, R j S'‖ ≤ (2 * ρ ^ (S - D) + 8 * √θ) * y + √θ * (Fintype.card J * N) +
      Fintype.card J * (2 * c ^ 2 * κ) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => each j).trans ?_)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left sy (show 0 ≤ 2 * ρ ^ (S - D) + 8 * √θ by positivity)
    linarith
  set X := ∫ V, refl2 W ((S : ℕ) : ZMod l.val) V ∂wilsonLaw g l β haar
  set X' := ∫ V, refl2 W ((S' : ℕ) : ZMod l.val) V ∂wilsonLaw g l β haar
  have e : X - X' = (X - ∑ j, R j S) + (∑ j, R j S - ∑ j, R j S') - (X' - ∑ j, R j S') := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (X - ∑ j, R j S) (∑ j, R j S - ∑ j, R j S')
  have o1' : ‖X - ∑ j, R j S‖ ≤ ε := o1
  have o2' : ‖X' - ∑ j, R j S'‖ ≤ ε := o2
  linarith

end Torus
end YangMills.Defect

#print axioms YangMills.Defect.block_clustering
#print axioms YangMills.Defect.settle
