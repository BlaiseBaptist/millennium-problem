import MassGap.UltraClustering

/-! # The transfer operator cut down to a set of slices

**The mass gap is not proved.** `A` is a measurable set of slices, for example the slices of one magnetic flux. The block operator is
`S = 1_A T 1_A` (`block`). It is compact and positive. Words of `S` and of cut observables are again slab operators, and their traces
are integrals over the configurations all of whose slices lie in `A` (`hasSum_trace_cut`). So the clustering proof for `T` applies to
every block. No other property of `A` is used. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Defect
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox YangMills.Ultra
open scoped InnerProductSpace ComplexConjugate

section Op
variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {A : Set (SConfigG G S)}

/-! ## Multiplication by `1_A` -/

/-- Multiplication by the indicator of `A` on `L²`. -/
def proj (hA : MeasurableSet A) : SliceHilbertG G S →L[ℂ] SliceHilbertG G S :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).indicator hA).toLp (A.indicator f)
      map_add' := fun f h => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f h] with x hx
        by_cases hm : x ∈ A
        · simp only [Set.indicator, hm, if_true, Pi.add_apply]; exact hx
        · simp [hm]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        by_cases hm : x ∈ A
        · simp only [Set.indicator, hm, if_true, Pi.smul_apply]; exact hx
        · simp [hm] } 1 fun f => by
    rw [one_mul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [((Lp.memLp f).indicator hA).coeFn_toLp] with x hx
    show ‖(((Lp.memLp f).indicator hA).toLp (A.indicator f)) x‖ ≤ _
    rw [hx]
    exact norm_indicator_le_norm_self _ _

theorem proj_coe (hA : MeasurableSet A) (f : SliceHilbertG G S) :
    ⇑(proj hA f) =ᵐ[sHaarG G (S := S)] A.indicator f := ((Lp.memLp f).indicator hA).coeFn_toLp

theorem proj_adjoint (hA : MeasurableSet A) : (proj hA).adjoint = proj hA := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f h
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [proj_coe hA f, proj_coe hA h] with x a b
  rw [a, b]
  by_cases hm : x ∈ A <;> simp [hm]

/-! ## Cut observables -/

open Classical in
/-- All slices of the window lie in `A`. -/
def winR (A : Set (SConfigG G S)) (m : ℕ) (x : SlabObs G S m) : ℝ := if ∀ i, x.1 i ∈ A then 1 else 0

/-- An observable times the indicator of `A` at every slice of its window. -/
def cut (A : Set (SConfigG G S)) {m : ℕ} (F : SlabObs G S m → ℂ) (x : SlabObs G S m) : ℂ := (winR A m x : ℂ) * F x

theorem measurable_winR (hA : MeasurableSet A) (m : ℕ) : Measurable (winR A m) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {x : SlabObs G S m | ∀ i, x.1 i ∈ A} = ⋂ i, {x | x.1 i ∈ A} := by ext; simp
  rw [this]
  exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp measurable_fst) hA

theorem winR_nonneg (m : ℕ) (x : SlabObs G S m) : 0 ≤ winR A m x := by unfold winR; split_ifs <;> norm_num
theorem winR_le_one (m : ℕ) (x : SlabObs G S m) : winR A m x ≤ 1 := by unfold winR; split_ifs <;> norm_num
theorem abs_winR_le (m : ℕ) (x : SlabObs G S m) : |winR A m x| ≤ 1 := by
  rw [abs_of_nonneg (winR_nonneg m x)]; exact winR_le_one m x

theorem measurable_cut (hA : MeasurableSet A) {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F) : Measurable (cut A F) :=
  (Complex.measurable_ofReal.comp (measurable_winR hA m)).mul hF

theorem norm_cut_le {m : ℕ} {F : SlabObs G S m → ℂ} {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) (x : SlabObs G S m) : ‖cut A F x‖ ≤ C := by
  rw [cut, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (abs_winR_le m x)).trans (hC x)

theorem winR_split {m₁ m₂ : ℕ} (x : SlabObs G S (m₁ + (m₂ + 1))) :
    winR A _ x = winR A m₁ (splitL x) * winR A m₂ (splitR x) := by
  have key : (∀ i, x.1 i ∈ A) ↔ (∀ i, (splitL x).1 i ∈ A) ∧ ∀ i, (splitR x).1 i ∈ A := by
    refine ⟨fun h => ⟨fun i => h _, fun i => h _⟩, fun ⟨h1, h2⟩ i => ?_⟩
    rcases Nat.lt_or_ge i.val (m₁ + 2) with h | h
    · exact h1 ⟨i.val, h⟩
    · have := h2 ⟨i.val - (m₁ + 1), by omega⟩
      have e : (⟨i.val - (m₁ + 1) + (m₁ + 1), by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) = i := Fin.ext (Nat.sub_add_cancel (by omega))
      rw [← e]; exact this
  unfold winR
  by_cases h1 : ∀ i, (splitL x).1 i ∈ A <;> by_cases h2 : ∀ i, (splitR x).1 i ∈ A
  · rw [if_pos (key.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, one_mul]
  · rw [if_neg fun h => h2 (key.1 h).2, if_neg h2, mul_zero]
  · rw [if_neg fun h => h1 (key.1 h).1, if_neg h1, zero_mul]
  · rw [if_neg fun h => h1 (key.1 h).1, if_neg h1, zero_mul]

theorem winR_theta {m : ℕ} (x : SlabObs G S m) : winR A m (thetaObs x) = winR A m x := by
  have : (∀ i, (thetaObs x).1 i ∈ A) ↔ ∀ i, x.1 i ∈ A :=
    ⟨fun h i => by rw [← Fin.rev_rev i]; exact h (Fin.rev i), fun h i => h _⟩
  unfold winR
  by_cases h : ∀ i, x.1 i ∈ A
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg fun h' => h (this.1 h')]

theorem prod_cut {m₁ m₂ : ℕ} (F : SlabObs G S m₁ → ℂ) (F' : SlabObs G S m₂ → ℂ) :
    prodObsC (cut A F) (cut A F') = cut A (prodObsC F F') := funext fun x => by
  simp only [prodObsC, cut, winR_split]; push_cast; ring

/-- The slab operator of a cut observable. -/
def cutOp {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) : SliceHilbertG G S →L[ℂ] SliceHilbertG G S :=
  slabOpC hβ (measurable_cut hA hF) (norm_cut_le hC)

theorem cutOp_mul {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) {m₁ m₂ : ℕ} {F : SlabObs G S m₁ → ℂ} {F' : SlabObs G S m₂ → ℂ}
    (hF : Measurable F) (hF' : Measurable F') {C C' : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) (hC' : ∀ x, ‖F' x‖ ≤ C') :
    cutOp hβ hA hF hC * cutOp hβ hA hF' hC' = cutOp hβ hA (measurable_prodObsC hF hF') (norm_prodObsC_le hC hC') :=
  (slabOpC_comp hβ _ _ _ _).trans (slabOpC_congr hβ (prod_cut F F') _ _ _ _)

theorem cutOp_congr {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) {m : ℕ} {F F' : SlabObs G S m → ℂ} (h : F = F')
    (hF : Measurable F) (hF' : Measurable F') {C C' : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) (hC' : ∀ x, ‖F' x‖ ≤ C') :
    cutOp hβ hA hF hC = cutOp hβ hA hF' hC' := slabOpC_congr hβ (by rw [h]) _ _ _ _

theorem cutOp_adjoint {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) : cutOp hβ hA ((Complex.continuous_conj.measurable.comp hF).comp (measurable_thetaObs m))
      (norm_reflect_le hC) = (cutOp hβ hA hF hC).adjoint :=
  (slabOpC_congr hβ (funext fun x => by
    simp only [Function.comp_apply, cut, map_mul, Complex.conj_ofReal, winR_theta]) _ _ _ _).trans (slabOpC_reflect hβ _ _)

/-- **The block operator** `1_A T 1_A`. -/
def block {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) : SliceHilbertG G S →L[ℂ] SliceHilbertG G S :=
  cutOp hβ hA (m := 0) (F := fun _ => 1) measurable_const (C := 1) fun _ => by simp

theorem block_pow {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) : ∀ s : ℕ, block (G := G) hβ hA ^ (s + 1) =
    cutOp hβ hA (m := s) (F := fun _ => 1) measurable_const (C := 1) fun _ => by simp
  | 0 => pow_one _
  | s + 1 => by
    rw [pow_succ, block_pow hβ hA s, block, cutOp_mul]
    exact cutOp_congr hβ hA (funext fun x => by simp [prodObsC]) _ _ _ _

/-- A slab operator with a real observable. -/
theorem slabOpC_ofReal {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs G S m → ℂ} {f : SlabObs G S m → ℝ} (h : ∀ x, F x = (f x : ℂ))
    (hF : Measurable F) (hf : Measurable f) {C C' : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) (hC' : ∀ x, |f x| ≤ C') :
    slabOpC hβ hF hC = slabOp hβ hf hC' := by
  have h1 : slabOp hβ (Complex.measurable_re.comp hF) (abs_re_le_of hC) = slabOp hβ hf hC' :=
    kOp_congr (congrArg _ (funext fun x => by simp [h])) _ _ _ _
  have h2 : slabOp hβ (Complex.measurable_im.comp hF) (abs_im_le_of hC) =
      slabOp hβ (measurable_const : Measurable fun _ : SlabObs G S m => (0 : ℝ)) (C := 0) (fun _ => by simp) :=
    kOp_congr (congrArg _ (funext fun x => by simp [h])) _ _ _ _
  unfold slabOpC
  rw [h1, h2, slabOp_zero, smul_zero, add_zero]

/-- Powers of the block operator have the kernel of the cut slab. -/
theorem block_pow_real {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) (s : ℕ) :
    block (G := G) hβ hA ^ (s + 1) = slabOp hβ (measurable_winR hA s) (abs_winR_le s) := by
  rw [block_pow]
  exact slabOpC_ofReal hβ (fun x => by simp [cut]) _ _ _ _

theorem winR_zero (x : SlabObs G S 0) :
    winR A 0 x = ends (fun q => A.indicator (fun _ => (1 : ℝ)) q.1 * A.indicator (fun _ => (1 : ℝ)) q.2) x := by
  have : (∀ i, x.1 i ∈ A) ↔ x.1 0 ∈ A ∧ x.1 (Fin.last 1) ∈ A :=
    ⟨fun h => ⟨h _, h _⟩, fun h i => by fin_cases i; exacts [h.1, h.2]⟩
  unfold winR ends
  by_cases h1 : x.1 0 ∈ A <;> by_cases h2 : x.1 (Fin.last 1) ∈ A
  all_goals simp only [this, h1, h2, Set.indicator, if_true, if_false, and_true, and_false, mul_one, mul_zero]

theorem block_eq {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) :
    block (G := G) hβ hA = proj hA ∘L transferOpG G hβ ∘L proj hA := by
  have e1 : block (G := G) hβ hA = slabOp hβ (measurable_winR hA 0) (abs_winR_le 0) := (pow_one _).symm.trans (block_pow_real hβ hA 0)
  have e2 : slabOp hβ (measurable_const : Measurable fun _ : SlabObs G S 0 => (1 : ℝ)) (C := 1) (fun _ => by simp) =
      transferOpG G (S := S) hβ := (slabOp_one hβ 0).trans (pow_one _)
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  rw [e1, ← e2]
  have b1 := coeFn_kOp (measurable_slabKer β (measurable_winR (G := G) hA 0)) (abs_slabKer_le hβ (abs_winR_le (A := A) 0)) f
  have b2 := coeFn_kOp (measurable_slabKer β (measurable_const : Measurable fun _ : SlabObs G S 0 => (1 : ℝ)))
    (abs_slabKer_le hβ (C := 1) fun _ => by simp) (proj hA f)
  filter_upwards [b1, b2, proj_coe hA (slabOp hβ (measurable_const : Measurable fun _ : SlabObs G S 0 => (1 : ℝ)) (C := 1)
    (fun _ => by simp) (proj hA f))] with V a b c
  refine Eq.trans a (Eq.trans ?_ c.symm)
  have hw : winR A 0 = ends (m := 0) fun q => A.indicator (fun _ => (1 : ℝ)) q.1 * A.indicator (fun _ => (1 : ℝ)) q.2 :=
    funext winR_zero
  by_cases hV : V ∈ A
  · rw [Set.indicator_of_mem hV]
    refine Eq.trans ?_ b.symm
    unfold applyK
    refine integral_congr_ae ?_
    filter_upwards [proj_coe hA f] with V' h'
    rw [h', hw, slabKer_ends hβ, slabKer_one hβ]
    by_cases hV' : V' ∈ A <;> simp [hV, hV']
  · rw [Set.indicator_of_notMem hV]
    unfold applyK
    refine (integral_congr_ae (Eventually.of_forall fun V' => ?_)).trans (integral_zero _ _)
    rw [hw, slabKer_ends hβ]; simp [hV]

theorem block_isPositive {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) : (block (G := G) hβ hA).IsPositive := by
  have h := (transferOp_isPositive (G := G) (S := S) hβ).conj_adjoint (proj hA)
  rwa [proj_adjoint, ← block_eq] at h

theorem block_isCompact {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) : IsCompactOperator (block (G := G) hβ hA) := by
  rw [block_eq]
  exact ((transferOp_isCompactOperator (G := G) (S := S) hβ).comp_clm (proj hA)).clm_comp (proj hA)

/-- Next to a cut observable the full operator between two cut windows may be replaced by the block. -/
theorem block_mul_transfer {β : ℝ} (hβ : 0 ≤ β) (hA : MeasurableSet A) {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) :
    block hβ hA * (transferOpG G hβ * cutOp hβ hA hF hC) = block hβ hA * (block hβ hA * cutOp hβ hA hF hC) := by
  have t1 : transferOpG G (S := S) hβ = slabOpC hβ (measurable_const : Measurable fun _ : SlabObs G S 0 => (1 : ℂ)) (C := 1)
      fun _ => by simp := ((slabOpC_one hβ 0).trans (pow_one _)).symm
  have a1 := slabOpC_comp hβ (measurable_const : Measurable fun _ : SlabObs G S 0 => (1 : ℂ)) (measurable_cut hA hF) (C := 1)
    (fun _ => by simp) (norm_cut_le hC)
  have a2 := slabOpC_comp hβ (measurable_cut hA (measurable_const : Measurable fun _ : SlabObs G S 0 => (1 : ℂ)))
    (measurable_prodObsC (measurable_const : Measurable fun _ : SlabObs G S 0 => (1 : ℂ)) (measurable_cut hA hF)) (C := 1)
    (norm_cut_le fun _ => by simp) (norm_prodObsC_le (C := 1) (fun _ => by simp) (norm_cut_le hC))
  rw [← a1] at a2
  have b2 := cutOp_mul hβ hA (measurable_const : Measurable fun _ : SlabObs G S 0 => (1 : ℂ))
    (measurable_prodObsC (measurable_const : Measurable fun _ : SlabObs G S 0 => (1 : ℂ)) hF) (C := 1)
    (fun _ => by simp) (norm_prodObsC_le (C := 1) (fun _ => by simp) hC)
  rw [← cutOp_mul hβ hA measurable_const hF (fun _ => by simp) hC] at b2
  rw [t1]
  refine a2.trans (Eq.trans (slabOpC_congr hβ (funext fun x => ?_) _ _ _ _) b2.symm)
  have w : winR A 0 (splitL x) * winR A m (splitR (splitR x)) =
      winR A 0 (splitL x) * (winR A 0 (splitL (splitR x)) * winR A m (splitR (splitR x))) := by
    unfold winR
    by_cases h1 : ∀ i, (splitL x).1 i ∈ A <;> by_cases h2 : ∀ i, (splitR (splitR x)).1 i ∈ A
    · have h3 : ∀ i, (splitL (splitR x)).1 i ∈ A := fun i => by
        fin_cases i
        · exact h1 1
        · exact h2 0
      simp only [h1, h2, h3, implies_true, if_true, mul_one]
    · simp only [if_neg h2, mul_zero]
    · simp only [if_neg h1, zero_mul]
    · simp only [if_neg h1, zero_mul]
  simp only [prodObsC, cut, winR_split]
  have w' := congrArg (fun t : ℝ => (t : ℂ)) w
  push_cast at w' ⊢
  linear_combination F (splitR (splitR x)) * w'

end Op

/-! ## Traces -/

/-- At an eigenvector of `B` one factor `B` of a cyclic word may be replaced by `T`. -/
theorem trace_step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T B X : E →L[ℂ] E} (sym : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    {e : E} {c : ℝ} (he : B e = (c : ℂ) • e) (key : B * (T * X) = B * (B * X)) (s : ℕ) :
    ⟪e, (B ^ (s + 1 + 1) * X) e⟫_ℂ = ⟪e, T ((X * B ^ (s + 1)) e)⟫_ℂ := by
  have hp : ∀ k, (B ^ k) e = ((c : ℂ) ^ k) • e := fun k => YangMillsMassGap.EigenBasis.pow_apply_eigen _ he k
  have e1 : ∀ y, ⟪e, B y⟫_ℂ = (c : ℂ) * ⟪e, y⟫_ℂ := fun y => by rw [← sym, he, inner_smul_left, Complex.conj_ofReal]
  have e2 : ∀ k y, ⟪e, (B ^ k) y⟫_ℂ = (c : ℂ) ^ k * ⟪e, y⟫_ℂ := fun k => by
    induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [pow_succ']; show ⟪e, B ((B ^ k) y)⟫_ℂ = _; rw [e1, ih, pow_succ]; ring
  show ⟪e, (B ^ (s + 2)) (X e)⟫_ℂ = ⟪e, T (X ((B ^ (s + 1)) e))⟫_ℂ
  rw [e2, hp, map_smul, map_smul, inner_smul_right]
  by_cases h0 : c = 0
  · simp [h0]
  · have c0 : (c : ℂ) ≠ 0 := by exact_mod_cast h0
    have k1 : (c : ℂ) * ⟪e, T (X e)⟫_ℂ = (c : ℂ) * ((c : ℂ) * ⟪e, X e⟫_ℂ) := by
      rw [← e1, ← e1, ← e1]
      exact congrArg (fun Q : E →L[ℂ] E => ⟪e, Q e⟫_ℂ) key
    rw [mul_left_cancel₀ c0 k1]
    ring

section Torus
variable {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

/-- The configurations all of whose slices lie in `A`. -/
def allIn (A : Set (SConfigG (toUGroup g) (Sl l))) : Set (Configuration g l) := {V | ∀ t, slice t V ∈ A}

theorem measurableSet_allIn {A : Set (SConfigG (toUGroup g) (Sl l))} (hA : MeasurableSet A) :
    MeasurableSet (allIn (g := g) (l := l) A) := by
  have : allIn (g := g) (l := l) A = ⋂ t, slice t ⁻¹' A := by ext; simp [allIn]
  rw [this]; exact MeasurableSet.iInter fun t => measurable_slice t hA

/-- The window that sees every slice. -/
theorem winR_read {A : Set (SConfigG (toUGroup g) (Sl l))} {m : ℕ} (hl : l.val ≤ m + 2) (a : ZMod l.val) (V : Configuration g l) :
    winR A m (read m a V) = (allIn A).indicator (fun _ => (1 : ℝ)) V := by
  have : (∀ i, (read m a V).1 i ∈ A) ↔ V ∈ allIn (g := g) (l := l) A := by
    refine ⟨fun h t => ?_, fun h i => h _⟩
    have := h ⟨(t - a).val, (ZMod.val_lt _).trans_le hl⟩
    convert this using 1
    funext e
    show imageEquiv g (V (at' l t e.1, _)) = imageEquiv g (V (at' l (a + (((t - a).val : ℕ) : ZMod l.val)) e.1, _))
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  unfold winR
  by_cases h : V ∈ allIn (g := g) (l := l) A
  · rw [Set.indicator_of_mem h, if_pos (this.2 h)]
  · rw [Set.indicator_of_notMem h, if_neg fun h' => h (this.1 h')]

/-- **The trace of a cut word** is an integral over the configurations with all slices in `A`. -/
theorem hasSum_trace_cut {β : ℝ} (hβ : 0 ≤ β) {A : Set (SConfigG (toUGroup g) (Sl l))} (hA : MeasurableSet A) {r m : ℕ}
    (hr : 1 ≤ r) (hl : l.val = r + (m + 2)) {F : SlabObs (toUGroup g) (Sl l) m → ℂ} (hF : Measurable F) {K : ℝ}
    (hK : ∀ x, ‖F x‖ ≤ K) (a : ZMod l.val) {ι : Type*} (b : HilbertBasis ι ℂ (Slice g l)) {μ : ι → ℝ}
    (hb : ∀ i, block hβ hA (b i) = (μ i : ℂ) • b i) :
    HasSum (fun i => ⟪b i, (block hβ hA ^ (r + 1) * cutOp hβ hA hF hK) (b i)⟫_ℂ)
      ((Zl g l haar β : ℂ) * ∫ V, (allIn A).indicator (fun _ => (1 : ℂ)) V * F (read m a V) ∂wilsonLaw g l β haar) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  set B := block (G := toUGroup g) hβ hA with hB
  set X := cutOp hβ hA hF hK with hX
  have sym : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ := fun x y => (block_isPositive hβ hA).isSymmetric x y
  -- the word `F ⊠ 1`
  have eY : X * B ^ (s + 1) = cutOp hβ hA (measurable_prodObsC hF (measurable_const : Measurable fun _ : SlabObs (toUGroup g) (Sl l) s => (1 : ℂ)))
      (norm_prodObsC_le hK (C' := 1) fun _ => by simp) := by rw [hB, block_pow, cutOp_mul]
  have h := hasSum_trace_read haar hβ (r := 0) (m := m + (s + 1)) (by omega)
    (measurable_cut hA (measurable_prodObsC hF (measurable_const : Measurable fun _ : SlabObs (toUGroup g) (Sl l) s => (1 : ℂ))))
    (norm_cut_le (norm_prodObsC_le hK (C' := 1) fun _ => by simp)) a b
  have val : ∀ V : Configuration g l, cut A (prodObsC F (fun _ : SlabObs (toUGroup g) (Sl l) s => (1 : ℂ))) (read _ a V) =
      (allIn A).indicator (fun _ => (1 : ℂ)) V * F (read m a V) := fun V => by
    rw [cut, winR_read (by omega), prodObsC, splitL_read, mul_one]
    congr 1
    by_cases hV : V ∈ allIn (g := g) (l := l) A <;> simp [hV]
  simp_rw [val] at h
  refine h.congr_fun fun i => ?_
  refine (trace_step sym (hb i) (block_mul_transfer (G := toUGroup g) hβ hA hF hK) s).trans ?_
  rw [eY]
  exact congrArg (fun Q : Slice g l →L[ℂ] Slice g l => ⟪b i, Q (cutOp hβ hA (measurable_prodObsC hF
    (measurable_const : Measurable fun _ : SlabObs (toUGroup g) (Sl l) s => (1 : ℂ))) (norm_prodObsC_le hK (C' := 1) fun _ => by simp)
      (b i))⟫_ℂ) (pow_one (Tr g l hβ)).symm

end Torus
end YangMills.Defect

#print axioms YangMills.Defect.hasSum_trace_cut
