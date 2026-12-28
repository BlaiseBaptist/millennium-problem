import MassGap.SpectrumUnipotent
import MassGap.SpectrumTube
import MassGap.Decay

/-! # Light-like translations and boosts on word functions

A word of labels `v` gives a function `word v` from lists of tests to the Hilbert space. The
Poincaré group acts on such functions by `Φ ↦ U(g) ∘ Φ ∘ g⁻¹`, and by W2 this takes `word v` to
the word of the transformed labels. If the labels are a countable union of finite-dimensional
spaces, `BoostedGroup.unipotent_orbit` applies (`lightlike_unipotent`). -/

noncomputable section
namespace YangMills.Spectrum
open MeasureTheory Filter Set Complex Function Euclid
open scoped Topology InnerProductSpace SchwartzMap

variable {H : HilbertSpace} {Lb : FieldLabels} (W : WightmanTheory H Lb)

/-- Functions of `n` tests with values in the Hilbert space, with pointwise convergence. -/
abbrev Fn (H : HilbertSpace) (n : ℕ) := (Fin n → TestFunction) → H.carrier

/-- The word `φ(v₁, f₁) ⋯ φ(vₙ, fₙ) Ω` as a function of the tests. -/
def word {n : ℕ} (v : Fin n → Lb.carrier) : Fn H n := fun f =>
  (W.fields.vector (List.ofFn fun i => (v i, f i))).1

variable {W}

/-- The symmetry group acts on words through labels and tests (W2). -/
theorem onStates_word (A : W.Axioms) (g : W.poincare.Symmetry) {n : ℕ} (v : Fin n → Lb.carrier)
    (f : Fin n → TestFunction) : W.poincare.onStates g (word W v f) =
      word W (fun i => W.poincare.onLabels g (v i)) fun i => W.poincare.onTests g (f i) := by
  have : ∀ l : List (Lb.carrier × TestFunction),
      W.poincare.onStates g (W.fields.vector l).1 =
        (W.fields.vector (l.map fun q => (W.poincare.onLabels g q.1, W.poincare.onTests g q.2))).1 := by
    intro l
    induction l with
    | nil => exact A.w2.vacuumInvariant _
    | cons q l ih =>
      change W.poincare.onStates _ (W.fields.field q.1 q.2 (W.fields.vector l)).1 = _
      rw [A.w2.fieldCovariance]
      change _ = (W.fields.field _ _ _).1
      congr 2
      exact Subtype.ext ih
  unfold word
  rw [this, List.map_ofFn]
  rfl

theorem inner_word (A : W.Axioms) {k m : ℕ} (v : Fin k → Lb.carrier) (f : Fin k → TestFunction)
    (v' : Fin m → Lb.carrier) (g : Fin m → TestFunction) :
    ⟪word W v f, word W v' g⟫_ℂ =
      W.fields.vacuumExpectation (Fin.append (fun i => W.adjointLabel (v i.rev)) v')
        (Fin.append (fun i => conjugateTest (f i.rev)) g) := by
  have h0 : ∀ f : TestFunction, shift (timeVec 0) f = f := fun f => by ext x; simp [timeVec_zero]
  have := WightmanTheory.inner_wordVec A v f (fun _ => 0) v' g (fun _ => 0)
  have e : Fin.append (fun _ : Fin k => (0:ℝ)) (fun _ : Fin m => 0) = fun _ => 0 := by
    ext1 j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  unfold WightmanTheory.wordVec at this
  simp only [h0, e] at this
  exact this

theorem conj_append_shift {k m : ℕ} (y : Fin k → Spacetime) (y' : Fin m → Spacetime)
    (f : Fin k → TestFunction) (g : Fin m → TestFunction) :
    Fin.append (fun i => conjugateTest (shift (y i.rev) (f i.rev))) (fun i => shift (y' i) (g i)) =
      fun j => shift (Fin.append (fun i => y i.rev) y' j)
        (Fin.append (fun i => conjugateTest (f i.rev)) g j) := by
  ext1 j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; rfl
  · simp only [Fin.append_right]

/-- Words are continuous under translation of the tests. -/
theorem continuous_word_shift (A : W.Axioms) {n : ℕ} (v : Fin n → Lb.carrier)
    (f : Fin n → TestFunction) :
    Continuous fun y : Fin n → Spacetime => word W v fun i => shift (y i) (f i) := by
  refine WightmanTheory.continuous_of_inner ?_
  simp_rw [inner_word A, conj_append_shift]
  refine (continuous_translate (WightmanTheory.vev A _) (WightmanTheory.vev_sepCont A _) _).comp
    (f := fun p : (Fin n → Spacetime) × (Fin n → Spacetime) => fun j =>
      Fin.append (fun i => p.1 i.rev) p.2 j) (continuous_pi fun j => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; fun_prop
  · simp only [Fin.append_right]; fun_prop

/-- Joint continuity of the translations. -/
theorem continuous_operator {X : Type*} [TopologicalSpace X] {a : X → Spacetime} {ψ : X → H.carrier}
    (ha : Continuous a) (hψ : Continuous ψ) :
    Continuous fun x => W.translations.operator (a x) (ψ x) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun y => ‖ψ y - ψ x‖) (𝓝 x) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hψ.tendsto x)
  have h2 : Tendsto (fun y => ‖W.translations.operator (a y) (ψ x) -
      W.translations.operator (a x) (ψ x)‖) (𝓝 x) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (((W.translations.stronglyContinuous (ψ x)).comp ha).tendsto x)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) (by simpa using h1.add h2)
  have e : W.translations.operator (a y) (ψ y) - W.translations.operator (a x) (ψ x) =
      W.translations.operator (a y) (ψ y - ψ x) +
        (W.translations.operator (a y) (ψ x) - W.translations.operator (a x) (ψ x)) := by
    rw [map_sub]; abel
  rw [e]
  exact (norm_add_le _ _).trans_eq (by rw [W.translations.unitary])

/-! ## The action of translations and boosts on functions of tests -/

variable (W) in
/-- Translation by `y`. -/
def trans (n : ℕ) (y : Spacetime) : Fn H n →ₗ[ℂ] Fn H n where
  toFun Φ f := W.translations.operator y (Φ fun i => shift (-y) (f i))
  map_add' _ _ := by ext1 f; simp
  map_smul' _ _ := by ext1 f; simp

theorem shift_shift (a b : Spacetime) (f : TestFunction) : shift a (shift b f) = shift (a + b) f := by
  ext x
  simp only [SchwartzMap.compSubConstCLM_apply]
  congr 1; abel

theorem shift_zero (f : TestFunction) : shift 0 f = f := by ext x; simp

theorem trans_apply {n : ℕ} (y : Spacetime) (Φ : Fn H n) (f : Fin n → TestFunction) :
    trans W n y Φ f = W.translations.operator y (Φ fun i => shift (-y) (f i)) := rfl

theorem trans_add {n : ℕ} (y z : Spacetime) (Φ : Fn H n) :
    trans W n (y + z) Φ = trans W n y (trans W n z Φ) := by
  ext1 f
  rw [trans_apply, trans_apply, trans_apply, ← W.translations.add]
  simp only [ContinuousLinearMap.comp_apply, shift_shift]
  rw [neg_add_rev]

theorem trans_zero {n : ℕ} (Φ : Fn H n) : trans W n 0 Φ = Φ := by
  ext1 f
  rw [trans_apply, W.translations.identity]
  simp only [neg_zero, shift_zero]; rfl

theorem trans_word (A : W.Axioms) {n : ℕ} (y : Spacetime) (v : Fin n → Lb.carrier) :
    trans W n y (word W v) =
      word W fun i => W.poincare.onLabels (W.poincare.pureTranslation y) (v i) := by
  ext1 f
  rw [trans_apply, ← W.translationCompatibility, onStates_word A]
  simp only [WightmanTheory.onTests_translation, shift_shift, add_neg_cancel, shift_zero]

variable (W) in
/-- The symmetry whose inverse Lorentz part is the boost along `e` with rapidity `s`. -/
def boostSym {e : Space} (he : ‖e‖ = 1) (s : ℝ) : W.poincare.Symmetry :=
  W.poincare.coordinates.symm (Decay.boostLorentz he (-s), 0)

theorem lorentzInv_boostSym {e : Space} (he : ‖e‖ = 1) (s : ℝ) :
    Decay.lorentzInv W (boostSym W he s) = Decay.boostL e s := by
  unfold Decay.lorentzInv boostSym
  rw [W.poincare.coordinates.apply_symm_apply]
  show Decay.boostL e (-(-s)) = Decay.boostL e s
  rw [neg_neg]

theorem onTests_boostSym {e : Space} (he : ‖e‖ = 1) (s : ℝ) (f : TestFunction) (x : Spacetime) :
    W.poincare.onTests (boostSym W he s) f x = f (Decay.boostL e s x) := by
  rw [W.poincare.pullback]
  change f (Decay.lorentzInv W (boostSym W he s) (x - (W.poincare.coordinates (boostSym W he s)).2)) = _
  rw [lorentzInv_boostSym, boostSym, W.poincare.coordinates.apply_symm_apply]
  simp only [sub_zero]

theorem onTests_boostSym_neg {e : Space} (he : ‖e‖ = 1) (s : ℝ) (f : TestFunction) :
    W.poincare.onTests (boostSym W he s) (W.poincare.onTests (boostSym W he (-s)) f) = f := by
  ext x
  rw [onTests_boostSym, onTests_boostSym, Decay.boost_add he, neg_add_cancel, Decay.boost_zero]

variable (W) in
/-- The boost along `e` with rapidity `s`. -/
def boost {e : Space} (he : ‖e‖ = 1) (n : ℕ) (s : ℝ) : Fn H n →ₗ[ℂ] Fn H n where
  toFun Φ f := W.poincare.onStates (boostSym W he s)
    (Φ fun i => W.poincare.onTests (boostSym W he (-s)) (f i))
  map_add' _ _ := by ext1 f; simp
  map_smul' _ _ := by ext1 f; simp

theorem boost_apply {e : Space} (he : ‖e‖ = 1) {n : ℕ} (s : ℝ) (Φ : Fn H n)
    (f : Fin n → TestFunction) : boost W he n s Φ f = W.poincare.onStates (boostSym W he s)
      (Φ fun i => W.poincare.onTests (boostSym W he (-s)) (f i)) := rfl

theorem boost_word (A : W.Axioms) {e : Space} (he : ‖e‖ = 1) {n : ℕ} (s : ℝ)
    (v : Fin n → Lb.carrier) : boost W he n s (word W v) =
      word W fun i => W.poincare.onLabels (boostSym W he s) (v i) := by
  ext1 f
  rw [boost_apply, onStates_word A]
  simp only [onTests_boostSym_neg]

/-- The light-like vector with spatial part `e`. -/
def ray (e : Space) : Spacetime := Decay.spacetimeMk 1 e

theorem boost_ray {e : Space} (he : ‖e‖ = 1) (s a : ℝ) :
    Decay.boostL e s (a • ray e) = (Real.exp s * a) • ray e := by
  rw [map_smul, mul_comm, mul_smul]
  congr 1
  have h1 : Decay.along e (ray e) = 1 := by simp [Decay.along, ray, he]
  refine Decay.spacetime_ext ?_ ?_
  · rw [Decay.time_boost, Decay.time_smul, h1, ← Real.cosh_add_sinh]; simp [ray]
  · rw [Decay.spatial_boost, Decay.spatial_smul, h1, ← Real.cosh_add_sinh]
    simp only [ray, Decay.time_spacetimeMk, Decay.spatial_spacetimeMk]
    module

/-- Light-like translations and boosts satisfy the scaling relation. -/
theorem boostedGroup {e : Space} (he : ‖e‖ = 1) (n : ℕ) :
    BoostedGroup (fun a => trans W n (a • ray e)) (boost W he n) where
  zero Φ := by simp only [zero_smul]; exact trans_zero Φ
  add a b Φ := by simp only [add_smul]; exact trans_add _ _ Φ
  injective s Φ Ψ h := by
    ext1 f
    have h1 := congrFun h fun i => W.poincare.onTests (boostSym W he s) (f i)
    rw [boost_apply, boost_apply] at h1
    have h2 : ∀ f, W.poincare.onTests (boostSym W he (-s)) (W.poincare.onTests (boostSym W he s) f) =
        f := fun f => by simpa using onTests_boostSym_neg (W := W) he (-s) f
    simp only [h2] at h1
    rw [← sub_eq_zero, ← map_sub] at h1
    have h3 := W.poincare.unitary (boostSym W he s) (Φ f - Ψ f)
    rw [h1, norm_zero] at h3
    exact sub_eq_zero.mp (norm_eq_zero.mp h3.symm)
  comm a s Φ := by
    ext1 f
    rw [trans_apply, boost_apply, boost_apply, trans_apply, ← W.translationCompatibility,
      Decay.onStates_translation_comm, lorentzInv_boostSym, boost_ray he, W.translationCompatibility]
    congr 4
    ext i x
    rw [onTests_boostSym]
    simp only [SchwartzMap.compSubConstCLM_apply]
    rw [onTests_boostSym]
    congr 1
    rw [sub_neg_eq_add, sub_neg_eq_add, map_add, boost_ray he, ← mul_assoc, ← Real.exp_add]
    simp

/-! ## Finite-dimensional spaces of words -/

/-- Words depend linearly on each label. -/
theorem word_slot {n : ℕ} (v : Fin n → Lb.carrier) (j : Fin n) :
    ∃ Λ : Lb.carrier →ₗ[ℂ] ((Fin n → TestFunction) → W.fields.domain),
      ∀ l f, Λ l f = W.fields.vector (List.ofFn fun i => (update v j l i, f i)) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · refine ⟨{ toFun := fun l f => W.fields.field l (f 0)
                  (W.fields.vector (List.ofFn fun i : Fin n => (v i.succ, f i.succ)))
                map_add' := fun _ _ => by ext1 f; simp
                map_smul' := fun _ _ => by ext1 f; simp }, fun l f => ?_⟩
      rw [List.ofFn_succ]
      simp only [update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true, update_of_ne]
      rfl
    · obtain ⟨Λ, hΛ⟩ := ih (fun i => v i.succ) j
      refine ⟨{ toFun := fun l f => W.fields.field (v 0) (f 0) (Λ l fun i => f i.succ)
                map_add' := fun _ _ => by ext1 f; simp
                map_smul' := fun _ _ => by ext1 f; simp }, fun l f => ?_⟩
      change W.fields.field (v 0) (f 0) (Λ l fun i => f i.succ) = _
      rw [hΛ, List.ofFn_succ, update_of_ne (Fin.succ_ne_zero j).symm]
      have : (fun i : Fin n => (update v j.succ l i.succ, f i.succ)) =
          fun i => (update (fun i => v i.succ) j l i, f i.succ) := by
        ext1 i
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      rw [this]; rfl

variable (W) in
/-- Words as a multilinear function of the labels. -/
def wordML (n : ℕ) : MultilinearMap ℂ (fun _ : Fin n => Lb.carrier) (Fn H n) where
  toFun := word W
  map_update_add' v j a b := by
    obtain ⟨Λ, hΛ⟩ := word_slot (W := W) v j
    ext1 f
    have h := congrArg Subtype.val (congrFun (Λ.map_add a b) f)
    simp only [Pi.add_apply, Submodule.coe_add, hΛ] at h
    rw [Pi.add_apply]
    unfold word
    convert h
  map_update_smul' v j c a := by
    obtain ⟨Λ, hΛ⟩ := word_slot (W := W) v j
    ext1 f
    have h := congrArg Subtype.val (congrFun (Λ.map_smul c a) f)
    simp only [Pi.smul_apply, Submodule.coe_smul, hΛ] at h
    rw [Pi.smul_apply]
    unfold word
    convert h

/-- The span of the words with labels in given finite-dimensional spaces. -/
def wordSpan (W : WightmanTheory H Lb) {n : ℕ} (E : Fin n → Submodule ℂ Lb.carrier) :
    Submodule ℂ (Fn H n) :=
  Submodule.span ℂ {Φ | ∃ v : Fin n → Lb.carrier, (∀ i, v i ∈ E i) ∧ word W v = Φ}

theorem finite_wordSpan {n : ℕ} (E : Fin n → Submodule ℂ Lb.carrier)
    [∀ i, FiniteDimensional ℂ (E i)] : FiniteDimensional ℂ (wordSpan W E) := by
  classical
  let b := fun i => Module.finBasis ℂ (E i)
  let w : ((i : Fin n) → Fin (Module.finrank ℂ (E i))) → Fn H n :=
    fun r => word W fun i => (b i (r i) : Lb.carrier)
  have : FiniteDimensional ℂ (Submodule.span ℂ (range w)) :=
    FiniteDimensional.span_of_finite ℂ (finite_range w)
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.mpr ?_ :
    wordSpan W E ≤ Submodule.span ℂ (range w))
  rintro _ ⟨v, hv, rfl⟩
  have e : v = fun i => ∑ j, ((b i).repr ⟨v i, hv i⟩ j) • (b i j : Lb.carrier) := by
    ext1 i
    have := congrArg (E i).subtype ((b i).sum_repr ⟨v i, hv i⟩)
    rw [map_sum] at this
    exact this.symm
  change wordML W n v ∈ _
  rw [e, MultilinearMap.map_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

/-- **Light-like translations are unipotent on every word**, if the labels are a countable union
of finite-dimensional spaces. Uses W2 for the boosts as well as the translations. -/
theorem lightlike_unipotent (A : W.Axioms) {ι : Type*} [Countable ι]
    (E : ι → Submodule ℂ Lb.carrier) [∀ i, FiniteDimensional ℂ (E i)] (hE : ∀ l, ∃ i, l ∈ E i)
    {e : Space} (he : ‖e‖ = 1) {n : ℕ} (v : Fin n → Lb.carrier) (a : ℝ) :
    ∃ d : ℕ, ((trans W n (a • ray e) - LinearMap.id : Fn H n →ₗ[ℂ] Fn H n) ^ d) (word W v) = 0 := by
  have : ∀ κ : Fin n → ι, FiniteDimensional ℂ (wordSpan W fun i => E (κ i)) := fun κ =>
    finite_wordSpan _
  refine (boostedGroup (W := W) he n).unipotent_orbit (S := range (word W))
    (E := fun κ : Fin n → ι => wordSpan W fun i => E (κ i)) ?_ ?_ ?_ ?_ (mem_range_self v) a
  · rintro _ ⟨v, rfl⟩
    choose κ hκ using fun i => hE (v i)
    exact ⟨κ, Submodule.subset_span ⟨v, hκ, rfl⟩⟩
  · rintro a _ ⟨v, rfl⟩
    exact ⟨_, (trans_word A _ v).symm⟩
  · rintro s _ ⟨v, rfl⟩
    exact ⟨_, (boost_word A he s v).symm⟩
  · rintro _ ⟨v, rfl⟩
    refine continuous_pi fun f => ?_
    simp only [trans_apply]
    exact continuous_operator (by fun_prop) ((continuous_word_shift A v f).comp
      (f := fun a : ℝ => fun _ => -(a • ray e)) (by fun_prop))

end YangMills.Spectrum

#print axioms YangMills.Spectrum.lightlike_unipotent
