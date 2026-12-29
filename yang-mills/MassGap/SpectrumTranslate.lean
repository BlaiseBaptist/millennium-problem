import MassGap.SpectrumWords

/-! # Translations of word vectors, without `TranslationTrivial`

`WightmanTheory.TranslationTrivial` says that translations act trivially on the field labels. W0
to W3 do not give it: for a field `φ` the multiplet `(φ, x_μ φ)` has a unipotent action. But the
growth clause of `PhaseContinuation` is uniform in the real positions, and `x_μ φ` violates it.

For words of labels in a phase with a continuation we prove `wordShift`:
`U(a) φ(v₁, f₁) ⋯ φ(vₙ, fₙ) Ω = φ(v₁, f₁(· - a)) ⋯ φ(vₙ, fₙ(· - a)) Ω`. Light-like translations
are unipotent on words (`lightlike_unipotent`), so along `k ↦ k a` both sides differ by a
polynomial in `k`. The continuation is bounded, so the polynomial is constant.

If the fields are faithful, as for the selected phase, `TranslationTrivial` follows
(`translationTrivial_of_faithful`). -/

noncomputable section
namespace YangMills.Spectrum
open MeasureTheory Filter Set Complex Function Euclid Hierarchy
open scoped Topology InnerProductSpace SchwartzMap

/-! ## Finite differences -/

/-- The `d`-th difference of a sequence. -/
def diff {E : Type*} [AddCommGroup E] : ℕ → (ℕ → E) → ℕ → E
  | 0, p => p
  | d + 1, p => diff d fun k => p (k + 1) - p k

/-- A bounded sequence with a vanishing difference is constant. -/
theorem eq_of_diff_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] : ∀ (d : ℕ) (p : ℕ → E),
    (∀ k, diff d p k = 0) → (∃ B, ∀ k, ‖p k‖ ≤ B) → ∀ k, p k = p 0
  | 0, p, h, _, k => by rw [show p k = 0 from h k, show p 0 = 0 from h 0]
  | d + 1, p, h, ⟨B, hB⟩, k => by
    have hq := eq_of_diff_zero d (fun k => p (k + 1) - p k) h
      ⟨B + B, fun k => (norm_sub_le _ _).trans (add_le_add (hB _) (hB _))⟩
    set c := p (0 + 1) - p 0 with hc
    have hp : ∀ k : ℕ, p k = p 0 + (k : ℝ) • c := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← sub_add_cancel (p (k + 1)) (p k), hq k, ih]; push_cast; module
    have hc0 : c = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := exists_nat_gt ((B + B) / ‖c‖)
      rw [div_lt_iff₀ (norm_pos_iff.mpr hne)] at hk
      have h1 : ‖(k : ℝ) • c‖ ≤ B + B := by
        rw [show (k : ℝ) • c = p k - p 0 by rw [hp k]; abel]
        exact (norm_sub_le _ _).trans (add_le_add (hB _) (hB _))
      rw [norm_smul, Real.norm_natCast] at h1
      linarith
    rw [hp k, hc0, smul_zero, add_zero]

theorem map_diff {E E' : Type*} [AddCommGroup E] [AddCommGroup E'] (φ : E →+ E') :
    ∀ (d : ℕ) (p : ℕ → E) (k : ℕ), φ (diff d p k) = diff d (fun k => φ (p k)) k
  | 0, _, _ => rfl
  | d + 1, p, k => by
    unfold diff
    rw [map_diff φ d]
    simp only [map_sub]

/-- Differences of tube functions are tube functions. -/
theorem TubeFn.diff {n : ℕ} : ∀ (d : ℕ) (G : ℕ → (Fin n → ℂ) → (Fin n → Space) → ℂ)
    (ℓ : ℕ → (Fin n → TestFunction) → ℂ), (∀ k, TubeFn (G k) (ℓ k)) → ∀ k,
      TubeFn (fun z s => Spectrum.diff d (fun k => G k z s) k) fun f => Spectrum.diff d (fun k => ℓ k f) k
  | 0, _, _, h, k => h k
  | d + 1, G, ℓ, h, k => by
    have := TubeFn.diff d (fun k z s => G (k + 1) z s - G k z s) (fun k f => ℓ (k + 1) f - ℓ k f)
      (fun k => by
        have := (h (k + 1)).add ((h k).smul (-1))
        simpa only [neg_one_mul, ← sub_eq_add_neg] using this) k
    exact this

/-! ## The translation law on words -/

section Law
variable {H : HilbertSpace} {Lb : FieldLabels} (W : WightmanTheory H Lb)

/-- Translations of word vectors only move the tests. -/
def WordShift : Prop := ∀ (a : Spacetime) {n : ℕ} (v : Fin n → Lb.carrier) (f : Fin n → TestFunction),
  W.translations.operator a (word W v f) = word W v fun i => shift a (f i)

variable {W}

theorem trans_diff {n : ℕ} (y : Spacetime) : ∀ (d : ℕ) (Φ : Fn H n) (k : ℕ),
    diff d (fun k : ℕ => trans W n ((k : ℝ) • y) Φ) k =
      trans W n ((k : ℝ) • y) (((trans W n y - LinearMap.id : Fn H n →ₗ[ℂ] Fn H n) ^ d) Φ)
  | 0, _, _ => rfl
  | d + 1, Φ, k => by
    have e : (fun k : ℕ => trans W n (((k + 1 : ℕ) : ℝ) • y) Φ - trans W n ((k : ℝ) • y) Φ) =
        fun k : ℕ => trans W n ((k : ℝ) • y)
          ((trans W n y - LinearMap.id : Fn H n →ₗ[ℂ] Fn H n) Φ) := by
      ext1 k
      rw [LinearMap.sub_apply, map_sub, ← trans_add, LinearMap.id_apply]
      congr 3; push_cast; module
    unfold diff
    rw [e, trans_diff y d, pow_succ]
    rfl

theorem diff_word_zero {n : ℕ} {y : Spacetime} {v : Fin n → Lb.carrier} {d : ℕ}
    (h : ((trans W n y - LinearMap.id : Fn H n →ₗ[ℂ] Fn H n) ^ d) (word W v) = 0)
    (f : Fin n → TestFunction) (k : ℕ) :
    diff d (fun k : ℕ => trans W n ((k : ℝ) • y) (word W v) f) k = 0 := by
  have h1 := map_diff (Pi.evalAddMonoidHom (fun _ : Fin n → TestFunction => H.carrier) f) d
    (fun k : ℕ => trans W n ((k : ℝ) • y) (word W v)) k
  rw [trans_diff, h, map_zero, map_zero] at h1
  exact h1.symm

theorem inner_vacuum_trans (A : W.Axioms) {n : ℕ} (y : Spacetime) (v : Fin n → Lb.carrier)
    (f : Fin n → TestFunction) : ⟪W.fields.vacuum.1, trans W n y (word W v) f⟫_ℂ =
      W.fields.vacuumExpectation v fun i => shift (-y) (f i) := by
  rw [trans_apply]
  conv_lhs => rw [← A.w2.translation_vacuum y]
  let V : H.carrier →ₗᵢ[ℂ] H.carrier :=
    ⟨(W.translations.operator y).toLinearMap, W.translations.unitary y⟩
  exact V.inner_map_map _ _

end Law

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem Sel.unipotent (R : T.Sel) {e : Space} (he : ‖e‖ = 1) {n : ℕ}
    (v : Fin n → T.labels.carrier) (a : ℝ) :
    ∃ d : ℕ, ((trans T.theory n (a • ray e) - LinearMap.id : Fn T.H n →ₗ[ℂ] Fn T.H n) ^ d)
      (word T.theory v) = 0 := by
  refine lightlike_unipotent R.axioms (fun d => LinearMap.range (T.toLabel d)) (fun l => ?_) he v a
  obtain ⟨⟨d, x⟩, hx⟩ := R.covers l
  exact ⟨d, x, hx⟩

/-- Vacuum expectations are invariant under light-like translations of the tests. -/
theorem vev_ray (R : T.Sel) {e : Space} (he : ‖e‖ = 1) {n : ℕ} (v : Fin n → T.labels.carrier)
    (a : ℝ) (f : Fin n → TestFunction) :
    T.theory.fields.vacuumExpectation v (fun i => shift (a • ray e) (f i)) =
      T.theory.fields.vacuumExpectation v f := by
  choose c hc using fun i => R.covers (v i)
  obtain rfl : (fun i => T.toLabel (c i).1 (c i).2) = v := funext hc
  set v := fun i => T.toLabel (c i).1 (c i).2
  have hF := tubeFn_continuation R c
  set y := a • ray e with hy
  obtain ⟨d, hd⟩ := Sel.unipotent R he v (-a)
  have hs : ∀ k : ℕ, TubeFn
      (fun z s => T.continuation c (fun i => z i + (time ((k : ℝ) • y) : ℂ))
        fun i => s i + spatial ((k : ℝ) • y))
      fun f => T.theory.fields.vacuumExpectation v fun i => shift ((k : ℝ) • y) (f i) := fun k =>
    hF.translate fun _ => (k : ℝ) • y
  have hz : ∀ z ∈ orderedTube n, ∀ s, T.continuation c (fun i => z i + (time y : ℂ))
      (fun i => s i + spatial y) = T.continuation c z s := by
    intro z hz s
    have h1 := eq_of_diff_zero d (fun k : ℕ => T.continuation c
      (fun i => z i + (time ((k : ℝ) • y) : ℂ)) fun i => s i + spatial ((k : ℝ) • y)) (fun k => ?_) ?_ 1
    · have h0 : time (0 : Spacetime) = 0 := rfl
      have h0' : spatial (0 : Spacetime) = 0 := by ext i; rfl
      simpa [h0, h0'] using h1
    · refine TubeFn.unique (G := fun _ _ => 0) (TubeFn.diff d _ _ hs k) ?_ hz s
      convert TubeFn.zero (n := n) using 1
      ext1 f
      have h2 := map_diff (innerₛₗ ℂ T.theory.fields.vacuum.1).toAddMonoidHom d
        (fun k : ℕ => trans T.theory n ((k : ℝ) • ((-a) • ray e)) (word T.theory v) f) k
      rw [diff_word_zero hd, map_zero] at h2
      refine Eq.trans ?_ h2.symm
      congr 1
      ext1 j
      change _ = ⟪T.theory.fields.vacuum.1, trans T.theory n _ (word T.theory v) f⟫_ℂ
      rw [inner_vacuum_trans R.axioms]
      congr 1; ext1 i; congr 1
      rw [hy]; module
    · obtain ⟨δ, hδ, hg⟩ := gap_of_mem_tube hz
      obtain ⟨B, hB⟩ := hF.bdd δ hδ
      exact ⟨B, fun k => hB _ _ fun i j hij => by simpa using hg i j hij⟩
  have hh : StrictMono fun i : Fin n => ((i : ℕ) : ℝ) := fun i j hij => by simpa using hij
  have h1 := (hF.translate fun _ => y).bdry _ hh f
  refine tendsto_nhds_unique h1 ((hF.bdry _ hh f).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [hz _ fun i j hij => by simpa [complexShift] using mul_lt_mul_of_pos_left (hh hij) hr]

theorem wordShift_ray (R : T.Sel) {e : Space} (he : ‖e‖ = 1) (a : ℝ) {n : ℕ}
    (v : Fin n → T.labels.carrier) (f : Fin n → TestFunction) :
    T.theory.translations.operator (a • ray e) (word T.theory v f) =
      word T.theory v fun i => shift (a • ray e) (f i) := by
  have hn : ∀ (a : ℝ) f, ‖word T.theory v fun i => shift (a • ray e) (f i)‖ = ‖word T.theory v f‖ := by
    intro a f
    have h1 := inner_word R.axioms v (fun i => shift (a • ray e) (f i)) v
      fun i => shift (a • ray e) (f i)
    rw [conj_append_shift (fun _ => a • ray e) (fun _ => a • ray e)] at h1
    have h2 : Fin.append (fun _ : Fin n => a • ray e) (fun _ : Fin n => a • ray e) =
        fun _ => a • ray e := by
      ext1 j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left]
      · rw [Fin.append_right]
    rw [h2, vev_ray R he, ← inner_word R.axioms, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at h1
    have h3 : ‖word T.theory v fun i => shift (a • ray e) (f i)‖ ^ 2 = ‖word T.theory v f‖ ^ 2 := by
      exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3
  obtain ⟨d, hd⟩ := Sel.unipotent R he v a
  let f' : Fin n → TestFunction := fun i => shift (a • ray e) (f i)
  have h1 := eq_of_diff_zero d (fun k : ℕ => trans T.theory n ((k : ℝ) • (a • ray e))
    (word T.theory v) f') (diff_word_zero hd f') ⟨‖word T.theory v f'‖, fun k => by
      rw [trans_apply, T.theory.translations.unitary,
        show -((k : ℝ) • (a • ray e)) = (-(k * a)) • ray e by module, hn]⟩ 1
  simp only [Nat.cast_one, one_smul, Nat.cast_zero, zero_smul, trans_zero] at h1
  rw [trans_apply] at h1
  simpa only [f', shift_shift, neg_add_cancel, shift_zero] using h1

/-- **The translation law on words**, in every phase with a continuation. -/
theorem wordShift (R : T.Sel) : WordShift T.theory := by
  intro y n v f
  obtain ⟨e, he, hs⟩ : ∃ e : Space, ‖e‖ = 1 ∧ spatial y = ‖spatial y‖ • e := by
    by_cases h : spatial y = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    · refine ⟨‖spatial y‖⁻¹ • spatial y, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
  have e1 : y = ((time y + ‖spatial y‖) / 2) • ray e + ((time y - ‖spatial y‖) / 2) • ray (-e) := by
    refine Decay.spacetime_ext ?_ ?_
    · simp only [Decay.time_add, Decay.time_smul, ray, Decay.time_spacetimeMk]; ring
    · simp only [Decay.spatial_add, Decay.spatial_smul, ray, Decay.spatial_spacetimeMk]
      nth_rewrite 1 [hs]; module
  rw [e1, ← T.theory.translations.add, ContinuousLinearMap.comp_apply,
    wordShift_ray R (by rwa [norm_neg]), wordShift_ray R he]
  simp only [shift_shift]

/-- For faithful fields the labels themselves are translation invariant. So the hypothesis
`TranslationTrivial` of `Euclidean.lean` holds for the selected phase. -/
theorem translationTrivial_of_faithful (R : T.Sel) (hf : T.theory.fields.Faithful) :
    T.theory.TranslationTrivial := by
  intro y l
  by_contra hne
  set l' := T.theory.poincare.onLabels (T.theory.poincare.pureTranslation y) l
  obtain ⟨f, hf⟩ := hf (l' - l) (sub_ne_zero.mpr hne)
  refine hf ?_
  have hw : ∀ w : List (T.labels.carrier × TestFunction),
      (T.theory.fields.field (l' - l) f (T.theory.fields.vector w)).1 = 0 := by
    intro w
    let n := w.length
    have hwv : ∀ q : T.labels.carrier, (T.theory.fields.field q f (T.theory.fields.vector w)).1 =
        word T.theory (Fin.cons q fun i : Fin n => (w.get i).1)
          (Fin.cons f fun i : Fin n => (w.get i).2) := fun q => by
      unfold word
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Prod.mk.eta]
      rw [List.ofFn_get]
      rfl
    let g : Fin n → TestFunction := fun i => shift (-y) (w.get i).2
    have h1 := wordShift R y (Fin.cons l fun i : Fin n => (w.get i).1) (Fin.cons (shift (-y) f) g)
    have h2 : word T.theory (Fin.cons l fun i : Fin n => (w.get i).1) (Fin.cons (shift (-y) f) g) =
        (T.theory.fields.field l (shift (-y) f) ⟨word T.theory (fun i : Fin n => (w.get i).1) g,
          Submodule.coe_mem _⟩).1 := by
      unfold word
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rfl
    have h3 := R.axioms.w2.fieldCovariance (T.theory.poincare.pureTranslation y) l (shift (-y) f)
      ⟨word T.theory (fun i : Fin n => (w.get i).1) g, Submodule.coe_mem _⟩
    rw [← h2] at h3
    rw [← T.theory.translationCompatibility] at h1
    have h5 := h1.symm.trans h3
    have h4 : (⟨T.theory.poincare.onStates (T.theory.poincare.pureTranslation y)
        (word T.theory (fun i : Fin n => (w.get i).1) g),
        R.axioms.w2.domainInvariant _ (Submodule.coe_mem _)⟩ : T.theory.fields.domain) =
        T.theory.fields.vector w := by
      refine Subtype.ext ?_
      change T.theory.poincare.onStates (T.theory.poincare.pureTranslation y)
        (word T.theory (fun i : Fin n => (w.get i).1) g) = _
      rw [T.theory.translationCompatibility, wordShift R]
      unfold word
      simp only [g, shift_shift, add_neg_cancel, shift_zero, Prod.mk.eta]
      rw [List.ofFn_get]
    have h6 : word T.theory (Fin.cons l fun i : Fin n => (w.get i).1)
        (fun i => shift y ((Fin.cons (shift (-y) f) g : Fin (n + 1) → TestFunction) i)) =
        (T.theory.fields.field l' f (T.theory.fields.vector w)).1 := by
      rw [← h4]
      refine h5.trans ?_
      rw [WightmanTheory.onTests_translation, shift_shift, add_neg_cancel, shift_zero]
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, Submodule.coe_sub, ← h6, hwv, sub_eq_zero]
    congr 1
    ext1 i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [g]
  refine LinearMap.ext fun u => Subtype.ext ?_
  have hu : u.1 ∈ Submodule.span ℂ (range fun w => (T.theory.fields.vector w).1) := by
    rw [← R.axioms.w1.domain.cyclicVacuum]; exact u.2
  have hall : ∀ x (hx : x ∈ Submodule.span ℂ (range fun w => (T.theory.fields.vector w).1)),
      (T.theory.fields.field (l' - l) f ⟨x, by
        rw [R.axioms.w1.domain.cyclicVacuum]; exact hx⟩).1 = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨w, rfl⟩ := hx; exact hw w
    | zero =>
      rw [show (⟨0, _⟩ : T.theory.fields.domain) = 0 from rfl, map_zero]; rfl
    | add x x' hx hx' h1 h2 =>
      have := congrArg Subtype.val ((T.theory.fields.field (l' - l) f).map_add
        ⟨x, by rw [R.axioms.w1.domain.cyclicVacuum]; exact hx⟩
        ⟨x', by rw [R.axioms.w1.domain.cyclicVacuum]; exact hx'⟩)
      refine this.trans ?_
      rw [Submodule.coe_add, h1, h2, add_zero]
    | smul c x hx h1 =>
      have := congrArg Subtype.val ((T.theory.fields.field (l' - l) f).map_smul c
        ⟨x, by rw [R.axioms.w1.domain.cyclicVacuum]; exact hx⟩)
      refine this.trans ?_
      rw [Submodule.coe_smul, h1, smul_zero]
  exact hall u.1 hu

end YangMills.Spectrum

#print axioms YangMills.Spectrum.wordShift
#print axioms YangMills.Spectrum.translationTrivial_of_faithful
