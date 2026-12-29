import MassGap.NeutralGap
import MassGap.CoverSeedMain

/-! # The box test for a subgroup of the fluxes of a cover

**The mass gap is not proved.** `ClassNeutralSeed` is **open**. For a simply connected group, such as SU(2), it is the old box test, which asks for confinement (`trivial_iff_boxTest`, `NeutralReferee.lean`).

* `famZ_covariant`: a permutation of the axes permutes the flux classes of a finite central cover. A plane whose orientation is reversed changes the sign of its flux;
* `pairDecay_of_classNeutral`: `PairDecay` from `ClassNeutralSeed` alone, since `ClassBridge` is a theorem;
* `yangMillsMassGapStrong_of_neutral`: the strong goal from `ClassNeutralSeed` for some finite cover of each group.
  `yangMillsMassGapStrong_of_box'`: the theorem with `ClassSeed` is a special case. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.CoverSeed.Neutral
open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge LocalBox
open YangMills.FluxSeed (Short Beside)
open YangMills.BridgeOp (sortP Short.mono)

/-! ## The permuted flux -/

section Act
variable {G : Type} [AddCommGroup G]

/-- A flux as an antisymmetric function of two axes. -/
def ext (φ : Directions → G) (i j : Axis) : G := if h : i < j then φ ⟨(i, j), h⟩ else if h : j < i then -φ ⟨(j, i), h⟩ else 0

/-- The flux after a permutation of the axes. -/
def act (τ : Equiv.Perm Axis) (φ : Directions → G) : Directions → G := fun p => ext φ (τ p.val.1) (τ p.val.2)

theorem ext_swap (φ : Directions → G) (i j : Axis) : ext φ i j = -ext φ j i := by
  unfold ext
  rcases lt_trichotomy i j with h | h | h
  · rw [dif_pos h, dif_neg h.not_gt, dif_pos h, neg_neg]
  · subst h; simp
  · rw [dif_neg h.not_gt, dif_pos h, dif_pos h]

theorem ext_act (τ : Equiv.Perm Axis) (φ : Directions → G) (i j : Axis) : ext (act τ φ) i j = ext φ (τ i) (τ j) := by
  rcases lt_trichotomy i j with h | h | h
  · conv_lhs => rw [ext, dif_pos h]
    rfl
  · subst h; simp [ext]
  · conv_lhs => rw [ext, dif_neg h.not_gt, dif_pos h]
    rw [ext_swap φ (τ i)]; rfl

theorem act_symm_act (τ : Equiv.Perm Axis) (φ : Directions → G) : act τ.symm (act τ φ) = φ := funext fun p => by
  show ext (act τ φ) _ _ = _
  rw [ext_act, τ.apply_symm_apply, τ.apply_symm_apply, ext, dif_pos p.2]

theorem act_injective (τ : Equiv.Perm Axis) : Function.Injective (act (G := G) τ) := Function.LeftInverse.injective (act_symm_act τ)

theorem act_value (τ : Equiv.Perm Axis) (φ : Directions → G) (p : Directions) : ∃ q, act τ φ p = φ q ∨ act τ φ p = -φ q := by
  unfold act ext
  split_ifs with h1 h2
  · exact ⟨_, Or.inl rfl⟩
  · exact ⟨_, Or.inr rfl⟩
  · exact absurd (τ.injective (le_antisymm (not_lt.1 h2) (not_lt.1 h1))) p.2.ne

end Act

/-! ## The permuted class -/

attribute [local instance] FluxCover.imageMetric
variable {g : GaugeGroup} (κ : YangMills.FiniteCover g) {L M : Axis → ℕ+} {f : BoxSite M → BoxSite L} {τ : Equiv.Perm Axis}

theorem dist_inv_inv' (x y : κ.H.image) : dist x⁻¹ y⁻¹ = dist x y := by
  rw [← dist_mul_left x x⁻¹ y⁻¹, mul_inv_cancel, ← dist_mul_right 1 (x * y⁻¹) y, one_mul, inv_mul_cancel_right, dist_comm]

theorem dist_plaq_act (hf : ∀ x i, f (x + Pi.single i 1) = f x + Pi.single (τ i) 1) (h0 : ∀ x i, f x (τ i) = 0 ↔ x i = 0) (φ : Directions → κ.Z)
    (u : BoxSite L × Axis → κ.H.image) (x : BoxSite M) (p : Directions) :
    dist (liftPlaq κ (fun e : BoxSite M × Axis => u (f e.1, τ e.2)) (x, p)) (κ.ι (sheet (act τ φ) (x, p))) =
      dist (liftPlaq κ u (f x, sortP τ p)) (κ.ι (sheet φ (f x, sortP τ p))) := by
  by_cases h : τ p.val.1 < τ p.val.2
  · have e : sheet (act τ φ) (x, p) = sheet φ (f x, sortP τ p) := by
      rw [sortP, dif_pos h]
      simp only [sheet, h0, act, ext, dif_pos h]
    rw [e, sortP, dif_pos h]; simp only [liftPlaq, hf]
  · have h' : τ p.val.2 < τ p.val.1 := lt_of_le_of_ne (not_lt.1 h) fun e => p.2.ne (τ.injective e).symm
    have e : sheet (act τ φ) (x, p) = -sheet φ (f x, sortP τ p) := by
      rw [sortP, dif_neg h]
      simp only [sheet, h0, act, ext, dif_neg h, dif_pos h', and_comm (a := x p.val.2 = 0)]
      split_ifs <;> simp
    rw [e, FiniteCover.ι_neg, ← dist_inv_inv' κ (liftPlaq κ u _), sortP, dif_neg h]
    simp only [liftPlaq, hf, mul_inv_rev, inv_inv, mul_assoc]

theorem mem_classSet_act (hf : ∀ x i, f (x + Pi.single i 1) = f x + Pi.single (τ i) 1) (h0 : ∀ x i, f x (τ i) = 0 ↔ x i = 0)
    (hd : ∀ x y i, (f x (τ i) - f y (τ i)).valMinAbs.natAbs = (x i - y i).valMinAbs.natAbs) {r : ℕ} {φ : Directions → κ.Z} {U : BoxConfiguration g L} (hU : U ∈ classSet κ r φ) :
    (fun e : BoxSite M × Axis => U (f e.1, τ e.2)) ∈ classSet (L := M) κ r (act τ φ) := by
  obtain ⟨u, hu, hs⟩ := hU
  refine ⟨fun e => u (f e.1, τ e.2), fun e => hu _, fun a b hab i => ?_⟩
  have w : ∀ p, p ∈ wrong κ (act τ φ) (fun e : BoxSite M × Axis => u (f e.1, τ e.2)) → (f p.1, sortP τ p.2) ∈ wrong κ φ u := fun p hp => by
    have hp' : FiniteCover.sep κ / 6 ≤ dist (liftPlaq κ (fun e : BoxSite M × Axis => u (f e.1, τ e.2)) p) (κ.ι (sheet (act τ φ) p)) := hp
    rw [dist_plaq_act κ hf h0 φ u p.1 p.2] at hp'
    exact hp'
  have := hs (f a.1, sortP τ a.2) (f b.1, sortP τ b.2) (hab.lift (fun p => (f p.1, sortP τ p.2)) fun a b h => ⟨w _ h.1, w _ h.2.1, fun j => by
    obtain ⟨i, rfl⟩ := τ.surjective j
    rw [hd]; exact h.2.2 i⟩) (τ i)
  rwa [hd] at this

/-- **A permutation of the axes permutes the classes.** The class zero is `BridgeOp.classZ_perm`, and this proof follows it. -/
theorem classZ_act (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (β : ℝ) (r : ℕ) (φ : Directions → κ.Z) (L : Axis → ℕ+) (τ : Equiv.Perm Axis) :
    classZ κ haar β r (act τ φ) (L ∘ τ) = classZ κ haar β r φ L := by
  let q : Torus L ≃ Torus (L ∘ τ) := qperm (fun i => (L i).val) τ
  have q1 : ∀ (y : BoxSite L) i, q y i = y (τ i) := fun y i => rfl
  have qs : ∀ (y : BoxSite L) i, q (y + Pi.single (τ i) 1) = q y + Pi.single i 1 := fun y i => by
    funext j
    rw [Pi.add_apply, q1, Pi.add_apply, q1]
    by_cases h : j = i
    · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]; rfl
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (τ.injective h')]; rfl
  have q2 : ∀ (z : BoxSite (L ∘ τ)) i, q.symm z (τ i) = z i := fun z i => congrFun (q.apply_symm_apply z) i
  have h1 : ∀ (x : BoxSite (L ∘ τ)) i, q.symm (x + Pi.single i 1) = q.symm x + Pi.single (τ i) 1 := fun x i => by
    rw [Equiv.symm_apply_eq, qs, Equiv.apply_symm_apply]
  have h2 : ∀ (x y : BoxSite (L ∘ τ)) i, (q.symm x (τ i) - q.symm y (τ i)).valMinAbs.natAbs = (x i - y i).valMinAbs.natAbs := fun x y i => by
    rw [q2, q2]; rfl
  have h3 : ∀ (y : BoxSite L) j, q (y + Pi.single j 1) = q y + Pi.single (τ.symm j) 1 := fun y j => by
    obtain ⟨i, rfl⟩ := τ.surjective j; rw [Equiv.symm_apply_apply]; exact qs y i
  have h4 : ∀ (x y : BoxSite L) j, (q x (τ.symm j) - q y (τ.symm j)).valMinAbs.natAbs = (x j - y j).valMinAbs.natAbs := fun x y j => by
    obtain ⟨i, rfl⟩ := τ.surjective j; rw [Equiv.symm_apply_apply]; rfl
  have z1 : ∀ (x : BoxSite (L ∘ τ)) i, q.symm x (τ i) = 0 ↔ x i = 0 := fun x i => by rw [q2]; rfl
  have z2 : ∀ (y : BoxSite L) j, q y (τ.symm j) = 0 ↔ y j = 0 := fun y j => by
    obtain ⟨i, rfl⟩ := τ.surjective j; rw [Equiv.symm_apply_apply]; rfl
  let e : (BoxSite (L ∘ τ) × Axis) ≃ (BoxSite L × Axis) := q.symm.prodCongr τ
  let Q : BoxConfiguration g L ≃ᵐ BoxConfiguration g (L ∘ τ) := (MeasurableEquiv.piCongrLeft (fun _ => g.image) e).symm
  have Q1 : ∀ U, Q U = fun x => U (q.symm x.1, τ x.2) := fun U => funext fun x => by
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => g.image) e (Q U) x
    rw [show MeasurableEquiv.piCongrLeft (fun _ => g.image) e (Q U) = U from MeasurableEquiv.apply_symm_apply _ U] at this
    exact this.symm
  have mp : MeasurePreserving Q (Measure.pi fun _ : BoxSite L × Axis => haar) (Measure.pi fun _ : BoxSite (L ∘ τ) × Axis => haar) :=
    (measurePreserving_piCongrLeft (fun _ => haar) e).symm (MeasurableEquiv.piCongrLeft (fun _ => g.image) e)
  have en : ∀ U : BoxConfiguration g L, Real.exp (-β * boxEnergy (Q U)) = Real.exp (-β * boxEnergy U) := fun U => by
    rw [FluxRare.boltz_eq, FluxRare.boltz_eq]
    have h := YangMillsMassGap.LSymm.wilsonAction_iso (G := toUGroup g) (X := Torus (L ∘ τ)) (Y := Torus L) q.symm τ (fun x i => by rw [shift_eq, shift_eq]; exact h1 x i) β (configE g L U)
    unfold boltz
    rw [← h]
    congr 2
  have cl : ∀ U : BoxConfiguration g L, Q U ∈ classSet κ r (act τ φ) ↔ U ∈ classSet κ r φ := fun U => by
    constructor
    · intro h
      have := mem_classSet_act κ (f := q) (τ := τ.symm) h3 z2 h4 h
      rw [act_symm_act] at this
      convert this using 1
      funext x
      rw [Q1]; simp
    · intro h
      rw [Q1]; exact mem_classSet_act κ h1 z1 h2 h
  unfold classZ
  rw [← mp.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  by_cases h : U ∈ classSet κ r φ
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((cl U).2 h), en]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((cl U).1 h')]

/-- **The class partition functions of a family are covariant.** -/
theorem famZ_covariant (C : WilsonFamily g) [IsProbabilityMeasure C.haar] [C.haar.IsHaarMeasure] (N p : ℕ) : Covariant (famZ κ C N p) := fun τ s =>
  ⟨act τ, act_injective τ, act_value τ, fun φ => classZ_act κ C.haar (C.beta N p) (FluxSeed.lineLength C N) φ (fun i => Nat.toPNat' (2 * s i)) τ⟩

/-! ## The clause for a cover -/

/-- **OPEN. The box test for some subgroup of the fluxes** of a cover, at one fixed physical size. -/
def ClassNeutralSeed (κ : YangMills.FiniteCover g) (C : WilsonFamily g) : Prop := NeutralSeed C (famZ κ C)

/-- It follows from the present clause. -/
theorem classNeutralSeed_of_classSeed {C : WilsonFamily g} (h : ClassSeed κ C) : ClassNeutralSeed κ C := neutralSeed_of_seed h

/-- **`PairDecay` from the clause alone**, for any finite central cover. `seed` is **open**. -/
theorem pairDecay_of_classNeutral {C : WilsonFamily g} (real : Upstream.Realizes C) (ins : PowerInsertions C) (κ : FiniteCover g) (seed : ClassNeutralSeed κ C) :
    ∃ r : ℝ, 0 < r ∧ C.PairDecay r := by
  haveI := C.probability; haveI := C.invariantHaar
  exact pairDecay_of_neutral real ins seed (BridgeOp.classBridge κ real.construction.1 fun p => even_iff_two_dvd.1 (Ultra.even_of_realizes real p)) fun N p => famZ_covariant κ C N p

/-- **The strong goal for all connected simple groups, from the box test for some subgroup of the fluxes of some finite cover.** `published` is the published theorem. `seed` is **open**.

It avoids confinement only for groups that are **not** simply connected. For SU(2) or SU(3) the kernel is trivial, and `seed` is the old box test (`NeutralReferee.trivial_iff_boxTest`). -/
theorem yangMillsMassGapStrong_of_neutral (published : GradedAll.PublishedWithPowers)
    (seed : ∀ (g : GaugeGroup) (_ : g.IsSimple) (_ : g.IsConnected) (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
      PowerInsertions C → ∃ κ : FiniteCover g, ClassNeutralSeed κ C) : YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, C, real, ins⟩ := published g hg
  obtain ⟨κ, h⟩ := seed g hg hc B C real ins
  exact ⟨B, C, real.withMassGap_of_pairDecay (pairDecay_of_classNeutral real.upstream ins κ h)⟩

/-- **The theorem with `ClassSeed` is a special case**: its hypothesis gives the one above. -/
theorem yangMillsMassGapStrong_of_box' (published : GradedAll.PublishedWithPowers)
    (seed : ∀ (g : GaugeGroup), g.IsSimple → g.IsConnected → ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
      PowerInsertions C → ∃ κ : FiniteCover g, SimplyConnectedSpace κ.H.image ∧ ClassSeed κ C) : YangMillsMassGapStrong :=
  yangMillsMassGapStrong_of_neutral published fun g hg hc B C real ins => by
    obtain ⟨κ, _, h⟩ := seed g hg hc B C real ins
    exact ⟨κ, classNeutralSeed_of_classSeed κ h⟩

end YangMills.CoverSeed.Neutral

#print axioms YangMills.CoverSeed.Neutral.famZ_covariant
#print axioms YangMills.CoverSeed.Neutral.classNeutralSeed_of_classSeed
#print axioms YangMills.CoverSeed.Neutral.pairDecay_of_classNeutral
#print axioms YangMills.CoverSeed.Neutral.yangMillsMassGapStrong_of_neutral
#print axioms YangMills.CoverSeed.Neutral.yangMillsMassGapStrong_of_box'
