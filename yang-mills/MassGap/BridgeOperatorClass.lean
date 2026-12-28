import MassGap.CoverSeedGap
import MassGap.FluxRare

/-! # The class sets are open, and the class zero is symmetric

**The mass gap is not proved.** Two facts about `CoverSeed.classSet` for any finite central cover, used in `BridgeOperator.lean`.

* `isOpen_classSet`: every class set is open, hence Borel. A lift is allowed to be wrong on a set of plaquettes with short pieces. For a fixed set this is an open condition on the lift, there are finitely many
  sets, and the covering map is open;
* `classZ_perm`: the partition function of the class zero does not change if the axes are permuted, sides and all. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.BridgeOp
open MeasureTheory Set YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.FluxSeed (Short Beside)
open YangMills.CoverSeed (liftPlaq sheet wrong classSet classZ)

attribute [local instance] FluxCover.imageMetric

variable {g : GaugeGroup} (κ : YangMills.FiniteCover g) {L : Axis → ℕ+}

theorem Short.mono {r : ℕ} {A B : Set (BoxSite L × Directions)} (h : A ⊆ B) (hB : Short r B) : Short r A := fun a b hab =>
  hB a b (hab.lift id fun _ _ h' => ⟨h h'.1, h h'.2.1, h'.2.2⟩)

theorem isOpen_classSet (r : ℕ) (φ : Directions → κ.Z) : IsOpen (classSet (L := L) κ r φ) := by
  let Φ : (BoxSite L × Axis → κ.H.image) → BoxConfiguration g L := Pi.map fun _ => κ.π
  have hΦ : IsOpenMap Φ := IsOpenMap.piMap (fun _ => (FiniteCover.coverAt κ 1).isOpenMap) (Filter.Eventually.of_forall fun _ => κ.surj)
  have e : classSet (L := L) κ r φ = ⋃ (J : Set (BoxSite L × Directions)) (_ : Short r J), Φ '' ⋂ p : {p // p ∉ J}, {u | dist (liftPlaq κ u p.1) (κ.ι (sheet φ p.1)) < FiniteCover.sep κ / 6} := by
    ext U
    simp only [classSet, mem_setOf_eq, mem_iUnion, mem_image, mem_iInter]
    constructor
    · rintro ⟨u, hu, hs⟩
      exact ⟨wrong κ φ u, hs, u, fun p => not_le.1 p.2, funext hu⟩
    · rintro ⟨J, hJ, u, hu, rfl⟩
      refine ⟨u, fun _ => rfl, Short.mono (fun p hp => ?_) hJ⟩
      by_contra h
      exact absurd (hu ⟨p, h⟩) (not_lt.2 hp)
  rw [e]
  refine isOpen_iUnion fun J => isOpen_iUnion fun _ => hΦ _ (isOpen_iInter_of_finite fun p => ?_)
  have c : Continuous fun u : BoxSite L × Axis → κ.H.image => liftPlaq κ u p.1 := by
    unfold liftPlaq
    exact (continuous_apply _).mul ((continuous_apply _).mul ((continuous_apply _).inv.mul (continuous_apply _).inv))
  exact isOpen_lt (c.dist continuous_const) continuous_const

theorem measurableSet_classSet (r : ℕ) (φ : Directions → κ.Z) : MeasurableSet (classSet (L := L) κ r φ) := (isOpen_classSet κ r φ).measurableSet

/-! ## Permutations of the axes -/

/-- The plane of `p` after the permutation `τ`, with the smaller axis first. -/
def sortP (τ : Equiv.Perm Axis) (p : Directions) : Directions :=
  if h : τ p.val.1 < τ p.val.2 then ⟨(τ p.val.1, τ p.val.2), h⟩
  else ⟨(τ p.val.2, τ p.val.1), lt_of_le_of_ne (not_lt.1 h) fun e => p.2.ne (τ.injective e).symm⟩

theorem dist_inv_one (x : κ.H.image) : dist x⁻¹ 1 = dist x 1 := by
  rw [← dist_mul_left x x⁻¹ 1, mul_inv_cancel, mul_one, dist_comm]

variable {M : Axis → ℕ+} {f : BoxSite M → BoxSite L} {τ : Equiv.Perm Axis}

theorem dist_plaq (hf : ∀ x i, f (x + Pi.single i 1) = f x + Pi.single (τ i) 1) (u : BoxSite L × Axis → κ.H.image) (x : BoxSite M) (p : Directions) :
    dist (liftPlaq κ (fun e : BoxSite M × Axis => u (f e.1, τ e.2)) (x, p)) 1 = dist (liftPlaq κ u (f x, sortP τ p)) 1 := by
  by_cases h : τ p.val.1 < τ p.val.2
  · rw [sortP, dif_pos h]; simp only [liftPlaq, hf]
  · rw [sortP, dif_neg h, ← dist_inv_one κ (liftPlaq κ u _)]
    simp only [liftPlaq, hf, mul_inv_rev, inv_inv, mul_assoc]

theorem mem_classSet_perm (hf : ∀ x i, f (x + Pi.single i 1) = f x + Pi.single (τ i) 1)
    (hd : ∀ x y i, (f x (τ i) - f y (τ i)).valMinAbs.natAbs = (x i - y i).valMinAbs.natAbs) {r : ℕ} {U : BoxConfiguration g L} (hU : U ∈ classSet κ r 0) :
    (fun e : BoxSite M × Axis => U (f e.1, τ e.2)) ∈ classSet (L := M) κ r 0 := by
  obtain ⟨u, hu, hs⟩ := hU
  refine ⟨fun e => u (f e.1, τ e.2), fun e => hu _, fun a b hab i => ?_⟩
  have sh : ∀ (N : Axis → ℕ+) (p : BoxSite N × Directions), κ.ι (sheet (0 : Directions → κ.Z) p) = 1 := fun N p => by
    unfold sheet; split_ifs <;> exact FiniteCover.ι_zero κ
  have w : ∀ p, p ∈ wrong κ 0 (fun e : BoxSite M × Axis => u (f e.1, τ e.2)) → (f p.1, sortP τ p.2) ∈ wrong κ 0 u := fun p hp => by
    have hp' : FiniteCover.sep κ / 6 ≤ dist (liftPlaq κ (fun e : BoxSite M × Axis => u (f e.1, τ e.2)) p) (κ.ι (sheet 0 p)) := hp
    show FiniteCover.sep κ / 6 ≤ dist (liftPlaq κ u (f p.1, sortP τ p.2)) (κ.ι (sheet 0 _))
    rw [sh] at hp' ⊢
    rwa [← dist_plaq κ hf u p.1 p.2]
  have := hs (f a.1, sortP τ a.2) (f b.1, sortP τ b.2) (hab.lift (fun p => (f p.1, sortP τ p.2)) fun a b h => ⟨w _ h.1, w _ h.2.1, fun j => by
    obtain ⟨i, rfl⟩ := τ.surjective j
    rw [hd]; exact h.2.2 i⟩) (τ i)
  rwa [hd] at this

instance neZeroL (N : Axis → ℕ+) : ∀ i : Fin 4, NeZero ((fun i => (N i).val) i) := fun i => ⟨(N i).ne_zero⟩

/-- **The class zero does not see the order of the axes.** -/
theorem classZ_perm (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (β : ℝ) (r : ℕ) (L : Axis → ℕ+) (τ : Equiv.Perm Axis) :
    classZ κ haar β r 0 (L ∘ τ) = classZ κ haar β r 0 L := by
  let q : Torus L ≃ Torus (L ∘ τ) := qperm (fun i => (L i).val) τ
  have q1 : ∀ (y : BoxSite L) i, q y i = y (τ i) := fun y i => rfl
  have qs : ∀ (y : BoxSite L) i, q (y + Pi.single (τ i) 1) = q y + Pi.single i 1 := fun y i => by
    funext j
    rw [Pi.add_apply, q1, Pi.add_apply, q1]
    by_cases h : j = i
    · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]; rfl
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (τ.injective h')]; rfl
  have h1 : ∀ (x : BoxSite (L ∘ τ)) i, q.symm (x + Pi.single i 1) = q.symm x + Pi.single (τ i) 1 := fun x i => by
    rw [Equiv.symm_apply_eq, qs, Equiv.apply_symm_apply]
  have h2 : ∀ (x y : BoxSite (L ∘ τ)) i, (q.symm x (τ i) - q.symm y (τ i)).valMinAbs.natAbs = (x i - y i).valMinAbs.natAbs := fun x y i => by
    have a : ∀ z : BoxSite (L ∘ τ), q.symm z (τ i) = z i := fun z => congrFun (q.apply_symm_apply z) i
    rw [a, a]; rfl
  have h3 : ∀ (y : BoxSite L) j, q (y + Pi.single j 1) = q y + Pi.single (τ.symm j) 1 := fun y j => by
    obtain ⟨i, rfl⟩ := τ.surjective j; rw [Equiv.symm_apply_apply]; exact qs y i
  have h4 : ∀ (x y : BoxSite L) j, (q x (τ.symm j) - q y (τ.symm j)).valMinAbs.natAbs = (x j - y j).valMinAbs.natAbs := fun x y j => by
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
  have cl : ∀ U : BoxConfiguration g L, Q U ∈ classSet κ r 0 ↔ U ∈ classSet κ r 0 := fun U => by
    constructor
    · intro h
      have := mem_classSet_perm κ (f := q) (τ := τ.symm) h3 h4 h
      convert this using 1
      funext x
      rw [Q1]; simp
    · intro h
      rw [Q1]; exact mem_classSet_perm κ h1 h2 h
  unfold classZ
  rw [← mp.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  by_cases h : U ∈ classSet κ r 0
  · rw [indicator_of_mem h, indicator_of_mem ((cl U).2 h), en]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((cl U).1 h')]

end YangMills.BridgeOp

#print axioms YangMills.BridgeOp.isOpen_classSet
#print axioms YangMills.BridgeOp.classZ_perm
