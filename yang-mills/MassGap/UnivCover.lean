import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Algebra.Group.Quotient

/-! # The universal covering group

`G` is a connected, locally path connected topological group, and small loops at `1` are null-homotopic in `G` (`LoopNull`).
The space of paths from `1` is a group under the pointwise product. The null-homotopic loops are a normal subgroup.
The quotient `UnivCover G` is simply connected, and the end point map `UnivCover.proj : UnivCover G →* G` is a covering map
with discrete central kernel, isomorphic to the fundamental group. Nothing is assumed beyond the hypotheses in the statements.
The proofs are written for this file; they use covering maps and path lifting from Mathlib. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open Function Set Topology
open scoped unitInterval

universe u

/-- Loops at `1` that stay in some neighbourhood of `1` are null-homotopic in `G`. -/
def LoopNull (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ U ∈ 𝓝 (1 : G), ∀ γ : Path (1 : G) 1, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl 1)

/-- A simply connected neighbourhood of `1` is enough. -/
theorem LoopNull.of_simplyConnected {G : Type u} [Group G] [TopologicalSpace G] {U : Set G} (hU : U ∈ 𝓝 (1 : G))
    (h : IsSimplyConnected U) : LoopNull G :=
  ⟨U, hU, fun γ hγ => ⟨((isSimplyConnected_iff_exists_homotopy_refl_forall_mem.1 h).2 1 γ hγ).choose⟩⟩

namespace UnivCover
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Paths from `1`, with the pointwise product. -/
def paths : Subgroup C(I, G) where
  carrier := {γ | γ 0 = 1}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a 0 * b 0 = 1
    rw [show a 0 = 1 from ha, show b 0 = 1 from hb, one_mul]
  inv_mem' {a} ha := by
    change (a 0)⁻¹ = 1
    rw [show a 0 = 1 from ha, inv_one]

variable {G}

theorem paths_zero (γ : paths G) : γ.1 0 = 1 := γ.2

/-- `H` contracts the loop `γ` to `1`, with fixed end points. -/
structure Contracts (γ : C(I, G)) (H : C(I × I, G)) : Prop where
  zero : ∀ t, H (0, t) = γ t
  one : ∀ t, H (1, t) = 1
  left : ∀ s, H (s, 0) = 1
  right : ∀ s, H (s, 1) = 1

variable (G) in
/-- The null-homotopic loops. -/
def null : Subgroup (paths G) where
  carrier := {γ | ∃ H, Contracts γ.1 H}
  one_mem' := ⟨1, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
  mul_mem' := by
    rintro a b ⟨H, hH⟩ ⟨K, hK⟩
    exact ⟨H * K, ⟨fun t => congrArg₂ (· * ·) (hH.zero t) (hK.zero t), fun t => by simp [hH.one, hK.one],
      fun t => by simp [hH.left, hK.left], fun t => by simp [hH.right, hK.right]⟩⟩
  inv_mem' := by
    rintro a ⟨H, hH⟩
    exact ⟨H⁻¹, ⟨fun t => congrArg (·⁻¹) (hH.zero t), fun t => by simp [hH.one],
      fun t => by simp [hH.left], fun t => by simp [hH.right]⟩⟩

instance : (null G).Normal where
  conj_mem := by
    rintro a ⟨H, hH⟩ b
    let c : C(I × I, G) := b.1.comp ContinuousMap.snd
    have hc : ∀ x, c x = b.1 x.2 := fun _ => rfl
    refine ⟨c * H * c⁻¹, ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩⟩
    · change b.1 t * H (0, t) * (b.1 t)⁻¹ = b.1 t * a.1 t * (b.1 t)⁻¹
      rw [hH.zero]
    · simp [hH.one]
    · simp [hH.left]
    · simp [hH.right]

instance : IsTopologicalGroup (paths G) where
  continuous_mul := (continuous_induced_dom.fst'.mul continuous_induced_dom.snd').subtype_mk _
  continuous_inv := ((ContinuousMap.continuous_postcomp (⟨_, continuous_inv⟩ : C(G, G))).comp continuous_subtype_val).subtype_mk _

end UnivCover

/-- **The universal covering group**: paths from `1` modulo null-homotopic loops. -/
abbrev UnivCover (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Type u :=
  UnivCover.paths G ⧸ UnivCover.null G

namespace UnivCover
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The end point of a path. -/
def last : paths G →* G where
  toFun γ := γ.1 1
  map_one' := rfl
  map_mul' _ _ := rfl

variable (G) in
/-- The covering map: the end point of a class of paths. -/
def proj : UnivCover G →* G := QuotientGroup.lift (null G) last fun _ ⟨_, hH⟩ => (hH.zero 1).symm.trans (hH.right 0)

theorem proj_mk (γ : paths G) : proj G (γ : UnivCover G) = γ.1 1 := rfl

theorem continuous_last : Continuous (last : paths G → G) := (continuous_eval_const (1 : I)).comp continuous_subtype_val

theorem continuous_proj : Continuous (proj G) := continuous_quot_lift _ continuous_last

theorem continuous_mulI : Continuous fun x : I × I => x.1 * x.2 :=
  ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- The part of a path up to time `s`. -/
def upTo (γ : paths G) (s : I) : paths G :=
  ⟨⟨fun t => γ.1 (s * t), γ.1.continuous.comp (continuous_mulI.comp (.prodMk_right s))⟩, by change γ.1 (s * 0) = 1; rw [mul_zero]; exact γ.2⟩

theorem continuous_upTo (γ : paths G) : Continuous (upTo γ) :=
  (ContinuousMap.curry (⟨fun x : I × I => γ.1 (x.1 * x.2), γ.1.continuous.comp continuous_mulI⟩ : C(I × I, G))).continuous.subtype_mk _

theorem upTo_one (γ : paths G) : upTo γ 1 = γ := Subtype.ext (ContinuousMap.ext fun t => congrArg γ.1 (one_mul t))

theorem upTo_zero (γ : paths G) : upTo γ 0 = 1 :=
  Subtype.ext (ContinuousMap.ext fun t => (congrArg γ.1 (zero_mul t)).trans γ.2)

/-- The lift of a path. -/
def lift (γ : paths G) : C(I, UnivCover G) := ⟨fun s => (upTo γ s : UnivCover G), continuous_quot_mk.comp (continuous_upTo γ)⟩

theorem proj_lift (γ : paths G) (s : I) : proj G (lift γ s) = γ.1 s := congrArg γ.1 (mul_one s)

theorem lift_zero (γ : paths G) : lift γ 0 = 1 := congrArg _ (upTo_zero γ)

theorem lift_one (γ : paths G) : lift γ 1 = γ := congrArg _ (upTo_one γ)

instance : PathConnectedSpace (UnivCover G) := by
  have h : ∀ x : UnivCover G, Joined 1 x := fun x => by
    induction x using QuotientGroup.induction_on with
    | H γ => exact ⟨⟨lift γ, lift_zero γ, lift_one γ⟩⟩
  exact ⟨⟨1⟩, fun x y => (h x).symm.trans (h y)⟩

/-- A path from `1` is close to the constant path when its values are close to `1`. -/
theorem exists_small {S : Set (paths G)} (hS : S ∈ 𝓝 1) : ∃ V ∈ 𝓝 (1 : G), ∀ γ : paths G, (∀ t, γ.1 t ∈ V) → γ ∈ S := by
  let F : Filter (paths G) := ⨅ V ∈ 𝓝 (1 : G), Filter.principal {γ | ∀ t, γ.1 t ∈ V}
  have hF : F.HasBasis (fun V => V ∈ 𝓝 (1 : G)) fun V => {γ : paths G | ∀ t, γ.1 t ∈ V} :=
    Filter.hasBasis_biInf_principal' (fun V hV W hW => ⟨V ∩ W, Filter.inter_mem hV hW, fun γ h t => (h t).1, fun γ h t => (h t).2⟩)
      ⟨univ, Filter.univ_mem⟩
  have h : Filter.Tendsto id F (𝓝 1) := by
    rw [tendsto_subtype_rng, ContinuousMap.tendsto_nhds_compactOpen]
    intro K _ U hU hK
    rcases K.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · exact Filter.Eventually.of_forall fun _ => mapsTo_empty _ _
    · exact Filter.mem_of_superset (hF.mem_of_mem (hU.mem_nhds (hK ht))) fun γ h s _ => h s
  exact hF.mem_iff.1 (h hS)

theorem isOpenMap_last [LocallyPathConnectedSpace G] : IsOpenMap (last : paths G → G) := by
  refine IsTopologicalGroup.isOpenMap_iff_nhds_one.2 fun S hS => ?_
  obtain ⟨V, hV, h⟩ := exists_small (Filter.mem_map.1 hS)
  refine Filter.mem_of_superset (pathComponentIn_mem_nhds hV) fun x hx => ?_
  obtain ⟨γ, hγ⟩ : JoinedIn V 1 x := hx
  have := h ⟨γ.toContinuousMap, γ.source⟩ hγ
  have h2 : γ 1 ∈ S := this
  rwa [γ.target] at h2

theorem isOpenMap_proj [LocallyPathConnectedSpace G] : IsOpenMap (proj G) := fun S hS => by
  have h := isOpenMap_last _ (hS.preimage (continuous_quot_mk : Continuous ((↑) : paths G → UnivCover G)))
  convert! h using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    induction y using QuotientGroup.induction_on with
    | H γ => exact ⟨γ, hy, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ, rfl⟩

theorem surjective_proj [PathConnectedSpace G] : Surjective (proj G) := fun x =>
  let γ := PathConnectedSpace.somePath (1 : G) x
  ⟨((⟨γ.toContinuousMap, γ.source⟩ : paths G) : UnivCover G), γ.target⟩

omit [IsTopologicalGroup G] in
theorem contracts_of_homotopic {γ : Path (1 : G) 1} (h : γ.Homotopic (Path.refl 1)) : ∃ H, Contracts γ.toContinuousMap H := by
  obtain ⟨H⟩ := h
  exact ⟨H.toContinuousMap, ⟨fun t => H.apply_zero t, fun t => H.apply_one t, fun s => H.source s, fun s => H.target s⟩⟩

theorem isDiscrete_ker (h : LoopNull G) : IsDiscrete ((proj G).ker : Set (UnivCover G)) := by
  obtain ⟨U, hU, h⟩ := h
  have : DiscreteTopology (proj G).ker := by
    refine discreteTopology_of_isOpen_singleton_one ?_
    let S : Set (paths G) := {γ | MapsTo γ.1 univ (interior U)}
    have hS : IsOpen S := (ContinuousMap.isOpen_setOf_mapsTo isCompact_univ isOpen_interior).preimage continuous_subtype_val
    refine ⟨((↑) : paths G → UnivCover G) '' S, QuotientGroup.isOpenMap_coe _ hS, ?_⟩
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      refine Subtype.ext ((QuotientGroup.eq_one_iff γ).2 ?_)
      exact contracts_of_homotopic (h ⟨γ.1, γ.2, hx⟩ fun t => interior_subset (hγ (mem_univ t)))
    · rintro hx
      have h1 : x = 1 := congrArg Subtype.val hx
      exact ⟨1, fun t _ => mem_interior_iff_mem_nhds.2 hU, h1.symm⟩
  exact ⟨this⟩

section Main
variable [ConnectedSpace G] [LocallyPathConnectedSpace G]

theorem isQuotientCoveringMap (h : LoopNull G) : IsQuotientCoveringMap (proj G) (proj G).ker := by
  haveI : PathConnectedSpace G := .of_locallyPathConnectedSpace
  exact (isOpenMap_proj.isQuotientMap continuous_proj surjective_proj).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (isDiscrete_ker h)

theorem isCoveringMap (h : LoopNull G) : IsCoveringMap (proj G) := (isQuotientCoveringMap h).isCoveringMap

/-- **The universal covering group is simply connected.** -/
theorem simplyConnectedSpace (h : LoopNull G) : SimplyConnectedSpace (UnivCover G) := by
  have cov := isCoveringMap h
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x Γ => ?_⟩
  let γ : paths G := ⟨⟨fun s => proj G (Γ s) * (proj G x)⁻¹, (continuous_proj.comp Γ.continuous).mul continuous_const⟩, by
    change proj G (Γ 0) * (proj G x)⁻¹ = 1
    rw [Γ.source, mul_inv_cancel]⟩
  have h1 : (fun s => Γ s * x⁻¹) = lift γ := by
    refine cov.eq_of_comp_eq (Γ.continuous.mul continuous_const) (lift γ).continuous (funext fun s => ?_) 0 ?_
    · change proj G (Γ s * x⁻¹) = proj G (lift γ s)
      rw [proj_lift, map_mul, map_inv]; rfl
    · rw [lift_zero, Γ.source, mul_inv_cancel]
  have h2 : (γ : UnivCover G) = 1 := by
    rw [← lift_one, ← congrFun h1 1, Γ.target, mul_inv_cancel]
  obtain ⟨H, hH⟩ := (QuotientGroup.eq_one_iff γ).1 h2
  have h3 : (Γ.map cov.continuous).Homotopic ((Path.refl x).map cov.continuous) := by
    refine ⟨⟨⟨H * .const _ (proj G x), fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
    · change H (0, t) * proj G x = proj G (Γ t)
      rw [hH.zero]; exact inv_mul_cancel_right _ _
    · change H (1, t) * proj G x = proj G x
      rw [hH.one, one_mul]
    · change H (s, t) * proj G x = proj G (Γ t)
      rcases ht with rfl | rfl
      · rw [hH.left, one_mul, Γ.source]
      · rw [hH.right, one_mul, Γ.target]
  exact Path.Homotopic.Quotient.exact (cov.injective_path_homotopic_map x x (Path.Homotopic.Quotient.eq.2 h3))

omit [ConnectedSpace G] [LocallyPathConnectedSpace G] in
/-- A discrete normal subgroup of a connected group is central. -/
theorem ker_le_center (h : LoopNull G) : (proj G).ker ≤ Subgroup.center (UnivCover G) := fun k hk => by
  haveI := (isDiscrete_ker h).to_subtype
  refine Subgroup.mem_center_iff.2 fun x => ?_
  let f : UnivCover G → (proj G).ker := fun y => ⟨y * k * y⁻¹, (proj G).normal_ker.conj_mem k hk y⟩
  have hf : Continuous f := ((continuous_id.mul continuous_const).mul continuous_inv).subtype_mk _
  have h1 : x * k * x⁻¹ = 1 * k * 1⁻¹ := congrArg Subtype.val (PreconnectedSpace.constant inferInstance hf (x := x) (y := 1))
  rw [one_mul, inv_one, mul_one] at h1
  exact mul_inv_eq_iff_eq_mul.1 h1

/-- **The kernel is the fundamental group.** -/
def fundamentalGroupEquiv (h : LoopNull G) : FundamentalGroup G 1 ≃* (proj G).ker :=
  haveI := simplyConnectedSpace h
  ((isQuotientCoveringMap h).fundamentalGroupEquiv ⟨1, map_one (proj G)⟩).trans (MulEquiv.inv' _).symm

/-! ## Finite fundamental group -/

omit [ConnectedSpace G] [LocallyPathConnectedSpace G] in
theorem t2Space (cov : IsCoveringMap (proj G)) [T2Space G] : T2Space (UnivCover G) := ⟨fun x y hxy => by
  by_cases h : proj G x = proj G y
  · exact cov.isSeparatedMap x y h hxy
  · obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation h
    exact ⟨_, _, hU.preimage continuous_proj, hV.preimage continuous_proj, hx, hy, hUV.preimage _⟩⟩

theorem finite_ker (h : LoopNull G) [Finite (FundamentalGroup G 1)] : Finite (proj G).ker :=
  Finite.of_equiv _ (fundamentalGroupEquiv h).toEquiv

/-- **A finite cover of a compact group is compact.** -/
theorem compactSpace (h : LoopNull G) [CompactSpace G] [Finite (FundamentalGroup G 1)] : CompactSpace (UnivCover G) := by
  haveI := finite_ker h
  haveI : PathConnectedSpace G := .of_locallyPathConnectedSpace
  have hK : IsCompact ((proj G).ker : Set (UnivCover G)) := (Set.toFinite _).isCompact
  have hc : IsClosedMap (proj G) := fun S hS => by
    have h1 := QuotientGroup.isClosedMap_coe hK S hS
    have h2 : IsQuotientMap (proj G) := isOpenMap_proj.isQuotientMap continuous_proj surjective_proj
    refine h2.isClosed_preimage.1 ?_
    convert! h1.preimage continuous_quot_mk using 1
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y, hy, QuotientGroup.eq.2 (by rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel])⟩
    · rintro ⟨y, hy, hxy⟩
      have h3 := QuotientGroup.eq.1 hxy
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h3
      exact ⟨y, hy, h3⟩
  have hp : IsProperMap (proj G) := isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_proj, hc, fun y => by
    obtain ⟨x, rfl⟩ := surjective_proj y
    refine Set.Finite.isCompact (((Set.toFinite ((proj G).ker : Set (UnivCover G))).image (x * ·)).subset fun z hz => ?_)
    refine ⟨x⁻¹ * z, ?_, mul_inv_cancel_left _ _⟩
    change proj G (x⁻¹ * z) = 1
    rw [map_mul, map_inv, show proj G z = proj G x from hz, inv_mul_cancel]⟩
  exact ⟨by simpa using hp.isCompact_preimage isCompact_univ⟩

end Main
end UnivCover

/-- **Every connected, locally path connected topological group with `LoopNull` has a universal covering group.** -/
theorem exists_univCover (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G]
    [LocallyPathConnectedSpace G] (h : LoopNull G) :
    ∃ (E : Type u) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (p : E →* G),
      SimplyConnectedSpace E ∧ IsCoveringMap p ∧ Surjective p ∧ IsDiscrete (p.ker : Set E) ∧ p.ker ≤ Subgroup.center E ∧
        Nonempty (FundamentalGroup G 1 ≃* p.ker) :=
  haveI : PathConnectedSpace G := .of_locallyPathConnectedSpace
  ⟨UnivCover G, inferInstance, inferInstance, inferInstance, UnivCover.proj G, UnivCover.simplyConnectedSpace h,
    UnivCover.isCoveringMap h, UnivCover.surjective_proj, UnivCover.isDiscrete_ker h, UnivCover.ker_le_center h,
    ⟨UnivCover.fundamentalGroupEquiv h⟩⟩

/-- **With finite fundamental group and compact Hausdorff base, the universal covering group is compact Hausdorff**, and the
kernel is a finite central subgroup. -/
theorem exists_compact_univCover (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G]
    [LocallyPathConnectedSpace G] [CompactSpace G] [T2Space G] (h : LoopNull G) [Finite (FundamentalGroup G 1)] :
    ∃ (E : Type u) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (p : E →* G),
      CompactSpace E ∧ T2Space E ∧ SimplyConnectedSpace E ∧ IsCoveringMap p ∧ Surjective p ∧ Finite p.ker ∧
        p.ker ≤ Subgroup.center E ∧ Nonempty (FundamentalGroup G 1 ≃* p.ker) :=
  haveI : PathConnectedSpace G := .of_locallyPathConnectedSpace
  ⟨UnivCover G, inferInstance, inferInstance, inferInstance, UnivCover.proj G, UnivCover.compactSpace h,
    UnivCover.t2Space (UnivCover.isCoveringMap h), UnivCover.simplyConnectedSpace h,
    UnivCover.isCoveringMap h, UnivCover.surjective_proj, UnivCover.finite_ker h, UnivCover.ker_le_center h,
    ⟨UnivCover.fundamentalGroupEquiv h⟩⟩

end YangMills

#print axioms YangMills.exists_univCover
#print axioms YangMills.exists_compact_univCover
