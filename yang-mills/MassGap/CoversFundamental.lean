import MassGap.CoversWeyl
import MassGap.UnivCoverGauge
import MassGap.PeterWeylMatrix

/-! # The fundamental group of a compact connected simple matrix group is finite

`finite_fundamentalGroup`: Weyl's theorem for `g.image`, with the fundamental group of Mathlib at the base point `1`.
`exists_simplyConnected_cover`: so `g` has a finite central cover by a simply connected gauge group. Both hold for every
connected `g` with simple Lie algebra. No classification is used, and nothing else is assumed. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Covers
open Function Set

/-- **Weyl's theorem.** The fundamental group of a connected matrix group with simple Lie algebra is finite. -/
theorem finite_fundamentalGroup {g : GaugeGroup} (hg : g.IsSimple) (hc : g.IsConnected) : Finite (FundamentalGroup g.image 1) := by
  haveI : ConnectedSpace g.image := hc
  obtain ⟨E, _, _, _, p, hE, hp, hs, -, -, ⟨e⟩⟩ := exists_univCover_image g
  haveI := finite_ker_of_isSimple hg hp hs
  exact Finite.of_equiv _ e.symm.toEquiv

/-- **The simply connected cover.** For every connected `g` with simple Lie algebra there are a gauge group `K` with simply connected
`K.image` and a continuous surjective homomorphism `K.image → g.image` with finite central kernel. The kernel is the fundamental group. -/
theorem exists_simplyConnected_cover {g : GaugeGroup} (hg : g.IsSimple) (hc : g.IsConnected) :
    ∃ (K : GaugeGroup) (π : K.image →* g.image), SimplyConnectedSpace K.image ∧ Continuous π ∧ Surjective π ∧ Finite π.ker ∧
      π.ker ≤ Subgroup.center K.image ∧ Nonempty (FundamentalGroup g.image 1 ≃* π.ker) := by
  haveI : ConnectedSpace g.image := hc
  haveI := finite_fundamentalGroup hg hc
  obtain ⟨E, _, _, _, p, _, _, hE, hp, hs, hfin, hcen, ⟨i⟩⟩ := exists_compact_univCover_image g
  obtain ⟨K, e, π, h1, h2, h3⟩ := PeterWeyl.exists_gaugeGroup p hp.continuous hs (Set.toFinite _)
  have hmem : ∀ x, x ∈ p.ker ↔ e x ∈ π.ker := fun x => by rw [MonoidHom.mem_ker, MonoidHom.mem_ker, h3]
  let k : p.ker ≃* π.ker :=
    { toFun := fun x => ⟨e x, (hmem x).1 x.2⟩
      invFun := fun y => ⟨e.symm y, (hmem _).2 (by rw [e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun x y => Subtype.ext (map_mul e _ _) }
  refine ⟨K, π, e.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace, h1, h2, Finite.of_equiv _ k.toEquiv, fun y hy => ?_, ⟨i.trans k⟩⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  refine Subgroup.mem_center_iff.2 fun z => ?_
  obtain ⟨w, rfl⟩ := e.surjective z
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 (hcen ((hmem x).2 hy)) w]

end YangMills.Covers

#print axioms YangMills.Covers.finite_fundamentalGroup
#print axioms YangMills.Covers.exists_simplyConnected_cover
