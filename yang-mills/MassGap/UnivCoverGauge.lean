import MassGap.UnivCover
import MassGap.FluxCoverLocal

/-! # The universal covering group of a matrix group

A closed matrix group is the exponential of its Lie algebra near `1` (`IsGroup.exp_near`). So a neighbourhood of `1` contracts to `1`
along `s ↦ exp (s • log u)`. This gives the two local hypotheses of `exists_univCover` for `g.image`. The hypotheses that remain are
that `g.image` is connected and, for a compact cover, that its fundamental group is finite. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open Function Set Topology NormedSpace
open scoped unitInterval NNReal

namespace UnivCover

section Contraction
variable {G : Type} [Group G] [TopologicalSpace G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) {H : I × U → G}
  (hH : Continuous H) (h0 : ∀ u, H (0, u) = 1) (h1 : ∀ u, H (1, u) = u) (h2 : ∀ s, H (s, ⟨1, mem_of_mem_nhds hU⟩) = 1)
include hH h0 h1 h2

/-- If a neighbourhood of `1` contracts to `1` in `G`, small loops at `1` are null-homotopic. -/
theorem loopNull_of_contraction : LoopNull G := by
  refine ⟨U, hU, fun γ hγ => ⟨⟨⟨⟨fun x => H (unitInterval.symm x.1, ⟨γ x.2, hγ x.2⟩), ?_⟩, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩⟩
  · exact hH.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk ((γ.continuous.comp continuous_snd).subtype_mk _))
  · change H (unitInterval.symm 0, _) = γ t
    rw [unitInterval.symm_zero, h1]
  · change H (unitInterval.symm 1, _) = 1
    rw [unitInterval.symm_one, h0]
  · have h3 : γ t = 1 := by rcases ht with rfl | rfl <;> simp
    change H (unitInterval.symm s, ⟨γ t, hγ t⟩) = γ t
    rw [show (⟨γ t, hγ t⟩ : U) = ⟨1, mem_of_mem_nhds hU⟩ from Subtype.ext h3, h2, h3]

/-- If a neighbourhood of `1` contracts to `1` in `G`, then `G` is locally path connected. -/
theorem locallyPathConnected_of_contraction [IsTopologicalGroup G] : LocallyPathConnectedSpace G := by
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.2 fun x V hV hx => ?_
  have h3 : ∀ᶠ u in 𝓝 (⟨1, mem_of_mem_nhds hU⟩ : U), ∀ s ∈ (univ : Set I), x * H (s, u) ∈ V := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : Continuous fun z : U × I => x * H (z.2, z.1) := continuous_const.mul (hH.comp continuous_swap)
    refine hc.continuousAt.eventually_mem (hV.mem_nhds ?_)
    change x * H (s, ⟨1, _⟩) ∈ V
    rwa [h2, mul_one]
  have h4 := Filter.image_mem_map (m := ((↑) : U → G)) h3
  rw [map_nhds_subtype_coe_eq_nhds (mem_of_mem_nhds hU) hU] at h4
  have h5 : Filter.Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    have h6 : Continuous fun y : G => x⁻¹ * y := continuous_const.mul continuous_id
    simpa using h6.tendsto x
  refine Filter.mem_of_superset (h5 h4) ?_
  rintro y ⟨u, hu, hy⟩
  refine ⟨⟨⟨fun s => x * H (s, u), continuous_const.mul (hH.comp (.prodMk_left u))⟩, ?_, ?_⟩, fun s => hu s (mem_univ s)⟩
  · change x * H (0, u) = x
    rw [h0, mul_one]
  · change x * H (1, u) = y
    rw [h1, hy, mul_inv_cancel_left]

end Contraction

open scoped Matrix.Norms.Frobenius in
/-- **A neighbourhood of `1` in a closed matrix group contracts to `1`.** -/
theorem exists_contraction (g : GaugeGroup) : ∃ (U : Set g.image) (hU : U ∈ 𝓝 1) (H : I × U → g.image), Continuous H ∧
    (∀ u, H (0, u) = 1) ∧ (∀ u, H (1, u) = u) ∧ ∀ s, H (s, ⟨1, mem_of_mem_nhds hU⟩) = 1 := by
  let v : g.image → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ := fun u => u.1.val
  have hv : Continuous v := continuous_subtype_val.comp continuous_subtype_val
  have hi : IsInducing v := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have h : FluxCover.IsGroup (range v) g.lieAlgebra :=
    { closed := by
        haveI := compactSpace_image g
        have h1 := (isCompact_range hv).isClosed
        exact h1
      mul := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩
      inv := by
        rintro _ ⟨a, rfl⟩
        exact ⟨_, ⟨a⁻¹, rfl⟩, congrArg v (inv_mul_cancel a)⟩
      lie := g.generates }
  obtain ⟨r, C, lg, hr, hlg, hlg1, hG⟩ := h.exp_near
  have hU : v ⁻¹' Metric.closedBall 1 r ∈ 𝓝 (1 : g.image) := hv.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr)
  have hm : ∀ x : I × (v ⁻¹' Metric.closedBall 1 r), exp ((x.1 : ℝ) • lg (v x.2.1)) ∈ range v := fun x =>
    (g.generates _).1 (hG _ ⟨x.2.1, rfl⟩ x.2.2).1 _
  choose H hH using hm
  have hinj : Injective v := fun a b hab => Subtype.ext (Subtype.ext hab)
  refine ⟨_, hU, H, hi.continuous_iff.2 ?_, fun u => hinj ?_, fun u => hinj ?_, fun s => hinj ?_⟩
  · have h1 : Continuous fun u : v ⁻¹' Metric.closedBall 1 r => lg (v u.1) :=
      hlg.continuousOn.comp_continuous (hv.comp continuous_subtype_val) fun u => u.2
    have h2 : v ∘ H = fun x => exp ((x.1 : ℝ) • lg (v x.2.1)) := funext hH
    rw [h2]
    haveI := FiniteDimensional.complete ℝ (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    letI : NormedAlgebra ℚ (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
    exact exp_continuous.comp ((continuous_subtype_val.comp continuous_fst).smul (h1.comp continuous_snd))
  · rw [hH]; change exp ((0 : ℝ) • _) = (1 : Matrix _ _ ℂ)
    rw [zero_smul, exp_zero]
  · rw [hH]; change exp ((1 : ℝ) • _) = v u.1
    rw [one_smul]; exact (hG _ ⟨u.1, rfl⟩ u.2).2
  · rw [hH]; change exp ((s : ℝ) • lg 1) = (1 : Matrix _ _ ℂ)
    rw [hlg1, smul_zero, exp_zero]

theorem loopNull_image (g : GaugeGroup) : LoopNull g.image := by
  obtain ⟨U, hU, H, hH, h0, h1, h2⟩ := exists_contraction g
  exact loopNull_of_contraction hU hH h0 h1 h2

instance locallyPathConnected_image (g : GaugeGroup) : LocallyPathConnectedSpace g.image := by
  obtain ⟨U, hU, H, hH, h0, h1, h2⟩ := exists_contraction g
  exact locallyPathConnected_of_contraction hU hH h0 h1 h2

end UnivCover

/-- **The universal covering group of a connected matrix group.** No finiteness is assumed. -/
theorem exists_univCover_image (g : GaugeGroup) [ConnectedSpace g.image] :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (p : E →* g.image),
      SimplyConnectedSpace E ∧ IsCoveringMap p ∧ Surjective p ∧ IsDiscrete (p.ker : Set E) ∧ p.ker ≤ Subgroup.center E ∧
        Nonempty (FundamentalGroup g.image 1 ≃* p.ker) :=
  exists_univCover g.image (UnivCover.loopNull_image g)

/-- **If the fundamental group is finite, the universal covering group is compact Hausdorff** with finite central kernel. -/
theorem exists_compact_univCover_image (g : GaugeGroup) [ConnectedSpace g.image] [Finite (FundamentalGroup g.image 1)] :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (p : E →* g.image),
      CompactSpace E ∧ T2Space E ∧ SimplyConnectedSpace E ∧ IsCoveringMap p ∧ Surjective p ∧ Finite p.ker ∧
        p.ker ≤ Subgroup.center E ∧ Nonempty (FundamentalGroup g.image 1 ≃* p.ker) :=
  haveI := compactSpace_image g
  exists_compact_univCover g.image (UnivCover.loopNull_image g)

end YangMills

#print axioms YangMills.exists_univCover_image
#print axioms YangMills.exists_compact_univCover_image
