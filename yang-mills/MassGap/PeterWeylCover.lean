import MassGap.PeterWeylMatrix
import MassGap.FluxCoverSmooth

/-! # A `TextbookCover` from a topological cover

`textbookCover_of_cover`: let `H` be a compact Hausdorff group with a continuous surjective homomorphism `π` to `g` with finite kernel.
If maps from spheres of dimension at most 2 to `H` extend to balls, and a torus in `H` contains the kernel, then `g` has a `TextbookCover`.
Here `H` is only a topological group. That it is a group of unitary matrices with a Lie algebra, and that the kernel is central, is proved.

The hypotheses `sphere` and `torus` are not proved here. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.PeterWeyl
open Function Set Topology
open YangMills.FluxCover (SphereExt)

local notation "E" => EuclideanSpace ℝ (Fin (0 + 1))

/-- The case `n = 0` of `SphereExt`: two points are joined by the image of an interval. -/
theorem preconnected_of_sphereExt {H : Type} [TopologicalSpace H] (hs : SphereExt H) : PreconnectedSpace H := by
  refine ⟨isPreconnected_of_forall_pair fun a _ b _ => ?_⟩
  have hE : ∀ x : E, ‖x‖ = |x 0| := fun x => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  have hc : Continuous fun x : Metric.sphere (0 : E) 1 => x.1 0 := by fun_prop
  have hcl : IsClopen {x : Metric.sphere (0 : E) 1 | 0 < x.1 0} := by
    refine ⟨?_, isOpen_lt continuous_const hc⟩
    have : {x : Metric.sphere (0 : E) 1 | 0 < x.1 0} = {x | 0 ≤ x.1 0} := by
      ext x
      have h1 : |x.1 0| = 1 := by rw [← hE]; exact mem_sphere_zero_iff_norm.1 x.2
      refine ⟨fun h => le_of_lt (show 0 < x.1 0 from h), fun h => show 0 < x.1 0 from lt_of_le_of_ne h fun h0 => ?_⟩
      rw [← h0, abs_zero] at h1; exact zero_ne_one h1
    rw [this]; exact isClosed_le continuous_const hc
  classical
  let f : C(Metric.sphere (0 : E) 1, H) := ⟨fun x => if 0 < x.1 0 then a else b,
    continuous_const.if (fun x hx => by rw [hcl.frontier_eq] at hx; exact hx.elim) continuous_const⟩
  obtain ⟨F, hF⟩ := hs 0 (by norm_num) f
  haveI : PreconnectedSpace (Metric.closedBall (0 : E) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : E) 1).isPreconnected
  let p : ℝ → E := fun r => EuclideanSpace.single 0 r
  have hp : ∀ r : ℝ, |r| = 1 → p r ∈ Metric.sphere (0 : E) 1 := fun r hr => by
    rw [mem_sphere_zero_iff_norm, hE]; simpa [p] using hr
  refine ⟨range F, subset_univ _, ⟨_, (hF ⟨p 1, hp 1 (by simp)⟩).trans ?_⟩, ⟨_, (hF ⟨p (-1), hp (-1) (by simp)⟩).trans ?_⟩,
    isPreconnected_range F.continuous⟩
  · exact if_pos (by simp [p])
  · exact if_neg (by simp [p])

/-- A finite normal subgroup of a connected group is central. -/
theorem central_of_finite {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T1Space H] [PreconnectedSpace H]
    (N : Subgroup H) [N.Normal] (hN : (N : Set H).Finite) {z : H} (hz : z ∈ N) (u : H) : z * u = u * z := by
  have h := isPreconnected_univ.constant_of_mapsTo hN.isDiscrete (f := fun u : H => u * z * u⁻¹) (by fun_prop)
    (fun u _ => (inferInstance : N.Normal).conj_mem z hz u) (mem_univ u) (mem_univ 1)
  simp only [one_mul, inv_one, mul_one] at h
  exact (mul_inv_eq_iff_eq_mul.1 h).symm

theorem sphereExt_congr {H K : Type} [TopologicalSpace H] [TopologicalSpace K] (e : H ≃ₜ K) (h : SphereExt H) : SphereExt K := by
  intro n hn f
  obtain ⟨F, hF⟩ := h n hn ((e.symm : C(K, H)).comp f)
  exact ⟨(e : C(H, K)).comp F, fun x => (congrArg e (hF x)).trans (e.apply_symm_apply _)⟩

/-- **A `TextbookCover` from a topological cover.** `sphere` and `torus` are hypotheses. The matrix form of `H`, its Lie algebra and the
centrality of the kernel are proved. -/
theorem textbookCover_of_cover {g : GaugeGroup} (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] (π : H →* g.image) (continuous : Continuous π) (surj : Surjective π) (finite_ker : (π.ker : Set H).Finite)
    (sphere : SphereExt H)
    (torus : ∃ (r : ℕ) (T : (Fin r → ℝ) → H), Continuous T ∧ (∀ s t, T (s + t) = T s * T t) ∧ ∀ z ∈ π.ker, ∃ t, T t = z) :
    Nonempty (TextbookCover g) := by
  obtain ⟨K, e, ϖ, h1, h2, h3⟩ := exists_gaugeGroup π continuous surj finite_ker
  obtain ⟨r, T, hT, hadd, hmem⟩ := torus
  haveI := preconnected_of_sphereExt sphere
  haveI : Finite π.ker := finite_ker.to_subtype
  have hcen : ∀ z ∈ π.ker, ∀ u, z * u = u * z := fun z hz u => central_of_finite π.ker finite_ker hz u
  letI : CommGroup π.ker := { (inferInstance : Group π.ker) with mul_comm := fun a b => Subtype.ext (hcen a a.2 b) }
  exact ⟨{
    H := K
    π := ϖ
    continuous := h1
    surj := h2
    Z := Additive π.ker
    fintype := Fintype.ofFinite _
    ι := fun z => e (z.toMul : H)
    ι_add := fun z w => map_mul e (z.toMul : H) (w.toMul : H)
    ι_inj := fun z w h => Additive.toMul.injective (Subtype.ext (e.injective h))
    central := fun z u => by
      obtain ⟨v, rfl⟩ := e.surjective u
      rw [← map_mul, ← map_mul, hcen _ z.toMul.2]
    kernel := fun u => by
      obtain ⟨v, rfl⟩ := e.surjective u
      rw [h3]
      exact ⟨fun h => ⟨Additive.ofMul ⟨v, h⟩, rfl⟩, fun ⟨z, hz⟩ => by rw [← e.injective hz]; exact z.toMul.2⟩
    rank := r
    torus := fun t => e (T t)
    torus_add := fun s t => by rw [hadd, map_mul]
    torus_continuous := e.continuous.comp hT
    torus_mem := fun z => (hmem _ z.toMul.2).imp fun t ht => congrArg e ht
    sphere := sphereExt_congr e.toHomeomorph sphere }⟩

end YangMills.PeterWeyl

#print axioms YangMills.PeterWeyl.textbookCover_of_cover
