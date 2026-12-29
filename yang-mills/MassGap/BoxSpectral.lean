import MassGap.BoxBasic
import YangMillsMassGap.R5_Wilson

/-! Permutation symmetry and the transfer-matrix representation of `partitionFunction`.

The analysis is in `YangMillsMassGap.R5_Wilson` (`Zq_perm`, `eigen_family`), from
https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean (MIT) at
`2c29c7469713470518ebfd6d9ca7e7a70f1272b7`, directory `bridge/Corridor`. This file proves that
our `partitionFunction` is their `ZqG` for the same group, action and side lengths, for
boxes with unequal sides. `toUGroup`, `imageEquiv` and the shape of the energy comparison are
adapted from `PublicBridge.lean` there (MIT, Copyright (c) 2026 José Cláudio da Silva Junior),
which treats cubic boxes. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open MeasureTheory MeasureTheory.Measure
open YangMillsMassGap.G5A YangMillsMassGap.G5B

namespace BoxBridge
variable (g : GaugeGroup)

/-- The gauge group as a closed, star-closed submonoid of `U(n+1)`. -/
def toUGroup : UGroup (g.n + 1) where
  carrier := g.image.toSubmonoid.map (Matrix.unitaryGroup (Fin (g.n + 1)) ℂ).subtype
  le_unitary := by
    rintro _ ⟨u, -, rfl⟩
    exact u.2
  star_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u⁻¹, g.image.inv_mem hu, rfl⟩
  isClosed' := by
    have hU : IsClosed ((Matrix.unitaryGroup (Fin (g.n + 1)) ℂ :
        Set (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ))) := isClosed_unitary
    rw [Submonoid.coe_map]
    exact hU.isClosedEmbedding_subtypeVal.isClosedMap _ g.imageClosed

def imageEquiv : g.image ≃* (toUGroup g).carrier where
  toFun u := ⟨((u : UnitaryRepresentation g.n) :
      Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ), ⟨u.1, u.2, rfl⟩⟩
  invFun A := ⟨⟨A.1, (toUGroup g).le_unitary A.2⟩, by
    obtain ⟨u, hu, h⟩ := A.2
    have : u = ⟨A.1, (toUGroup g).le_unitary A.2⟩ := Subtype.ext h
    exact this ▸ hu⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem continuous_imageEquiv : Continuous (imageEquiv g) :=
  ((continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

theorem continuous_imageEquiv_symm : Continuous (imageEquiv g).symm :=
  ((continuous_subtype_val).subtype_mk _).subtype_mk _

def imageMEquiv : g.image ≃ᵐ (toUGroup g).carrier :=
  (Homeomorph.mk (imageEquiv g).toEquiv (continuous_imageEquiv g)
    (continuous_imageEquiv_symm g)).toMeasurableEquiv

/-- Uniqueness of the Haar probability measure identifies the two priors on one link. -/
theorem measurePreserving_imageMEquiv (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] : MeasurePreserving (imageMEquiv g) haar (haarG (toUGroup g)) := by
  refine ⟨(imageMEquiv g).measurable, ?_⟩
  change haar.map (imageEquiv g) = _
  haveI : IsHaarMeasure (haar.map (imageEquiv g)) :=
    (imageEquiv g).isHaarMeasure_map haar (continuous_imageEquiv g)
      (continuous_imageEquiv_symm g)
  haveI : IsProbabilityMeasure (haar.map (imageEquiv g)) :=
    Measure.isProbabilityMeasure_map (continuous_imageEquiv g).measurable.aemeasurable
  exact eq_haarSU2 (G := toUGroup g) _

variable (L : Axis → ℕ+)

/-- The rectangular torus with our sides; the same type as `BoxSite L`. -/
abbrev Torus := YangMillsMassGap.R5.QTorus (fun i => (L i).val)

def configE : BoxConfiguration g L ≃ᵐ GaugeConfig (toUGroup g) (Torus L) :=
  MeasurableEquiv.arrowCongr' (linkEquiv (Torus L)).symm (imageMEquiv g)

theorem configE_apply (U : BoxConfiguration g L) (x : Torus L) (i : Axis) :
    configE g L U ⟨x, i⟩ = imageEquiv g (U (x, i)) := rfl

theorem measurePreserving_configE (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] :
    MeasurePreserving (configE g L) (Measure.pi fun _ : BoxSite L × Axis => haar)
      (haarConfigG (toUGroup g) (Site := Torus L)) :=
  measurePreserving_arrowCongr' (fun _ => haar) (fun _ => haarG (toUGroup g)) _ _
    (fun _ => measurePreserving_imageMEquiv g haar)

theorem shift_eq (x : Torus L) (i : Axis) :
    Lattice4D.shift x i = x + Pi.single i 1 := by
  rw [YangMillsMassGap.R5.shift_qtorus]
  funext j
  by_cases h : j = i
  · subst h; simp [YangMillsMassGap.R5.qshift]
  · simp [YangMillsMassGap.R5.qshift, h]

/-- Same plaquettes, orientation, inverse convention and normalization `1/(n+1)`. -/
theorem boxEnergy_eq (U : BoxConfiguration g L) :
    boxEnergy U = ∑ p : Plaquette (Torus L), plaqTerm (configE g L U) p := by
  rw [← (plaqEquiv (Torus L)).symm.sum_comp]
  unfold boxEnergy
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := q
  have hhol : plaquetteHolonomy (configE g L U)
      ((plaqEquiv (Torus L)).symm (x, ⟨(i, j), hij⟩)) =
        imageEquiv g (boxPlaquette U x i j) := by
    simp only [plaquetteHolonomy, plaqEquiv, Equiv.coe_fn_symm_mk, configE_apply, shift_eq,
      boxPlaquette, map_mul, map_inv, mul_assoc]
  unfold plaqTerm
  rw [hhol]
  rfl

/-- **Bridge**: `partitionFunction` is `ZqG` of the transported group, axis by axis. -/
theorem partitionFunction_eq_ZqG (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] (β : ℝ) :
    partitionFunction g haar β L =
      YangMillsMassGap.R5.ZqG (toUGroup g) β (fun i => (L i).val) := by
  haveI : ∀ i : Fin 4, NeZero ((fun i : Fin 4 => (L i).val) i) := fun i => ⟨(L i).ne_zero⟩
  rw [YangMillsMassGap.R5.Zq_eq (G := toUGroup g), partitionG,
    ← (measurePreserving_configE g L haar).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show Real.exp (-β * boxEnergy U) = boltz β (configE g L U)
  rw [boltz, wilsonAction, boxEnergy_eq, neg_mul]

end BoxBridge

variable (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
  [haar.IsHaarMeasure]

/-- Permuting the four sides does not change the partition function (any real `β`). -/
theorem partitionFunction_perm (β : ℝ) (L : Axis → ℕ+) (π : Equiv.Perm Axis) :
    partitionFunction g haar β (L ∘ π) = partitionFunction g haar β L := by
  rw [BoxBridge.partitionFunction_eq_ZqG, BoxBridge.partitionFunction_eq_ZqG]
  exact YangMillsMassGap.R5.Zq_perm β (fun i => (L i).val) π

/-- **Transfer-matrix representation.** If the transverse sides of `L` are at least `2`, there
is a countable family of positive eigenvalues with a largest member, depending only on
`g, haar, β` and the transverse sides, such that `Z = ∑ᵢ μᵢᵗ` for every time side `t ≥ 2`.
The time side of `L` itself is overwritten. Zero eigenvalues are dropped. -/
theorem partitionFunction_eigen_family {β : ℝ} (hβ : 0 ≤ β) (L : Axis → ℕ+)
    (hL : ∀ i, i ≠ timeAxis → 2 ≤ (L i).val) :
    ∃ (ι : Type) (_ : Countable ι) (μ : ι → ℝ) (i₀ : ι),
      (∀ i, 0 < μ i) ∧ (∀ i, μ i ≤ μ i₀) ∧
      ∀ t : ℕ+, 2 ≤ t.val →
        HasSum (fun i => μ i ^ t.val)
          (partitionFunction g haar β (Function.update L timeAxis t)) := by
  obtain ⟨ι, μ, j, h0, hmax, hpos, hs⟩ :=
    YangMillsMassGap.R5.eigen_family (G := BoxBridge.toUGroup g) hβ
      (hL 1 (by decide)) (hL 2 (by decide)) (hL 0 (by decide))
  have hsupp : ∀ t : ℕ, 2 ≤ t →
      Function.support (fun i => μ i ^ t) = Function.support μ := fun t ht => by
    ext i; simp [show t ≠ 0 by omega]
  refine ⟨Function.support μ, ?_, fun i => μ i, ⟨j, hpos.ne'⟩,
    fun i => lt_of_le_of_ne (h0 i) (Ne.symm i.2), fun i => hmax i, fun t ht => ?_⟩
  · have := (hs 2 le_rfl).summable.countable_support
    rw [hsupp 2 le_rfl] at this
    exact this.to_subtype
  · have hZ : partitionFunction g haar β (Function.update L timeAxis t) =
        YangMillsMassGap.R5.ZqG (BoxBridge.toUGroup g) β
          ![t.val, (L 1).val, (L 2).val, (L 0).val] := by
      rw [BoxBridge.partitionFunction_eq_ZqG,
        ← YangMillsMassGap.R5.Zq_perm β _ (Equiv.swap 0 3)]
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [hZ]
    exact (hasSum_subtype_iff_of_support_subset (hsupp t.val ht).subset).2 (hs t.val ht)

/-- The same statement for the boxes used by `BoxTest`. -/
theorem partitionFunction_slab_eigen_family {β : ℝ} (hβ : 0 ≤ β) (w : ℕ+) (hw : 2 ≤ w.val) :
    ∃ (ι : Type) (_ : Countable ι) (μ : ι → ℝ) (i₀ : ι),
      (∀ i, 0 < μ i) ∧ (∀ i, μ i ≤ μ i₀) ∧
      ∀ t : ℕ+, 2 ≤ t.val →
        HasSum (fun i => μ i ^ t.val) (partitionFunction g haar β (slab t w)) := by
  obtain ⟨ι, hc, μ, i₀, h0, hmax, hs⟩ :=
    partitionFunction_eigen_family g haar hβ (fun _ => w) (fun _ _ => hw)
  refine ⟨ι, hc, μ, i₀, h0, hmax, fun t ht => ?_⟩
  have h : slab t w = Function.update (fun _ => w) timeAxis t := by
    funext i
    simp [slab, Function.update_apply]
  rw [h]
  exact hs t ht

end YangMills

#print axioms YangMills.BoxBridge.partitionFunction_eq_ZqG
#print axioms YangMills.partitionFunction_perm
#print axioms YangMills.partitionFunction_eigen_family
#print axioms YangMills.partitionFunction_slab_eigen_family
