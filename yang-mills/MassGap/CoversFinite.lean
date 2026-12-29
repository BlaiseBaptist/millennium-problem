import Mathlib

/-! # A covering group of a compact group has a finite kernel if it has no real characters

`finite_ker`: let `p : E → G` be a homomorphism of topological groups that is a covering map, with `E` connected and `G` compact. If
every continuous homomorphism `E → ℝ` is zero, then the kernel of `p` is finite. Nothing is assumed beyond the statement.

Proof. The kernel is central (`ker_central`) and finitely generated (`ker_fg`), so it is finite or has an element of infinite order.
In the second case there is a homomorphism `χ` from the kernel to `ℝ` that is not zero, because `ℝ` is divisible. A partition of unity on `G`
gives a continuous `f : E → ℝ` with `f (e * a) = f e + χ a` (`exists_equivariant`). The mean over `y ∈ G` of `f (x * y) - f y` is a
continuous homomorphism `E → ℝ` that extends `χ` (`exists_extension`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Covers
open Function Set Filter MeasureTheory
open scoped Topology Pointwise
open Topology (IsQuotientMap)

variable {E G : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {p : E →* G}

/-! ## The kernel -/

theorem ker_central [ConnectedSpace E] (hp : IsCoveringMap p) {a : E} (ha : p a = 1) (e : E) : e * a = a * e := by
  have h := hp.const_of_comp (g := fun x : E => x * a * x⁻¹) (by fun_prop) (fun x y => by simp [ha]) e 1
  simp only [one_mul, inv_one, mul_one] at h
  exact mul_inv_eq_iff_eq_mul.1 h

theorem ker_near (hp : IsCoveringMap p) : ∀ᶠ x in 𝓝 (1 : E), p x = 1 → x = 1 := by
  obtain ⟨U, hU, h1, hinj⟩ := hp.isLocalHomeomorph.isLocallyInjective 1
  filter_upwards [hU.mem_nhds h1] with x hx h
  exact hinj hx h1 (h.trans (map_one p).symm)

theorem ker_fg [ConnectedSpace E] [CompactSpace G] [T2Space G] (hp : IsCoveringMap p) (hs : Surjective p) : Group.FG p.ker := by
  classical
  -- a compact set `W` whose interior covers `G`
  have hloc : ∀ e : E, ∃ K : Set E, IsCompact K ∧ K ∈ 𝓝 e := fun e => by
    let φ := hp.isLocalHomeomorph.localInverseAt e
    have h1 : p e ∈ φ.source := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
    obtain ⟨C, hC, hCs, hCc⟩ := local_compact_nhds (φ.open_source.mem_nhds h1)
    refine ⟨φ '' C, hCc.image_of_continuousOn (φ.continuousOn.mono hCs), ?_⟩
    have := φ.image_mem_nhds h1 hC
    rwa [show φ (p e) = e from hp.isLocalHomeomorph.localInverseAt_apply_self] at this
  choose K hK hKn using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun e : E => p '' interior (K e)) (fun e => hp.isOpenMap _ isOpen_interior)
    fun g _ => by
      obtain ⟨e, rfl⟩ := hs g
      exact mem_iUnion.2 ⟨e, mem_image_of_mem p (mem_interior_iff_mem_nhds.2 (hKn e))⟩
  let W : Set E := ⋃ e ∈ insert 1 t, K e
  have hW : IsCompact W := (insert 1 t).isCompact_biUnion fun e _ => hK e
  have hW1 : W ∈ 𝓝 (1 : E) := mem_of_superset (hKn 1) (subset_biUnion_of_mem (u := K) (Finset.mem_coe.2 (Finset.mem_insert_self 1 t)))
  have hcov : ∀ x : E, ∃ a : p.ker, x * (a : E)⁻¹ ∈ interior W := fun x => by
    obtain ⟨e, he, y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ (p x)))
    refine ⟨⟨y⁻¹ * x, by rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]⟩, ?_⟩
    have : x * (y⁻¹ * x)⁻¹ = y := by group
    rw [this]
    exact interior_mono (subset_biUnion_of_mem (u := K) (Finset.mem_coe.2 (Finset.mem_insert_of_mem he))) hy
  -- finitely many translates cover `W * W`
  obtain ⟨s, hs'⟩ := (hW.mul hW).elim_finite_subcover (fun a : p.ker => {x : E | x * (a : E)⁻¹ ∈ interior W})
    (fun a => isOpen_interior.preimage (continuous_id.mul continuous_const)) fun x _ => mem_iUnion.2 (hcov x)
  have hfin : (W ∩ p ⁻¹' {1}).Finite := by
    have hd : DiscreteTopology (p ⁻¹' {(1 : G)}) := (hp 1).discreteTopology_fiber
    have hc : IsCompact (W ∩ p ⁻¹' {1}) := hW.inter_right (isClosed_singleton.preimage hp.continuous)
    exact hc.finite (IsDiscrete.mono ⟨hd⟩ inter_subset_right)
  let T : Finset E := s.image (fun a : p.ker => (a : E)) ∪ hfin.toFinset
  let A₀ : Subgroup E := Subgroup.closure (T : Set E)
  have hA₀ : A₀ ≤ p.ker := (Subgroup.closure_le _).2 fun x hx => by
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h; exact a.2
    · exact ((hfin.mem_toFinset).1 h).2
  -- `W * A₀` is stable under `W`, so it is everything
  let S : Set E := W * (A₀ : Set E)
  have hWS : ∀ w ∈ W, ∀ x ∈ S, w * x ∈ S := by
    rintro w hw _ ⟨v, hv, a, ha, rfl⟩
    obtain ⟨b, hb, hb'⟩ := mem_iUnion₂.1 (hs' (mul_mem_mul hw hv))
    refine ⟨w * v * (b : E)⁻¹, interior_subset hb', b * a, A₀.mul_mem (Subgroup.subset_closure ?_) ha, by simp [mul_assoc]⟩
    exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))
  have hopen : IsOpen S := isOpen_iff_mem_nhds.2 fun x hx => by
    have h1 : (fun y : E => y * x⁻¹) ⁻¹' W ∈ 𝓝 x := (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds (by simpa using hW1)
    filter_upwards [h1] with y hy
    have := hWS _ hy x hx
    rwa [inv_mul_cancel_right] at this
  have hclosed : IsClosed S := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun x hx => by
    have h1 : (fun y : E => x * y⁻¹) ⁻¹' W ∈ 𝓝 x := (continuous_const.mul continuous_inv).continuousAt.preimage_mem_nhds (by simpa using hW1)
    filter_upwards [h1] with y hy hyS
    have := hWS _ hy y hyS
    rw [inv_mul_cancel_right] at this
    exact hx this
  have hSu : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨1, 1, mem_of_mem_nhds hW1, 1, A₀.one_mem, one_mul 1⟩
  refine (Group.fg_iff_subgroup_fg _).2 ⟨T, le_antisymm hA₀ fun a ha => ?_⟩
  obtain ⟨w, hw, b, hb, hwb⟩ := (hSu ▸ mem_univ a : a ∈ S)
  have hwb' : w * b = a := hwb
  have hw' : p w = 1 := by
    have h1 : p a = 1 := ha
    rw [← hwb', map_mul, (hA₀ hb : p b = 1), mul_one] at h1; exact h1
  rw [← hwb']
  exact A₀.mul_mem (Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_union_right _ (hfin.mem_toFinset.2 ⟨hw, hw'⟩)))) hb

/-! ## An equivariant function -/

open Classical in
/-- A homomorphism from the kernel to `ℝ`, extended by zero. -/
def ext0 (χ : Additive p.ker →+ ℝ) (x : E) : ℝ := if h : x ∈ p.ker then χ (Additive.ofMul ⟨x, h⟩) else 0

theorem ext0_mul (χ : Additive p.ker →+ ℝ) {x y : E} (hx : x ∈ p.ker) (hy : y ∈ p.ker) : ext0 χ (x * y) = ext0 χ x + ext0 χ y := by
  rw [ext0, ext0, ext0, dif_pos hx, dif_pos hy, dif_pos (p.ker.mul_mem hx hy), ← map_add]; rfl

theorem exists_equivariant [CompactSpace G] [T2Space G] (hp : IsCoveringMap p) (hs : Surjective p) (χ : Additive p.ker →+ ℝ) :
    ∃ f : E → ℝ, Continuous f ∧ ∀ x, ∀ a ∈ p.ker, f (x * a) = f x + ext0 χ a := by
  let φ := fun e : E => hp.isLocalHomeomorph.localInverseAt e
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun e : E => (φ e).source) (fun e => (φ e).open_source) fun g _ => by
    obtain ⟨e, rfl⟩ := hs g
    exact mem_iUnion.2 ⟨e, hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i : t => (φ i).source) (fun i => (φ i).open_source)
    fun g hg => by obtain ⟨e, he, h⟩ := mem_iUnion₂.1 (ht hg); exact mem_iUnion.2 ⟨⟨e, he⟩, h⟩
  have hφ : ∀ (i : E) (g : G), g ∈ (φ i).source → p (φ i g) = g := fun i g hg =>
    hp.isLocalHomeomorph.apply_localInverseAt_of_mem hg
  let w : t → E → E := fun i x => (φ i (p x))⁻¹ * x
  have hw : ∀ (i : t) x, p x ∈ (φ i).source → w i x ∈ p.ker := fun i x hx => by
    show p ((φ i (p x))⁻¹ * x) = 1
    rw [map_mul, map_inv, hφ _ _ hx, inv_mul_cancel]
  have hzero : ∀ (i : t) x, p x ∉ (φ i).source → ρ i (p x) = 0 := fun i x hx => by
    by_contra h
    exact hx (hρ i (subset_tsupport _ h))
  refine ⟨fun x => ∑ i, ρ i (p x) * ext0 χ (w i x), continuous_finsetSum _ fun i _ => ?_, fun x a ha => ?_⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : p x ∈ (φ i).source
    · have hwc : ContinuousAt (w i) x :=
        (((φ i).continuousAt hx).comp hp.continuous.continuousAt).inv.mul continuousAt_id
      have h1 : Tendsto (fun y => (w i x)⁻¹ * w i y) (𝓝 x) (𝓝 1) := by
        have := (tendsto_const_nhds (x := (w i x)⁻¹)).mul hwc.tendsto
        rwa [inv_mul_cancel] at this
      have h2 : ∀ᶠ y in 𝓝 x, ext0 χ (w i y) = ext0 χ (w i x) := by
        filter_upwards [h1.eventually (ker_near hp), hp.continuous.continuousAt.preimage_mem_nhds ((φ i).open_source.mem_nhds hx)] with y hy hy'
        have := hy (p.ker.mul_mem (p.ker.inv_mem (hw i x hx)) (hw i y hy'))
        rw [inv_mul_eq_one.1 this]
      refine ContinuousAt.mul ((ρ i).continuous.comp hp.continuous).continuousAt ?_
      exact (continuousAt_const (y := ext0 χ (w i x))).congr (h2.mono fun y hy => hy.symm)
    · have hx' : p x ∉ tsupport (ρ i) := fun h => hx (hρ i h)
      have h2 : ∀ᶠ y in 𝓝 x, ρ i (p y) = 0 := by
        filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds ((isClosed_tsupport _).isOpen_compl.mem_nhds hx')] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact (continuousAt_const (y := (0 : ℝ))).congr (h2.mono fun y hy => by simp only [hy, zero_mul])
  · have hpa : p (x * a) = p x := by rw [map_mul, (ha : p a = 1), mul_one]
    have hsum : ∑ i, ρ i (p x) = 1 := by
      have := ρ.sum_eq_one (mem_univ (p x)); rwa [finsum_eq_sum_of_fintype] at this
    have h1 : ∀ i, ρ i (p (x * a)) * ext0 χ (w i (x * a)) = ρ i (p x) * ext0 χ (w i x) + ρ i (p x) * ext0 χ a := fun i => by
      rw [hpa]
      by_cases hx : p x ∈ (φ i).source
      · have : w i (x * a) = w i x * a := by simp only [w, hpa, mul_assoc]
        rw [this, ext0_mul χ (hw i x hx) ha, mul_add]
      · rw [hzero i x hx]; ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]

/-! ## The mean -/

theorem exists_extension [ConnectedSpace E] [CompactSpace G] [T2Space G] (hp : IsCoveringMap p) (hs : Surjective p)
    (χ : Additive p.ker →+ ℝ) :
    ∃ F : E → ℝ, Continuous F ∧ (∀ x y, F (x * y) = F x + F y) ∧ ∀ a ∈ p.ker, F a = ext0 χ a := by
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  haveI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  obtain ⟨f, hf, hfa⟩ := exists_equivariant hp hs χ
  let k : E × G → ℝ := fun q => f (q.1 * surjInv hs q.2) - f (surjInv hs q.2)
  have hk : ∀ x y, k (x, p y) = f (x * y) - f y := fun x y => by
    have ha : y⁻¹ * surjInv hs (p y) ∈ p.ker := by
      show p _ = 1
      rw [map_mul, map_inv, surjInv_eq hs, inv_mul_cancel]
    have h1 := hfa y _ ha
    have h2 := hfa (x * y) _ ha
    rw [mul_inv_cancel_left] at h1
    rw [mul_assoc, mul_inv_cancel_left] at h2
    simp only [k]; rw [h1, h2]; ring
  have hkc : Continuous k := by
    have hq : IsQuotientMap (Prod.map id p : E × E → E × G) :=
      (IsOpenQuotientMap.id.prodMap ⟨hs, hp.continuous, hp.isOpenMap⟩).isQuotientMap
    refine hq.continuous_iff.2 ?_
    have : k ∘ Prod.map id p = fun q : E × E => f (q.1 * q.2) - f q.2 := funext fun q => hk q.1 q.2
    rw [this]; fun_prop
  let κ : C(E, C(G, ℝ)) := ContinuousMap.curry ⟨k, hkc⟩
  have hκ : ∀ x g, κ x g = k (x, g) := fun _ _ => rfl
  have hint : ∀ x, Integrable (κ x) μ := fun x => (κ x).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨fun x => ∫ g, κ x g ∂μ, ?_, fun x y => ?_, fun a ha => ?_⟩
  · have hL : LipschitzWith 1 fun u : C(G, ℝ) => ∫ g, u g ∂μ := LipschitzWith.of_dist_le_mul fun u v => by
      have hu : ∀ u : C(G, ℝ), Integrable u μ := fun u => u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [dist_eq_norm, ← integral_sub (hu u) (hu v), NNReal.coe_one, one_mul]
      refine (norm_integral_le_of_norm_le_const (C := dist u v) (Eventually.of_forall fun g => ?_)).trans ?_
      · rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist g
      · rw [probReal_univ, mul_one]
    exact hL.continuous.comp κ.continuous
  · have h1 : ∀ g, κ (x * y) g = κ x (p y * g) + κ y g := fun g => by
      obtain ⟨z, rfl⟩ := hs g
      rw [hκ, hκ, hκ, ← map_mul, hk, hk, hk, mul_assoc]; ring
    simp only [h1]
    rw [integral_add ((hint x).comp_mul_left (p y)) (hint y), integral_mul_left_eq_self (fun g => κ x g) (p y)]
  · have h1 : ∀ g, κ a g = ext0 χ a := fun g => by
      obtain ⟨z, rfl⟩ := hs g
      rw [hκ, hk, ← ker_central hp ha, hfa z a ha]; ring
    simp only [h1, integral_const, probReal_univ, one_smul]

/-! ## The theorem -/

/-- **A connected covering group of a compact group has a finite kernel if it has no real character.** -/
theorem finite_ker [ConnectedSpace E] [CompactSpace G] [T2Space G] (hp : IsCoveringMap p) (hs : Surjective p)
    (h : ∀ F : E → ℝ, Continuous F → (∀ x y, F (x * y) = F x + F y) → ∀ x, F x = 0) : Finite p.ker := by
  letI : CommGroup p.ker := { (inferInstance : Group p.ker) with
    mul_comm := fun a b => Subtype.ext (ker_central hp b.2 a) }
  haveI : Group.FG p.ker := ker_fg hp hs
  refine CommGroup.finite_of_fg_torsion p.ker fun a => ?_
  by_contra hcon
  have hinj : Injective (zmultiplesHom (Additive p.ker) (Additive.ofMul a)) := by
    have := injective_zpow_iff_not_isOfFinOrder.2 hcon
    exact this
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom _ hinj (Int.castAddHom ℝ)
  have h1 : χ (Additive.ofMul a) = 1 := by
    have := DFunLike.congr_fun hχ 1
    simpa using this
  obtain ⟨F, hF, hF', hFχ⟩ := exists_extension hp hs χ
  have h2 := hFχ a a.2
  rw [h F hF hF', ext0, dif_pos a.2] at h2
  exact zero_ne_one (h2.trans h1)

end YangMills.Covers

#print axioms YangMills.Covers.finite_ker
