import CopyPack

/-! # The average of a polymer over the fluctuation field and the frozen links

`SameVertex i' i`: the factor of the label `i'` on the cover is the factor of the label `i` below, for every
`Paired` pair of coats and every fluctuation. `attains_lift`: if every label of a polymer `q'` in a ball has this
property, then the average of the polymer over the Gaussian fluctuation and over the frozen links is
the same on the two tori. The source has this for coats without records and one kind of label
(`Deck/Purloin.lean`); with records the frozen links enter, and their average is compared as well. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Finset Matrix YM.Wilson
open YM.Push YM.Push.AbsoluteSums YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.ConnectedActivityE6.Channel YM.ConnectedActivityE6.Shell
open YM.Push.AbsoluteSums.Animals YM.ConnectedActivityE6.SliceRows
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Pulse Shell Census
open YM.PhysicalNext.Repeat.Deck.Mint YM.ConnectedActivityE6.Mask YM.ConnectedActivityE6.Tags
open YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open Poll Pond MeasureTheory ProbabilityTheory
open scoped Classical

section product
variable {I J α : Type} [Fintype I] [Fintype J] [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

/-- A family of independent copies, read along an injective map, is again one. -/
lemma pi_inj {g : J → I} (hg : Injective g) :
    MeasurePreserving (fun y : I → α => y ∘ g) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have hm : Measurable (fun y : I → α => y ∘ g) := measurable_pi_lambda _ fun j => measurable_pi_apply (g j)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun y : I → α => y ∘ g) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (Function.extend g s fun _ => Set.univ) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Function.comp_apply]
    constructor
    · intro h0 i
      by_cases hi : ∃ j, g j = i
      · obtain ⟨j, rfl⟩ := hi; rw [hg.extend_apply]; exact h0 j
      · rw [extend_apply' _ _ _ hi]; trivial
    · intro h0 j; have := h0 (g j); rwa [hg.extend_apply] at this
  rw [hpre, Measure.pi_pi]
  refine (Fintype.prod_of_injective g hg _ _ (fun i hi => ?_) fun j => by rw [hg.extend_apply]).symm
  rw [extend_apply' _ _ _ hi, measure_univ]

/-- If a function reads only coordinates on which `φ` is injective, its average does not change when the
coordinates are read through `φ`. -/
lemma pi_pullback [Nonempty α] (φ : J → I) (s : Finset J) (hφ : Set.InjOn φ s) (F : (J → α) → ℝ)
    (hF : Measurable F) (hs : ∀ y y' : J → α, (∀ j ∈ s, y j = y' j) → F y = F y') :
    ∫ y, F y ∂(Measure.pi fun _ => μ) = ∫ y : I → α, F (y ∘ φ) ∂(Measure.pi fun _ => μ) := by
  let o : α := Classical.arbitrary α
  let ext (u : ↥s → α) : J → α := fun j => if h0 : j ∈ s then u ⟨j, h0⟩ else o
  have hext : Measurable ext := measurable_pi_lambda _ fun j => by
    by_cases h0 : j ∈ s
    · simp only [ext, dif_pos h0]; exact measurable_pi_apply _
    · simp only [ext, dif_neg h0]; exact measurable_const
  have h1 := pi_inj μ (g := fun j : ↥s => j.val) Subtype.val_injective
  have h2 := pi_inj μ (g := fun j : ↥s => φ j.val) fun a b hab => Subtype.ext (hφ a.2 b.2 hab)
  have key : ∀ y : J → α, F y = F (ext (y ∘ fun j : ↥s => j.val)) := fun y =>
    hs _ _ fun j hj => by simp [ext, hj]
  calc ∫ y, F y ∂(Measure.pi fun _ => μ)
      = ∫ y, F (ext (y ∘ fun j : ↥s => j.val)) ∂(Measure.pi fun _ : J => μ) := integral_congr_ae (ae_of_all _ key)
    _ = ∫ u, F (ext u) ∂(Measure.pi fun _ : ↥s => μ) := by
        have i1 := integral_map (μ := Measure.pi fun _ : J => μ) h1.measurable.aemeasurable (f := fun u => F (ext u))
          (hF.comp hext).aestronglyMeasurable
        rw [h1.map_eq] at i1; exact i1.symm
    _ = ∫ y, F (ext (y ∘ fun j : ↥s => φ j.val)) ∂(Measure.pi fun _ : I => μ) := by
        have i2 := integral_map (μ := Measure.pi fun _ : I => μ) h2.measurable.aemeasurable (f := fun u => F (ext u))
          (hF.comp hext).aestronglyMeasurable
        rw [h2.map_eq] at i2; exact i2
    _ = _ := integral_congr_ae (ae_of_all _ fun y => hs _ _ fun j hj => by simp [ext, hj])

end product

variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
  {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {p : ℝ}
  {E : Forest (stepped Q h).ratio} {E' : Forest (stepped Q H).ratio}
  {X : Coat T E} {X' : Coat T' E'}

/-- The factor of the label `i'` on the cover is the factor of the label `i` below. The records, the coarse field,
the choices and the forest of the coats are arbitrary. -/
def SameVertex (hC : C.val = c.val * M) (he : 2 ≤ c.val) (K : Teller G) (p : ℝ) (T : Tube G (stepped Q h))
    (T' : Tube G (stepped Q H)) (R : RG.Rep G f) (R' : RG.Rep G F) (O : ChartRatio G) (W a : ℝ)
    (k k' : Finset ℕ) (l : ℕ) (i' : Head (stepped Q H)) (i : Head (stepped Q h)) : Prop :=
  ∀ (E : Forest (stepped Q h).ratio) (E' : Forest (stepped Q H).ratio) (X : Coat T E) (X' : Coat T' E'),
    Paired hC he K p X X' → ∀ z : Air f G,
      X'.vertex R' O W a k' l (blow (Lace.project (h := h) (H := H) hC he) z) i' = X.vertex R O W a k l z i

/-- The free links of the cover, sent to the free links below. -/
def freeCut (V : Lace h H M) {E : Forest (stepped Q h).ratio} {E' : Forest (stepped Q H).ratio}
    (ht : V.Fitted E E') (i : E'.Free) : E.Free :=
  ⟨curr V.high.cut i.val, fun h0 => i.2 ((ht.pines i.val).2 h0)⟩

/-- Changing the frozen links on both tori keeps the pair. -/
lemma Paired.redraw (A : Paired hC he K p X X') (y : E.Slice G) :
    Paired hC he K p (X.wrapY y) (X'.wrapY (y ∘ freeCut (L) A.tree)) := by
  refine ⟨A.stores, A.equal, A.reached, A.clips, A.wit, A.views, A.tree, A.reach, ?_, A.old, A.wall, A.tall, A.news⟩
  ext1 i
  change E'.drape (y ∘ freeCut (L) A.tree) i = E.drape y (curr (L).high.cut i)
  by_cases hi : i ∈ E'.trunks
  · rw [E'.on_tree _ ⟨i, hi⟩]; exact (E.on_tree y ⟨_, (A.tree.pines i).1 hi⟩).symm
  · rw [E'.off_tree _ ⟨i, hi⟩]; exact (E.off_tree y ⟨_, fun h0 => hi ((A.tree.pines i).2 h0)⟩).symm

namespace Paired
variable (A : Paired hC he K p X X')
include A
variable {R : RG.Rep G f} {R' : RG.Rep G F}
variable {a v W K₀ : ℝ} {J : ConnectedActivityE6.Target G K} {o : ConnectedActivityE6.Target.Order G W} {L₀ : Side}
  (C' : Cash W p a L₀ J o K₀ T' R') (c' : Cash W p a L₀ J o v T R)
include C' c'

set_option synthInstance.maxHeartbeats 400000 in
/-- **The average of a polymer in a ball is the same on the two tori.** -/
theorem attains_lift (hf : X'.manifest) (hm : X.manifest) (hK : X.width = o.K) {k k' : Finset ℕ}
    {Z : Site C} {n : ℕ} (hZ : 2 * (2 * n) < c.val) {q : Molecule (stepped Q H)}
    {g : Head (stepped Q H) → Head (stepped Q h)} (hg : Set.InjOn g q)
    (hq : C'.unionP q ⊆ neighbors n Z)
    (hv : ∀ i ∈ q, SameVertex hC he K p T T' R R' J.table W o.a k k' J.halo i (g i)) :
    X'.attains R' J.table W o.a k' J.halo q = X.attains R J.table W o.a k J.halo (q.image g) := by
  have hz' : X'.width = o.K := A.wit.symm.trans hK
  set D := C'.unionP q with hD
  let I : Finset (Tubular F G) := podium (Y) G D X'.B
  let N : Finset E'.Free := univ.filter fun i => atEdge (Y) i.val ∈ D
  let b' := X'.body R' J.table W o.a k' J.halo q
  let b := X.body R J.table W o.a k J.halo (q.image g)
  have hI : ∀ i ∈ I, separation Z (along (Y) i) ≤ n := fun i hi =>
    (neighbors_mem ..).1 (hq ((mem_filter.mp hi).2 _ (by rw [separation_self]; omega)))
  have ht := tempnest (G := G) (H := H) (h := h) (Q := Q) hC he
  let e : ↥I ↪ Tubular f G := ⟨fun i => seed (L) i.val, fun i j hij =>
    Subtype.ext (ht.point (k := n) (by omega) Z _ _ (hI _ i.2) (hI _ j.2) hij)⟩
  -- what the polymer reads
  have reads : ∀ y y' : E'.Slice G, ∀ z z' : Air F G, (∀ i ∈ N, y i = y' i) → swim I z = swim I z' →
      b' (y, z) = b' (y', z') := by
    intro y y' z z' hy hz
    refine C'.concord q (X'.wrapY y) (X'.wrapY y') ⟨⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, fun i hi => ?_,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩, (observe _).1 hz, fun _ _ => Iff.rfl⟩ A.reached
      (Finset.Subset.refl _)
    exact hy i (mem_filter.mpr ⟨mem_univ _, hi⟩)
  -- the polymer below at a field is the polymer above at the periodic field
  have lifts : ∀ (y : E.Slice G) (z : Air f G), b' (y ∘ freeCut (L) A.tree, blow (L) z) = b (y, z) := by
    intro y z
    change (X'.wrapY _).term _ _ _ _ _ _ _ _ = (X.wrapY y).term _ _ _ _ _ _ _ _
    unfold Coat.term
    rw [prod_image hg]
    exact prod_congr rfl fun i hi => hv i hi E E' _ _ (A.redraw y) z
  have meas : Measurable b' := X'.body_b J.table_exists (A.reached.symm ▸ C'.laws.intake)
    (by rw [A.reached, hz']; exact C'.laws.data.access) ..
  -- the Gaussian average
  have hcov : circuit I X'.relating = X.relating.submatrix e e := by
    ext i j
    refine A.relating hZ _ _ ((separation_triangle _ Z _).trans ?_)
    have h1 := hI _ i.2; have h2 := hI _ j.2
    rw [separation_comm _ Z]; exact (add_le_add h1 h2).trans (by omega)
  have m1 : MeasurePreserving (swim I) X'.dice (arch I X'.relating) :=
    orbit (C'.laws.data.localP E' X' A.reached hz' hf).sails.fullC.posSemidef I
  have m2 : MeasurePreserving (mount e) X.dice (arch I X'.relating) := by
    unfold arch; rw [hcov]
    exact loss e _ (c'.laws.data.localP E X A.equal hK hm).sails.fullC.posSemidef
  have gauss : ∀ y : E.Slice G,
      ∫ z, b' (y ∘ freeCut (L) A.tree, z) ∂X'.dice = ∫ z, b (y, z) ∂X.dice := by
    intro y
    have mb : Measurable fun z => b' (y ∘ freeCut (L) A.tree, z) :=
      meas.comp (measurable_const.prodMk measurable_id)
    have ms := mb.comp (spill_m I)
    have e1 : ∀ z, b' (y ∘ freeCut (L) A.tree, z) = b' (y ∘ freeCut (L) A.tree, spill I (swim I z)) := fun z =>
      reads _ _ _ _ (fun _ _ => rfl) (Pond.settled _ _).symm
    have e2 : ∀ z, b (y, z) = b' (y ∘ freeCut (L) A.tree, spill I (mount e z)) := fun z => by
      rw [← lifts]; refine reads _ _ _ _ (fun _ _ => rfl) ((Pond.settled _ _).trans ?_).symm
      rfl
    simp_rw [e2]
    rw [integral_congr_ae (ae_of_all _ e1)]
    have i1 := integral_map (μ := X'.dice) m1.measurable.aemeasurable
      (f := fun u => b' (y ∘ freeCut (L) A.tree, spill I u)) ms.aestronglyMeasurable
    have i2 := integral_map (μ := X.dice) m2.measurable.aemeasurable
      (f := fun u => b' (y ∘ freeCut (L) A.tree, spill I u)) ms.aestronglyMeasurable
    rw [m1.map_eq] at i1; rw [m2.map_eq] at i2
    exact i1.symm.trans i2
  -- the average over the frozen links
  haveI : IsProbabilityMeasure (E'.order G) := by unfold Forest.order; infer_instance
  haveI : IsProbabilityMeasure (E.order G) := by unfold Forest.order; infer_instance
  unfold Coat.attains
  rw [integral_prod _ (C'.integrated X' A.reached hz' hf k' q),
    integral_prod _ (c'.integrated X A.equal hK hm k (q.image g))]
  change (∫ y, (∫ z, b' (y, z) ∂X'.dice) ∂E'.order G) = ∫ y, (∫ z, b (y, z) ∂X.dice) ∂E.order G
  simp_rw [← gauss]
  haveI : Nonempty G.El := ⟨1⟩
  refine pi_pullback G.probHaar (freeCut (L) A.tree) N ?_ (fun y => ∫ z, b' (y, z) ∂X'.dice)
    meas.stronglyMeasurable.integral_prod_right'.measurable fun y y' hy =>
      integral_congr_ae (ae_of_all _ fun z => reads _ _ _ _ hy rfl)
  intro i hi j hj hij
  have near : ∀ i ∈ N, separation Z (atEdge (Y) i.val) ≤ n := fun i hi =>
    (neighbors_mem ..).1 (hq (mem_filter.mp hi).2)
  exact Subtype.ext ((bond_nest (Q := Q) (hC := hC) (he := he) (h := h) (H := H)).point (k := n) (by omega) Z _ _
    (near i hi) (near j hj) (congr_arg Subtype.val hij))

end Paired
end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.Paired.attains_lift
