import CopyChains

/-! # Every label of a polymer on a cover

`labels` sends each label of the cover down: letters, chains and warnings. `areas_down`: supports go to supports.
`vertex_lift`: in a ball that the cover does not wrap, every label has the same factor on the two tori.
`entry_lift`: hence every polymer in the ball has the same activity as its image. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Finset Matrix YM.Wilson
open YM.Push YM.Push.AbsoluteSums YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.ConnectedActivityE6.Channel YM.ConnectedActivityE6.Shell
open YM.Push.AbsoluteSums.Animals YM.ConnectedActivityE6.SliceRows
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Pulse Shell Census Matter Footprint
open YM.PhysicalNext.Repeat.Deck.Mint
open YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open scoped Classical

variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
variable {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

/-- The images of the warnings. -/
def panicDown (V : Lace h H M) : Panic C F → Panic c f :=
  Sum.map (curr V.high.cut) (Sum.map (curr V.low.cut) (Sum.map (curr V.low.cut) (Sum.map V.low.cut V.high.cut)))

/-- The images of the letters and the warnings. -/
def labels (V : Lace h H M) (ke : ℕ → ℕ) : LogIndex C F ⊕ WarningAt C F → LogIndex c f ⊕ WarningAt c f :=
  Sum.map (Sum.map (rawDown V ke) (Sum.map (minnow V) (chainDown (curr V.high.cut))))
    (Sum.map (panicDown V) (curr V.high.cut))

/-! ## Warnings -/

lemma districts_cut (i : Panic C F) :
    districts (S) (panicDown (L) i) = (districts (Y) i).image (L).low.cut := by
  rcases i with i | i | i | i | i
  · exact Lifts.startPos_cut (hC := hC) (he := he) i
  · exact Lifts.pinPos_cut (h := h) (H := H) (hC := hC) (he := he) i
  · exact Lifts.pinPos_cut (h := h) (H := H) (hC := hC) (he := he) i
  · exact (image_singleton _ _).symm
  · change ({(decreed h).parent ((L).high.cut i)} : Support c) = ({(decreed H).parent i} : Support C).image _
    rw [image_singleton]; exact congr_arg _ ((L).position i)

variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {p : ℝ}
  {E : Forest (stepped Q h).ratio} {E' : Forest (stepped Q H).ratio} {X : Coat T E} {X' : Coat T' E'}
variable {R : RG.Rep G f} {R' : RG.Rep G F}

namespace Paired
variable (A : Paired hC he K p X X')
include A

lemma mandatory_same (i : Panic C F) :
    mandatory X'.seeds X'.B i ↔ mandatory X.seeds X.B (panicDown (L) i) := by
  unfold mandatory
  rw [districts_cut, A.D.1, A.D.2, not_disjoint_iff, not_disjoint_iff]
  constructor
  · rintro ⟨z, h1, h2⟩; exact ⟨_, (A.stores.dome A.fine4 _ z).1 h1, mem_image_of_mem _ h2⟩
  · rintro ⟨z, h1, h2⟩
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h2
    exact ⟨w, (A.stores.dome A.fine4 _ w).2 h1, hw⟩

/-- The test functions of the warnings. -/
lemma storm_same (ht : R'.p.threshold = R.p.threshold) {k k' : Finset ℕ} (W : ℝ) (u : Directions G f) (i : Panic C F)
    (hl : ∀ j : Site F, i = .inr (.inr (.inr (.inr j))) →
      (j ∈ Contract.covered R' k' ↔ (L).high.cut j ∈ Contract.covered R k)) :
    X'.rawStorm (Deck.light (L).high.cut u) W X'.seeds R' k' i = X.rawStorm u W X.seeds R k (panicDown (L) i) := by
  unfold Coat.rawStorm
  rw [(A.glass u).2.2, A.reach, A.views, A.clips, show X'.t = X.t by unfold Coat.t; rw [A.reached, A.equal]]
  rcases i with i | i | i | i | i
  · change Mask.fine _ _ i _ _ = Mask.fine _ _ (curr (L).high.cut i) _ _
    unfold Mask.fine
    have h1 : toll ((L).high.links (X.input u)) i = toll (X.input u) (curr (L).high.cut i) :=
      congr_arg G.chord (mirror (divides (fineP h H hC)) (fineP h H hC) (X.input u) i)
    rw [h1]
    exact if_congr (A.stores.costs i) rfl rfl
  · change Mask.noise _ _ i _ _ _ _ _ = Mask.noise _ _ (curr (L).low.cut i) _ _ _ _ _
    unfold Mask.noise
    rw [Lace.predicts Q (L)]
    exact if_congr (A.stores.aisles i) rfl rfl
  · exact pin_mass (X.input u) X.k i
  · exact site_mass (X.input u) X.k i
  · change Contract.charges _ _ _ i = Contract.charges _ _ _ ((L).high.cut i)
    unfold Contract.charges
    refine if_congr (and_congr (hl i rfl).not ?_) rfl rfl
    rw [ht]; exact flagged (fineP h H hC) (X.input u) i A.fine4 _

/-- **A warning has the same factor on the cover.** -/
theorem detect_lift (ht : R'.p.threshold = R.p.threshold) {k k' : Finset ℕ} {n l : ℕ} {x : Site C} (hl1 : 1 ≤ l)
    (hn : 2 * (n + 1) < c.val) (hl : ∀ j : Site F, (decreed H).parent j ∈ neighbors n x →
      (j ∈ Contract.covered R' k' ↔ (L).high.cut j ∈ Contract.covered R k))
    (W a : ℝ) (u : Directions G f) (i : WarningAt C F) (hW : field_support (Y) (radiusB p) l i ⊆ neighbors n x) :
    X'.detect (Deck.light (L).high.cut u) W a R' k' i =
      X.detect u W a R k (Sum.map (panicDown (L)) (curr (L).high.cut) i) := by
  rcases i with i | i
  · change X'.mayor _ W a R' k' i = X.mayor u W a R k (panicDown (L) i)
    have h1 : halo (l * radiusB p) (districts (Y) i) ⊆ neighbors n x := hW
    have h2 : halo (radiusB p) (districts (Y) i) ⊆ neighbors n x :=
      (Lattice.Corona.halo_mono (Nat.le_mul_of_pos_left _ hl1) (Finset.Subset.refl _)).trans h1
    unfold Coat.mayor
    refine if_congr (A.mandatory_same i) rfl (congr_arg₂ (· * ·) ?_ (congr_arg (· - 1) ?_))
    · rw [A.D.1, A.D.2, A.enforce h2 hn, districts_cut, show halo (radiusB p) ((districts (Y) i).image (L).low.cut) = _
        from ringed hC _ _]; rfl
    · refine A.storm_same ht W u i fun j hj => hl j ?_
      subst hj
      exact h1 (Lattice.halo_subset _ _ (mem_singleton_self _))
  · change X'.aura _ a i = X.aura u a (curr (L).high.cut i)
    unfold Coat.aura
    rw [A.cone, A.D.1, A.D.2]
    exact if_congr (and_congr (A.hot i) (A.plaza_dome _ i).not) rfl rfl

end Paired

/-! ## All labels -/

/-- The data of the input that the step reads: the path letters, the thresholds, the coupling and the clip. -/
structure SameInput (R : RG.Rep G f) (R' : RG.Rep G F) : Prop where
  path : R'.path = R.path
  budget : R'.p = R.p
  beta : R'.beta = R.beta
  clip : R'.clip = R.clip
  room : 0 ≤ R.p.threshold

/-- The support of the image of a label is the image of its support. -/
theorem areas_down (hf : 4 < f.val) (I : SameInput R R') (hT : T' = re T) {ke kd : ℕ → ℕ} (l B : ℕ) (i : Head (Y))
    (hE : ∀ j, i = .inr (.inr (.inl (.inl (.inl j)))) → RegularLift (L) R R' j (ke j))
    (hK : ∀ j, i = .inr (.inl j) → ForcedLift (L) R R' j (kd j)) :
    areas R T l B (heads Q (L) kd (labels (L) ke) i) = (areas R' T' l B i).image (L).low.cut := by
  rcases i with i | i | (i | i | i) | (i | i)
  · exact drop_dome (hC := hC) (he := he) i (l * B)
  · exact forcedFoot_cut hf (hK i rfl) l B
  · exact space_cut hf I.path hT l B i fun j hj => hE j (hj ▸ rfl)
  · exact sleeve_cut B l i
  · exact basisFoot_cut B l i
  · change halo (l * B) (districts (S) (panicDown (L) i)) = (halo (l * B) (districts (Y) i)).image _
    rw [districts_cut]; exact ringed hC _ _
  · exact town_cut B l i

/-- **Every label in a ball has the same factor on the two tori.** -/
theorem vertex_lift (I : SameInput R R') {ke kd : ℕ → ℕ} {n l : ℕ} {x : Site C} (hl : 304 ≤ l)
    (hn : 2 * (2 * n) < c.val) (hn' : 2 * (n + 3) < c.val) {k k' : Finset ℕ}
    (hc : ∀ j : Site F, (decreed H).parent j ∈ neighbors n x →
      (j ∈ Contract.covered R' k' ↔ (L).high.cut j ∈ Contract.covered R k))
    (O : ChartRatio G) (W a : ℝ) (i : Head (Y))
    (hE : ∀ j, i = .inr (.inr (.inl (.inl (.inl j)))) → RegularLift (L) R R' j (ke j))
    (hK : ∀ j, i = .inr (.inl j) → ForcedLift (L) R R' j (kd j))
    (hi : areas R' T' l (radiusB p) i ⊆ neighbors n x) :
    SameVertex hC he K p T T' R R' O W a k k' l i (heads Q (L) kd (labels (L) ke) i) := by
  intro E E' X X' A z
  have hp : R'.p.threshold = R.p.threshold := congr_arg _ I.budget
  unfold Coat.vertex
  dsimp only
  rw [I.beta, A.raise]
  rcases i with i | i | (i | i | i) | i
  · have h1 : i.dome (l * radiusB p) ⊆ neighbors n x := hi
    have h2 : i.dome (304 * radiusB p) ⊆ neighbors n x :=
      (Lattice.Corona.halo_mono (Nat.mul_le_mul_right _ hl) (Finset.Subset.refl _)).trans h1
    have h3 : i.dome (300 * radiusB p) ⊆ neighbors n x :=
      (Lattice.Corona.halo_mono (by omega) (Finset.Subset.refl _)).trans h2
    change (if Packets.connected (Y) l X'.B i then X'.Pack R' O k' W a i _ else 0) =
      if Packets.connected (S) l X.B (drop (L) i) then X.Pack R O k W a (drop (L) i) _ else 0
    rw [A.D.1, A.D.2]
    exact if_congr (connected_drop (by omega) l (radiusB p) i h1).symm
      (A.pack_lift I.beta hp h2 hn' (fun j hj => hc j (h3 hj)) O W a _) rfl
  · exact A.bag_same (hK i rfl) hi (by omega) a _
  · refine congr_arg (fun t => Real.exp t - 1) ?_
    change X'.inhale R' a (X'.liftA R'.beta _) i = X.inhale R a (X.liftA R.beta z) (rawDown (L) ke i)
    rw [I.beta, A.raise]
    exact A.inhale_lift I.path I.budget I.beta I.clip I.room (YM.Push.SectorMeasure.temp_nonneg p) i
      (fun j hj => hE j (hj ▸ rfl)) hi (by omega) a _
  · refine congr_arg (fun t => Real.exp t - 1) ?_
    change X'.Short (X'.liftA R'.beta _) O R'.beta a i = X.Short (X.liftA R.beta z) O R.beta a (minnow (L) i)
    rw [I.beta, A.raise]
    exact A.short_lift i R.beta a _ O
  · refine congr_arg (fun t => Real.exp t - 1) ?_
    change X'.fuel a R'.beta _ i = X.fuel a R.beta z (chainDown _ i)
    rw [I.beta]
    exact A.fuel_lift hn (radiusB p) l a R.beta z i hi
  · exact A.detect_lift hp (by omega) (by omega) hc W a _ i hi

/-- The inputs of a polymer cover corresponding sites on the two tori. -/
lemma covered_cut {kd : ℕ → ℕ} {q : Molecule (Y)} {n l B : ℕ} {x : Site C} (hn : 2 * n < c.val)
    (hq : ground R' T' l B q ⊆ neighbors n x) (hK : ∀ i ∈ own q, ForcedLift (L) R R' i (kd i)) (j : Site F)
    (hj : (decreed H).parent j ∈ neighbors n x) :
    j ∈ Contract.covered R' (own q) ↔ (L).high.cut j ∈ Contract.covered R ((own q).image kd) := by
  unfold Contract.covered
  simp only [mem_biUnion, mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨i, hi, h1⟩; exact ⟨i, hi, (hK i hi).support ▸ mem_image_of_mem _ h1⟩
  · rintro ⟨i, hi, h1⟩
    rw [(hK i hi).support] at h1
    obtain ⟨y, hy, h2⟩ := mem_image.mp h1
    exact ⟨i, hi, fine_inj (hC := hC) (he := he) (h := h) (H := H) hn (hq (claim_zoneK R' T' l B q i hi hy)) hj h2 ▸ hy⟩

/-- The inputs of the step near a ball: the labels that a polymer in the ball uses are lifts. -/
structure Lifted (V : Lace h H M) (R : RG.Rep G f) (R' : RG.Rep G F) (ke kd : ℕ → ℕ) (q : Molecule (stepped Q H)) :
    Prop where
  regular : ∀ j, Sum.inr (.inr (.inl (.inl (.inl j)))) ∈ q → RegularLift V R R' j (ke j)
  forced : ∀ j, Sum.inr (.inl j) ∈ q → ForcedLift V R R' j (kd j)

lemma mem_own {q : Molecule (Y)} {j : ℕ} : j ∈ own q ↔ Sum.inr (Sum.inl j) ∈ q := by
  unfold own; rw [mem_toLeft, mem_toRight]

variable {a v W K₀ : ℝ} {J : ConnectedActivityE6.Target G K} {o : ConnectedActivityE6.Target.Order G W} {L₀ : Side}

/-- **Every polymer in a ball has the same activity on the cover as its image below**, at every coarse field. -/
theorem entry_lift (C' : Cash W p a L₀ J o K₀ T' R') (c' : Cash W p a L₀ J o v T R) (I : SameInput R R')
    (hT : T' = re T) (hc : 10 * radiusB p + 10 < c.val) {ke kd : ℕ → ℕ} {q : Molecule (Y)} {x : Site C} {n : ℕ}
    (hn : 2 * (2 * n) < c.val) (hq : C'.unionP q ⊆ neighbors n x)
    (hg : Set.InjOn (heads Q (L) kd (labels (L) ke)) q) (hl : Lifted (L) R R' ke kd q) (χ : Chi) (V : Config G c) :
    C'.spawn χ ((L).low.links V) q = c'.spawn χ V (q.image (heads Q (L) kd (labels (L) ke))) := by
  have hK : ∀ i ∈ own q, ForcedLift (L) R R' i (kd i) := fun i hi => hl.forced i (mem_own.1 hi)
  have hf4 : 4 < f.val := by
    have hm := P.L.property
    have hh : c.val ≤ f.val := h ▸ Nat.le_mul_of_pos_right _ hm
    omega
  refine spawn_lift C' c' χ V hT hc hn hq hg (fun i hi => ?_) (fun i hi => ?_) hK fun i hi j hj hij => ?_
  · refine vertex_lift I (by have := J.buys; omega) hn (by omega) (covered_cut (by omega) hq hK) J.table W o.a i
      (fun j hj => hl.regular j (hj ▸ hi)) (fun j hj => hl.forced j (hj ▸ hi)) ?_
    exact (subset_biUnion_of_mem C'.supportP hi).trans hq
  · exact areas_down hf4 I hT J.halo (radiusB p) i (fun j hj => hl.regular j (hj ▸ hi)) fun j hj =>
      hl.forced j (hj ▸ hi)
  · have h1 := hg (mem_own.1 hi) (mem_own.1 hj) (show Sum.inr (Sum.inl (kd i)) = Sum.inr (Sum.inl (kd j)) by rw [hij])
    exact Sum.inl_injective (Sum.inr_injective h1)

end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.vertex_lift
#print axioms YangMills.Locality.Source.entry_lift
