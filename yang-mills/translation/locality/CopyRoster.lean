import CopyAverage

/-! # Labels of a polymer on a cover

A polymer is a finite set of labels: records, input activities `K`, logarithmic letters and warnings. `heads` maps
the labels of the cover to the labels below. For a polymer in a ball the records are collected in the same
way (`roster_heads`), and the polymer is admissible (`standsIn`: connected, with separated records and
inputs, and with exactly the flags of the coarse field) on the cover if and only if its image is
(`stands_lift`). -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Finset Matrix YM.Wilson
open YM.Push YM.Push.AbsoluteSums YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.ConnectedActivityE6.Channel YM.ConnectedActivityE6.Shell
open YM.Push.AbsoluteSums.Animals YM.ConnectedActivityE6.SliceRows
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Pulse Shell Census Matter
open YM.PhysicalNext.Repeat.Deck.Mint
open YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open scoped Classical

section general
variable {α β : Type} {I J : Type}

lemma disjoint_image_iff [DecidableEq β] {π : α → β} {A B D : Finset α} (hπ : Set.InjOn π D) (hA : A ⊆ D) (hB : B ⊆ D) :
    Disjoint (A.image π) (B.image π) ↔ Disjoint A B := by
  rw [disjoint_left, disjoint_left]
  constructor
  · intro h0 a ha hb; exact h0 (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  · intro h0 b h1 h2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
    obtain ⟨a', ha', haa⟩ := mem_image.mp h2
    exact h0 ha (hπ (hB ha') (hA ha) haa ▸ ha')

/-- Connectedness of a finite family of supports passes to the image. -/
lemma spark_image [DecidableEq I] {c C : Side} {π : Site C → Site c} {g : J → I} {s : Finset J} {X' : J → Support C}
    {X : I → Support c} {D : Support C} (hπ : Set.InjOn π D) (hg : Set.InjOn g s) (hD : ∀ j ∈ s, X' j ⊆ D)
    (hX : ∀ j ∈ s, X (g j) = (X' j).image π) :
    Ac.Spark X (s.image g) ↔ Ac.Spark X' s := by
  have link : ∀ i ∈ s, ∀ j ∈ s, (Ac.bonds X' s i j ↔ Ac.bonds X (s.image g) (g i) (g j)) := by
    intro i hi j hj
    constructor
    · rintro ⟨-, -, z, h1, h2⟩
      exact ⟨mem_image_of_mem _ hi, mem_image_of_mem _ hj, π z, hX i hi ▸ mem_image_of_mem _ h1,
        hX j hj ▸ mem_image_of_mem _ h2⟩
    · rintro ⟨-, -, z, h1, h2⟩
      rw [hX i hi] at h1; rw [hX j hj] at h2
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
      obtain ⟨b, hb, hab⟩ := mem_image.mp h2
      exact ⟨hi, hj, a, ha, hπ (hD j hj hb) (hD i hi ha) hab ▸ hb⟩
  have fwd : ∀ i j, Ac.chain X' s i j → Ac.chain X (s.image g) (g i) (g j) := by
    intro i j h0
    refine Relation.ReflTransGen.lift g ?_ _ _ h0
    intro a b hab; exact (link a hab.1 b hab.2.1).1 hab
  have back : ∀ i ∈ s, ∀ y, Ac.chain X (s.image g) (g i) y → ∃ j ∈ s, g j = y ∧ Ac.chain X' s i j := by
    intro i hi y h0
    induction h0 with
    | refl => exact ⟨i, hi, rfl, .refl⟩
    | tail _ hb ih =>
      obtain ⟨j, hj, rfl, hc⟩ := ih
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hb.2.1
      exact ⟨k, hk, rfl, hc.tail ((link j hj k hk).2 hb)⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨image_nonempty.mp h1, fun i hi j hj => ?_⟩
    obtain ⟨k, hk, hkj, hc⟩ := back i hi _ (h2 _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj))
    exact hg hk hj hkj ▸ hc
  · rintro ⟨h1, h2⟩
    refine ⟨h1.image _, fun x hx y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact fwd i j (h2 i hi j hj)

lemma stores_ext {c f : Side} {S₀ : StepData c f} {A B : Pressure.Stores S₀} (h1 : ∀ i, i ∈ A.costs ↔ i ∈ B.costs)
    (h2 : ∀ i, i ∈ A.aisles ↔ i ∈ B.aisles) (h3 : ∀ i, i ∈ A.flags ↔ i ∈ B.flags) : A = B := by
  obtain ⟨a1, a2, a3⟩ := A
  obtain ⟨b1, b2, b3⟩ := B
  obtain rfl : a1 = b1 := Finset.ext h1
  obtain rfl : a2 = b2 := Finset.ext h2
  obtain rfl : a3 = b3 := Finset.ext h3
  rfl

variable {c f : Side} {S₀ : StepData c f} (q : Molecule S₀)

lemma roster_costs (i : Cell f) : i ∈ (roster q).costs ↔ ∃ A, Sum.inl A ∈ q ∧ i ∈ A.costs := by
  simp [roster, Packets.store, Packets.seeds]
lemma roster_aisles (i : Bond c) : i ∈ (roster q).aisles ↔ ∃ A, Sum.inl A ∈ q ∧ i ∈ A.aisles := by
  simp [roster, Packets.store, Packets.seeds]
lemma roster_flags (i : Site c) : i ∈ (roster q).flags ↔ ∃ A, Sum.inl A ∈ q ∧ i ∈ A.flags := by
  simp [roster, Packets.store, Packets.seeds]

end general

variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}

/-- The map of labels: records go to their image, inputs and letters by given maps. -/
abbrev heads (Q : KernelChoices) (V : Lace h H M) (kd : ℕ → ℕ)
    (r : LogIndex C F ⊕ WarningAt C F → LogIndex c f ⊕ WarningAt c f) :
    Head (stepped Q H) → Head (stepped Q h) := Sum.map (drop V) (Sum.map kd r)

section names
variable (V : Lace h H M) (kd : ℕ → ℕ) (r : LogIndex C F ⊕ WarningAt C F → LogIndex c f ⊕ WarningAt c f)
  (q : Molecule (stepped Q H))

lemma heads_store (A : Pressure.Stores (stepped Q h)) :
    Sum.inl A ∈ q.image (heads Q V kd r) ↔ ∃ A', Sum.inl A' ∈ q ∧ drop V A' = A := by
  rw [mem_image]
  constructor
  · rintro ⟨i | i, hi, h0⟩
    · exact ⟨i, hi, Sum.inl_injective h0⟩
    · simp [heads] at h0
  · rintro ⟨A', hA, rfl⟩; exact ⟨_, hA, rfl⟩

lemma heads_left : (q.image (heads Q V kd r)).toLeft = q.toLeft.image (drop V) := by
  ext A; rw [mem_toLeft, heads_store, mem_image]; simp only [mem_toLeft]

lemma roster_heads : roster (q.image (heads Q V kd r)) = drop V (roster q) := by
  refine stores_ext (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · rw [roster_costs]; change _ ↔ i ∈ (roster q).costs.image _; rw [mem_image]; simp only [roster_costs]
    constructor
    · rintro ⟨A, hA, hi⟩
      obtain ⟨A', hA', rfl⟩ := (heads_store V kd r q A).1 hA
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact ⟨j, ⟨A', hA', hj⟩, rfl⟩
    · rintro ⟨j, ⟨A', hA', hj⟩, rfl⟩
      exact ⟨drop V A', (heads_store V kd r q _).2 ⟨A', hA', rfl⟩, mem_image_of_mem _ hj⟩
  · rw [roster_aisles]; change _ ↔ i ∈ (roster q).aisles.image _; rw [mem_image]; simp only [roster_aisles]
    constructor
    · rintro ⟨A, hA, hi⟩
      obtain ⟨A', hA', rfl⟩ := (heads_store V kd r q A).1 hA
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact ⟨j, ⟨A', hA', hj⟩, rfl⟩
    · rintro ⟨j, ⟨A', hA', hj⟩, rfl⟩
      exact ⟨drop V A', (heads_store V kd r q _).2 ⟨A', hA', rfl⟩, mem_image_of_mem _ hj⟩
  · rw [roster_flags]; change _ ↔ i ∈ (roster q).flags.image _; rw [mem_image]; simp only [roster_flags]
    constructor
    · rintro ⟨A, hA, hi⟩
      obtain ⟨A', hA', rfl⟩ := (heads_store V kd r q A).1 hA
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact ⟨j, ⟨A', hA', hj⟩, rfl⟩
    · rintro ⟨j, ⟨A', hA', hj⟩, rfl⟩
      exact ⟨drop V A', (heads_store V kd r q _).2 ⟨A', hA', rfl⟩, mem_image_of_mem _ hj⟩

lemma own_heads : own (q.image (heads Q V kd r)) = (own q).image kd := by
  ext i
  rw [literal, mem_image, mem_image]
  constructor
  · rintro ⟨j | j | j, hj, h0⟩
    · simp [heads] at h0
    · exact ⟨j, (literal _ _).2 hj, by simpa [heads] using h0⟩
    · simp [heads] at h0
  · rintro ⟨j, hj, rfl⟩; exact ⟨_, (literal _ _).1 hj, rfl⟩

end names

variable {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

/-- An input activity on the cover is the lift of one below. -/
structure ForcedLift (V : Lace h H M) (R : RG.Rep G f) (R' : RG.Rep G F) (i' i : ℕ) : Prop where
  support : (R.activities.forced i).support = (R'.activities.forced i').support.image V.high.cut
  inventory : (R.activities.forced i).inventory = (R'.activities.forced i').inventory.image V.high.cut
  value : ∀ U : Config G f, R'.activities.K i' (V.high.links U) = R.activities.K i U

/-- The labels of the parts of a record, sent down. -/
def seedCut (Q : KernelChoices) (V : Lace h H M) : Packets.Seed (stepped Q H) → Packets.Seed (stepped Q h) :=
  Sum.map (curr V.high.cut) (Sum.map (curr V.low.cut) V.low.cut)

lemma seeds_drop (V : Lace h H M) (A : Pressure.Stores (stepped Q H)) :
    Packets.seeds (S) (drop V A) = (Packets.seeds (Y) A).image (seedCut Q V) := by
  ext i; rw [mem_image]
  rcases i with i | i | i <;> simp [Packets.seeds, drop, seedCut, Sum.exists]

lemma seed_nest : Nest (divides hC) (seedCut Q (L)) (Packets.anchor (Y)) (Packets.anchor (S)) := by
  have h0 := (cell_nest (h := h) (H := H) (hC := hC) (he := he)).sum
    ((link_nest (h := h) (H := H) (hC := hC) (he := he)).sum (onfloor (h := h) (H := H) hC he))
  convert h0 using 1 <;> (ext1 i; rcases i with i | i | i <;> rfl)

lemma skin_cut (l B : ℕ) (i : Packets.Seed (Y)) :
    Packets.skin (S) l B (seedCut Q (L) i) = (Packets.skin (Y) l B i).image (L).low.cut := by
  unfold Packets.skin
  have : Packets.points (S) (seedCut Q (L) i) = (Packets.points (Y) i).image (L).low.cut := by
    rcases i with i | i | i
    · exact Lifts.startPos_cut (hC := hC) (he := he) i
    · exact Lifts.pinPos_cut (h := h) (H := H) (hC := hC) (he := he) i
    · exact (image_singleton _ _).symm
  rw [this]; exact ringed hC _ _

variable {n : ℕ} {Z : Site C}

lemma ball_inj (hn : 2 * n < c.val) : Set.InjOn (L).low.cut (neighbors n Z) := fun i hi j hj hij =>
  (onfloor (h := h) (H := H) hC he).point hn Z i j ((neighbors_mem ..).1 hi) ((neighbors_mem ..).1 hj) hij

lemma fine_inj (hn : 2 * n < c.val) :
    Set.InjOn (L).high.cut {i : Site F | (decreed H).parent i ∈ neighbors n Z} := fun i hi j hj hij =>
  (Deck.footing (h := h) (H := H) hC he).point hn Z i j ((neighbors_mem ..).1 hi) ((neighbors_mem ..).1 hj) hij

/-- A record in a ball is connected exactly when its image is. -/
lemma connected_drop (hn : 2 * n < c.val) (l B : ℕ) (A : Pressure.Stores (stepped Q H))
    (hA : A.dome (l * B) ⊆ neighbors n Z) :
    Packets.connected (S) l B (drop (L) A) ↔ Packets.connected (Y) l B A := by
  unfold Packets.connected Packets.Whole
  rw [seeds_drop]
  have hs : ∀ j ∈ Packets.seeds (Y) A, Packets.skin (Y) l B j ⊆ A.dome (l * B) := fun j hj => by
    refine Lattice.Corona.halo_mono le_rfl fun z hz => ?_
    rw [← Packets.place_reads (Y) A]; exact mem_biUnion.mpr ⟨j, hj, hz⟩
  refine spark_image (π := (L).low.cut) (g := seedCut Q (L)) (ball_inj (hC := hC) (he := he) (h := h) (H := H) hn) (fun i hi j hj hij => ?_)
    (fun j hj => (hs j hj).trans hA) (fun j _ => skin_cut l B j)
  have near : ∀ j ∈ Packets.seeds (Y) A, separation Z (Packets.anchor (Y) j) ≤ n := fun j hj =>
    (neighbors_mem ..).1 (hA (hs j hj (Lattice.halo_subset _ _ (Packets.contains (Y) j))))
  exact (seed_nest (Q := Q) (hC := hC) (he := he) (h := h) (H := H)).point hn Z i j (near i hi) (near j hj) hij

/-- The corners of a plaquette. -/
lemma touched_cut (j : Cell F) : RG.touched (curr (L).high.cut j) = (RG.touched j).image (L).high.cut :=
  touches_here (fineP h H hC) j

section stands
variable {R : RG.Rep G f} {R' : RG.Rep G F} {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)}
  {kd : ℕ → ℕ} {r : LogIndex C F ⊕ WarningAt C F → LogIndex c f ⊕ WarningAt c f}
  {q : Molecule (stepped Q H)} {l B : ℕ}

/-- The ground of the image is the image of the ground. -/
lemma ground_heads (V : Lace h H M)
    (ha : ∀ i ∈ q, areas R T l B (heads Q V kd r i) = (areas R' T' l B i).image V.low.cut) :
    ground R T l B (q.image (heads Q V kd r)) = (ground R' T' l B q).image V.low.cut := by
  unfold ground
  rw [image_biUnion, biUnion_image]
  exact biUnion_congr rfl fun i hi => ha i hi

/-- The records, the inputs and their incidences are admissible on the cover exactly when they are below. -/
lemma troupe_lift (hf : 4 < f.val) (hn : 2 * n < c.val) (hq : ground R' T' l B q ⊆ neighbors n Z)
    (hK : ∀ i ∈ own q, ForcedLift (L) R R' i (kd i)) (hinj : Set.InjOn kd (own q)) :
    troupe T R l B (q.image (heads Q (L) kd r)) ↔ troupe T' R' l B q := by
  have hdome : ∀ A ∈ q.toLeft, A.dome (l * B) ⊆ ground R' T' l B q := fun A hA =>
    subset_biUnion_of_mem (areas R' T' l B) (mem_toLeft.mp hA)
  have hsup : ∀ i ∈ own q, ∀ y ∈ (R'.activities.forced i).support, (decreed H).parent y ∈ neighbors n Z :=
    fun i hi y hy => hq (claim_zoneK R' T' l B q i hi hy)
  have hb := ball_inj (Z := Z) (hC := hC) (he := he) (h := h) (H := H) hn
  have hi := fine_inj (Z := Z) (hC := hC) (he := he) (h := h) (H := H) hn
  unfold troupe
  refine and_congr ?_ (and_congr ?_ ?_)
  · -- the records
    have h1 : (∀ A ∈ (q.image (heads Q (L) kd r)).toLeft, Packets.connected (S) l B A) ↔
        ∀ A ∈ q.toLeft, Packets.connected (Y) l B A := by
      rw [heads_left, forall_mem_image]
      exact forall₂_congr fun A hA => connected_drop hn l B A ((hdome A hA).trans hq)
    have h2 : ((q.image (heads Q (L) kd r)).toLeft : Set (Pressure.Stores (S))).PairwiseDisjoint
        (fun A => A.dome (l * B)) ↔
        (q.toLeft : Set (Pressure.Stores (Y))).PairwiseDisjoint (fun A => A.dome (l * B)) := by
      rw [heads_left]
      have hd : ∀ A A' : Pressure.Stores (Y), A ∈ q.toLeft → A' ∈ q.toLeft →
          (Disjoint ((drop (L) A : Pressure.Stores (S)).dome (l * B)) ((drop (L) A').dome (l * B)) ↔
            Disjoint (A.dome (l * B)) (A'.dome (l * B))) := fun A A' hA hA' => by
        rw [drop_dome, drop_dome]
        exact disjoint_image_iff hb ((hdome A hA).trans hq) ((hdome A' hA').trans hq)
      constructor
      · intro h0 A hA A' hA' hne
        refine (hd A A' hA hA').1 (h0 (mem_image_of_mem _ hA) (mem_image_of_mem _ hA') fun h3 => hne ?_)
        -- records with the same image in a ball are equal
        have near : ∀ B' ∈ q.toLeft, B'.place ⊆ neighbors n Z := fun B' hB =>
          (Lattice.halo_subset _ _).trans ((hdome B' hB).trans hq)
        refine stores_ext (fun i => ?_) (fun i => ?_) (fun i => ?_)
        · have e1 := congr_arg (fun D : Pressure.Stores (S) => D.costs) h3
          constructor
          · intro h4
            obtain ⟨j, hj, hij⟩ := mem_image.mp ((congr_arg (_ ∈ ·) e1).mp (mem_image_of_mem _ h4))
            exact (cell_nest (h := h) (H := H) (hC := hC) (he := he)).point hn Z j i (cost_near (near _ hA') j hj)
              (cost_near (near _ hA) i h4) hij ▸ hj
          · intro h4
            obtain ⟨j, hj, hij⟩ := mem_image.mp ((congr_arg (_ ∈ ·) e1).mpr (mem_image_of_mem _ h4))
            exact (cell_nest (h := h) (H := H) (hC := hC) (he := he)).point hn Z j i (cost_near (near _ hA) j hj)
              (cost_near (near _ hA') i h4) hij ▸ hj
        · have e1 := congr_arg (fun D : Pressure.Stores (S) => D.aisles) h3
          constructor
          · intro h4
            obtain ⟨j, hj, hij⟩ := mem_image.mp ((congr_arg (_ ∈ ·) e1).mp (mem_image_of_mem _ h4))
            exact (link_nest (h := h) (H := H) (hC := hC) (he := he)).point hn Z j i (aisle_near (near _ hA') j hj)
              (aisle_near (near _ hA) i h4) hij ▸ hj
          · intro h4
            obtain ⟨j, hj, hij⟩ := mem_image.mp ((congr_arg (_ ∈ ·) e1).mpr (mem_image_of_mem _ h4))
            exact (link_nest (h := h) (H := H) (hC := hC) (he := he)).point hn Z j i (aisle_near (near _ hA) j hj)
              (aisle_near (near _ hA') i h4) hij ▸ hj
        · have e1 := congr_arg (fun D : Pressure.Stores (S) => D.flags) h3
          constructor
          · intro h4
            obtain ⟨j, hj, hij⟩ := mem_image.mp ((congr_arg (_ ∈ ·) e1).mp (mem_image_of_mem _ h4))
            exact (onfloor (h := h) (H := H) hC he).point hn Z j i (flag_near (near _ hA') j hj)
              (flag_near (near _ hA) i h4) hij ▸ hj
          · intro h4
            obtain ⟨j, hj, hij⟩ := mem_image.mp ((congr_arg (_ ∈ ·) e1).mpr (mem_image_of_mem _ h4))
            exact (onfloor (h := h) (H := H) hC he).point hn Z j i (flag_near (near _ hA) j hj)
              (flag_near (near _ hA') i h4) hij ▸ hj
      · intro h0 D hD D' hD' hne
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hD
        obtain ⟨A', hA', rfl⟩ := mem_image.mp hD'
        exact (hd A A' hA hA').2 (h0 hA hA' fun h3 => hne (h3 ▸ rfl))
    exact ⟨fun h0 => ⟨h1.1 h0.checkpoints, h2.1 h0.crews, Matter.register _⟩,
      fun h0 => ⟨h1.2 h0.checkpoints, h2.2 h0.crews, Matter.register _⟩⟩
  · -- the inputs do not overlap
    unfold Contract.sealed
    rw [own_heads]
    have hd : ∀ i ∈ own q, ∀ j ∈ own q,
        (Disjoint (R.activities.forced (kd i)).support (R.activities.forced (kd j)).support ↔
          Disjoint (R'.activities.forced i).support (R'.activities.forced j).support) := fun i h1 j h2 => by
      rw [(hK i h1).support, (hK j h2).support]
      exact disjoint_image_iff (D := univ.filter fun y => (decreed H).parent y ∈ neighbors n Z)
        (fun a ha b hb hab => hi (mem_filter.mp ha).2 (mem_filter.mp hb).2 hab)
        (fun y hy => mem_filter.mpr ⟨mem_univ _, hsup i h1 y hy⟩)
        (fun y hy => mem_filter.mpr ⟨mem_univ _, hsup j h2 y hy⟩)
    constructor
    · intro h0 i h1 j h2 hne
      exact (hd i h1 j h2).1 (h0 (mem_image_of_mem _ h1) (mem_image_of_mem _ h2) fun h3 => hne (hinj h1 h2 h3))
    · intro h0 a ha b hb hne
      obtain ⟨i, h1, rfl⟩ := mem_image.mp ha
      obtain ⟨j, h2, rfl⟩ := mem_image.mp hb
      exact (hd i h1 j h2).2 (h0 h1 h2 fun h3 => hne (h3 ▸ rfl))
  · -- every required site of an input lies on a recorded plaquette
    unfold Contract.incidence
    rw [own_heads, forall_mem_image]
    refine forall₂_congr fun i h1 => ?_
    rw [(hK i h1).inventory, forall_mem_image]
    refine forall₂_congr fun y hy => ?_
    rw [roster_heads]
    constructor
    · rintro ⟨j₀, hj₀, h2⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hj₀
      rw [touched_cut] at h2
      obtain ⟨w, hw, h3⟩ := mem_image.mp h2
      refine ⟨j, hj, ?_⟩
      have h4 : (decreed H).parent w ∈ neighbors n Z :=
        hq (Matter.range (R := R') (T := T') (l := l) (b := B) q (mem_union_left _ (mem_union_left _
          (mem_biUnion.mpr ⟨j, hj, mem_image_of_mem _ hw⟩))))
      exact hi (hsup i h1 y ((R'.activities.forced i).inventory_sup hy)) h4 h3.symm ▸ hw
    · rintro ⟨j, hj, h2⟩
      refine ⟨_, mem_image_of_mem _ hj, ?_⟩
      rw [touched_cut]; exact mem_image_of_mem _ h2

/-- **A polymer in a ball is admissible on the cover exactly when its image is admissible below.** -/
theorem stands_lift {E : Forest (stepped Q h).ratio} {E' : Forest (stepped Q H).ratio} {X : Coat T E}
    {X' : Coat T' E'} (hx : X'.x = X.x) (hV : X'.V = (L).low.links X.V) (hf : 4 < f.val) (hc : 4 < c.val)
    (hn : 2 * n < c.val) (hq : ground R' T' l X'.B q ⊆ neighbors n Z)
    (ha : ∀ i ∈ q, areas R T l X'.B (heads Q (L) kd r i) = (areas R' T' l X'.B i).image (L).low.cut)
    (hg : Set.InjOn (heads Q (L) kd r) q)
    (hK : ∀ i ∈ own q, ForcedLift (L) R R' i (kd i)) (hinj : Set.InjOn kd (own q)) :
    standsIn X R l (q.image (heads Q (L) kd r)) ↔ standsIn X' R' l q := by
  have hB : X.B = X'.B := by unfold Coat.B; rw [hx]
  have hb := ball_inj (Z := Z) (hC := hC) (he := he) (h := h) (H := H) hn
  unfold standsIn claimed
  rw [hB]
  refine and_congr (spark_image hb hg (fun i hi => (subset_biUnion_of_mem (areas R' T' l X'.B) hi).trans hq)
    ha) (and_congr (troupe_lift hf hn hq hK hinj) ?_)
  rw [ground_heads (L) ha, roster_heads, hV, hx]
  have hflag : ∀ z, z ∈ RG.flags (Pressure.temp X.x) ((L).low.links X.V) ↔
      (L).low.cut z ∈ RG.flags (Pressure.temp X.x) X.V := fun z => flagged hC X.V z hc _
  have e1 : RG.flags (Pressure.temp X.x) X.V ∩ (ground R' T' l X'.B q).image (L).low.cut =
      (RG.flags (Pressure.temp X.x) ((L).low.links X.V) ∩ ground R' T' l X'.B q).image (L).low.cut := by
    ext z
    simp only [mem_inter, mem_image]
    constructor
    · rintro ⟨h1, w, hw, rfl⟩; exact ⟨w, ⟨(hflag w).2 h1, hw⟩, rfl⟩
    · rintro ⟨w, ⟨h1, hw⟩, rfl⟩; exact ⟨(hflag w).1 h1, w, hw, rfl⟩
  rw [e1]
  change image _ _ = image _ _ ↔ _
  have hr : (roster q).flags ⊆ ground R' T' l X'.B q := Matter.range_flags q
  constructor
  · intro h0
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, h1⟩ := mem_image.mp ((congr_arg (_ ∈ ·) h0).mp (mem_image_of_mem _ hz))
      exact hb (hq (hr hw)) (hq (mem_inter.mp hz).2) h1 ▸ hw
    · intro hz
      obtain ⟨w, hw, h1⟩ := mem_image.mp ((congr_arg (_ ∈ ·) h0).mpr (mem_image_of_mem _ hz))
      exact hb (hq (mem_inter.mp hw).2) (hq (hr hz)) h1 ▸ hw
  · intro h0; rw [h0]

end stands
end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.stands_lift
