import CopyKernel

/-! # The part of a cover seen by one localized record

A polymer on the cover contains one lift of a record, not its full preimage. `drop A'` is the image below of a
localized record `A'`. The finite index sets that its activity runs over (fine plaquettes, bonds,
sites and rows near `A'`) are mapped one to one onto the index sets of `drop A'`, as long as
everything stays in a ball smaller than half the period (`region_image`). -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Finset Matrix YM.Wilson
open YM.Push YM.Push.AbsoluteSums YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.ConnectedActivityE6.Channel YM.ConnectedActivityE6.Shell
open YM.Push.AbsoluteSums.Animals YM.ConnectedActivityE6.SliceRows
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Pulse Shell Census
open YM.PhysicalNext.Repeat.Deck.Mint
open YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open scoped Classical

section region
variable {c C : Side} (hc : c.val ∣ C.val) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {q : J → I}
  {root : J → Site C} {u : I → Site c}

/-- The indices whose region meets `W` are mapped one to one onto the indices whose region meets the image. -/
lemma region_image (N : Nest hc q root u) (R' : J → Support C) (R : I → Support c)
    (hR : ∀ j, R (q j) = (R' j).image (splitter hc)) {r n : ℕ}
    (hr : ∀ j, ∀ z ∈ R' j, separation z (root j) ≤ r) {x : Site C} {W : Support C}
    (hW : W ⊆ neighbors n x) (hn : 2 * (n + r) < c.val) :
    (univ.filter fun i => ¬ Disjoint (W.image (splitter hc)) (R i)) =
      (univ.filter fun j => ¬ Disjoint W (R' j)).image q ∧
    Set.InjOn q ((univ.filter fun j => ¬ Disjoint W (R' j) : Finset J) : Set J) ∧
    ∀ j, ¬ Disjoint W (R' j) → separation x (root j) ≤ n + r := by
  have near : ∀ j, ¬ Disjoint W (R' j) → separation x (root j) ≤ n + r := by
    intro j hj
    obtain ⟨z, hz, hj⟩ := not_disjoint_iff.mp hj
    exact (separation_triangle x z _).trans (add_le_add ((neighbors_mem ..).1 (hW hz)) (hr j z hj))
  refine ⟨?_, fun i hi j hj hij => ?_, near⟩
  · ext i
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hi
      obtain ⟨z, hz, hzi⟩ := not_disjoint_iff.mp hi
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      obtain ⟨j, rfl, hj⟩ := N.esc w i
      refine ⟨j, not_disjoint_iff.mpr ⟨w, hw, ?_⟩, rfl⟩
      rw [hR] at hzi
      obtain ⟨v, hv, hvw⟩ := mem_image.mp hzi
      have h1 := hr j v hv
      have h2 : separation (splitter hc w) (u (q j)) ≤ r := by
        rw [← hvw, ← N.footing]; exact (less hc v _).trans h1
      have h3 := separation_triangle v (root j) w
      rw [separation_comm (root j)] at h3
      rwa [← tiniest hc hvw (by omega)]
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨z, hz, hj⟩ := not_disjoint_iff.mp hj
      exact not_disjoint_iff.mpr ⟨_, mem_image_of_mem _ hz, hR j ▸ mem_image_of_mem _ hj⟩
  · exact N.point hn x i j (near i (mem_filter.mp hi).2) (near j (mem_filter.mp hj).2) hij

/-- Sums over such index sets. -/
lemma region_sum (N : Nest hc q root u) (R' : J → Support C) (R : I → Support c)
    (hR : ∀ j, R (q j) = (R' j).image (splitter hc)) {r n : ℕ}
    (hr : ∀ j, ∀ z ∈ R' j, separation z (root j) ≤ r) {x : Site C} {W : Support C}
    (hW : W ⊆ neighbors n x) (hn : 2 * (n + r) < c.val) {f : J → ℝ} {g : I → ℝ}
    (hfg : ∀ j, ¬ Disjoint W (R' j) → f j = g (q j)) :
    (∑ j ∈ univ.filter fun j => ¬ Disjoint W (R' j), f j) =
      ∑ i ∈ univ.filter fun i => ¬ Disjoint (W.image (splitter hc)) (R i), g i := by
  obtain ⟨h1, h2, -⟩ := region_image hc N R' R hR hr hW hn
  rw [h1, sum_image h2]
  exact sum_congr rfl fun j hj => hfg j (mem_filter.mp hj).2

/-- Products over such index sets. -/
lemma region_prod (N : Nest hc q root u) (R' : J → Support C) (R : I → Support c)
    (hR : ∀ j, R (q j) = (R' j).image (splitter hc)) {r n : ℕ}
    (hr : ∀ j, ∀ z ∈ R' j, separation z (root j) ≤ r) {x : Site C} {W : Support C}
    (hW : W ⊆ neighbors n x) (hn : 2 * (n + r) < c.val) {f : J → ℝ} {g : I → ℝ}
    (hfg : ∀ j, ¬ Disjoint W (R' j) → f j = g (q j)) :
    (∏ j ∈ univ.filter fun j => ¬ Disjoint W (R' j), f j) =
      ∏ i ∈ univ.filter fun i => ¬ Disjoint (W.image (splitter hc)) (R i), g i := by
  obtain ⟨h1, h2, -⟩ := region_image hc N R' R hR hr hW hn
  rw [h1, prod_image h2]
  exact prod_congr rfl fun j hj => hfg j (mem_filter.mp hj).2

omit [Fintype I] [Fintype J] [DecidableEq I] in
/-- A labelled family turned by a fixed signed permutation. -/
lemma nest_turn {M : ℕ} (hC : C.val = c.val * M) {q : J → I} {root : J → Site C} {u : I → Site c}
    (N : Nest (divides hC) q root u) (s : Signed) :
    Nest (divides hC) q (fun j => s.act (root j)) (fun i => s.act (u i)) := by
  refine ⟨fun j => ?_, fun x i hi => ?_, fun i j hij h0 => N.firm i j hij (s.act_injective h0)⟩
  · rw [← usual, N.footing]
  · obtain ⟨j, hj, h0⟩ := N.extend (s⁻¹.act x) i (by rw [← usual, ← hi, s.inv_act])
    exact ⟨j, hj, by rw [h0, ← Signed.act_mul, mul_inv_cancel, Signed.act_one]⟩

end region

variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}

/-- The image below of a record on the cover. -/
def drop (V : Lace h H M) (A : Pressure.Stores (stepped Q H)) : Pressure.Stores (stepped Q h) where
  costs := A.costs.image (curr V.high.cut)
  aisles := A.aisles.image (curr V.low.cut)
  flags := A.flags.image V.low.cut

variable {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

lemma drop_place (A : Pressure.Stores (stepped Q H)) :
    (drop (L) A : Pressure.Stores (stepped Q h)).place = A.place.image (L).low.cut := by
  unfold Pressure.Stores.place drop
  rw [image_union, image_union, biUnion_image, biUnion_image, image_biUnion, image_biUnion]
  refine congr_arg₂ (· ∪ ·) (congr_arg₂ (· ∪ ·) ?_ ?_) rfl
  · exact biUnion_congr rfl fun i _ => Lifts.startPos_cut (hC := hC) (he := he) i
  · exact biUnion_congr rfl fun i _ => Lifts.pinPos_cut (h := h) (H := H) (hC := hC) (he := he) i

lemma drop_dome (A : Pressure.Stores (stepped Q H)) (n : ℕ) :
    (drop (L) A : Pressure.Stores (stepped Q h)).dome n = (A.dome n).image (L).low.cut := by
  unfold Pressure.Stores.dome
  rw [drop_place]; exact ringed hC _ n

/-- Labels of a record that are close are equal if their images are. -/
lemma drop_mem {I J : Type} [DecidableEq I] {q : J → I} {root : J → Site C} {u : I → Site c}
    (N : Nest (divides hC) q root u) {n : ℕ} (hn : 2 * n < c.val) {x : Site C} {B : Finset J}
    (hB : ∀ j ∈ B, separation x (root j) ≤ n) {j : J} (hj : separation x (root j) ≤ n) :
    q j ∈ B.image q ↔ j ∈ B := by
  constructor
  · intro h0
    obtain ⟨i, hi, hij⟩ := mem_image.mp h0
    exact N.point hn x i j (hB i hi) hj hij ▸ hi
  · exact mem_image_of_mem _

section places
variable {A : Pressure.Stores (stepped Q H)} {n : ℕ} {x : Site C} (hA : A.place ⊆ neighbors n x)
include hA

omit hA in
lemma parent_mem (i : Cell F) : (decreed H).parent i.1 ∈ startPos (Y) i := Packets.contains (Y) (.inl i)

lemma cost_near (i : Cell F) (hi : i ∈ A.costs) : separation x ((decreed H).parent i.1) ≤ n :=
  (neighbors_mem ..).1 (hA (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨i, hi, parent_mem i⟩))))

lemma aisle_near (i : Bond C) (hi : i ∈ A.aisles) : separation x i.1 ≤ n :=
  (neighbors_mem ..).1 (hA (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_insert_self _ _⟩))))

lemma flag_near (i : Site C) (hi : i ∈ A.flags) : separation x i ≤ n :=
  (neighbors_mem ..).1 (hA (mem_union_right _ hi))
end places

variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {p : ℝ}
  {E : Forest (stepped Q h).ratio} {E' : Forest (stepped Q H).ratio}
  {X : Coat T E} {X' : Coat T' E'}

/-- Smooth cut-offs on the active bonds. -/
lemma Paired.cone (A : Paired hC he K p X X') (a : ℝ) (u : Directions G f) (i : Bond F) :
    X'.cone a (Deck.light (L).high.cut u) i = X.cone a u (curr (L).high.cut i) := by
  unfold Coat.cone Coat.t; rw [A.reached, A.equal, A.clips]; rfl

/-- Bonds, with the ends of a bond as its region. -/
lemma bond_nest : Nest (divides hC) (curr (L).high.cut (X := Axis)) (atEdge (Y)) (atEdge (S)) :=
  (Deck.footing (h := h) (H := H) hC he).pr

lemma bond_reach (j : Bond F) : ∀ z ∈ ends (Y) j, separation z (atEdge (Y) j) ≤ 1 := fun _ hz => stride j hz

lemma Paired.plaza_iff (A : Paired hC he K p X X') (W : Support C) (i : Bond F) :
    i ∈ X'.plaza W ↔ i ∈ (univ.filter fun j => ¬ Disjoint W (ends (Y) j)) ∧ X.Hot (curr (L).high.cut i) := by
  unfold Coat.plaza; simp only [mem_filter, mem_univ, true_and]; rw [A.hot, and_comm]

/-- The active bonds near `W` are mapped one to one to the active bonds near its image. -/
lemma Paired.plaza (A : Paired hC he K p X X') {W : Support C} {n : ℕ} {x : Site C}
    (hW : W ⊆ neighbors n x) (hn : 2 * (n + 1) < c.val) :
    X.plaza (W.image (L).low.cut) = (X'.plaza W).image (curr (L).high.cut) ∧
      Set.InjOn (curr (L).high.cut (X := Axis)) (X'.plaza W : Set (Bond F)) := by
  obtain ⟨h1, h2, -⟩ := region_image (divides hC) (bond_nest (Q := Q) (hC := hC) (he := he) (h := h) (H := H))
    (ends (Y)) (ends (S)) (fun j => finish_point (hC := hC) (he := he) (Q := Q) j) (bond_reach (Q := Q)) hW hn
  refine ⟨?_, fun i hi j hj => h2 ((A.plaza_iff W i).1 hi).1 ((A.plaza_iff W j).1 hj).1⟩
  ext i
  rw [mem_image]
  constructor
  · intro hi
    obtain ⟨-, hi, hd⟩ := mem_filter.mp hi
    have : i ∈ (univ.filter fun i => ¬ Disjoint (W.image (L).low.cut) (ends (S) i)) :=
      mem_filter.mpr ⟨mem_univ _, hd⟩
    rw [show (univ.filter fun i => ¬ Disjoint (W.image (L).low.cut) (ends (S) i)) = _ from h1] at this
    obtain ⟨j, hj, rfl⟩ := mem_image.mp this
    exact ⟨j, (A.plaza_iff W j).2 ⟨hj, hi⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hj, hi⟩ := (A.plaza_iff W j).1 hj
    have : curr (L).high.cut j ∈ (univ.filter fun i => ¬ Disjoint (W.image (L).low.cut) (ends (S) i)) := by
      rw [show (univ.filter fun i => ¬ Disjoint (W.image (L).low.cut) (ends (S) i)) = _ from h1]
      exact mem_image_of_mem _ hj
    exact mem_filter.mpr ⟨mem_univ _, hi, (mem_filter.mp this).2⟩

/-- The product of cut-offs near `W`. -/
lemma Paired.enforce (A : Paired hC he K p X X') {W : Support C} {n : ℕ} {x : Site C}
    (hW : W ⊆ neighbors n x) (hn : 2 * (n + 1) < c.val) (a : ℝ) (u : Directions G f) :
    X'.enforce a (Deck.light (L).high.cut u) (X'.plaza W) = X.enforce a u (X.plaza (W.image (L).low.cut)) := by
  obtain ⟨h1, h2⟩ := A.plaza hW hn
  rw [h1]; unfold Coat.enforce; rw [prod_image h2]
  exact prod_congr rfl fun i _ => A.cone a u i

end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.region_image
#print axioms YangMills.Locality.Source.drop_dome
#print axioms YangMills.Locality.Source.Paired.enforce
