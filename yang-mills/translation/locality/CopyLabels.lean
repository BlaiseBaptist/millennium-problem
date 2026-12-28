import CopyLift

/-! # The labels in a ball on the two tori

`labels_inj`, `labels_onto`: the labels with support in the ball about `x` on the cover correspond one to one to the
labels with support in the ball about the image of `x`. For the inputs `E`, `K` this is a hypothesis on the incoming
activities (`InputCopy`), needed only for inputs that are not zero; for all other labels it is proved. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Finset Matrix YM.Wilson
open YM.Push YM.Push.AbsoluteSums YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.ConnectedActivityE6.Channel YM.ConnectedActivityE6.Shell
open YM.Push.AbsoluteSums.Animals YM.ConnectedActivityE6.SliceRows
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Pulse Shell Census Matter Footprint
open YM.PhysicalNext.Repeat.Deck.Mint Itinerary
open YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open scoped Classical

lemma sum_map_inj {α β γ δ : Type*} {g : α → γ} {k : β → δ} {i j : α ⊕ β} (h : Sum.map g k i = Sum.map g k j)
    (hg : ∀ a b, i = .inl a → j = .inl b → g a = g b → a = b)
    (hk : ∀ a b, i = .inr a → j = .inr b → k a = k b → a = b) : i = j := by
  rcases i with a | a <;> rcases j with b | b
  · exact congr_arg _ (hg a b rfl rfl (Sum.inl_injective h))
  · simp at h
  · simp at h
  · exact congr_arg _ (hk a b rfl rfl (Sum.inr_injective h))

variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
variable {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

variable {n : ℕ} {x : Site C}

/-- **The incoming activities in a ball match**: inputs that are not zero and whose support lies in the ball about
`x` are lifts of inputs below, one to one, and every input below in the ball about the image of `x` is reached. -/
structure InputCopy (V : Lace h H M) (R : RG.Rep G f) (R' : RG.Rep G F) (n : ℕ) (x : Site C) (ke kd : ℕ → ℕ) :
    Prop where
  forced : ∀ j, R'.activities.K j ≠ 0 → (∀ v ∈ (R'.activities.forced j).support, (decreed H).parent v ∈ neighbors n x) →
    ForcedLift V R R' j (kd j)
  forced_inj : ∀ i j, R'.activities.K i ≠ 0 → R'.activities.K j ≠ 0 →
    (∀ v ∈ (R'.activities.forced i).support, (decreed H).parent v ∈ neighbors n x) →
    (∀ v ∈ (R'.activities.forced j).support, (decreed H).parent v ∈ neighbors n x) → kd i = kd j → i = j
  forced_onto : ∀ i, R.activities.K i ≠ 0 →
    (∀ v ∈ (R.activities.forced i).support, (decreed h).parent v ∈ neighbors n (V.low.cut x)) →
    ∃ j, kd j = i ∧ R'.activities.K j ≠ 0 ∧
      ∀ v ∈ (R'.activities.forced j).support, (decreed H).parent v ∈ neighbors n x
  regular : ∀ j, R'.activities.E j ≠ 0 → (∀ v ∈ (R'.activities.reg j).support, (decreed H).parent v ∈ neighbors n x) →
    RegularLift V R R' j (ke j)
  regular_inj : ∀ i j, R'.activities.E i ≠ 0 → R'.activities.E j ≠ 0 →
    (∀ v ∈ (R'.activities.reg i).support, (decreed H).parent v ∈ neighbors n x) →
    (∀ v ∈ (R'.activities.reg j).support, (decreed H).parent v ∈ neighbors n x) → ke i = ke j → i = j
  regular_onto : ∀ i, R.activities.E i ≠ 0 →
    (∀ v ∈ (R.activities.reg i).support, (decreed h).parent v ∈ neighbors n (V.low.cut x)) →
    ∃ j, ke j = i ∧ R'.activities.E j ≠ 0 ∧
      ∀ v ∈ (R'.activities.reg j).support, (decreed H).parent v ∈ neighbors n x

/-- Inputs without activities match. -/
lemma InputCopy.of_zero (V : Lace h H M) {R : RG.Rep G f} {R' : RG.Rep G F} (h1 : R.activities.K = 0)
    (h2 : R.activities.E = 0) (h3 : R'.activities.K = 0) (h4 : R'.activities.E = 0) (n : ℕ) (x : Site C) :
    InputCopy V R R' n x id id where
  forced j h0 := (h0 (congr_fun h3 j)).elim
  forced_inj i _ h0 := (h0 (congr_fun h3 i)).elim
  forced_onto i h0 := (h0 (congr_fun h1 i)).elim
  regular j h0 := (h0 (congr_fun h4 j)).elim
  regular_inj i _ h0 := (h0 (congr_fun h4 i)).elim
  regular_onto i h0 := (h0 (congr_fun h2 i)).elim

/-- A label that is not one of the vanishing inputs. -/
structure Alive {c f : Side} {S₀ : StepData c f} (R : RG.Rep G f) (i : Head S₀) : Prop where
  forced : ∀ j, i = .inr (.inl j) → R.activities.K j ≠ 0
  regular : ∀ j, i = .inr (.inr (.inl (.inl (.inl j)))) → R.activities.E j ≠ 0

/-! ## Supports contain the roots -/

section roots
variable {c f : Side} {R : RG.Rep G f} {l B : ℕ} {W : Support c}

lemma forced_root {S₀ : StepData c f} {j : ℕ} (hW : Raw.forcedFoot S₀.ratio l B R j ⊆ W) :
    ∀ v ∈ (R.activities.forced j).support, S₀.ratio.parent v ∈ W :=
  fun _ hv => hW (mem_enlargement _ (mem_inspected hv))

lemma regular_root {S₀ : StepData c f} {j : ℕ} (hW : Raw.regularFoot S₀.ratio l B R j ⊆ W) :
    ∀ v ∈ (R.activities.reg j).support, S₀.ratio.parent v ∈ W :=
  fun _ hv => hW (mem_enlargement _ (mem_inspected hv))

lemma atom_root {q : Ratio c f} {D : ℕ} {A : ℕ → Atom G D} {i : Raw.Trans f} (hW : Raw.atomFoot q l B A i ⊆ W) :
    i.1.act (q.parent i.2.1) ∈ W := by
  refine hW ?_
  rw [← affine_zero]
  refine mem_image_of_mem _ (mem_enlargement _ (mem_inspected ?_))
  rw [Paths.atom_foot]; exact mem_insert_self _ _

lemma both_root {q : Ratio c f} {T : PathData G} {i : Raw.Pairs f} (hW : Raw.bothFoot q l B T i ⊆ W) :
    i.1.act (q.parent i.2.2.1) ∈ W := by
  refine hW ?_
  rw [← affine_zero]
  exact mem_image_of_mem _ (mem_enlargement _ (mem_union_right _ (mem_insert_self _ _)))

lemma sleeve_root {S₀ : StepData c f} {t : Miniature c f} (hW : Coat.sleeve S₀ B l t ⊆ W) : Coat.caption S₀ t ∈ W := by
  refine hW ?_
  rcases t with t | t | t
  · exact (neighbors_mem ..).mpr (by rw [show Coat.caption S₀ (.inl t) = rowSite S₀ t from rfl, separation_self]; omega)
  · exact city S₀ l B t
  · exact city S₀ l B t
end roots

/-! ## One to one -/

lemma trans_inj (hn : 2 * n < c.val) {i j : Raw.Trans F} (hi : seat H i.1 i.2.1 ∈ neighbors n x)
    (hj : seat H j.1 j.2.1 ∈ neighbors n x) (hij : turn_down (L) i = turn_down (L) j) : i = j := by
  obtain ⟨s, v, k⟩ := i
  obtain ⟨s', v', k'⟩ := j
  have h1 := (fonts (hC := hC) _ _ _ (Deck.footing (h := h) (H := H) hC he)).point hn x (s, v) (s', v')
    ((neighbors_mem ..).1 hi) ((neighbors_mem ..).1 hj)
    (Prod.ext (congr_arg (fun t => t.1) hij) (congr_arg (fun t => t.2.1) hij))
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h1
  exact Prod.ext rfl (Prod.ext rfl (congr_arg (fun t => t.2.2) hij))

lemma pair_inj (hn : 2 * n < c.val) {i j : Raw.Pairs F} (hi : seat H i.1 i.2.2.1 ∈ neighbors n x)
    (hj : seat H j.1 j.2.2.1 ∈ neighbors n x) (hij : pairDown (L).high.cut i = pairDown (L).high.cut j) : i = j := by
  obtain ⟨s, r, v, k⟩ := i
  obtain ⟨s', r', v', k'⟩ := j
  have h1 := (fonts (hC := hC) _ _ _ (Deck.footing (h := h) (H := H) hC he)).point hn x (s, v) (s', v')
    ((neighbors_mem ..).1 hi) ((neighbors_mem ..).1 hj)
    (Prod.ext (congr_arg (fun t => t.1) hij) (congr_arg (fun t => t.2.2.1) hij))
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h1
  exact Prod.ext rfl (Prod.ext (congr_arg (fun t => t.2.1) hij) (Prod.ext rfl (congr_arg (fun t => t.2.2.2) hij)))

lemma pair_low_inj (hn : 2 * n < c.val) {i j : Raw.Pairs C} (hi : i.1.act i.2.2.1 ∈ neighbors n x)
    (hj : j.1.act j.2.2.1 ∈ neighbors n x) (hij : pairDown (L).low.cut i = pairDown (L).low.cut j) : i = j := by
  obtain ⟨s, r, v, k⟩ := i
  obtain ⟨s', r', v', k'⟩ := j
  have h1 := (fonts (hC := hC) _ _ _ (onfloor (h := h) (H := H) hC he)).point hn x (s, v) (s', v')
    ((neighbors_mem ..).1 hi) ((neighbors_mem ..).1 hj)
    (Prod.ext (congr_arg (fun t => t.1) hij) (congr_arg (fun t => t.2.2.1) hij))
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h1
  exact Prod.ext rfl (Prod.ext (congr_arg (fun t => t.2.1) hij) (Prod.ext rfl (congr_arg (fun t => t.2.2.2) hij)))

lemma edge_inj (hn : 2 * n < c.val) {i j : Bond F} (hi : atEdge (Y) i ∈ neighbors n x)
    (hj : atEdge (Y) j ∈ neighbors n x) (hij : curr (L).high.cut i = curr (L).high.cut j) : i = j :=
  (bond_nest (Q := Q) (hC := hC) (he := he) (h := h) (H := H)).point hn x i j ((neighbors_mem ..).1 hi)
    ((neighbors_mem ..).1 hj) hij

lemma path_inj (hn : 2 * n < c.val) (B l : ℕ) : ∀ {m : ℕ} (i j : Bond F) (k k' : Itinerary F m),
    visited (Y) B l i k ⊆ neighbors n x → visited (Y) B l j k' ⊆ neighbors n x →
    pathDown (curr (L).high.cut) k = pathDown (curr (L).high.cut) k' → k = k'
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, i, j, k, k', hi, hj, hij => by
    have h1 : next k = next k' := edge_inj (Q := Q) (hC := hC) (he := he) (h := h) hn
      (hi (mem_union_right _ (cities (Y) l B _ (after k)))) (hj (mem_union_right _ (cities (Y) l B _ (after k'))))
      (congr_arg Prod.fst hij)
    have h2 : after k = after k' := path_inj hn B l (next k) (next k') _ _ ((subset_union_right).trans hi)
      ((subset_union_right).trans hj) (congr_arg Prod.snd hij)
    exact Prod.ext h1 h2

lemma ledger_inj (hn : 2 * n < c.val) (B l : ℕ) {u : ℕ} {i j : Ledger F u}
    (hi : receipt (Y) B l u i ⊆ neighbors n x) (hj : receipt (Y) B l u j ⊆ neighbors n x)
    (hij : ledgerDown (curr (L).high.cut) i = ledgerDown (curr (L).high.cut) j) : i = j := by
  obtain ⟨m, i, k⟩ := i
  obtain ⟨m', j, k'⟩ := j
  obtain rfl : m = m' := congr_arg Sigma.fst hij
  have h0 : ((curr (L).high.cut i, pathDown (curr (L).high.cut) k) : Bond f × Itinerary f (m + u)) =
      (curr (L).high.cut j, pathDown (curr (L).high.cut) k') := eq_of_heq (Sigma.mk.inj hij).2
  have h1 := edge_inj (Q := Q) (hC := hC) (he := he) (h := h) hn (hi (cities (Y) l B i k)) (hj (cities (Y) l B j k'))
    (congr_arg Prod.fst h0)
  have h2 := path_inj (hC := hC) (he := he) (h := h) hn B l i j k k' hi hj (congr_arg Prod.snd h0)
  rw [h1, h2]

/-- The warnings, with their site. -/
lemma alarm_nest : Nest (divides hC) (Sum.map (panicDown (L)) (curr (L).high.cut)) (shouting (Y)) (shouting (S)) := by
  have h1 := cell_nest (h := h) (H := H) (hC := hC) (he := he)
  have h2 := link_nest (h := h) (H := H) (hC := hC) (he := he)
  have h3 := onfloor (h := h) (H := H) hC he
  have h4 := Deck.footing (h := h) (H := H) hC he
  exact (h1.sum (h2.sum (h2.sum (h3.sum h4)))).sum (bond_nest (Q := Q) (hC := hC) (he := he) (h := h) (H := H))

lemma store_inj (hn : 2 * n < c.val) (l B : ℕ) {A A' : Pressure.Stores (Y)} (hA : A.dome (l * B) ⊆ neighbors n x)
    (hA' : A'.dome (l * B) ⊆ neighbors n x) (h0 : drop (L) A = drop (L) A') : A = A' := by
  have near : ∀ D : Pressure.Stores (Y), D.dome (l * B) ⊆ neighbors n x → ∀ i ∈ Packets.seeds (Y) D,
      separation x (Packets.anchor (Y) i) ≤ n := fun D hD i hi => (neighbors_mem ..).1 (hD (by
    rw [← Packets.support_reads]; exact mem_biUnion.mpr ⟨i, hi, Packets.contained (Y) l B i⟩))
  have h1 : (Packets.seeds (Y) A).image (seedCut Q (L)) = (Packets.seeds (Y) A').image (seedCut Q (L)) := by
    rw [← seeds_drop, ← seeds_drop, h0]
  have hs := seed_nest (Q := Q) (hC := hC) (he := he) (h := h) (H := H)
  have h2 : Packets.seeds (Y) A = Packets.seeds (Y) A' := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, hij⟩ := mem_image.mp (h1 ▸ mem_image_of_mem (seedCut Q (L)) hi)
      exact hs.point hn x j i (near A' hA' j hj) (near A hA i hi) hij ▸ hj
    · intro hi
      obtain ⟨j, hj, hij⟩ := mem_image.mp (h1.symm ▸ mem_image_of_mem (seedCut Q (L)) hi)
      exact hs.point hn x j i (near A hA j hj) (near A' hA' i hi) hij ▸ hj
  rw [← Packets.store_seeds (Y) A, h2, Packets.store_seeds]

variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {R : RG.Rep G f} {R' : RG.Rep G F}

/-- **Labels in the ball are told apart by their images.** -/
theorem labels_inj {ke kd : ℕ → ℕ} (I : InputCopy (L) R R' n x ke kd) (hn : 2 * n < c.val) (l B : ℕ) {i j : Head (Y)}
    (hi : areas R' T' l B i ⊆ neighbors n x) (hj : areas R' T' l B j ⊆ neighbors n x)
    (ai : Alive R' i) (aj : Alive R' j)
    (hij : heads Q (L) kd (labels (L) ke) i = heads Q (L) kd (labels (L) ke) j) : i = j := by
  refine sum_map_inj hij (fun a b e1 e2 k1 => ?_) fun a b e1 e2 k1 => ?_
  · subst e1; subst e2; exact store_inj hn l B hi hj k1
  refine sum_map_inj k1 (fun i j e3 e4 k2 => ?_) fun i j e3 e4 k2 => ?_
  · subst e3; subst e4; subst e1; subst e2
    exact I.forced_inj i j (ai.forced i rfl) (aj.forced j rfl) (forced_root hi) (forced_root hj) k2
  refine sum_map_inj k2 (fun a b e5 e6 k3 => ?_) fun a b e5 e6 k3 => ?_
  swap
  · subst e5; subst e6; subst e3; subst e4; subst e1; subst e2
    exact (alarm_nest (Q := Q) (hC := hC) (he := he) (h := h) (H := H)).point hn x a b
      ((neighbors_mem ..).1 (hi (crucial (Y) a B l))) ((neighbors_mem ..).1 (hj (crucial (Y) b B l))) k3
  refine sum_map_inj k3 (fun i j e7 e8 k4 => ?_) fun i j e7 e8 k4 => ?_
  · refine sum_map_inj k4 (fun a b e9 e10 k5 => ?_) fun a b e9 e10 k5 => ?_
    · subst e9; subst e10; subst e7; subst e8; subst e5; subst e6; subst e3; subst e4; subst e1; subst e2
      exact I.regular_inj a b (ai.regular a rfl) (aj.regular b rfl) (regular_root hi) (regular_root hj) k5
    subst e9; subst e10; subst e7; subst e8; subst e5; subst e6; subst e3; subst e4; subst e1; subst e2
    refine sum_map_inj k5 (fun i j e1 e2 k6 => ?_) fun a₁ b₁ e1 e2 k6 => ?_
    · subst e1; subst e2; exact trans_inj hn (atom_root hi) (atom_root hj) k6
    subst e1; subst e2
    refine sum_map_inj k6 (fun i j e1 e2 k7 => ?_) fun a₂ b₂ e1 e2 k7 => ?_
    · subst e1; subst e2; exact trans_inj hn (atom_root hi) (atom_root hj) k7
    subst e1; subst e2
    refine sum_map_inj k7 (fun i j e1 e2 k8 => ?_) fun a₃ b₃ e1 e2 k8 => ?_
    · subst e1; subst e2; exact trans_inj hn (atom_root hi) (atom_root hj) k8
    subst e1; subst e2
    refine sum_map_inj k8 (fun i j e1 e2 k9 => ?_) fun i j e1 e2 k9 => ?_
    · subst e1; subst e2; exact pair_inj hn (both_root hi) (both_root hj) k9
    · subst e1; subst e2
      have r1 := both_root (q := Raw.atOne C) hi
      have r2 := both_root (q := Raw.atOne C) hj
      rw [Raw.parent_one] at r1 r2
      exact pair_low_inj (h := h) (H := H) hn r1 r2 k9
  refine sum_map_inj k4 (fun a b e9 e10 k5 => ?_) fun a b e9 e10 k5 => ?_
  · subst e9; subst e10; subst e7; subst e8; subst e5; subst e6; subst e3; subst e4; subst e1; subst e2
    exact (swans (Q := Q) (hC := hC) (H := H) (h := h) (he := he)).point hn x a b
      ((neighbors_mem ..).1 (hi (sleeve_root (Finset.Subset.refl _))))
      ((neighbors_mem ..).1 (hj (sleeve_root (Finset.Subset.refl _)))) k5
  subst e9; subst e10; subst e7; subst e8; subst e5; subst e6; subst e3; subst e4; subst e1; subst e2
  refine sum_map_inj k5 (fun i j e1 e2 k6 => ?_) fun a₁ b₁ e1 e2 k6 => ?_
  · subst e1; subst e2; exact ledger_inj hn B l hi hj k6
  subst e1; subst e2
  refine sum_map_inj k6 (fun i j e1 e2 k7 => ?_) fun a₂ b₂ e1 e2 k7 => ?_
  · subst e1; subst e2; exact ledger_inj hn B l hi hj k7
  subst e1; subst e2
  refine sum_map_inj k7 (fun i j e1 e2 k8 => ?_) fun a₃ b₃ e1 e2 k8 => ?_
  · subst e1; subst e2; exact ledger_inj hn B l hi hj k8
  subst e1; subst e2
  refine sum_map_inj k8 (fun i j e1 e2 k9 => ?_) fun i j e1 e2 k9 => ?_
  · subst e1; subst e2
    exact edge_inj (Q := Q) (hC := hC) (he := he) (h := h) hn (hi (city (Y) l B i)) (hj (city (Y) l B j)) k9
  · subst e1; subst e2; exact ledger_inj hn B l hi hj k9

/-! ## Onto -/

lemma town_up {B l : ℕ} (hbig : 2 * (n + l * B + 1) < c.val) (b : Bond f)
    (hb : town (S) B l b ⊆ neighbors n ((L).low.cut x)) :
    ∃ b', curr (L).high.cut b' = b ∧ town (Y) B l b' ⊆ neighbors n x := by
  obtain ⟨b', rfl, h1⟩ := (bond_nest (Q := Q) (hC := hC) (he := he) (h := h) (H := H)).esc x b
  refine ⟨b', rfl, fun z hz => ?_⟩
  have h2 := (neighbors_mem ..).1 (hb (city (S) l B _))
  refine stay hC (m := n + l * B + 1) ?_ hbig (hb ?_)
  · have h3 := checking (Y) l B b' z hz
    have h4 := separation_triangle x (atEdge (Y) b') z
    change _ = separation ((L).low.cut x) _ at h1
    rw [← h1] at h2; omega
  · rw [town_cut]; exact mem_image_of_mem _ hz

lemma path_up {B l : ℕ} (hbig : 2 * (n + l * B + 1) < c.val) : ∀ {m : ℕ} (i : Bond f) (k : Itinerary f m),
    visited (S) B l i k ⊆ neighbors n ((L).low.cut x) →
    ∃ i' k', curr (L).high.cut i' = i ∧ pathDown (curr (L).high.cut) k' = k ∧
      visited (Y) B l i' k' ⊆ neighbors n x
  | 0, i, _, hi => by
    obtain ⟨i', h1, h2⟩ := town_up (hC := hC) (he := he) (H := H) hbig i hi
    exact ⟨i', (), h1, rfl, h2⟩
  | _ + 1, i, k, hi => by
    obtain ⟨i', h1, h2⟩ := town_up (hC := hC) (he := he) (H := H) hbig i ((subset_union_left).trans hi)
    obtain ⟨j, k', h3, h4, h5⟩ := path_up hbig (next k) (after k) ((subset_union_right).trans hi)
    exact ⟨i', bank j k', h1, Prod.ext h3 h4, union_subset h2 h5⟩

lemma ledger_up {B l u : ℕ} (hbig : 2 * (n + l * B + 1) < c.val) (k : Ledger f u)
    (hk : receipt (S) B l u k ⊆ neighbors n ((L).low.cut x)) :
    ∃ k', ledgerDown (curr (L).high.cut) k' = k ∧ receipt (Y) B l u k' ⊆ neighbors n x := by
  obtain ⟨m, i, k⟩ := k
  obtain ⟨i', k', rfl, rfl, h1⟩ := path_up (hC := hC) (he := he) (H := H) hbig i k hk
  exact ⟨⟨m, i', k'⟩, rfl, h1⟩

lemma store_up {B l : ℕ} (hbig : 2 * (n + l * B + 1) < c.val) (A : Pressure.Stores (S))
    (hA : A.dome (l * B) ⊆ neighbors n ((L).low.cut x)) :
    ∃ A', drop (L) A' = A ∧ A'.dome (l * B) ⊆ neighbors n x := by
  have hs := seed_nest (Q := Q) (hC := hC) (he := he) (h := h) (H := H)
  choose g hg h1 using fun i => hs.esc x i
  let A' := Packets.store (Y) ((Packets.seeds (S) A).image g)
  have e : drop (L) A' = A := by
    rw [← Packets.store_seeds (S) (drop (L) A'), seeds_drop, Packets.seeds_store, image_image,
      show seedCut Q (L) ∘ g = id from funext hg, image_id, Packets.store_seeds]
  refine ⟨A', e, fun z hz => ?_⟩
  refine stay hC (m := n + l * B + 1) ?_ hbig (hA ?_)
  · rw [← Packets.support_reads, Packets.seeds_store] at hz
    obtain ⟨i, hi, h2⟩ := mem_biUnion.mp hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    have h3 : separation ((L).low.cut x) (Packets.anchor (S) j) ≤ n := (neighbors_mem ..).1 (hA (by
      rw [← Packets.support_reads]; exact mem_biUnion.mpr ⟨j, hj, Packets.contained (S) l B j⟩))
    have h4 := Packets.price_skin (Y) l B (g j) z h2
    have h5 := separation_triangle x (Packets.anchor (Y) (g j)) z
    have h6 := h1 j
    change _ = separation ((L).low.cut x) _ at h6
    omega
  · rw [← e, drop_dome]; exact mem_image_of_mem _ hz

/-- The enlarged support of an input whose own support is near. -/
lemma input_stay {l B : ℕ} (hbig : 2 * (n + l * B + 5) < c.val) {J : Support F}
    (hJ : ∀ v ∈ J, (decreed H).parent v ∈ neighbors n x)
    (him : (enlargement (decreed H) l B (RG.inspected J)).image (L).low.cut ⊆ neighbors n ((L).low.cut x)) :
    enlargement (decreed H) l B (RG.inspected J) ⊆ neighbors n x := by
  intro z hz
  refine stay hC (m := n + l * B + 5) ?_ hbig (him (mem_image_of_mem _ hz))
  obtain ⟨v, hv, h1⟩ := enlargement_near _ hz
  obtain ⟨w, hw, h2⟩ := inspected_near hv
  have h3 := (neighbors_mem ..).1 (hJ w hw)
  have h4 := (Work.E04.parent_separation (decreed H) w v).trans (Nat.add_le_add_right h2 1)
  have h5 := separation_triangle ((decreed H).parent w) ((decreed H).parent v) z
  have h6 := separation_triangle x ((decreed H).parent w) z
  omega

/-- **Every label below in the ball about the image of `x` is the image of a label in the ball about `x`.** -/
theorem labels_onto {ke kd : ℕ → ℕ} (I : InputCopy (L) R R' n x ke kd) (J : SameInput R R') (hT : T' = re T)
    (hf : 4 < f.val) {l B : ℕ} (hB : 0 < B) (hbig : 2 * (n + l * B + B + 5) < c.val) (i : Head (S))
    (hi : areas R T l B i ⊆ neighbors n ((L).low.cut x)) (ai : Alive R i) :
    ∃ i', heads Q (L) kd (labels (L) ke) i' = i ∧ areas R' T' l B i' ⊆ neighbors n x ∧ Alive R' i' := by
  have dull : ∀ i' : Head (Y), (∀ j, i' ≠ .inr (.inl j)) → (∀ j, i' ≠ .inr (.inr (.inl (.inl (.inl j))))) →
      Alive R' i' := fun i' h1 h2 => ⟨fun j hj => (h1 j hj).elim, fun j hj => (h2 j hj).elim⟩
  rcases i with i | i | ((i | i | i | i | i | i) | i | (i | i | i | i | i)) | i
  · obtain ⟨A', rfl, h1⟩ := store_up (hC := hC) (he := he) (H := H) (l := l) (B := B) (by omega) i hi
    exact ⟨.inl A', rfl, h1, dull _ (by simp) (by simp)⟩
  · obtain ⟨j, rfl, h1, h2⟩ := I.forced_onto i (ai.forced i rfl) (forced_root (S₀ := S) hi)
    refine ⟨.inr (.inl j), rfl, ?_, fun k hk => ?_, fun k hk => by simp at hk⟩
    · refine input_stay (l := l) (B := B) (hC := hC) (he := he) (h := h) (by omega) h2 ?_
      have := forcedFoot_cut (hC := hC) (he := he) hf (I.forced j h1 h2) l B
      rw [show (enlargement (decreed H) l B _).image _ = _ from this.symm]; exact hi
    · obtain rfl : j = k := Sum.inl_injective (Sum.inr_injective hk); exact h1
  · obtain ⟨j, rfl, h1, h2⟩ := I.regular_onto i (ai.regular i rfl) (regular_root (S₀ := S) hi)
    refine ⟨.inr (.inr (.inl (.inl (.inl j)))), rfl, ?_, fun k hk => by simp at hk, fun k hk => ?_⟩
    · refine input_stay (l := l) (B := B) (hC := hC) (he := he) (h := h) (by omega) h2 ?_
      have h3 : enlargement (decreed h) l B (RG.inspected (R.activities.reg (ke j)).support) =
        (enlargement (decreed H) l B (RG.inspected (R'.activities.reg j).support)).image (L).low.cut := by
        rw [(I.regular j h1 h2).support, inspected_cut hf]; exact enlargement_cut (hC := hC) (he := he) l B _
      rw [← h3]; exact hi
    · simp only [Sum.inr.injEq, Sum.inl.injEq] at hk; exact hk ▸ h1
  · obtain ⟨j, rfl, h1⟩ := atom_lift (hC := hC) (he := he) (H := H) (l := l) (B := B) (by omega) hf R.path.cubic i hi
    exact ⟨.inr (.inr (.inl (.inl (.inr (.inl j))))), rfl, by rw [← J.path] at h1; exact h1, dull _ (by simp) (by simp)⟩
  · obtain ⟨j, rfl, h1⟩ := atom_lift (hC := hC) (he := he) (H := H) (l := l) (B := B) (by omega) hf R.path.quartic i hi
    exact ⟨.inr (.inr (.inl (.inl (.inr (.inr (.inl j)))))), rfl, by rw [← J.path] at h1; exact h1,
      dull _ (by simp) (by simp)⟩
  · obtain ⟨j, rfl, h1⟩ := atom_lift (hC := hC) (he := he) (H := H) (l := l) (B := B) (by omega) hf R.path.loop i hi
    exact ⟨.inr (.inr (.inl (.inl (.inr (.inr (.inr (.inl j))))))), rfl, by rw [← J.path] at h1; exact h1,
      dull _ (by simp) (by simp)⟩
  · obtain ⟨j, rfl, h1⟩ := both_lift (hC := hC) (he := he) (H := H) (l := l) (B := B) hbig R.path i hi fun j => by
      have := space_cut (hC := hC) (he := he) (Q := Q) hf J.path hT (ke := ke) l B (.inr (.inr (.inr (.inr (.inl j)))))
        (fun k hk => by simp at hk)
      change Raw.bothFoot (decreed h) l B R.path (pairDown (L).high.cut j) =
        (Raw.bothFoot (decreed H) l B R'.path j).image (L).low.cut at this
      rwa [J.path] at this
    exact ⟨.inr (.inr (.inl (.inl (.inr (.inr (.inr (.inr (.inl j)))))))), rfl, by rw [← J.path] at h1; exact h1,
      dull _ (by simp) (by simp)⟩
  · subst hT
    obtain ⟨j, rfl, h1⟩ := low_lift (hC := hC) (he := he) (h := h) (H := H) (l := l) (B := B) hbig T.down i hi fun j =>
      space_cut (hC := hC) (he := he) (Q := Q) hf J.path rfl (ke := ke) l B (.inr (.inr (.inr (.inr (.inr j)))))
        (fun k hk => by simp at hk)
    exact ⟨.inr (.inr (.inl (.inl (.inr (.inr (.inr (.inr (.inr j)))))))), rfl, h1, dull _ (by simp) (by simp)⟩
  · obtain ⟨t, rfl, h1⟩ := (swans (Q := Q) (hC := hC) (H := H) (h := h) (he := he)).esc x i
    refine ⟨.inr (.inr (.inl (.inr (.inl t)))), rfl, fun z hz => ?_, dull _ (by simp) (by simp)⟩
    have h2 := (neighbors_mem ..).1 (hi (sleeve_root (Finset.Subset.refl _)))
    change separation ((L).low.cut x) _ ≤ n at h2
    refine stay hC (m := n + l * B + B + 5) ?_ hbig (hi ?_)
    · have h3 := (neighbors_mem ..).1 (Coat.packed (Y) hB t hz)
      have h4 := separation_triangle x (Coat.caption (Y) t) z
      rw [Nat.add_mul, one_mul] at h3
      change _ = separation ((L).low.cut x) _ at h1
      omega
    · change (L).low.cut z ∈ Coat.sleeve (S) B l (minnow (L) t)
      rw [sleeve_cut]; exact mem_image_of_mem _ hz
  · obtain ⟨k, rfl, h1⟩ := ledger_up (hC := hC) (he := he) (H := H) (l := l) (B := B) (by omega) i hi
    exact ⟨.inr (.inr (.inl (.inr (.inr (.inl k))))), rfl, h1, dull _ (by simp) (by simp)⟩
  · obtain ⟨k, rfl, h1⟩ := ledger_up (hC := hC) (he := he) (H := H) (l := l) (B := B) (by omega) i hi
    exact ⟨.inr (.inr (.inl (.inr (.inr (.inr (.inl k)))))), rfl, h1, dull _ (by simp) (by simp)⟩
  · obtain ⟨k, rfl, h1⟩ := ledger_up (hC := hC) (he := he) (H := H) (l := l) (B := B) (by omega) i hi
    exact ⟨.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inl k))))))), rfl, h1, dull _ (by simp) (by simp)⟩
  · obtain ⟨k, rfl, h1⟩ := town_up (hC := hC) (he := he) (H := H) (l := l) (B := B) (by omega) i hi
    exact ⟨.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl k)))))))), rfl, h1, dull _ (by simp) (by simp)⟩
  · obtain ⟨k, rfl, h1⟩ := ledger_up (hC := hC) (he := he) (H := H) (l := l) (B := B) (by omega) i hi
    exact ⟨.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr k)))))))), rfl, h1, dull _ (by simp) (by simp)⟩
  · obtain ⟨t, rfl, h1⟩ := (alarm_nest (Q := Q) (hC := hC) (he := he) (h := h) (H := H)).esc x i
    refine ⟨.inr (.inr (.inr t)), rfl, fun z hz => ?_, dull _ (by simp) (by simp)⟩
    have h2 := (neighbors_mem ..).1 (hi (crucial (S) _ B l))
    change separation ((L).low.cut x) _ ≤ n at h2
    refine stay hC (m := n + l * B + B + 5) ?_ hbig (hi ?_)
    · have h3 := sigh (Y) t z B l hz
      have h4 := separation_triangle x (shouting (Y) t) z
      change _ = separation ((L).low.cut x) _ at h1
      omega
    · have := areas_down (hC := hC) (he := he) (ke := ke) (kd := kd) hf J hT l B (.inr (.inr (.inr t)))
        (fun k hk => by simp at hk) (fun k hk => by simp at hk)
      have h6 := mem_image_of_mem (L).low.cut hz
      rw [← this] at h6; exact h6

end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.labels_inj
#print axioms YangMills.Locality.Source.labels_onto
