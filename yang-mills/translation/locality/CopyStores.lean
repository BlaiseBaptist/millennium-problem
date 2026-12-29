import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Deck.Quips

/-! # Large-field records on a cover

The source compares one step on two tori for coats without records (`bleached`, in
`Deck/Festal.lean`). Here the records may be present. `Lifts A A'` says that the records `A'` on the
cover are the full preimage of the records `A` below. Every region that a coat reads from its records then has the
full preimage on the cover as well: the marked sites, the halos, the frozen bonds, the active bonds and the
selected rows. `Paired` is the published comparison `Stellar` with `Lifts` in place of `bleached`, and
with matching frozen bonds, which a coat without records does not have. -/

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

variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
  {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

/-- The records on the cover are the full preimage of the records below. -/
structure Lifts (hC : C.val = c.val * M) (he : 2 ≤ c.val) (A : Pressure.Stores (stepped Q h))
    (A' : Pressure.Stores (stepped Q H)) : Prop where
  costs : ∀ i, i ∈ A'.costs ↔ curr (Lace.project (h := h) (H := H) hC he).high.cut i ∈ A.costs
  aisles : ∀ i, i ∈ A'.aisles ↔ curr (Lace.project (h := h) (H := H) hC he).low.cut i ∈ A.aisles
  flags : ∀ z, z ∈ A'.flags ↔ (Lace.project (h := h) (H := H) hC he).low.cut z ∈ A.flags

namespace Lifts
variable {A : Pressure.Stores (stepped Q h)} {A' : Pressure.Stores (stepped Q H)} (B : Lifts hC he A A')

/-- The blocks met by a fine plaquette are the images of the blocks met by its lift. -/
lemma startPos_cut (i : Cell F) :
    startPos (S) (curr (L).high.cut i) = (startPos (Y) i).image (L).low.cut := by
  unfold startPos
  rw [show touched (curr (L).high.cut i) = (touched i).image (L).high.cut from
    touches_here (fineP h H hC) i, image_image, image_image]
  exact image_congr fun j _ => (L).position j

lemma pinPos_cut (i : Bond C) :
    pinPos (curr (L).low.cut i) = (pinPos i).image (L).low.cut := by
  unfold pinPos
  rw [image_insert, image_singleton, (L).low.step_up]; rfl

include B

/-- The marked sites on the cover are the full preimage. -/
lemma place (hf : 4 < f.val) (z : Site C) : z ∈ A'.place ↔ (L).low.cut z ∈ A.place := by
  unfold Pressure.Stores.place
  simp only [mem_union, mem_biUnion]
  refine or_congr (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩) (B.flags z)
  · rintro ⟨i, hi, hz⟩
    exact ⟨_, (B.costs i).1 hi, startPos_cut (hC := hC) (he := he) i ▸ mem_image_of_mem _ hz⟩
  · rintro ⟨i, hi, hz⟩
    obtain ⟨w, hw, hx⟩ := mem_image.mp hz
    obtain ⟨w', rfl, hp⟩ := (Deck.footing (h := h) (H := H) hC he).extend z w hx
    obtain ⟨j, rfl, hj⟩ := touched_by (fineP h H hC) hf i w' hw
    exact ⟨j, (B.costs j).2 hi, mem_image.mpr ⟨w', hj, hp⟩⟩
  · rintro ⟨i, hi, hz⟩
    exact ⟨_, (B.aisles i).1 hi, pinPos_cut (h := h) (H := H) (hC := hC) (he := he) i ▸ mem_image_of_mem _ hz⟩
  · rintro ⟨⟨i, d⟩, hi, hz⟩
    rcases mem_insert.mp hz with hz | hz
    · exact ⟨(z, d), (B.aisles _).2 (by rwa [show curr (L).low.cut (z, d) = (i, d) from Prod.ext hz rfl]), mem_insert_self _ _⟩
    refine ⟨(z - step d, d), (B.aisles _).2 ?_, mem_insert_of_mem (mem_singleton.mpr (by simp))⟩
    have : (L).low.cut (z - step d) = i := by
      rw [(L).low.step_down, mem_singleton.mp hz]; simp
    rwa [show curr (L).low.cut (z - step d, d) = (i, d) from Prod.ext this rfl]

/-- Halos of the marked sites on the cover are full preimages. -/
lemma dome (hf : 4 < f.val) (n : ℕ) (z : Site C) : z ∈ A'.dome n ↔ (L).low.cut z ∈ A.dome n := by
  unfold Pressure.Stores.dome
  rw [halo_spec, halo_spec]
  constructor
  · rintro ⟨x, hx, hs⟩
    exact ⟨_, (B.place hf x).1 hx, (less (divides hC) x z).trans hs⟩
  · rintro ⟨x, hx, hs⟩
    refine ⟨Deck.rise (divides hC) z x, (B.place hf _).2 ?_, ?_⟩
    · rwa [show (L).low.cut (Deck.rise (divides hC) z x) = x from dawns (divides hC) z x]
    · rw [separation_comm, climb]; rw [separation_comm] at hs; exact hs

lemma voyage (hf : 4 < f.val) (n : ℕ) (i : Bond F) :
    Coat.voyage A' n i ↔ Coat.voyage A n (curr (L).high.cut i) := by
  unfold Coat.voyage
  rw [finish_point (hC := hC) (he := he) (Q := Q) i, not_disjoint_iff, not_disjoint_iff]
  constructor
  · rintro ⟨x, hx, hs⟩; exact ⟨_, (B.dome hf n x).1 hx, mem_image_of_mem _ hs⟩
  · rintro ⟨x, hx, hs⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    exact ⟨y, (B.dome hf n y).2 hx, hy⟩

lemma frozen (hf : 4 < f.val) (n : ℕ) (i : Bond F) :
    Shell.frozen A' n i ↔ Shell.frozen A n (curr (L).high.cut i) := B.voyage hf (10 * n) i

end Lifts

variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {p : ℝ}
  {E : Forest (stepped Q h).ratio} {E' : Forest (stepped Q H).ratio}

/-- Two coats that differ only by the period, with records. -/
structure Paired (hC : C.val = c.val * M) (he : 2 ≤ c.val) (K : Teller G) (p : ℝ) (X : Coat T E)
    (X' : Coat T' E') : Prop where
  stores : Lifts hC he X.seeds X'.seeds
  equal : X.x = p
  reached : X'.x = p
  clips : X.χ = X'.χ
  wit : X.width = X'.width
  views : X'.V = (Lace.project (h := h) (H := H) hC he).low.links X.V
  tree : (Lace.project (h := h) (H := H) hC he).Fitted E E'
  reach : X'.k = (Lace.project (h := h) (H := H) hC he).pullTag Q X.k
  slices : E'.drape X'.Y = (Lace.project (h := h) (H := H) hC he).high.links (E.drape X.Y)
  old : Room K (stepped Q h) T p
  wall : Room K (stepped Q H) T' p
  tall : T' = re T
  news : 10 * radiusB p + 10 < c.val

/-- The coat with its records removed. -/
abbrev bare (X : Coat T E) : Coat T E := { X with seeds := ⟨∅, ∅, ∅⟩ }

namespace Paired
variable {X : Coat T E} {X' : Coat T' E'} (A : Paired hC he K p X X')
include A

/-- Without its records the pair is one of the published kind. -/
lemma bare : Stellar hC he K p (bare X) (bare X') :=
  ⟨rfl, rfl, A.equal, A.reached, A.clips, A.wit, A.views, A.tree, A.reach, A.old, A.wall, A.tall, A.news⟩

lemma D : X'.B = radiusB p ∧ X.B = radiusB p := ⟨congr_arg _ A.reached, congr_arg _ A.equal⟩

lemma fine4 : 4 < f.val := by
  have hs := A.news; have hm := P.L.property
  have hh : c.val ≤ f.val := h ▸ Nat.le_mul_of_pos_right _ hm
  omega

/-- The active bonds match. -/
lemma hot (i : Bond F) : X'.Hot i ↔ X.Hot (curr (L).high.cut i) := by
  unfold Coat.Hot Shell.active
  rw [A.D.1, A.D.2, A.stores.frozen A.fine4]
  exact and_congr_left' (A.tree.pines i).not

/-- The selected rows match. -/
lemma selected (s : Signed) (i : Spot C F) : X'.selected s i ↔ X.selected s (Deck.spo (L) i) := by
  unfold Coat.selected Coat.addr Shell.Inside
  rw [A.D.1, A.D.2, A.stores.dome A.fine4]
  have hb := (birthS (Q := Q) (hC := hC) (he := he) (h := h) (H := H)).footing i
  rw [show (L).low.cut (s.act (lead (Y) i)) = s.act (lead (S) (Deck.spo (L) i)) by
    rw [← hb]; exact (usual (divides hC) s _).symm]

/-- The input, its logarithm and its active part match. -/
lemma glass (u : Directions G f) :
    X'.lens (Deck.light (L).high.cut u) = Deck.light (L).high.cut (X.lens u) ∧
    X'.signal (Deck.light (L).high.cut u) = Deck.light (L).high.cut (X.signal u) ∧
    X'.input (Deck.light (L).high.cut u) = (L).high.links (X.input u) := by
  have hr : replica (Y).ratio X'.V = (L).high.links (replica (S).ratio X.V) := by
    rw [A.views]; exact Lace.Fitted.replicate (L) X.V
  have hl : X'.lens (Deck.light (L).high.cut u) = Deck.light (L).high.cut (X.lens u) := by
    ext1 i; unfold Coat.lens; rw [A.hot]; rfl
  refine ⟨hl, ?_, ?_⟩
  · unfold Coat.signal; rw [hl]
    refine congr_arg₂ (· + ·) ?_ rfl
    ext1 i
    change (if i ∈ E'.trunks ∨ X'.Hot i then 0 else X'.small i _) =
      (if curr (L).high.cut i ∈ E.trunks ∨ X.Hot (curr (L).high.cut i) then 0 else X.small _ _)
    refine if_congr (or_congr (A.tree.pines i) (A.hot i)) rfl ?_
    unfold Coat.small Coat.t
    rw [A.clips, A.wit, A.equal, A.reached, A.slices, hr]; rfl
  · ext1 i
    by_cases hi : X'.Hot i
    · rw [X'.viewing _ i hi]
      change _ = X.input u (curr (L).high.cut i)
      rw [X.viewing _ _ ((A.hot i).1 hi), hr]; rfl
    rw [X'.dormant _ i hi, A.slices]
    exact (X.dormant u _ ((A.hot i).not.1 hi)).symm

lemma row (s : Signed) (t : Rod C F) (u : Directions G f) :
    X'.realPath s t (Deck.light (L).high.cut u) = X.realPath s (Deck.rod (L) t) u := by
  unfold Coat.realPath
  rw [A.views, A.reach]; unfold Coat.R
  rw [A.reached, A.equal, req hC he A.tall A.old A.wall X.V A.bare.rank, (A.glass u).2.1]
  exact congr_arg _ (wing hC he (hT := SectorMeasure.funds_branch A.old.accepted) A.tall _ t
    A.bare.optics (X.signal u) X.V s)

omit A in
lemma spot_cut (t : Rod C F) : spot (S) (Deck.rod (L) t) = Deck.spo (L) (spot (Y) t) := by
  rcases t with t | t <;> rfl

lemma motion (u : Directions G f) (z : Mention C F) :
    X'.motion (Deck.light (L).high.cut u) z = X.motion u (men (L) z) := by
  unfold Coat.motion
  rw [A.selected, show spot (S) (men (L) z).2 = _ from spot_cut z.2]
  refine if_congr Iff.rfl ?_ rfl
  unfold Coat.R; rw [(A.glass u).1, A.views, A.reached, A.equal]
  exact wing hC he (hT := SectorMeasure.funds_branch A.old.accepted) A.tall _ z.2 A.bare.optics ..

lemma priced (z : Mention C F) : X'.priced 0 z = X.priced 0 (men (L) z) := by
  unfold Coat.priced
  rw [A.selected, show spot (S) (men (L) z).2 = _ from spot_cut z.2]
  exact if_congr Iff.rfl (congr_arg _ (A.row z.1 z.2 0)) rfl

lemma surcharge (s : Signed) (j : Rod C F) (u : Directions G f) :
    X'.surcharge s j (Deck.light (L).high.cut u) = X.surcharge s (Deck.rod (L) j) u := by
  unfold Coat.surcharge; rw [A.selected, spot_cut, A.row]

lemma extracted (s : Signed) (u : Directions G f) (i : Spot C F) :
    X'.extracted (Deck.light (L).high.cut u) s i = X.extracted u s (Deck.spo (L) i) := by
  unfold Coat.extracted
  rcases i with i | i | i
  · change (∑ z ∈ parents (.inl i), _) = ∑ z ∈ parents (.inl (curr (L).high.cut i)), _
    simp only [parents, A.surcharge]; simp
  · change (∑ j ∈ parents (.inr (.inl i)), _) = ∑ j ∈ parents (.inr (.inl (curr (L).low.cut i))), _
    simp only [parents, sum_singleton, A.surcharge]; rfl
  · rfl

end Paired
end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.Lifts.dome
#print axioms YangMills.Locality.Source.Paired.extracted
