import CopyRegions

/-! # The factor of a large-field record on a cover

`Coat.Pack` is the factor of a polymer for one large-field record `A`: an energy, a condensation energy, a chart
Jacobian, a normalization, the weights of the averaging choices, the cut-offs that detect the record, and
the cut-offs on the active field. `pack_lift` proves that for a `Paired` pair of coats and a record `A'` in
a ball smaller than half the period the factor on the cover is the factor of `drop A'` below. -/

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
open scoped Classical

variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
  {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {p : ℝ}
  {E : Forest (stepped Q h).ratio} {E' : Forest (stepped Q H).ratio}
  {X : Coat T E} {X' : Coat T' E'}

/-! ## Energy of one row -/

/-- The fine-lattice part of the energy of one plaquette. -/
lemma crown_cut (R : PathData G) (a : Clip) (r d : ℕ) {t : ℝ} (ht : 0 ≤ t) (U : Config G f) (z : Cell F) :
    crown R a r d t ((L).high.links U) z = crown R a r d t U (curr (L).high.cut z) := by
  have hF := fineP h H hC
  have h1 : faceValue ((L).high.links U) z = faceValue U (curr (L).high.cut z) := mirror (divides hF) hF U z
  have h2 : PathData.kept a t z.1 ((L).high.links U) ↔ PathData.kept a t (curr (L).high.cut z).1 U :=
    shot (divides hF) hF U a ht z.1
  have h3 : shorten R r d ((L).high.links U) z = shorten R r d U (curr (L).high.cut z) :=
    fasces (divides hF) hF U R a r d (z, true)
  unfold crown trunk
  rw [h1, h3]
  exact congr_arg (· + _) (if_congr h2 rfl rfl)

namespace Paired
variable (A : Paired hC he K p X X')
include A

lemma fine_work (U : Config G f) (V : Config G c) (z : Cell F) :
    T'.workF (Pressure.Stores.till p) ((L).high.links U) ((L).low.links V)
        (Pressure.fiery G p P.L) (Pressure.temp p) z =
      T.workF (Pressure.Stores.till p) U V (Pressure.fiery G p P.L) (Pressure.temp p) (curr (L).high.cut z) := by
  have hr := (runs hC he A.tall A.old A.wall V A.bare.rank).1
  have hx := fun i => vele hC he A.tall U (Pressure.Stores.till p) 1 (z, i)
  unfold Pressure.Tube.workF
  refine congr_arg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_)
  · rw [show T'.up = T.up by rw [A.tall]; rfl, show T'.high = T.high by rw [A.tall]; rfl]
    exact crown_cut _ _ _ _ (temp_nonneg _) U z
  · rw [show T'.Mv (Pressure.Stores.till p) (Pressure.temp p) ((L).low.links V) (z, i) = _ from congr_fun hr (z, i),
      show T'.Xf (Pressure.Stores.till p) ((L).high.links U) (z, i) = _ from hx i]
    rfl

lemma energy (u : Directions G f) (s : Signed) (i : Spot C F) :
    X'.energy (Deck.light (L).high.cut u) s i = X.energy u s (Deck.spo (L) i) := by
  have hz : ∀ V : Config G c, pull s 0 ((L).low.links V) = (L).low.links (pull s 0 V) :=
    fun V => constellation hC s V
  have hf : pull s 0 ((L).high.links (X.input u)) = (L).high.links (pull s 0 (X.input u)) :=
    constellation (fineP h H hC) s _
  have hp := spun (H := H) hC he (X.input u) X.k s (SectorMeasure.funds_branch A.old.accepted)
  rw [hf] at hp
  unfold Coat.energy
  dsimp only
  rw [(A.glass u).2.2, A.views, A.reach, A.reached, A.equal, hf]
  rcases i with i | i
  · have := A.fine_work (pull s 0 (X.input u)) (pull s 0 X.V) i
    rw [hz]; exact this
  · have := stems hC he A.tall A.old A.wall (pull s 0 X.V) A.bare.rank (.inr i) (pull s 0 (X.input u)) hp
    rw [hz]; exact this

lemma debit (u : Directions G f) (s : Signed) (i : Spot C F) :
    X'.debit (Deck.light (L).high.cut u) s i = X.debit u s (Deck.spo (L) i) := by
  unfold Coat.debit; rw [A.energy, A.extracted]

end Paired

/-! ## Sums over rows and bonds near a record -/

variable {A' : Pressure.Stores (stepped Q H)} {d n : ℕ} {x : Site C}

lemma posted_filter {c f : Side} {S₀ : StepData c f} (B : Pressure.Stores S₀) (s : Signed) (d : ℕ) :
    posted (turnStore s B) d = univ.filter fun i => ¬ Disjoint (B.dome d) {s.act (lead S₀ i)} := by
  unfold posted
  refine filter_congr fun i _ => ?_
  rw [disjoint_singleton_right, not_not]; exact rotates_dome s B d _

lemma posted_sum (hW : A'.dome d ⊆ neighbors n x) (hn : 2 * n < c.val) (s : Signed)
    {f' : Spot C F → ℝ} {g : Spot c f → ℝ} (hfg : ∀ i, f' i = g (Deck.spo (L) i)) :
    (∑ i ∈ posted (turnStore s A') d, f' i) = ∑ i ∈ posted (turnStore s (drop (L) A')) d, g i := by
  rw [posted_filter, posted_filter, drop_dome]
  refine region_sum (divides hC) (nest_turn hC (birthS (Q := Q) (hC := hC) (he := he) (h := h) (H := H)) s)
    (fun i => {s.act (lead (Y) i)}) (fun i => {s.act (lead (S) i)}) (fun j => ?_) (r := 0) (fun j z hz => ?_) hW
    (by omega) (fun j _ => hfg j)
  · rw [image_singleton]
    exact congr_arg _ ((nest_turn hC (birthS (Q := Q) (hC := hC) (he := he) (h := h) (H := H)) s).footing j).symm
  · rw [mem_singleton.mp hz, separation_self]

lemma visit_filter {c f : Side} {S₀ : StepData c f} (B : Pressure.Stores S₀) (d : ℕ) :
    Coat.visit B d = univ.filter fun i => ¬ Disjoint (B.dome d) (ends S₀ i) :=
  filter_congr fun _ _ => Iff.rfl

lemma visit_sum (hW : A'.dome d ⊆ neighbors n x) (hn : 2 * (n + 1) < c.val) {f' : Bond F → ℝ} {g : Bond f → ℝ}
    (hfg : ∀ i, f' i = g (curr (L).high.cut i)) :
    (∑ i ∈ Coat.visit A' d, f' i) = ∑ i ∈ Coat.visit (drop (L) A' : Pressure.Stores (stepped Q h)) d, g i := by
  rw [visit_filter, visit_filter, drop_dome]
  exact region_sum (divides hC) (bond_nest (Q := Q) (hC := hC) (he := he) (h := h) (H := H)) (ends (Y)) (ends (S))
    (fun j => finish_point (hC := hC) (he := he) (Q := Q) j) (bond_reach (Q := Q)) hW hn (fun j _ => hfg j)

namespace Paired
variable (A : Paired hC he K p X X')
include A

lemma quoteNear (hW : A'.dome (200 * radiusB p) ⊆ neighbors n x) (hn : 2 * n < c.val) (u : Directions G f) :
    X'.quoteNear A' (Deck.light (L).high.cut u) = X.quoteNear (drop (L) A') u := by
  unfold Coat.quoteNear
  refine congr_arg averaged (funext fun s => ?_)
  unfold Coat.assigned
  rw [A.D.1, A.D.2]
  exact posted_sum hW hn s fun i => A.debit u s i

lemma far_bills (hW : A'.dome (200 * radiusB p) ⊆ neighbors n x) (hn : 2 * n < c.val) :
    X'.far_bills A' = X.far_bills (drop (L) A') := by
  unfold Coat.far_bills
  refine congr_arg averaged (funext fun s => ?_)
  rw [A.D.1, A.D.2, A.mean]
  exact posted_sum hW hn s fun i => A.extracted s X.μ i

lemma gentry (O : ChartRatio G) (a : ℝ) (u : Directions G f) (i : Bond F) :
    X'.gentry O a (Deck.light (L).high.cut u) i = X.gentry O a u (curr (L).high.cut i) := by
  unfold Coat.gentry; rw [A.cone]; rfl

lemma pens (hW : A'.dome (10 * radiusB p) ⊆ neighbors n x) (hn : 2 * (n + 1) < c.val) :
    ((X'.pens A').card : ℝ) = (X.pens (drop (L) A')).card := by
  unfold Coat.pens
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, A.D.1, A.D.2]
  exact visit_sum hW hn fun i => if_congr (A.tree.pines i).not rfl rfl

lemma steamLog {R : RG.Rep G f} {R' : RG.Rep G F} (hb : R'.beta = R.beta)
    (hW : A'.dome (304 * radiusB p) ⊆ neighbors n x) (hn : 2 * (n + 1) < c.val)
    (O : ChartRatio G) (a : ℝ) (u : Directions G f) :
    X'.steamLog R' O a A' (Deck.light (L).high.cut u) = X.steamLog R O a (drop (L) A') u := by
  have sub : ∀ m ≤ 304 * radiusB p, A'.dome m ⊆ neighbors n x := fun m hm =>
    (Lattice.Corona.halo_mono hm (Finset.Subset.refl _)).trans hW
  unfold Coat.steamLog
  rw [hb, A.quoteNear (sub _ (by omega)) (by omega), A.far_bills (sub _ (by omega)) (by omega),
    A.pens (sub _ (by omega)) hn]
  refine congr_arg (· - _) (congr_arg₂ (· + ·) (congr_arg _ ?_) ?_)
  · rw [A.D.1, A.D.2]; exact visit_sum (sub _ (by omega)) hn fun i => A.condensation i
  · obtain ⟨h1, h2⟩ := A.plaza hW hn
    rw [A.D.1, A.D.2, drop_dome, h1, sum_image h2]
    exact sum_congr rfl fun i _ => A.gentry O a u i

end Paired

/-! ## Weights and cut-offs near a record -/

/-- The weight of the choice at one coarse site. -/
lemma site_mass (U : Config G f) (k : (stepped Q h).Choices) (z : Site C) :
    siteMass ((L).high.links U) ((L).pullTag Q k) z = siteMass U k ((L).low.cut z) := by
  unfold siteMass
  rw [(L).high.expansion, show (Y).ratio.embed z = (L).R.embed z from rfl, (L).stake]; rfl

/-- The connector of a coarse bond. -/
lemma connector_cut (U : Config G f) (k : (stepped Q h).Choices) (b : Bond C) :
    (Y).connector ((L).high.links U) ((L).pullTag Q k).1 b = (S).connector U k.1 (curr (L).low.cut b) := by
  have h1 := (L).fountains Q k U b.1
  have h2 := (L).fountains Q k U (b.1 + step b.2)
  funext q
  unfold StepData.connector
  dsimp only
  rw [h1, h2, (L).high.expansion, show (Y).ratio.embed b.1 = (L).R.embed b.1 from rfl, (L).stake, (L).low.step_up]
  rfl

lemma pin_mass (U : Config G f) (k : (stepped Q h).Choices) (b : Bond C) :
    pinMass ((L).high.links U) ((L).pullTag Q k) b =
      pinMass U k (curr (L).low.cut b) := by
  unfold pinMass; rw [connector_cut]; rfl

lemma filter_single {c : Side} (W : Support c) :
    (univ.filter fun z => ¬ Disjoint W ({z} : Support c)) = W := by
  ext z; simp

/-- Blocks met by a fine plaquette are close to its own block. -/
lemma startPos_reach (j : Cell F) : ∀ z ∈ startPos (Y) j, separation z ((decreed H).parent j.1) ≤ 3 := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
  rw [separation_comm]
  exact (Work.E04.parent_separation _ _ _).trans (Nat.add_le_add_right (Work.E01.sep_touched j w hw) 1)

lemma pinPos_reach (j : Bond C) : ∀ z ∈ pinPos j, separation z j.1 ≤ 1 := by
  intro z hz
  rcases mem_insert.mp hz with h0 | h0
  · rw [h0, separation_self]; omega
  · rw [mem_singleton.mp h0, separation_comm]; exact sep_step j.1 j.2

lemma cell_nest : Nest (divides hC) (curr (L).high.cut (X := PlaqAxes)) (fun i => (decreed H).parent i.1)
    (fun i => (decreed h).parent i.1) := (Deck.footing (h := h) (H := H) hC he).pr

lemma link_nest : Nest (divides hC) (curr (L).low.cut (X := Axis)) (fun i : Bond C => i.1)
    (fun i : Bond c => i.1) := (onfloor (h := h) (H := H) hC he).pr

lemma bonds_prod (hW : A'.dome d ⊆ neighbors n x) (hn : 2 * (n + 1) < c.val) {f' : Bond C → ℝ} {g : Bond c → ℝ}
    (hfg : ∀ i, separation x i.1 ≤ n + 1 → f' i = g (curr (L).low.cut i)) :
    (∏ i ∈ readBonds (A'.dome d), f' i) =
      ∏ i ∈ readBonds ((drop (L) A' : Pressure.Stores (stepped Q h)).dome d), g i := by
  have hN := link_nest (h := h) (H := H) (hC := hC) (he := he)
  have hR := fun j => Lifts.pinPos_cut (h := h) (H := H) (hC := hC) (he := he) j
  have near := (region_image (divides hC) hN pinPos pinPos hR pinPos_reach hW hn).2.2
  rw [drop_dome]
  exact region_prod (divides hC) hN pinPos pinPos hR pinPos_reach hW hn fun j hj => hfg j (near j hj)

lemma cells_prod (hW : A'.dome d ⊆ neighbors n x) (hn : 2 * (n + 3) < c.val) {f' : Cell F → ℝ} {g : Cell f → ℝ}
    (hfg : ∀ i : Cell F, separation x ((decreed H).parent i.1) ≤ n + 3 → f' i = g (curr (L).high.cut i)) :
    (∏ i ∈ readFine (A'.dome d) (Y), f' i) =
      ∏ i ∈ readFine ((drop (L) A' : Pressure.Stores (stepped Q h)).dome d) (S), g i := by
  have hN := cell_nest (h := h) (H := H) (hC := hC) (he := he)
  have hR := fun j => Lifts.startPos_cut (Q := Q) (h := h) (H := H) (hC := hC) (he := he) j
  have near := (region_image (divides hC) hN (startPos (Y)) (startPos (S)) hR (startPos_reach (Q := Q)) hW hn).2.2
  rw [drop_dome]
  exact region_prod (divides hC) hN (startPos (Y)) (startPos (S)) hR (startPos_reach (Q := Q)) hW hn
    fun j hj => hfg j (near j hj)

lemma sites_prod (hW : A'.dome d ⊆ neighbors n x) (hn : 2 * n < c.val) {f' : Site C → ℝ} {g : Site c → ℝ}
    (hfg : ∀ i, f' i = g ((L).low.cut i)) :
    (∏ i ∈ A'.dome d, f' i) = ∏ i ∈ (drop (L) A' : Pressure.Stores (stepped Q h)).dome d, g i := by
  rw [drop_dome, prod_image fun i hi j hj hij => ?_]
  · exact prod_congr rfl fun i _ => hfg i
  · exact (onfloor (h := h) (H := H) hC he).point hn x i j ((neighbors_mem ..).1 (hW hi))
      ((neighbors_mem ..).1 (hW hj)) hij

lemma vias_prod (hW : A'.dome d ⊆ neighbors n x) (hn : 2 * n < c.val) {f' : Site F → ℝ} {g : Site f → ℝ}
    (hfg : ∀ i, (decreed H).parent i ∈ A'.dome d → f' i = g ((L).high.cut i)) :
    (∏ i ∈ vias (Y) A' d, f' i) = ∏ i ∈ vias (S) (drop (L) A') d, g i := by
  have key : ∀ {c f : Side} (S₀ : StepData c f) (B : Pressure.Stores S₀), vias S₀ B d =
      univ.filter fun i => ¬ Disjoint (B.dome d) {S₀.ratio.parent i} := fun S₀ B =>
    filter_congr fun i _ => by rw [disjoint_singleton_right, not_not]
  rw [key, key, drop_dome]
  refine region_prod (divides hC) (Deck.footing (h := h) (H := H) hC he) (fun i => {(Y).ratio.parent i})
    (fun i => {(S).ratio.parent i}) (fun j => ?_) (r := 0) (fun j z hz => ?_) hW (by omega) fun j hj => hfg j ?_
  · rw [image_singleton]; exact congr_arg _ ((L).position j)
  · rw [mem_singleton.mp hz]; exact (separation_self _).le
  · rwa [disjoint_singleton_right, not_not] at hj

/-- The weights of the averaging choices near a record. -/
lemma tickets_lift (hW : A'.dome d ⊆ neighbors n x) (hn : 2 * (n + 1) < c.val) (U : Config G f)
    (k : (stepped Q h).Choices) :
    tickets A' d ((L).high.links U) ((L).pullTag Q k) = tickets (drop (L) A') d U k := by
  unfold tickets
  exact congr_arg₂ (· * ·) (sites_prod hW (by omega) fun i => site_mass U k i)
    (bonds_prod hW hn fun i _ => pin_mass U k i)

/-- The cut-offs that detect a record. -/
lemma profiles_lift (hP : A'.place ⊆ neighbors n x) (hW : A'.dome d ⊆ neighbors n x) (hn : 2 * (n + 3) < c.val)
    (χ : Chi) (t W : ℝ) (U : Config G f) (k : (stepped Q h).Choices) (V : Config G c) :
    profiles A' χ d t W ((L).high.links U) ((L).pullTag Q k) ((L).low.links V) =
      profiles (drop (L) A') χ d t W U k V := by
  unfold profiles
  refine congr_arg₂ (· * ·) (cells_prod hW hn fun i hi => ?_) (bonds_prod hW (by omega) fun i hi => ?_)
  · unfold Mask.fine
    have h1 : toll ((L).high.links U) i = toll U (curr (L).high.cut i) :=
      congr_arg G.chord (mirror (divides (fineP h H hC)) (fineP h H hC) U i)
    have h2 := drop_mem (hC := hC) (cell_nest (h := h) (H := H) (hC := hC) (he := he)) (B := A'.costs) hn
      (fun j hj => (cost_near hP j hj).trans (by omega)) hi
    rw [h1]
    exact if_congr h2.symm rfl rfl
  · unfold Mask.noise
    have h2 := drop_mem (hC := hC) (link_nest (h := h) (H := H) (hC := hC) (he := he)) (B := A'.aisles) (n := n + 1)
      (by omega) (fun j hj => (aisle_near hP j hj).trans (by omega)) hi
    rw [Lace.predicts Q (L)]
    exact if_congr h2.symm rfl rfl

/-- The factor that forbids further large fields of the input outside the listed inputs. -/
lemma order_lift {R : RG.Rep G f} {R' : RG.Rep G F} (ht : R'.p.threshold = R.p.threshold) (hf : 4 < f.val)
    {l l' : Finset ℕ} (hW : A'.dome d ⊆ neighbors n x) (hn : 2 * n < c.val)
    (hl : ∀ i, (decreed H).parent i ∈ A'.dome d →
      (i ∈ Contract.covered R' l' ↔ (L).high.cut i ∈ Contract.covered R l)) (U : Config G f) :
    Contract.order R' l' (vias (Y) A' d) ((L).high.links U) = Contract.order R l (vias (S) (drop (L) A') d) U := by
  unfold Contract.order
  refine vias_prod hW hn fun i hi => ?_
  unfold Contract.charges
  refine if_congr (and_congr (hl i hi).not ?_) rfl rfl
  rw [ht]; exact flagged (fineP h H hC) U i hf _

namespace Paired
variable (A : Paired hC he K p X X')
include A

lemma coarse4 : 4 < c.val := by have := A.news; omega

/-- A record belongs to the coat on the cover exactly when its image belongs to the coat below. -/
lemma existSeeds (hW : A'.dome (300 * radiusB p) ⊆ neighbors n x) (hn : 2 * n < c.val) :
    X'.existSeeds A' 300 ↔ X.existSeeds (drop (L) A') 300 := by
  unfold Coat.existSeeds
  have hP : A'.place ⊆ neighbors n x := (Lattice.halo_subset _ _).trans hW
  rw [A.D.1, A.D.2, drop_place, drop_dome, image_subset_iff, A.reached, A.equal, A.views]
  refine and_congr ⟨fun h0 z hz => (A.stores.place A.fine4 z).1 (h0 hz),
    fun h0 z hz => (A.stores.place A.fine4 z).2 (h0 z hz)⟩ ?_
  rw [forall_mem_image]
  refine forall₂_congr fun z hz => iff_congr ?_ (flagged hC X.V z A.coarse4 _)
  exact (drop_mem (hC := hC) (onfloor (h := h) (H := H) hC he) hn (fun j hj => flag_near hP j hj)
    ((neighbors_mem ..).1 (hW hz))).symm

/-- **The factor of a large-field record is the same on the cover.** -/
theorem pack_lift {R : RG.Rep G f} {R' : RG.Rep G F} (hb : R'.beta = R.beta)
    (ht : R'.p.threshold = R.p.threshold) {l l' : Finset ℕ}
    (hW : A'.dome (304 * radiusB p) ⊆ neighbors n x) (hn : 2 * (n + 3) < c.val)
    (hl : ∀ i, (decreed H).parent i ∈ A'.dome (300 * radiusB p) →
      (i ∈ Contract.covered R' l' ↔ (L).high.cut i ∈ Contract.covered R l))
    (O : ChartRatio G) (W a : ℝ) (u : Directions G f) :
    X'.Pack R' O l' W a A' (Deck.light (L).high.cut u) = X.Pack R O l W a (drop (L) A') u := by
  have h3 : A'.dome (300 * radiusB p) ⊆ neighbors n x :=
    (Lattice.Corona.halo_mono (by omega) (Finset.Subset.refl _)).trans hW
  have hP : A'.place ⊆ neighbors n x := (Lattice.halo_subset _ _).trans hW
  unfold Coat.Pack
  refine if_congr (A.existSeeds h3 (by omega)) ?_ rfl
  unfold Coat.steam
  dsimp only
  rw [A.steamLog hb hW (by omega), (A.glass u).2.2, A.D.1, A.D.2, A.reach, A.views, A.reached, A.equal, A.clips,
    tickets_lift h3 (by omega), profiles_lift hP h3 hn, order_lift ht A.fine4 h3 (by omega) hl,
    A.enforce hW (by omega), drop_dome]

end Paired
end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.Paired.pack_lift
