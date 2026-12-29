import CopyRoster
import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Deck.Cobble

/-! # The activity of a polymer on a cover

The activity of a polymer (`Cash.spawn`) is the average, over the choices of the averaging and over the
forests, of the average computed in `CopyAverage`. `spawn_lift`: for a polymer in a ball whose labels have equal factors on
the two tori, and whose inputs are lifts, the activity on the cover equals the activity of its image below.

The records of a polymer on the cover are one lift of the records below, while `Paired` asks for the full
preimage. The passage uses the locality of the source (`Cash.vista`): the polymer does not read the other lifts. -/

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
open Greenbelt Poll Pond MeasureTheory ProbabilityTheory
open scoped Classical

variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}

/-- The full preimage of a record. -/
def lift (V : Lace h H M) (A : Pressure.Stores (stepped Q h)) : Pressure.Stores (stepped Q H) where
  costs := univ.filter fun i => curr V.high.cut i ∈ A.costs
  aisles := univ.filter fun i => curr V.low.cut i ∈ A.aisles
  flags := univ.filter fun i => V.low.cut i ∈ A.flags

variable {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

lemma lifts_lift (A : Pressure.Stores (stepped Q h)) : Lifts hC he A (lift (L) A) :=
  ⟨fun i => by simp [lift], fun i => by simp [lift], fun i => by simp [lift]⟩

lemma place_split {c f : Side} {S₀ : StepData c f} (A : Pressure.Stores S₀) (Φ : Support c) (z : Site c) :
    z ∈ ({ A with flags := Φ } : Pressure.Stores S₀).place ↔
      z ∈ ({ A with flags := ∅ } : Pressure.Stores S₀).place ∨ z ∈ Φ := by
  unfold Pressure.Stores.place; simp [or_assoc]

variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {p : ℝ}
  {E : Forest (stepped Q h).ratio} {E' : Forest (stepped Q H).ratio}
variable {R : RG.Rep G f} {R' : RG.Rep G F}
variable {a v W K₀ : ℝ} {J : ConnectedActivityE6.Target G K} {o : ConnectedActivityE6.Target.Order G W} {L₀ : Side}
  (C' : Cash W p a L₀ J o K₀ T' R') (c' : Cash W p a L₀ J o v T R)
variable {kd : ℕ → ℕ} {r : LogIndex C F ⊕ WarningAt C F → LogIndex c f ⊕ WarningAt c f}
  {q : Molecule (stepped Q H)} {Z : Site C} {n : ℕ} (χ : Chi) (V : Config G c)

include C' c' in
/-- The average over the choices of the averaging. -/
theorem amount_lift (hT : T' = re T) (hc : 10 * radiusB p + 10 < c.val) (hZ : 2 * (2 * n) < c.val)
    (hq : C'.unionP q ⊆ neighbors n Z) (hg : Set.InjOn (heads Q (L) kd r) q)
    (hv : ∀ i ∈ q, SameVertex hC he K p T T' R R' J.table W o.a ((own q).image kd) (own q) J.halo i
      (heads Q (L) kd r i)) (ht : (L).Fitted E E') :
    amountP R' (prism T' p χ o.K ((L).low.links V) E') W o.a J.halo J.table q =
      amountP R (prism T p χ o.K V E) W o.a J.halo J.table (q.image (heads Q (L) kd r)) := by
  set q₀ := q.image (heads Q (L) kd r) with hq₀
  let X := planted (prism T p χ o.K V E) q₀
  let X' := planted (prism T' p χ o.K ((L).low.links V) E') q
  have hk := c'.laws.data.room
  have hk' := C'.laws.data.room
  have hf4 : 4 < f.val := by
    have hm := P.L.property
    have hh : c.val ≤ f.val := h ▸ Nat.le_mul_of_pos_right _ hm
    omega
  have hflag : ∀ z, z ∈ RG.flags (Pressure.temp p) ((L).low.links V) ↔ (L).low.cut z ∈ RG.flags (Pressure.temp p) V :=
    fun z => flagged hC V z (by omega) _
  -- the coat with the full preimage of the records
  let X₂ (k : (stepped Q h).Choices) : Coat T' E' :=
    { (X'.taggedL ((L).pullTag Q k)) with seeds := lift (L) X.seeds }
  have pair : ∀ k, Paired hC he K p (X.taggedL k) (X₂ k) := fun k => by
    refine ⟨lifts_lift X.seeds, rfl, rfl, rfl, rfl, rfl, ht, rfl, ?_, hk, hk', hT, hc⟩
    ext1 i
    change E'.drape 1 i = E.drape 1 (curr (L).high.cut i)
    by_cases hi : i ∈ E'.trunks
    · rw [E'.on_tree _ ⟨i, hi⟩]; exact (E.on_tree 1 ⟨_, (ht.pines i).1 hi⟩).symm
    · rw [E'.off_tree _ ⟨i, hi⟩]; exact (E.off_tree 1 ⟨_, fun h0 => hi ((ht.pines i).2 h0)⟩).symm
  have m0 : X.manifest := planted_valid ..
  have m1 : X'.manifest := planted_valid ..
  have m2 : ∀ k, (X₂ k).manifest := fun k => by
    ext z
    change z ∈ (lift (L) X.seeds).flags ↔ z ∈ RG.flags (Pressure.temp p) ((L).low.links V)
    rw [hflag, (lifts_lift (hC := hC) (he := he) X.seeds).flags]; rfl
  let back := weftK (h := h) (Q := Q) (H := H) hC Z
  have hroster : (roster q).place ⊆ neighbors n Z := (Matter.range q).trans hq
  -- the polymer does not read the other lifts, nor the choices far away
  have local' : ∀ k', (X'.taggedL k').attains R' J.table W o.a (own q) J.halo q =
      (X₂ (back k')).attains R' J.table W o.a (own q) J.halo q := by
    intro k'
    have hs : ∀ i ∈ C'.unionP q, Deck.reverts hC Z ((L).low.cut i) = i := fun i hi =>
      same_site hC Z _ (by omega) hq i hi
    refine C'.vista q (X'.taggedL k') (X₂ (back k')) rfl rfl m1 (m2 _)
      ⟨rfl, rfl, rfl, fun y hy => ?_, fun _ _ => rfl, fun i hi => ?_, fun i hi => ?_, fun _ _ _ => rfl⟩
      fun _ _ => Iff.rfl
    · -- the marked sites in the ground of the polymer
      change y ∈ ({ roster q with flags := RG.flags (Pressure.temp p) ((L).low.links V) } :
        Pressure.Stores (stepped Q H)).place ↔ y ∈ (lift (L) X.seeds).place
      rw [(lifts_lift (hC := hC) (he := he) X.seeds).place hf4]
      change _ ↔ (L).low.cut y ∈ ({ roster q₀ with flags := RG.flags (Pressure.temp p) V } :
        Pressure.Stores (stepped Q h)).place
      refine (place_split (roster q) _ y).trans (Iff.trans ?_ (place_split (roster q₀) _ _).symm)
      refine or_congr ?_ (hflag y)
      have e1 : ({ roster q₀ with flags := ∅ } : Pressure.Stores (stepped Q h)) =
          drop (L) { roster q with flags := ∅ } := by
        rw [hq₀, roster_heads]; unfold drop; simp
      have hsub : ({ roster q with flags := ∅ } : Pressure.Stores (stepped Q H)).place ⊆ (roster q).place := by
        unfold Pressure.Stores.place; intro z; simp only [mem_union]; rintro (h0 | h0)
        · exact Or.inl h0
        · simp at h0
      rw [e1, drop_place, mem_image]
      constructor
      · intro h0; exact ⟨y, h0, rfl⟩
      · rintro ⟨w, hw, hwy⟩
        exact ball_inj (hC := hC) (he := he) (h := h) (H := H) (by omega) (hroster (hsub hw)) (hq hy) hwy ▸ hw
    · exact (congr_arg k'.1 (hs _ hi)).symm
    · exact (congr_arg k'.2 (show (Deck.reverts hC Z ((L).low.cut i.1), i.2) = i from Prod.ext (hs i.1 hi) rfl)).symm
  have down : ∀ k, (X₂ k).attains R' J.table W o.a (own q) J.halo q =
      (X.taggedL k).attains R J.table W o.a (own q₀) J.halo q₀ := fun k => by
    rw [hq₀, own_heads]
    exact (pair k).attains_lift C' c' (m2 k) m0 rfl hZ hg hq hv
  unfold amountP Coat.levelMean
  change likely (fun k' => (X'.taggedL k').attains R' J.table W o.a (own q) J.halo q) =
    likely fun k => (X.taggedL k).attains R J.table W o.a (own q₀) J.halo q₀
  rw [show (fun k' => (X'.taggedL k').attains R' J.table W o.a (own q) J.halo q) =
    (fun k => (X.taggedL k).attains R J.table W o.a (own q₀) J.halo q₀) ∘ back from
      funext fun k' => (local' k').trans (down _)]
  exact (makeup (hC := hC) Z).cashout _

/-- **The activity of a polymer in a ball is the activity of its image below.** -/
theorem spawn_lift (hT : T' = re T) (hc : 10 * radiusB p + 10 < c.val) (hZ : 2 * (2 * n) < c.val)
    (hq : C'.unionP q ⊆ neighbors n Z) (hg : Set.InjOn (heads Q (L) kd r) q)
    (hv : ∀ i ∈ q, SameVertex hC he K p T T' R R' J.table W o.a ((own q).image kd) (own q) J.halo i
      (heads Q (L) kd r i))
    (ha : ∀ i ∈ q, c'.supportP (heads Q (L) kd r i) = (C'.supportP i).image (L).low.cut)
    (hK : ∀ i ∈ own q, ForcedLift (L) R R' i (kd i)) (hinj : Set.InjOn kd (own q)) :
    C'.spawn χ ((L).low.links V) q = c'.spawn χ V (q.image (heads Q (L) kd r)) := by
  letI : Nonempty (Forest (stepped Q H).ratio) := Tree.select (decreed H) P.odd_side
  letI : Nonempty (Forest (stepped Q h).ratio) := Tree.select (decreed h) P.odd_side
  have hf4 : 4 < f.val := by
    have hm := P.L.property
    have hh : c.val ≤ f.val := h ▸ Nat.le_mul_of_pos_right _ hm
    omega
  -- one pair of forests that match
  have one : ∀ (E : Forest (stepped Q h).ratio) (E' : Forest (stepped Q H).ratio), (L).Fitted E E' →
      proceedsA R' (prism T' p χ o.K ((L).low.links V) E') W o.a J.halo J.table q =
        proceedsA R (prism T p χ o.K V E) W o.a J.halo J.table (q.image (heads Q (L) kd r)) := by
    intro E E' ht
    unfold proceedsA
    exact if_congr (stands_lift (X := prism T p χ o.K V E) (X' := prism T' p χ o.K ((L).low.links V) E') rfl rfl
      hf4 (by omega) (by omega) hq ha hg hK hinj).symm (amount_lift C' c' χ V hT hc hZ hq hg hv ht) rfl
  let w := Deck.reverts hC Z
  let back (i : Reserve (stepped Q H)) (j : Site c) := Deck.dismount (h := h) hC he Z (i (w j))
  -- the polymer reads the forest only near itself
  have key : ∀ k, proceedsA R' (prism T' p χ o.K ((L).low.links V) (allot k)) W o.a J.halo J.table q =
      proceedsA R (prism T p χ o.K V (allot (back k))) W o.a J.halo J.table (q.image (heads Q (L) kd r)) := by
    intro k
    let F₀ : Forest (stepped Q h).ratio := allot (back k)
    have ft : (L).Fitted F₀ ((L).repeater F₀) := ⟨fun i => rfl⟩
    refine Eq.trans ?_ (one F₀ _ ft)
    refine Horticulture.Travels.sails _ _ _ rfl rfl rfl rfl rfl rfl C' ?_
    intro i hi
    have hs : Deck.reverts hC Z ((L).low.cut ((decreed H).parent i)) = (decreed H).parent i :=
      same_site hC Z _ (by omega) hq _ hi
    have hr : (decreed H).parent i ∈ Set.range w := ⟨_, hs⟩
    change (k ((decreed H).parent i)).up i =
      (k (w ((decreed h).parent ((L).high.cut i)))).up (climbF (h := h) (H := H) hC he Z ((L).high.cut i))
    rw [show (decreed h).parent ((L).high.cut i) = (L).low.cut ((decreed H).parent i) from (L).position i,
      show w ((L).low.cut ((decreed H).parent i)) = (decreed H).parent i from hs,
      Deck.hereagain (h := h) (H := H) hC he Z hr i rfl]
  unfold Cash.spawn poolA
  change likely (fun k => proceedsA R' (prism T' p χ o.K ((L).low.links V) (allot k)) W o.a J.halo J.table q) = _
  rw [funext key]
  have hm : Matchup (back : Reserve (stepped Q H) → Reserve (stepped Q h)) :=
    (Deck.countingF (Q := Q) (h := h) (H := H) hC he Z).expands w (irrevocable ..)
  exact hm.cashout fun k => proceedsA R (prism T p χ o.K V (allot k)) W o.a J.halo J.table
    (q.image (heads Q (L) kd r))

end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.spawn_lift
