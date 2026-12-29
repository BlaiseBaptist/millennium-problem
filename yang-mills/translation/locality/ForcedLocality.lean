import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Deck.Cobble

/-! # The input activity `K` does not see the period

The source compares the polymers of its next step on two tori for its logarithmic letters
(`YM/RGComparison01/Whistle.lean:95`) and for one regular input per site (`YM/AllOrder/Burn/Wrap.lean:111`),
not for the forced input `K`, which carries the large fields. The vertex of a `K` polymer (`Coat.bag`) obeys the
same rule (`bag_lift`): if the input activity on the cover is the pull-back of the one below, with the same
support, the vertices are equal. No smallness and no coupling enters. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Finset Matrix YM.Wilson
open YM.Push YM.Push.AbsoluteSums YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.Push.AbsoluteSums.Animals
open YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open scoped Classical

variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
  {hC : C.val = c.val * M} {he : 2 ≤ c.val}
variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {p : ℝ}
  {E : Forest (stepped Q h).ratio} {E' : Forest (stepped Q H).ratio} {X : Coat T E} {X' : Coat T' E'}

/-- **The vertex of a `K` polymer is the same on the cover.** -/
theorem bag_lift (A : Stellar hC he K p X X') {R : RG.Rep G f} {R' : RG.Rep G F} {i j : ℕ}
    (hK : ∀ U : Config G f, R'.activities.K i
      ((Lace.project (h := h) (H := H) hC he).high.links U) = R.activities.K j U)
    (hs : Raw.forcedFoot (stepped Q h).ratio 0 (radiusB p) R j =
      (Raw.forcedFoot (stepped Q H).ratio 0 (radiusB p) R' i).image
        (Lace.project (h := h) (H := H) hC he).low.cut)
    {n : ℕ} (hn : 2 * (n + 3) < c.val) {x : Site C}
    (hx : Raw.forcedFoot (stepped Q H).ratio 0 (radiusB p) R' i ⊆ neighbors n x) (a : ℝ)
    (u : Directions G f) :
    X'.bag R' a (Deck.light (Lace.project (h := h) (H := H) hC he).high.cut u) i = X.bag R a u j := by
  unfold Coat.bag
  rw [(A.glassU u).2.2, hK, A.D.1, A.D.2, hs, A.porter _ n hn x hx]

end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.bag_lift
