import YM.FullVolume.C.Songbook
import YM.FullVolume.E6.Params

/-! # The order of a step does not matter once it is large

A published step has a cutoff `order`: polymers built from path atoms with a larger index are not moved into the
main term. This file proves that the output does not change at all when `order` passes a bound that depends only on
the two sets of path data of the step, and not on the period, the state or the coupling.

* `Few P b C`: a path term of length at most `b` has an index below `C`.
* `Thin P b C`: a path atom of length at most `b` with an index above `C` has coefficient zero.
-/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Step
open YM YM.PhysicalNext.Repeat YM.PhysicalNext
open Function Filter Lattice RG Pressure Pressure.Tube Tree Wilson Finset MeasureTheory
open ConnectedActivityE6 Shell Coat SliceRows Pulse Mask Raw Matter Pond
open Push Push.AbsoluteSums Gas Ursell Trees Multiple Letter OmitClusters RG Shoot Precision SectorMeasure Oriented Reserves
open AnalyticBridge VerifiedReset Collection Quotes UVNext Next.Scheduling
open Extra.Iteration Greenbelt Match Song Refrain Deck Mint Meadow
open ConnectedActivityE6.Blaze Blaze.March Captain Silica Height Brim
open scoped Topology InnerProductSpace Matrix.Norms.Frobenius ContDiff BigOperators Classical

variable {G : Gauge} {c f L₀ : Side} {K : Teller G} {p a W U : ℝ} {X : ConnectedActivityE6.Target G K}
  {o : Target.Order G W} {S : StepData c f} {T : Tube G S} {R : RG.Rep G f}

/-- A path term of length at most `b` has an index below `C`. -/
def Few (P : PathData G) (b C : ℕ) : Prop := ∀ i : Rags, melody P i ≤ b → i ∈ bough C

/-- A path atom of length at most `b` with an index above `C` has coefficient zero. -/
structure Thin (P : PathData G) (b C : ℕ) : Prop where
  cubic : ∀ i, C < i → (P.cubic i).length ≤ b → (P.cubic i).coeff = 0
  quartic : ∀ i, C < i → (P.quartic i).length ≤ b → (P.quartic i).coeff = 0
  loop : ∀ i, C < i → (P.loop i).length ≤ b → (P.loop i).coeff = 0

/-- The letter `x` comes from a path atom with coefficient zero. -/
def Mute (P : PathData G) (x : Music c f) : Prop :=
  x.elim (fun i => (P.cubic i.2.2).coeff = 0) (Sum.elim (fun i => (P.quartic i.2.2).coeff = 0)
    (Sum.elim (fun i => (P.loop i.2.2).coeff = 0) fun _ => False))

theorem placed_zero {k : ℕ} {n : Side} {A : Atom G k} (h : A.coeff = 0) (q : BudgetPoint) (V : Config G n) (x : Site n) :
    A.placed q V x = 0 := by
  have h0 : (fun V : Config G n => A.unmasked V x) = fun _ => 0 := by
    funext V; simp [Atom.unmasked, Atom.poly, h]
  unfold Atom.placed; rw [h0]; unfold masked Set.indicator; split <;> rfl

/-- A polymer with a letter of value zero has weight zero. -/
theorem stream_mute {H : Cash W p a L₀ X o U T R} (χ : Chi) (u : H.fragrances) (i) (x : Music c f)
    (hx : disc S x ∈ (u.2 i).val) (h : Mute R.path x) (V : Config G c) : stream H χ V u = 0 := by
  have hz (F : Tree.Forest S.ratio) (Y : Coat T F) J z : Polar.floating Y o.a R W X.table z J X.halo (u.2 i).val = 0 := by
    unfold Polar.floating; refine Finset.prod_eq_zero hx ?_
    rcases x with x | x | x | x
    · change Real.exp (-Raw.orientation * R.beta * (R.path.cubic x.2.2).placed _ _ _ * _) - 1 = _
      rw [placed_zero h, mul_zero, zero_mul, Real.exp_zero, sub_self]
    · change Real.exp (-Raw.orientation * R.beta * (R.path.quartic x.2.2).placed _ _ _ * _) - 1 = _
      rw [placed_zero h, mul_zero, zero_mul, Real.exp_zero, sub_self]
    · change Real.exp (-Raw.orientation * (R.path.loop x.2.2).placed _ _ _ * _) - 1 = _
      rw [placed_zero h, mul_zero, zero_mul, Real.exp_zero, sub_self]
    · exact h.elim
  have hV (F : Tree.Forest S.ratio) (Y : Coat T F) : Shield.shelter Y W o.a (u.2 i).val R X.table X.halo = 0 := by
    unfold Shield.shelter; split
    next => unfold Shield.seating; simp only [Shield.bars, Pond.likely, hz, mul_zero, MeasureTheory.integral_zero, sum_const_zero]
    rfl
  have hv : leaflet H χ V (u.2 i) = 0 := by
    unfold leaflet Pond.likely Stained.fringe; simp_rw [hV, MeasureTheory.integral_zero, sum_const_zero, mul_zero]
  unfold stream Gas.term; rw [prod_eq_zero (Finset.mem_univ i) hv, mul_zero, zero_div]

local notation "B" => radiusB p

/-- A short polymer that is not counted at order `C` has weight zero. -/
theorem poet_mute {H : Cash W p a L₀ X o U T R} {C : ℕ} (h : Thin R.path B C) (χ : Chi) (z : Poet H)
    (hz : z ∉ calendar H C) (V : Config G c) : stream H χ V (vintage z.val z.property) = 0 := by
  rw [Meadow.tunes] at hz; push Not at hz; obtain ⟨j, hj⟩ := hz
  obtain ⟨x, hx, hC⟩ := Finset.not_subset.mp hj
  rw [pocket, not_le] at hC
  have hl := (z.property.each j).earns x hx
  refine stream_mute χ _ j x (Finset.mem_map_of_mem _ hx) ?_ V
  rcases x with x | x | x | x
  · exact h.cubic _ hC hl
  · exact h.quartic _ hC hl
  · exact h.loop _ hC hl
  · exact absurd hC (Nat.not_lt_zero _)

theorem calendar_mono (H : Cash W p a L₀ X o U T R) {C k : ℕ} (h : C ≤ k) : calendar H C ⊆ calendar H k := by
  intro z hz; rw [Meadow.tunes] at hz ⊢
  exact fun j x hx => (pocket _ _).mpr (((pocket _ _).mp (hz j hx)).trans h)

theorem bough_mono {C k : ℕ} (h : C ≤ k) : bough C ⊆ bough k := by
  have hr := Finset.range_subset_range.mpr h
  exact Finset.disjSum_mono (Finset.product_subset_product_right (Finset.disjSum_mono (subset_refl _) (Finset.product_subset_product hr hr)))
    (Finset.disjSum_mono hr (Finset.disjSum_mono hr hr))

theorem ripened_eq {P : PathData G} {b C k : ℕ} (h : Few P b C) (hk : C ≤ k) : ripened P b k = ripened P b C := by
  ext i; simp only [ripened, mem_filter]
  exact ⟨fun hi => ⟨h i hi.2, hi.2⟩, fun hi => ⟨bough_mono hk hi.1, hi.2⟩⟩

variable {H : Cash W p a L₀ X o U T R} {C k : ℕ}

/-- The vacuum density of a step is the same for all orders from `C` on. -/
theorem barony_order (hu : Thin R.path B C) (hd : Few T.down B C) (hk : C ≤ k) (χ : Chi) (γ : ℝ) :
    barony H χ k γ = barony H χ C γ := by
  refine congrArg Meadow.atlas (congrArg₂ (· + ·) ?_ ?_)
  · funext x V; unfold echoing; symm
    refine Finset.sum_subset (Finset.filter_subset_filter _ (calendar_mono H hk)) fun z hz hC => ?_
    have h0 : z ∉ calendar H C := fun h => hC (mem_filter.mpr ⟨h, (mem_filter.mp hz).2⟩)
    unfold offer; rw [poet_mute hu χ z h0, mul_zero]
  · unfold garner; rw [ripened_eq hd hk]

theorem bouquet_mono (hk : C ≤ k) : bouquet H C ⊆ bouquet H k :=
  Finset.disjSum_mono (Finset.map_subset_map.mpr (calendar_mono H hk))
    (Finset.map_subset_map.mpr (Finset.product_subset_product_right (Finset.filter_subset_filter _ (bough_mono hk))))

variable {R' : RG.Rep G f} {I : Cash W p a L₀ X o U T R'}

/-- A term that is counted at order `k` and not at order `C` is zero. -/
theorem opus_order (hu : Thin R.path B C) (hd : Few T.down B C) (hk : C ≤ k) (Y : Match.Alliance I H 1 0)
    (hp : R'.path = R.path) (hs : I.supportP = H.supportP) (hY : Y.units = Equiv.refl _) (χ : Chi) (γ : ℝ)
    {z : Magazine I} (h1 : z ∈ bouquet I k) (h0 : z ∉ bouquet I C) : opus I Y χ γ z = 0 := by
  rcases z with z | z
  · obtain ⟨i, hi, rfl⟩ := mem_map.mp (inl_mem_disjSum.mp h1)
    have hC : i ∉ calendar I C := fun h => h0 (inl_mem_disjSum.mpr (mem_map_of_mem _ h))
    have hC' : firstBatch hp hs i ∉ calendar H C := fun h => hC ((Meadow.tunes i C).mpr ((Meadow.tunes (firstBatch hp hs i) C).mp h))
    funext V
    change (-1 : ℝ) * stream H χ V (Y.furrow (booths I i)) = 0
    rw [identifies Y hp hY hs i]
    change (-1 : ℝ) * stream H χ V (vintage (firstBatch hp hs i).val (firstBatch hp hs i).property) = 0
    rw [poet_mute hu χ _ hC', mul_zero]
  · refine absurd (inr_mem_disjSum.mpr ?_) h0
    rw [← ripened_eq hd hk]; exact inr_mem_disjSum.mp h1

/-- The main source is the same for all orders from `C` on. -/
theorem timbres_order (hu : Thin R.path B C) (hd : Few T.down B C) (hk : C ≤ k) (Y : Match.Alliance I H 1 0)
    (hp : R'.path = R.path) (hs : I.supportP = H.supportP) (hY : Y.units = Equiv.refl _) (χ : Chi) (γ : ℝ) :
    timbres Y (χ := χ) γ k = timbres Y (χ := χ) γ C := by
  suffices h : hKeep Y (χ := χ) γ k = hKeep Y (χ := χ) γ C by unfold timbres; rw [h]
  funext z; unfold hKeep
  by_cases h0 : z ∈ bouquet I C
  · rw [if_pos h0, if_pos (bouquet_mono hk h0)]
  · rw [if_neg h0]; split
    next h1 => exact (opus_order hu hd hk Y hp hs hY χ γ h1 h0).symm
    rfl

/-- The local vacuum correction is the same for all orders from `C` on. -/
theorem earned_order (hu : Thin R.path B C) (hd : Few T.down B C) (hk : C ≤ k) (Y : Match.Alliance H H 1 0)
    (hY : Y.units = Equiv.refl _) (q : BudgetPoint) (γ : ℝ) : Trio.earned q Y γ k = Trio.earned q Y γ C := by
  funext i V; unfold Trio.earned; symm
  refine Finset.sum_subset (fun x hx => (petaled H x).mpr (bouquet_mono hk ((petaled H x).mp hx))) fun x h1 h0 => ?_
  have h2 : (plusone H Y Chi.canonical γ).logRead x = 0 := by
    change choir (opus H Y Chi.canonical γ) (pennant H x) = 0
    unfold choir
    rw [opus_order hu hd hk Y rfl rfl hY _ γ ((petaled H x).mp h1) fun h => h0 ((petaled H x).mpr h)]
    funext V; simp
  have h3 : (((Beam.marquee H q).read (plusone H Y Chi.canonical γ))).regularOccurrence q x V = 0 := by
    change masked _ _ ((plusone H Y Chi.canonical γ).logRead x) V = 0
    rw [h2]; unfold masked Set.indicator; split <;> rfl
  rw [h3, mul_zero]

/-! ## The steps of the source -/

section chord
open Extra.Iteration Testing PriceCompiler Opera Org Supply Time Input
open JointLoad JointLoad.Heir JointLoad.Heir.Suite JointLoad.Psalm Clockwork Roof Daisy Charity Rain Roost Lotus Mallow Marlin Trio
open UVNext.CouplingReset Animals Progress.DirectedRecipe Ovens

variable {X : Metals G} {D : Supply.Rolls X.p} {A : Alloy X D} {R : Factor A} {N m n C : ℕ} {c c₁ : ℝ}

/-- `C` is large enough for the step from level `m + 1` to level `m` at cutoff `N`. The period does not occur. -/
def Enough (A : Alloy X D) (N m C : ℕ) : Prop :=
  Thin (A.B.kin.path N (m + 1)) (radiusB (A.B.a.clock.hatBeta m)) C ∧
    Few (A.B.kin.path N m) (radiusB (A.B.a.clock.hatBeta m)) C

theorem offers_order (h : Enough A N m C) {k : ℕ} (hk : C ≤ k) (Z : Zeal R.target R.shape A N m)
    (b : lands A m) : Z.offers k b = Z.offers C b := by
  funext i; exact barony_order (H := Z.tiers i b) h.1 h.2 hk _ _

/-- **The output of a step does not change when the order passes `C`.** -/
theorem moment_order (h : Enough A N m C) (W V : Chord R N m n c c₁) (ht : W.tone = V.tone) (Y : Chord.Flight A N m n)
    (hW : C ≤ W.pitch Y) (hV : C ≤ V.pitch Y) : W.moment Y = V.moment Y := by
  have hu : Thin Y.val.path (radiusB (A.B.a.clock.hatBeta m)) C := by
    have hp : Y.val.path = A.B.kin.path N (m + 1) :=
      Y.property.1.path.trans (congrFun (congrFun (spatial A).bases N) (m + 1))
    rw [hp]; exact h.1
  have hr : W.rates Y = V.rates Y := by
    unfold Chord.rates; rw [ht, offers_order h hW, offers_order h hV]
  have hs : W.sight Y = V.sight Y := rfl
  have e1 := (timbres_order (I := W.sight Y) hu h.2 hW (W.termF Y) rfl rfl rfl Chi.canonical (A.B.kin.alpha N m)).trans
    (timbres_order (I := W.sight Y) hu h.2 hV (W.termF Y) rfl rfl rfl Chi.canonical (A.B.kin.alpha N m)).symm
  have e2 := (earned_order hu h.2 hW (W.termF Y) rfl (A.B.a.budget m) (A.B.kin.alpha N m)).trans
    (earned_order hu h.2 hV (W.termF Y) rfl (A.B.a.budget m) (A.B.kin.alpha N m)).symm
  have e3 := (barony_order (H := W.sight Y) hu h.2 hW Chi.canonical (A.B.kin.alpha N m)).trans
    (barony_order (H := W.sight Y) hu h.2 hV Chi.canonical (A.B.kin.alpha N m)).symm
  have ho : W.offerT Y = V.offerT Y := by
    change Marlin.bison (Meadow.timbres (W.termF Y) (χ := Chi.canonical) _ (W.pitch Y)) (ornament _ (W.rates Y)) _ =
      Marlin.bison (Meadow.timbres (W.termF Y) (χ := Chi.canonical) _ (V.pitch Y)) (ornament _ (V.rates Y)) _
    rw [e1, hr]
    refine congrArg (Marlin.bison _ _) ?_
    funext i U; unfold Trio.insight
    rw [show Trio.earned _ _ _ _ i U = _ from congrFun (congrFun e2 i) U, show barony _ _ _ _ i 1 = _ from congrFun (congrFun e3 i) 1]
    rfl
  have hq : W.source Y = V.source Y := by unfold Chord.source; rw [ho]; rfl
  unfold Chord.moment; rw [hq]; rfl

/-- The two conditions of the source on an order hold for all orders from `C` on, or for none. -/
theorem retired_order (h : Enough A N m C) {Z : Zeal R.target R.shape A N m} {c₁ c₂ : ℝ}
    {L : Listing G (A.B.a.S.side (m + 1) n)} {d k : ℕ} (hd : C ≤ d) (hk : C ≤ k)
    (H : Retired R.shape A Z n c₁ c₂ L d) : Retired R.shape A Z n c₁ c₂ L k := by
  refine ⟨fun Q J hc he hr x hx => ?_⟩
  have h1 := H.emits Q J hc he hr x hx
  let y := J.latch x
  have hp : (Q y).path = A.B.kin.path N (m + 1) :=
    (he _ y.2).1.path.trans (congrFun (congrFun (spatial A).bases N) (m + 1))
  have hq := (he _ J.he).1.path.trans (he _ y.2).1.path.symm
  have hu : Thin (Q y).path (radiusB (A.B.a.clock.hatBeta m)) C := by rw [hp]; exact h.1
  have hs : J.base.supportP = (J.houses y).supportP :=
    Match.same_area hq (hc.reg _ J.he _ y.2) (hc.forced _ J.he _ y.2)
  have e1 : uptick J k x = uptick J d x :=
    (timbres_order (I := J.base) hu h.2 hk (J.sister y) hq hs (J.agrees y) Chi.canonical _).trans
      (timbres_order (I := J.base) hu h.2 hd (J.sister y) hq hs (J.agrees y) Chi.canonical _).symm
  have e2 : beams J he Z k x = beams J he Z d x := by
    unfold beams; rw [offers_order h hk, offers_order h hd]
  rw [e1, e2]; exact h1

/-- **One order for all periods.** For fixed `N` and `m` there are steps for all periods with the same constant order. -/
theorem steady_chords (h : Enough A N m C) (hm : m < N) (hR : Roofing R c c₁) (Z : Zeal R.target R.shape A N m) (n : ℕ) :
    ∃ W : Chord R N m n c c₁, W.tone = Z ∧ ∀ u, W.order u = max N C := by
  have h1 (v : Listing G (A.B.a.S.side (m + 1) n)) : Retired R.shape A Z n (1/16) (1/16) v (max N C) := by
    obtain ⟨d, h1, h2⟩ := ((Rain.celebrates R.pledging hm R.inn (R.settles _ _) R.floor Z v).and
      (eventually_ge_atTop C)).exists
    exact retired_order h h2 (le_max_right _ _) h1
  have h2 (v : Listing G (A.B.a.S.side (m + 1) n)) : Retired R.shape A Z n c c₁ v (max N C) := by
    obtain ⟨d, h1, h2⟩ := ((Rain.celebrates hR hm R.inn (R.settles _ _) R.floor Z v).and
      (eventually_ge_atTop C)).exists
    exact retired_order h h2 (le_max_right _ _) h1
  exact ⟨⟨hm, hR, Z, fun _ => max N C, h1, h2, fun _ => le_max_left _ _⟩, rfl, fun _ => rfl⟩

/-- **A full list of steps whose orders and vacuum densities do not depend on the period.** -/
theorem steady_lyrics (h : ∀ N m, m < N → ∃ C, Enough A N m C) (hR : Roofing R c c₁) :
    ∃ (V : Lyrics R c c₁) (o : ℕ → ℕ → ℕ) (Z : ∀ N m, m < N → Zeal R.target R.shape A N m),
      ∀ N m n (hm : m < N), Enough A N m (o N m) ∧ (V.prim N m n hm).tone = Z N m hm ∧ ∀ u, (V.prim N m n hm).order u = o N m := by
  obtain ⟨V⟩ := Lyrics.licenses hR
  choose C hC using h
  let Z : ∀ N m, m < N → Zeal R.target R.shape A N m := fun N m hm => (V.prim N m 0 hm).tone
  choose W h1 h2 using fun N m n hm => steady_chords (hC N m hm) hm hR (Z N m hm) n
  refine ⟨⟨W, V.start, V.origins⟩, fun N m => if hm : m < N then max N (C N m hm) else 0, Z, fun N m n hm => ?_⟩
  simp only [dif_pos hm]
  have hb := le_max_right N (C N m hm)
  refine ⟨⟨⟨fun i hi => (hC N m hm).1.cubic i (hb.trans_lt hi), fun i hi => (hC N m hm).1.quartic i (hb.trans_lt hi),
    fun i hi => (hC N m hm).1.loop i (hb.trans_lt hi)⟩, fun i hi => bough_mono hb ((hC N m hm).2 i hi)⟩, h1 N m n hm, h2 N m n hm⟩

end chord

end YangMills.Locality.Step

#print axioms YangMills.Locality.Step.moment_order
#print axioms YangMills.Locality.Step.steady_lyrics
