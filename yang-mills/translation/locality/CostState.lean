import CostOwn
import StepCover

/-! # One transplant for both fields

`StepLift.lean` moves a state to another torus along a pairing of labels (`Match`). This file shows that the vacuum
constant is local for the same transplant, so `raise` serves as `lift` for the state and for the constant.

`covering_copy`: a pairing along the covering map copies the incoming activities in the sense of `InputCopy`.
`level_cost_cover`: the bound of `level_cost_local` for any two live inputs that match, on periods that divide each other.
`raise_cost`: the bound for a cut state and its transplant (`cost_copy` in `Pieces`).
`divisor_chain`: a schedule with common multiples has a sequence of periods in which each divides the next. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open Finset
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Matrix YM.Wilson
open YM.ConnectedActivityE6 YM.Precision YM.Bid RG.Supply Pressure.Testing YM.Input RG.Shoot
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Greenbelt YM.PhysicalNext.Repeat.Deck
open YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.FullVolume.Urns Pressure.Stores Pressure.Tube YangMills.Locality.Step
open YM.AnalyticBridge.VerifiedReset YM.AnalyticBridge.VerifiedReset.Collection
open YM.Push YM.Push.AbsoluteSums YM.Push.AbsoluteSums.Animals
open scoped Classical Topology

/-! ## The copy of the activities -/

section copies
variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he

variable {p : BudgetPoint} {s n : ℕ} {x : Site C} {A : Listing G f} {A' : Listing G F}

/-- The pull-back of a field looks like the field. -/
lemma look_links (hd : f.val ∣ F.val) (z : Site F) (U : Config G f) :
    look (splitter hd z) z ((L).high.links U) = U := by
  funext e
  change U (splitter _ (mv (splitter hd z) z e.1), e.2) = U e
  rw [split_mv]

lemma cut_mv (hd : f.val ∣ F.val) (z : Site F) (X : Support f) :
    (X.image (mv (splitter hd z) z)).image (L).high.cut = X := down_up hd z X

/-- A small set that has a site near `x`, and whose image is near the image of `x`, is near `x`. -/
lemma near_up (hd : f.val ∣ F.val) {k : ℕ} (hk : 2 * k < f.val) (hn : 2 * (P.L.val * (2 * n + 1)) < f.val)
    {y w : Site F} (hy : (decreed H).parent y ∈ neighbors n x) (hw : separation w y ≤ k)
    (h1 : (decreed h).parent (splitter hd w) ∈ neighbors n ((L).low.cut x)) : (decreed H).parent w ∈ neighbors n x := by
  obtain ⟨w', h2, h3⟩ := fine_up (hC := hC) (he := he) (H := H) x _ h1
  have h4 : separation w' y ≤ P.L.val * (2 * n + 1) := fine_near (decreed H) h3 hy
  have h5 : w' = w := split_inj hd (x := y) (r := max k (P.L.val * (2 * n + 1))) (by omega)
    (h4.trans (le_max_right _ _)) (hw.trans (le_max_left _ _)) h2
  exact h5 ▸ h3

/-- **A pairing along the covering map copies the incoming activities**, if all labels below that are not zero are
small. No symmetry of the values is used. -/
theorem covering_copy {hd : f.val ∣ F.val} {W : Match p s A A'} (K : Covering hd W) (hr : Step.Room p s f)
    (hn : 2 * n < c.val) (hn' : 2 * (P.L.val * (2 * n + 1)) < f.val) {v : MatrixP G f}
    (small_e : ∀ i, v.1 i ≠ 0 → coverNumber p.B (A.reg i).support < s)
    (small_k : ∀ i, v.2 i ≠ 0 → coverNumber p.B (A.hard i).support < s) {R : RG.Rep G f} {R' : RG.Rep G F}
    (e : R.activities = Match.low A v) (e' : R'.activities = W.high v) :
    InputCopy (L) R R' n x (fun j => (W.e j).getD 0) (fun j => (W.k j).getD 0) := by
  have hr' : 2 * Step.reach p.B s < f.val := by unfold Step.Room at hr; omega
  have some_k : ∀ j, R'.activities.K j ≠ 0 → ∃ i, W.k j = some i := fun j h0 => by
    rw [e'] at h0
    change (W.values v).2 j ≠ 0 at h0
    cases hj : W.k j with
    | none => rw [W.values_k0 hj] at h0; exact (h0 rfl).elim
    | some i => exact ⟨i, rfl⟩
  have some_e : ∀ j, R'.activities.E j ≠ 0 → ∃ i, W.e j = some i := fun j h0 => by
    rw [e'] at h0
    change (W.values v).1 j ≠ 0 at h0
    cases hj : W.e j with
    | none => rw [W.values_e0 hj] at h0; exact (h0 rfl).elim
    | some i => exact ⟨i, rfl⟩
  have down_k : ∀ {j i}, W.k j = some i → (A.hard i).support = (A'.hard j).support.image (L).high.cut := fun hj => by
    rw [W.k_support hj, K.k_site hj, cut_mv]
  have down_e : ∀ {j i}, W.e j = some i → (A.reg i).support = (A'.reg j).support.image (L).high.cut := fun hj => by
    rw [W.e_support hj, K.e_site hj, cut_mv]
  have value_k : ∀ {j i}, W.k j = some i → ∀ U, (W.values v).2 j ((L).high.links U) = v.2 i U := fun hj U => by
    rw [W.values_k hj, K.k_site hj]; exact congr_arg (v.2 _) (look_links hd _ U)
  have value_e : ∀ {j i}, W.e j = some i → ∀ U, (W.values v).1 j ((L).high.links U) = v.1 i U := fun hj U => by
    rw [W.values_e hj, K.e_site hj]; exact congr_arg (v.1 _) (look_links hd _ U)
  rcases R with ⟨_, _, _, _, _, _⟩
  rcases R' with ⟨_, _, _, _, _, _⟩
  subst e e'
  constructor
  · intro j h0 _
    obtain ⟨i, hj⟩ := some_k j h0
    rw [hj]
    refine ⟨down_k hj, ?_, value_k hj⟩
    change (A.hard i).inventory = (A'.hard j).inventory.image _
    rw [W.k_inventory hj, K.k_site hj, cut_mv]
  · intro i j hi hj h1 h2 h3
    obtain ⟨a, ha⟩ := some_k i hi
    obtain ⟨b, hb⟩ := some_k j hj
    rw [ha, hb] at h3
    obtain rfl : a = b := h3
    obtain ⟨z, hz⟩ := (A'.hard i).inventory_ne
    have hz := (A'.hard i).inventory_sup hz
    have h4 := mem_image_of_mem (L).high.cut hz
    rw [← down_k ha, down_k hb] at h4
    obtain ⟨w, hw, h5⟩ := mem_image.1 h4
    obtain rfl := fine_inj (hC := hC) (he := he) (h := h) (H := H) hn (h2 w hw) (h1 z hz) h5
    exact K.k_inj ha hb hz hw
  · intro i h0 h1
    obtain ⟨o, ho⟩ := (A.hard i).inventory_ne
    have ho := (A.hard i).inventory_sup ho
    obtain ⟨y, hy, h2⟩ := fine_up (hC := hC) (he := he) (H := H) x o (h1 o ho)
    obtain ⟨j, hj, h3⟩ := K.k_all i (small_k i h0) y (by rw [show splitter hd y = o from hy]; exact ho)
    refine ⟨j, by rw [hj]; rfl, fun h4 => h0 (funext fun U => ?_), fun w hw => ?_⟩
    · change v.2 i U = 0
      rw [← value_k hj]; exact congr_fun h4 _
    · have h5 : coverNumber p.B (A'.hard j).support < s := by
        have := (W.cover_k hr (Nat.le_of_dvd F.pos hd) hj)
        rw [this]; exact W.k_small hj
      refine near_up hd hr' hn' h2 (near_of_cover h3 h5.le w hw) (h1 _ ?_)
      change _ ∈ (A.hard i).support
      rw [down_k hj]; exact mem_image_of_mem _ hw
  · intro j h0 _
    obtain ⟨i, hj⟩ := some_e j h0
    rw [hj]
    exact ⟨down_e hj, value_e hj⟩
  · intro i j hi hj h1 h2 h3
    obtain ⟨a, ha⟩ := some_e i hi
    obtain ⟨b, hb⟩ := some_e j hj
    rw [ha, hb] at h3
    obtain rfl : a = b := h3
    refine K.e_inj ha hb (fine_inj (hC := hC) (he := he) (h := h) (H := H) hn (h1 _ (A'.reg i).anchor)
      (h2 _ (A'.reg j).anchor) ?_)
    exact (K.e_site ha).symm.trans (K.e_site hb)
  · intro i h0 h1
    obtain ⟨y, hy, h2⟩ := fine_up (hC := hC) (he := he) (H := H) x _ (h1 _ (A.reg i).anchor)
    obtain ⟨j, hj, h3⟩ := K.e_all i (small_e i h0) y hy
    refine ⟨j, by rw [hj]; rfl, fun h4 => h0 (funext fun U => ?_), fun w hw => ?_⟩
    · change v.1 i U = 0
      rw [← value_e hj]; exact congr_fun h4 _
    · have h5 : coverNumber p.B (A'.reg j).support < s := by
        have := (W.cover_e hr (Nat.le_of_dvd F.pos hd) hj)
        rw [this]; exact W.e_small hj
      refine near_up hd hr' hn' h2 (near_of_cover (h3 ▸ (A'.reg j).anchor) h5.le w hw) (h1 _ ?_)
      change _ ∈ (A.reg i).support
      rw [down_e hj]; exact mem_image_of_mem _ hw

/-- **The published transplant of a cut state copies the incoming activities.** -/
theorem raise_copy {b k : ℝ} {b0 : 0 < b} {k0 : 0 < k} (hd : f.val ∣ F.val) (hl : f.val ≤ F.val) (hr : Step.Room p s f)
    (hn : 2 * n < c.val) (hn' : 2 * (P.L.val * (2 * n + 1)) < f.val) (S : Show (priceAt G f p b0 k0))
    {R : RG.Rep G f} {R' : RG.Rep G F} (e : R.activities = issue p (val (cutS s S)))
    (e' : R'.activities = issue p (val (raise hd hl hr S))) :
    InputCopy (L) R R' n x (fun j => ((coverMatch G hd hl hr).e j).getD 0)
      (fun j => ((coverMatch G hd hl hr).k j).getD 0) := by
  refine covering_copy (coverMatch_covering G hd hl hr) hr hn hn' (v := cutV p s (layout G f p) (val S)) ?_ ?_ e ?_
  · intro i hi
    by_contra h0
    exact hi (cutV_e0 h0)
  · intro i hi
    by_contra h0
    exact hi (cutV_k0 h0)
  · rw [e']
    change issue p ((coverMatch G hd hl hr).values (val S)) = issue p ((coverMatch G hd hl hr).values _)
    rw [Match.values_small _ le_rfl]
end copies

/-! ## The vacuum constant -/

section level
variable {G : Gauge} {Cs : Sheet G} {Mp : MapPrices} {D : Supply.Rolls Cs}
variable {Θ : Protection D} {W : Delays Θ} {Y : Bar W} {I : Wait Y}
variable {O : ChartRatio G} {K : PostCost D} (B : Directed G I O Mp K)

/-- The difference of the vacuum constants per site of two inputs of level `m + 1`. -/
def costDiff {m q t : ℕ} (R : RG.Rep G (B.a.S.side (m + 1) q)) (R' : RG.Rep G (B.a.S.side (m + 1) t)) : ℝ :=
  |Real.log ((B.a.clock.op m q).push R.beta R.eval (1 : Config G (B.a.S.side m q))) /
      (Fintype.card (Site (B.a.S.side m q)) : ℝ) -
    Real.log ((B.a.clock.op m t).push R'.beta R'.eval (1 : Config G (B.a.S.side m t))) /
      (Fintype.card (Site (B.a.S.side m t)) : ℝ)|

/-- **`cost_local` for two live inputs that match**, on a period and a multiple of it. -/
theorem level_cost_cover (hS : ∀ N m n, m ≤ N → Bid.Sworn (B.M.H N m) n G) {N m q t : ℕ} (hm : m < N)
    (hqt : (B.a.S.period q).val ∣ (B.a.S.period t).val)
    (b : Book (Pressure.Testing.query Cs Mp (B.a.clock.J (m + 1)) (B.a.clock.J m)) (D.L (B.a.clock.J (m + 1))))
    (hb : b.start ≤ B.a.clock.hatBeta m)
    {R : RG.Rep G (B.a.S.side (m + 1) q)} (hR : Lives B.bake N (m + 1) q R) (hx : R.beta ∈ band B.a (m + 1))
    {R' : RG.Rep G (B.a.S.side (m + 1) t)} (hR' : Lives B.bake N (m + 1) t R') (J : SameInput R R') (hv : R'.v = R.v)
    {ke kd : ℕ → ℕ} (A : ∀ (M : ℕ) (hC : (B.a.S.side m t).val = (B.a.S.side m q).val * M)
      (he : 2 ≤ (B.a.S.side m q).val) x, InputCopy (Lace.project (h := (B.a.clock.op m q).sizes)
        (H := (B.a.clock.op m t).sizes) hC he) R R' (ball (B.a.S.side m q).val) x ke kd) :
    costDiff B R R' ≤ b.size * Real.exp (-(b.rate / (4 * radiusB (B.a.clock.hatBeta m) + 2) *
      (((B.a.S.period q).val : ℝ) * (B.a.S.denominator m).val))) := by
  obtain ⟨M, hM⟩ : (B.a.S.side m q).val ∣ (B.a.S.side m t).val := by
    unfold Schedule.side; rw [PNat.mul_coe, PNat.mul_coe]; exact Nat.mul_dvd_mul_right hqt _
  have works : ∀ n, Works (Pressure.Testing.query Cs Mp (B.a.clock.J (m + 1)) (B.a.clock.J m))
      (D.L (B.a.clock.J (m + 1))) (B.a.clock.hatBeta m) (B.a.clock.op m n) (ships B N m n) := fun n =>
    ⟨Pressure.Testing.proceeds B N m n hm, YM.Push.PriceCompiler.block_eq B.valid m, by
      rw [add_comm 1]; exact B.a.fits.sizeT m n⟩
  have stamp : ∀ n, YM.ConnectedActivityE6.SliceRows.Stamp (ships B N m n) := fun n =>
    ⟨B.M.H N (m + 1), B.M.H N m, B.plan.crossings N m n hm, B.plan.stack N m n hm, hS N _ _ hm, hS N _ _ hm.le,
      B.support.links _ _ hm, B.support.links _ _ hm.le, _, _, B.plan.all N _ hm _, _, _, B.plan.all _ m hm.le _⟩
  have hi := Application.intake_at B N m q hm R hR hx
  have hi' := Application.intake_at B N m t hm R' hR' (J.beta ▸ hx)
  have hled := b.ledger _ hb
  have hs := (works q).fits
  obtain ⟨c', r⟩ := (hled.2 _ _ _ (ships B N m q) (works q)).2 (stamp q) R hi
  obtain ⟨d', r'⟩ := (hled.2 _ _ _ (ships B N m t) (works t)).2 (stamp t) R' hi'
  have g := half_cost (h := (B.a.clock.op m q).sizes) (H := (B.a.clock.op m t).sizes) (hC := hM) (he := le_trans (by omega) hs) J rfl
    hv c' d' YM.Push.SectorMeasure.Chi.canonical r r' (B.a.budget m) rfl hs le_rfl (A M hM (le_trans (by omega) hs))
  refine g.trans ?_
  have hside : ((B.a.S.side m q).val : ℝ) = ((B.a.S.period q).val : ℝ) * (B.a.S.denominator m).val := by
    unfold Schedule.side; rw [PNat.mul_coe]; push_cast; rfl
  have hL : (B.a.clock.op m q).patch.L = D.L (B.a.clock.J (m + 1)) := YM.Push.PriceCompiler.block_eq B.valid m
  have hΓ : b.J.overture (D.L (B.a.clock.J (m + 1))) b.μ (B.a.clock.hatBeta m) b.X.degrees ≤ 1 := by
    have h3 := hled.1
    have h4 : betaF G (B.a.clock.hatBeta m) (D.L (B.a.clock.J (m + 1))) ^ b.X.wanting ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ b.X.arrives.le
      have := hi.height; rw [hL] at this; exact this.le
    have h5 : b.J.mergeScale (D.L (B.a.clock.J (m + 1))) b.μ (B.a.clock.hatBeta m) b.X.degrees =
      20 * b.J.overture (D.L (B.a.clock.J (m + 1))) b.μ (B.a.clock.hatBeta m) b.X.degrees := rfl
    linarith
  rw [hside, ← mul_div_assoc, ← div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  unfold costSize bonds Book.size Book.gap Book.grade
  rw [hL]
  have h6 : (1 - 1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  rw [h6]
  have h7 := Real.exp_pos ((b.X.earn + b.X.two) * (b.J.halo + 3))
  have h8 := b.gap_pos
  have h9 : 0 ≤ (((D.L (B.a.clock.J (m + 1))).val : ℝ) ^ 4 * 4 * Fintype.card G.ColorIndex) / b.gap := by positivity
  unfold Book.gap at h9
  nlinarith
end level

/-! ## A run with slow constants -/

section run
open YM.PhysicalNext.Repeat.Legato
variable {G : Gauge} (R : Run G)

/-- **`cost_copy` for the transplant of states.** For a run with slow constants and every power `P` there is an error
`e` that tends to zero with the period, such that the constants of a live input whose activities are the cut state `cutS s S` and of
a live input whose activities are its transplant `raise S` differ per site by at most `e q / den m ^ P`, for all levels, all
states, all cuts with room, and all periods that are multiples of the first. -/
theorem raise_cost (h : Priced R) (P : ℕ) : ∃ e : ℕ → ℝ, (∀ q, 0 ≤ e q) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ {N m q t : ℕ}, m < N → (R.alloy.B.a.S.period q).val ∣ (R.alloy.B.a.S.period t).val →
      ∀ {p : BudgetPoint} {b k : ℝ} {b0 : 0 < b} {k0 : 0 < k} {s : ℕ}
        (hd : (R.alloy.B.a.S.side (m + 1) q).val ∣ (R.alloy.B.a.S.side (m + 1) t).val)
        (hl : (R.alloy.B.a.S.side (m + 1) q).val ≤ (R.alloy.B.a.S.side (m + 1) t).val)
        (hr : Step.Room p s (R.alloy.B.a.S.side (m + 1) q)) (S : Show (priceAt G (R.alloy.B.a.S.side (m + 1) q) p b0 k0))
        {X : RG.Rep G (R.alloy.B.a.S.side (m + 1) q)} {X' : RG.Rep G (R.alloy.B.a.S.side (m + 1) t)},
        X.activities = issue p (val (cutS s S)) → X'.activities = issue p (val (raise hd hl hr S)) →
        SameInput X X' → X'.v = X.v →
        Lives R.alloy.B.bake N (m + 1) q X → Lives R.alloy.B.bake N (m + 1) t X' →
        X.beta ∈ band R.alloy.B.a (m + 1) →
          costDiff R.alloy.B X X' ≤ e q / ((R.alloy.B.a.S.denominator m).val : ℝ) ^ P := by
  obtain ⟨A₀, σ, hA, hσ, H⟩ := h
  refine ⟨fun q => A₀ * ((2 * (1 + P)).factorial / (σ * (R.alloy.B.a.S.period q).val) ^ (2 * (1 + P))),
    fun q => by positivity, ?_, ?_⟩
  · have h1 : Tendsto (fun q => σ * ((R.alloy.B.a.S.period q).val : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp R.alloy.B.a.S.period_strict.tendsto_atTop).const_mul_atTop hσ
    have h2 := (tendsto_pow_atTop (n := 2 * (1 + P)) (by omega)).comp h1
    have h3 := (h2.const_div_atTop ((2 * (1 + P)).factorial : ℝ)).const_mul A₀
    rw [mul_zero] at h3
    exact h3
  intro N m q t hm hqt p b k b0 k0 s hd hl hr S X X' e e' J hv hX hX' hx
  obtain ⟨b, hb, h1, h2⟩ := H m
  have hs : 100 ≤ (R.alloy.B.a.S.side m q).val := le_trans (by omega) (R.alloy.B.a.fits.sizeT m q)
  have hball := ball_fine hs
  have hside : (R.alloy.B.a.S.side (m + 1) q).val = (R.alloy.B.a.S.side m q).val * (R.alloy.B.a.clock.op m q).patch.L.val :=
    (R.alloy.B.a.clock.op m q).sizes
  have hpos := (R.alloy.B.a.clock.op m q).patch.L.pos
  refine (level_cost_cover R.alloy.B R.kit.pledging.conducts.full hm hqt b hb hX hx hX' J hv
    fun M hC he x => raise_copy hd hl hr
      (show 2 * ball (R.alloy.B.a.S.side m q).val < (R.alloy.B.a.S.side m q).val by omega) ?_ S e e').trans
    (power_form hA (by exact_mod_cast (R.alloy.B.a.S.denominator m).pos)
      (by exact_mod_cast (R.alloy.B.a.S.period q).pos) hσ h1 h2)
  rw [hside]; nlinarith

/-- **A sequence of periods in which each one divides all later ones.** -/
theorem divisor_chain {S : Schedule} (h : AsDivisors S) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ q t, q ≤ t → (S.period (φ q)).val ∣ (S.period (φ t)).val := by
  let next (a : ℕ) : ℕ := (h (S.period a) (a + 1)).choose
  have hn : ∀ a, a + 1 ≤ next a ∧ (S.period a).val ∣ (S.period (next a)).val := fun a =>
    (h (S.period a) (a + 1)).choose_spec
  let φ : ℕ → ℕ := fun k => next^[k] 0
  have hs : ∀ k, φ (k + 1) = next (φ k) := fun k => iterate_succ_apply' next k 0
  refine ⟨φ, strictMono_nat_of_lt_succ fun k => ?_, fun q t hqt => ?_⟩
  · rw [hs]; exact (hn _).1
  · induction t, hqt using Nat.le_induction with
    | base => exact dvd_rfl
    | succ t _ ih => rw [hs]; exact ih.trans (hn _).2

end run
end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.covering_copy
#print axioms YangMills.Locality.Source.raise_copy
#print axioms YangMills.Locality.Source.level_cost_cover
#print axioms YangMills.Locality.Source.raise_cost
#print axioms YangMills.Locality.Source.divisor_chain
