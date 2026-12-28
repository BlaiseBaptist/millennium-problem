import CostCopy
import CostReal
import YM.AnalyticNext.CONNECTED_ACTIVITY_JETS_E6.Wall
import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Pane.Divisors

/-! # `cost_local` for the published step

`moveTo`: the transplant with a radius that only depends on the side. It serves as `lift` of `MassGap/Winding.lean`.
`half_cost`: one torus and a cover, with an error exponential in the side, for every side the source allows.
`ledger_cost_local`: two sides that need not divide each other, for the transplanted input; nothing is assumed about the
transplant.
`family_cost_local`: the same for the tori of a published trajectory, from `Lives` of the first input only. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open Finset
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Matrix YM.Wilson
open YM.Push YM.Push.AbsoluteSums YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.Push.AbsoluteSums.Ursell YM.Push.AbsoluteSums.Trees YM.Push.AbsoluteSums.Gas
open YM.Push.AbsoluteSums.Animals YM.ConnectedActivityE6.Matter YM.ConnectedActivityE6.Shell
open YM.Push.SectorMeasure YM.ConnectedActivityE6.Pond YM.Next.Fluctuations.Sector YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Greenbelt YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open scoped Classical

/-! ## The trivial bound for two gases -/

lemma pool_crude {ι κ : Type} {n N : Side} {X : ι → Support n} {w : ι → ℝ}
    {Y : κ → Support N} {v : κ → ℝ} {B : ℕ} {a γ δ q : ℝ} (hX : ∀ i, (X i).Nonempty) (hY : ∀ j, (Y j).Nonempty)
    (ha : 0 ≤ a) (h : Ready X B (fun i => ‖w i‖) a γ δ q) (h' : Ready Y B (fun j => ‖v j‖) a γ δ q) :
    |Real.log (total (blocked X) w) / (Fintype.card (Site n) : ℝ) -
      Real.log (total (blocked Y) v) / (Fintype.card (Site N) : ℝ)| ≤ 2 * (γ * (1 - q)⁻¹) := by
  rw [(price_log _ w (hard X) X B (literal_test X hX) ha h).2.2.2.2,
    (price_log _ v (hard Y) Y B (literal_test Y hY) ha h').2.2.2.2]
  have g := perSite_local (small := fun _ _ => False) (small' := fun _ _ => False) (k := 0) ha (decays hX ha h)
    (fun _ => Nat.cast_nonneg _) (union_nonempty hX) (decays hY ha h') (fun _ => Nat.cast_nonneg _) (union_nonempty hY)
    (fun _ _ _ _ => Nat.cast_nonneg _) (fun _ _ _ _ => Nat.cast_nonneg _) fun x y =>
      ⟨⟨⟨fun i => i.2.2.elim, fun i => i.2.2.elim, fun i => i.2.2.elim, fun i => i.2.2.elim⟩,
        fun i => i.2.2.elim, fun i => i.2.2.elim⟩⟩
  rwa [mul_zero, neg_zero, Real.exp_zero, mul_one] at g

/-! ## One torus and a cover -/

/-- The factor in front of the exponential: `g` the relative gap, `Γ` the weight of the gas, `a` its exponent,
`h` the reach of a letter in units of `B`. -/
def costSize (P : Patch) (G : Gauge) (g Γ a : ℝ) (h : ℕ) : ℝ :=
  bonds P G / g + 2 * (Γ * (1 - 1 / 2)⁻¹) * Real.exp (a * (h + 3))

section half
variable {G : Gauge} {c f C F L₀ : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
variable {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {R : RG.Rep G f} {R' : RG.Rep G F}
variable {p a W K₀ K₁ : ℝ} {J : ConnectedActivityE6.Target G K} {o : ConnectedActivityE6.Target.Order G W}
variable {ke kd : ℕ → ℕ} {j₀ : ℕ} {δ e a₀ : ℝ}

theorem half_cost (I : SameInput R R') (hT : T' = re T) (hv : R'.v = R.v)
    (c' : Cash W p a L₀ J o K₁ T R) (C' : Cash W p a L₀ J o K₀ T' R') (χ : Chi)
    (q : Cash.Renewed j₀ a₀ δ e c') (q' : Cash.Renewed j₀ a₀ δ e C') (b : BudgetPoint)
    (hb : b.threshold = Pressure.temp p) {s : ℕ} (hs : 100 * (1 + radiusB p) ≤ s) (hsc : s ≤ c.val)
    (N : ∀ x, InputCopy (L) R R' (ball s) x ke kd) :
    |Real.log ((S).push R.beta R.eval (1 : Config G c)) / (Fintype.card (Site c) : ℝ) -
      Real.log ((Y).push R'.beta R'.eval (1 : Config G C)) / (Fintype.card (Site C) : ℝ)| ≤
      costSize P G (o.gap / o.ample) (J.overture L₀ a p j₀) (a₀ + e) J.halo *
        Real.exp (-(costRate (o.gap / o.ample) (a₀ + e) * ((s : ℝ) / (4 * radiusB p + 2)))) := by
  have hs1 : 100 ≤ s := by omega
  have hg : 0 < o.gap / o.ample := div_pos o.f.spans (zero_lt_one.trans_le o.f.hQ)
  have hg1 : o.gap / o.ample ≤ 1 := (div_le_one (zero_lt_one.trans_le o.f.hQ)).2 (o.f.hv.trans o.f.hQ)
  have ha : 0 ≤ a₀ + e := add_nonneg q.full q.post.le
  have hΓ : 0 ≤ 2 * (J.overture L₀ a p j₀ * (1 - 1 / 2)⁻¹) := by
    have := q.shift.1.le; norm_num; exact this
  have hbo : 0 ≤ bonds P G := by unfold bonds; positivity
  letI : Nonempty (Forest (S).ratio) := Tree.select (S).ratio P.odd_side
  let O : Forest (S).ratio := Classical.arbitrary _
  let O' : Forest (Y).ratio := (L).repeater O
  let X := prism T p χ o.K (1 : Config G c) O
  let X' : Coat T' O' := (prism T' p χ o.K (1 : Config G C) O').taggedL ((L).pullTag Q X.k)
  set k := s / (16 * radiusB p + 8) with hk0
  have hk := (order_room hs).1
  rw [← hk0] at hk
  have e1 : 4 * (k + 1) * radiusB p = 4 * ((k + 1) * radiusB p) := by ring
  have e2 : 10 * (k + 1) * radiusB p = 10 * ((k + 1) * radiusB p) := by ring
  have e3 : radiusB p ≤ (k + 1) * radiusB p := Nat.le_mul_of_pos_left _ k.succ_pos
  have A : Deck.Stellar hC he K p X X' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨fun _ => rfl⟩, rfl,
    c'.laws.data.room, C'.laws.data.room, hT, by omega⟩
  have hm : X.manifest := (flags_flat c p).symm
  have hm' : X'.manifest := (flags_flat C p).symm
  have d := det_local A c' C' hm hm' rfl (N := k) (by omega)
  have g : |Real.log (C'.homesteadPool χ 1) / (Fintype.card (Site C) : ℝ) -
      Real.log (c'.homesteadPool χ 1) / (Fintype.card (Site c) : ℝ)| ≤
      2 * (J.overture L₀ a p j₀ * (1 - 1 / 2)⁻¹) * (Real.exp ((a₀ + e) * (J.halo + 3)) *
        Real.exp (-(costRate (o.gap / o.ample) (a₀ + e) * ((s : ℝ) / (4 * radiusB p + 2))))) := by
    have hball := ball_fine hs1
    by_cases hbig : 2 * (ball s + J.halo * radiusB p + radiusB p + 5) < s
    · exact (cover_pool_local C' c' I hT (by omega) (by omega) (by omega) N χ 1 q' q).trans
        (mul_le_mul_of_nonneg_left (gas_form hs1 ha _ _) hΓ)
    · refine (pool_crude (fun i : C'.ThinP => i.2.1) (fun i : c'.ThinP => i.2.1) ha (C'.first_logsPool χ _ q')
        (c'.first_logsPool χ _ q)).trans ?_
      exact le_mul_of_one_le_right hΓ (gas_trivial hs1 ha _ hbig)
  rw [abs_sub_comm] at g
  have hdet : X'.blank.plate.det = (prism T' p χ o.K (1 : Config G C) O').blank.plate.det :=
    TreeColor.unafraid X' _ rfl C'.laws.intake.ready
  rw [hdet] at d
  have hvol : volumePart (Y) R' J.table = volumePart (S) R J.table := by
    unfold volumePart; rw [I.beta, hv]; rfl
  have d' := det_form (b := bonds P G) hs hg hg1 hbo (a₀ + e)
  rw [← hk0] at d'
  rw [cost_flat c' χ q O b hb, cost_flat C' χ q' O' b hb, hvol]
  unfold costSize
  rw [add_mul]
  rw [abs_le] at d g ⊢
  constructor <;> linarith [d.1, d.2, g.1, g.2]
end half

/-! ## The transplant with a canonical radius -/

/-- The radius of the supports that are kept. -/
def reach (m : Side) : ℕ := (m.val - 1) / 10

/-- **The transplant of an input to a torus of side `N`.** -/
def moveTo {G : Gauge} {m : Side} (R : RG.Rep G m) (N : Side) : RG.Rep G N := transplant (reach m) R N

lemma reach_fit {m N : Side} (h : 200 ≤ m.val) (hN : m.val ≤ N.val) : Fit m N (reach m) :=
  ⟨by unfold reach; omega, h, hN⟩

theorem moveTo_lawful {G : Gauge} {m N : Side} {R : RG.Rep G m} {σ C Λ δ w : ℝ} (h : 200 ≤ m.val)
    (hN : m.val ≤ N.val) (hR : R.Lawful σ C Λ δ w) : (moveTo R N).Lawful σ C Λ δ w :=
  transplant_lawful (reach_fit h hN) hR

lemma same_moved {G : Gauge} {m N : Side} (R : RG.Rep G m) (r : ℕ) : SameInput R (transplant r R N) :=
  ⟨rfl, rfl, rfl, rfl, R.p.threshold_pos.le⟩

/-! ## Two sides, from the published ledger -/

section ledger
variable {G : Gauge} {c f c₂ f₂ C F L₀ : Side} {P : Patch} {M M₂ : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {h₂ : f₂.val = c₂.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
variable {p μ W c₀ : ℝ} {J : ConnectedActivityE6.Target G K} {o : ConnectedActivityE6.Target.Order G W}

/-- An input is admitted together with its transplants. -/
lemma intake_moved {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {R : RG.Rep G f} (hT : T' = re T)
    (I : Intake K T p R) (hF : K.Funds (stepped Q H) T') (h1 : 200 ≤ f.val) (h2 : f.val ≤ F.val) :
    Intake K T' p (moveTo R F) := by
  subst hT
  exact ⟨hF, ⟨I.received.path, I.received.clip, I.received.temp⟩, moveTo_lawful h1 h2 I.cap, I.exponent, I.height,
    I.sizes, I.window⟩

/-- **`cost_local` for two sides that need not divide each other.** `R` is any admitted input. The second input is its
transplant. `C` is a common cover that is only used in the proof. -/
theorem ledger_cost_local (X : ConnectedActivityE6.Target.Expense J)
    (hL : ConnectedActivityE6.Target.Ledgered X L₀ W μ c₀ o p) (hC : C.val = c.val * M) (hC₂ : C.val = c₂.val * M₂)
    (hle : c.val ≤ c₂.val) {T : Tube G (stepped Q h)} {T₂ : Tube G (stepped Q h₂)} {T' : Tube G (stepped Q H)}
    (hT₂ : T₂ = re T) (hT : T' = re T) (w : Works K L₀ p _ T) (w₂ : Works K L₀ p _ T₂) (w' : Works K L₀ p _ T')
    (s : YM.ConnectedActivityE6.SliceRows.Stamp T) (s₂ : YM.ConnectedActivityE6.SliceRows.Stamp T₂) (s' : YM.ConnectedActivityE6.SliceRows.Stamp T')
    {R : RG.Rep G f} (I : Intake K T p R) (b : BudgetPoint) (hb : b.threshold = Pressure.temp p) :
    |Real.log ((stepped Q h).push R.beta R.eval (1 : Config G c)) / (Fintype.card (Site c) : ℝ) -
      Real.log ((stepped Q h₂).push (moveTo R f₂).beta (moveTo R f₂).eval (1 : Config G c₂)) /
        (Fintype.card (Site c₂) : ℝ)| ≤
      2 * costSize P G (o.gap / o.ample) (J.overture L₀ μ p X.degrees) (X.earn + X.two) J.halo *
        Real.exp (-(costRate (o.gap / o.ample) (X.earn + X.two) * ((c.val : ℝ) / (4 * radiusB p + 2)))) := by
  have hs := w.fits
  have hs1 : 100 ≤ c.val := by omega
  have hl := P.coarse
  have hball := ball_fine hs1
  have hcC : c.val ≤ C.val := Nat.le_of_dvd C.pos ⟨M, hC⟩
  have hf : 200 ≤ f.val := by rw [h]; nlinarith
  have hf₂ : f.val ≤ f₂.val := by rw [h, h₂]; exact Nat.mul_le_mul_right _ hle
  have hF : f.val ≤ F.val := by rw [h, H]; exact Nat.mul_le_mul_right _ hcC
  have hr : P.L.val * (2 * ball c.val + 1) ≤ reach f := by
    unfold reach
    rw [Nat.le_div_iff_mul_le (by norm_num), h]
    have h1 : (10 * (2 * ball c.val + 1) + 1) * P.L.val ≤ c.val * P.L.val := Nat.mul_le_mul_right _ hball
    have h2 : (10 * (2 * ball c.val + 1) + 1) * P.L.val = P.L.val * (2 * ball c.val + 1) * 10 + P.L.val := by ring
    omega
  have D : ∀ s b, R.activities.Moves s b := fun s b => Classical.choice (I.cap.labels.moves s b)
  obtain ⟨c', q⟩ := (hL.2 _ _ _ T w).2 s R I
  obtain ⟨d', q₂⟩ := (hL.2 _ _ _ T₂ w₂).2 s₂ (moveTo R f₂) (intake_moved hT₂ I w₂.funds hf hf₂)
  obtain ⟨C', q'⟩ := (hL.2 _ _ _ T' w').2 s' (moveTo R F) (intake_moved hT I w'.funds hf hF)
  have g1 := half_cost (h := h) (H := H) (hC := hC) (he := by omega) (same_moved R (reach f)) hT rfl c' C'
    Chi.canonical q q' b hb hs le_rfl fun x => copy_first (h := h) (H := H) (hC := hC) (he := by omega) (x := x) R D
      (by omega) hr (reach_fit hf hF)
  have he₂ : 2 ≤ c₂.val := by omega
  have g2 := half_cost (h := h₂) (H := H) (hC := hC₂) (he := he₂) (R := moveTo R f₂) (R' := moveTo R F)
    ⟨rfl, rfl, rfl, rfl, R.p.threshold_pos.le⟩ (hT.trans (by rw [hT₂]; rfl)) rfl d' C' Chi.canonical q₂ q' b hb hs hle
    fun x => copy_second (n := ball c.val) (h := h₂) (H := H) (hC := hC₂) (he := he₂) (x := x) (R := R) (by omega)
      (reach_fit hf hf₂) (reach_fit hf hF)
  rw [abs_sub_comm] at g2
  refine (abs_sub_le _ _ _).trans ((add_le_add g1 g2).trans (le_of_eq ?_))
  ring
end ledger

/-! ## The published trajectories -/

section family
open YM.Precision YM.Bid RG.Supply Pressure.Testing YM.Input RG.Shoot YM.ConnectedActivityE6.Planning
variable {G : Gauge} {Cs : Sheet G} {Mp : MapPrices} {Q : ∀ j i, ConnectedActivityE6.Target G (Pressure.Testing.query Cs Mp j i)}
variable {p : ∀ j i, ConnectedActivityE6.Target.Expense (Q j i)} {D : Supply.Rolls Cs}
variable {Θ : Protection D} {W : Delays Θ} {Y : Bar W} {I : Wait Y}
variable {O : ChartRatio G} {K : PostCost D} (B : Directed G I O Mp K)
variable {w : ℕ → ℕ → ℝ} {A : ℕ → ℝ} (U : Purchase Cs Mp Q p D w A)

/-- The constants of level `m`. They depend on the stages of the levels `m` and `m + 1`, not on a period. -/
def levelSize (m : ℕ) : ℝ :=
  let j := B.a.clock.J (m + 1); let i := B.a.clock.J m
  2 * costSize (B.a.clock.op m 0).patch G ((U.o j i).gap / (U.o j i).ample)
    ((Q j i).overture (D.L j) (U.μ j i) (B.a.clock.hatBeta m) (p j i).degrees) ((p j i).earn + (p j i).two) (Q j i).halo

/-- The rate per unit of side at level `m`. -/
def levelRate (m : ℕ) : ℝ :=
  let j := B.a.clock.J (m + 1); let i := B.a.clock.J m
  costRate ((U.o j i).gap / (U.o j i).ample) ((p j i).earn + (p j i).two) / (4 * radiusB (B.a.clock.hatBeta m) + 2)

lemma levelRate_pos (m : ℕ) : 0 < levelRate B U m := by
  refine div_pos (costRate_pos ?_ ?_) (by positivity)
  · exact div_pos (U.o _ _).f.spans (zero_lt_one.trans_le (U.o _ _).f.hQ)
  · exact add_pos_of_nonneg_of_pos (p _ _).price (p _ _).second

/-- **`lift_live`**, if the free predicate `retain` of the recipe passes to transplants. -/
theorem moveTo_lives {N m q t : ℕ} {R : RG.Rep G (B.a.S.side m q)} (hR : Lives B.bake N m q R)
    (h1 : 200 ≤ (B.a.S.side m q).val) (h2 : (B.a.S.side m q).val ≤ (B.a.S.side m t).val)
    (hr : B.bake.retain N m t (moveTo R (B.a.S.side m t))) : Lives B.bake N m t (moveTo R (B.a.S.side m t)) :=
  ⟨hR.path, hR.point, hR.clip, moveTo_lawful h1 h2 hR.valid, hr⟩

variable (he : A ≤ W.betaEntry) (hS : ∀ N m n, m ≤ N → Bid.Sworn (B.M.H N m) n G)
include he hS

/-- **`cost_local` for a published trajectory.** For every level, all periods `q ≤ t` and every live input in the band,
the vacuum constants per site of the input and of its transplant differ by at most `levelSize m · exp (-(levelRate m · side))`,
where `side = period q · den m`. -/
theorem family_cost_local (hd : AsDivisors B.a.S) {N m q t : ℕ} (hm : m < N) (hqt : q ≤ t)
    {R : RG.Rep G (B.a.S.side (m + 1) q)} (hR : Lives B.bake N (m + 1) q R) (hx : R.beta ∈ band B.a (m + 1)) :
    |Real.log ((B.a.clock.op m q).push R.beta R.eval (1 : Config G (B.a.S.side m q))) /
        (Fintype.card (Site (B.a.S.side m q)) : ℝ) -
      Real.log ((B.a.clock.op m t).push (moveTo R (B.a.S.side (m + 1) t)).beta (moveTo R (B.a.S.side (m + 1) t)).eval
        (1 : Config G (B.a.S.side m t))) / (Fintype.card (Site (B.a.S.side m t)) : ℝ)| ≤
      levelSize B U m * Real.exp (-(levelRate B U m * (((B.a.S.period q).val : ℝ) * (B.a.S.denominator m).val))) := by
  obtain ⟨u, -, hu⟩ := hd (B.a.S.period q * B.a.S.period t) 0
  rw [PNat.mul_coe] at hu
  have dv : ∀ {v : ℕ}, (B.a.S.period v).val ∣ (B.a.S.period u).val → (B.a.S.side m v).val ∣ (B.a.S.side m u).val :=
    fun hv => by unfold Schedule.side; rw [PNat.mul_coe, PNat.mul_coe]; exact Nat.mul_dvd_mul_right hv _
  obtain ⟨M₁, h1⟩ := dv ((Dvd.intro _ rfl).trans hu)
  obtain ⟨M₂, h2⟩ := dv ((Dvd.intro_left _ rfl).trans hu)
  have hle : (B.a.S.side m q).val ≤ (B.a.S.side m t).val := by
    unfold Schedule.side; rw [PNat.mul_coe, PNat.mul_coe]
    exact Nat.mul_le_mul_right _ (B.a.S.period_strict.monotone hqt)
  have works := fun n => testing B U he N m n hm
  have stamp : ∀ n, YM.ConnectedActivityE6.SliceRows.Stamp (ships B N m n) := fun n =>
    ⟨B.M.H N (m + 1), B.M.H N m, B.plan.crossings N m n hm, B.plan.stack N m n hm, hS N _ _ hm, hS N _ _ hm.le,
      B.support.links _ _ hm, B.support.links _ _ hm.le, _, _, B.plan.all N _ hm _, _, _, B.plan.all _ m hm.le _⟩
  have g := ledger_cost_local (P := (B.a.clock.op m q).patch) (Q := B.a.clock.kernel) (h := (B.a.clock.op m q).sizes)
    (h₂ := (B.a.clock.op m t).sizes) (H := (B.a.clock.op m u).sizes) _ (works q).2.2.2 h1 h2 hle (T := ships B N m q)
    (T₂ := ships B N m t) (T' := ships B N m u) rfl rfl (works q).2.2.1 (works t).2.2.1 (works u).2.2.1 (stamp q)
    (stamp t) (stamp u) (Application.intake_at B N m q hm R hR hx) (B.a.budget m) rfl
  refine g.trans (le_of_eq ?_)
  have hside : ((B.a.S.side m q).val : ℝ) = ((B.a.S.period q).val : ℝ) * (B.a.S.denominator m).val := by
    unfold Schedule.side; rw [PNat.mul_coe]; push_cast; rfl
  rw [hside]
  unfold levelSize levelRate
  dsimp only
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  rfl

/-- **The form that `Winding` asks for.** If the constants of the levels grow at most like a power of the inverse spacing
and the rates do not fall below its inverse square root, the error is `e q / den m ^ P` with `e q → 0`. -/
theorem family_cost_power (hd : AsDivisors B.a.S) {A₀ s : ℝ} {k P : ℕ} (hA₀ : 0 ≤ A₀) (hs : 0 < s) {N m q t : ℕ}
    (hA : levelSize B U m ≤ A₀ * ((B.a.S.denominator m).val : ℝ) ^ k)
    (hκ : s * √((B.a.S.denominator m).val : ℝ) ≤ levelRate B U m * (B.a.S.denominator m).val) (hm : m < N) (hqt : q ≤ t)
    {R : RG.Rep G (B.a.S.side (m + 1) q)} (hR : Lives B.bake N (m + 1) q R) (hx : R.beta ∈ band B.a (m + 1)) :
    |Real.log ((B.a.clock.op m q).push R.beta R.eval (1 : Config G (B.a.S.side m q))) /
        (Fintype.card (Site (B.a.S.side m q)) : ℝ) -
      Real.log ((B.a.clock.op m t).push (moveTo R (B.a.S.side (m + 1) t)).beta (moveTo R (B.a.S.side (m + 1) t)).eval
        (1 : Config G (B.a.S.side m t))) / (Fintype.card (Site (B.a.S.side m t)) : ℝ)| ≤
      A₀ * ((2 * (k + P)).factorial / (s * (B.a.S.period q).val) ^ (2 * (k + P))) /
        ((B.a.S.denominator m).val : ℝ) ^ P :=
  (family_cost_local B U he hS hd hm hqt hR hx).trans
    (power_form hA₀ (by exact_mod_cast (B.a.S.denominator m).pos) (by exact_mod_cast (B.a.S.period q).pos) hs hA hκ)
end family

end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.half_cost
#print axioms YangMills.Locality.Source.moveTo_lawful
#print axioms YangMills.Locality.Source.ledger_cost_local
#print axioms YangMills.Locality.Source.moveTo_lives
#print axioms YangMills.Locality.Source.family_cost_local
#print axioms YangMills.Locality.Source.family_cost_power
