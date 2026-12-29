import CostLocal
import YM.Independent.ConstructionRun

/-! # `cost_local` for every published run

`level_cost_local`: the bound at one level, from the ledger of that level only.
`run_cost_local`: every `Run` of the source satisfies the hypotheses of `family_cost_local`. So the bound holds for
the run named in the published existence proof. What a run does not record is how large its constants become. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open Finset
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Matrix YM.Wilson
open YM.ConnectedActivityE6 YM.Precision YM.Bid RG.Supply Pressure.Testing YM.Input RG.Shoot
open YM.PhysicalNext.Repeat YM.Next.Foundations
open scoped Classical

section level
variable {G : Gauge}

/-- What the source provides for one pair of stages and one block length: targets, weights, and the ledger from the
coupling `start` on. -/
structure Book (K : Teller G) (L : Side) where
  J : ConnectedActivityE6.Target G K
  X : ConnectedActivityE6.Target.Expense J
  W : ℝ
  μ : ℝ
  c : ℝ
  o : ConnectedActivityE6.Target.Order G W
  start : ℝ
  ledger : ∀ x, start ≤ x → ConnectedActivityE6.Target.Ledgered X L W μ c o x

namespace Book
variable {K : Teller G} {L : Side} (b : Book K L)

/-- The relative gap. -/
def gap : ℝ := b.o.gap / b.o.ample

/-- The exponent of the gas. -/
def grade : ℝ := b.X.earn + b.X.two

/-- The factor in front of the exponential. -/
def size : ℝ :=
  2 * ((L.val : ℝ) ^ 4 * 4 * Fintype.card G.ColorIndex / b.gap + 4 * Real.exp (b.grade * (b.J.halo + 3)))

/-- The rate in units of `4 B + 2`. -/
def rate : ℝ := costRate b.gap b.grade

lemma gap_pos : 0 < b.gap := div_pos b.o.f.spans (zero_lt_one.trans_le b.o.f.hQ)

lemma grade_pos : 0 < b.grade := add_pos_of_nonneg_of_pos b.X.price b.X.second

lemma rate_pos : 0 < b.rate := costRate_pos b.gap_pos b.grade_pos

lemma size_pos : 0 < b.size := by
  have := b.gap_pos
  unfold size; positivity

end Book

/-- **Every pair of stages has a book**, for all large block lengths. -/
theorem book_exists (K : Teller G) : ∃ n : ℕ, ∀ L : Side, n ≤ L.val → Nonempty (Book K L) := by
  obtain ⟨J, X, -⟩ := aim_budget (chart_ok G) K 1 (-(1 / 4)) 1 500 le_rfl zero_le_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := ConnectedActivityE6.Target.quotesTogether J X
  refine ⟨n, fun L hL => ?_⟩
  obtain ⟨W, -, μ, c, o, -, -, hx⟩ := (hn L hL).exists
  obtain ⟨x₀, h₀⟩ := eventually_atTop.1 hx
  exact ⟨⟨J, X, W, μ, c, o, x₀, h₀⟩⟩

variable {Cs : Sheet G} {Mp : MapPrices} {D : Supply.Rolls Cs}
variable {Θ : Protection D} {W : Delays Θ} {Y : Bar W} {I : Wait Y}
variable {O : ChartRatio G} {K : PostCost D} (B : Directed G I O Mp K)

/-- The difference of the vacuum constants per site of an input on period `q` and of its transplant to period `t`. -/
def costGap {m q : ℕ} (R : RG.Rep G (B.a.S.side (m + 1) q)) (t : ℕ) : ℝ :=
  |Real.log ((B.a.clock.op m q).push R.beta R.eval (1 : Config G (B.a.S.side m q))) /
      (Fintype.card (Site (B.a.S.side m q)) : ℝ) -
    Real.log ((B.a.clock.op m t).push (moveTo R (B.a.S.side (m + 1) t)).beta (moveTo R (B.a.S.side (m + 1) t)).eval
      (1 : Config G (B.a.S.side m t))) / (Fintype.card (Site (B.a.S.side m t)) : ℝ)|

/-- **`cost_local` at one level, from a book of that level.** -/
theorem level_cost_local (hS : ∀ N m n, m ≤ N → Bid.Sworn (B.M.H N m) n G) (hd : AsDivisors B.a.S) {N m q t : ℕ}
    (hm : m < N) (hqt : q ≤ t)
    (b : Book (Pressure.Testing.query Cs Mp (B.a.clock.J (m + 1)) (B.a.clock.J m)) (D.L (B.a.clock.J (m + 1))))
    (hb : b.start ≤ B.a.clock.hatBeta m)
    {R : RG.Rep G (B.a.S.side (m + 1) q)} (hR : Lives B.bake N (m + 1) q R) (hx : R.beta ∈ band B.a (m + 1)) :
    costGap B R t ≤ b.size * Real.exp (-(b.rate / (4 * radiusB (B.a.clock.hatBeta m) + 2) *
      (((B.a.S.period q).val : ℝ) * (B.a.S.denominator m).val))) := by
  obtain ⟨u, -, hu⟩ := hd (B.a.S.period q * B.a.S.period t) 0
  rw [PNat.mul_coe] at hu
  have dv : ∀ {v : ℕ}, (B.a.S.period v).val ∣ (B.a.S.period u).val → (B.a.S.side m v).val ∣ (B.a.S.side m u).val :=
    fun hv => by unfold Schedule.side; rw [PNat.mul_coe, PNat.mul_coe]; exact Nat.mul_dvd_mul_right hv _
  obtain ⟨M₁, h1⟩ := dv ((Dvd.intro _ rfl).trans hu)
  obtain ⟨M₂, h2⟩ := dv ((Dvd.intro_left _ rfl).trans hu)
  have hle : (B.a.S.side m q).val ≤ (B.a.S.side m t).val := by
    unfold Schedule.side; rw [PNat.mul_coe, PNat.mul_coe]
    exact Nat.mul_le_mul_right _ (B.a.S.period_strict.monotone hqt)
  have works : ∀ n, Works (Pressure.Testing.query Cs Mp (B.a.clock.J (m + 1)) (B.a.clock.J m))
      (D.L (B.a.clock.J (m + 1))) (B.a.clock.hatBeta m) (B.a.clock.op m n) (ships B N m n) := fun n =>
    ⟨Pressure.Testing.proceeds B N m n hm, YM.Push.PriceCompiler.block_eq B.valid m, by
      rw [add_comm 1]; exact B.a.fits.sizeT m n⟩
  have stamp : ∀ n, YM.ConnectedActivityE6.SliceRows.Stamp (ships B N m n) := fun n =>
    ⟨B.M.H N (m + 1), B.M.H N m, B.plan.crossings N m n hm, B.plan.stack N m n hm, hS N _ _ hm, hS N _ _ hm.le,
      B.support.links _ _ hm, B.support.links _ _ hm.le, _, _, B.plan.all N _ hm _, _, _, B.plan.all _ m hm.le _⟩
  have hi := Application.intake_at B N m q hm R hR hx
  have hled := b.ledger _ hb
  have g := ledger_cost_local (P := (B.a.clock.op m q).patch) (Q := B.a.clock.kernel) (h := (B.a.clock.op m q).sizes)
    (h₂ := (B.a.clock.op m t).sizes) (H := (B.a.clock.op m u).sizes) b.X hled h1 h2 hle (T := ships B N m q)
    (T₂ := ships B N m t) (T' := ships B N m u) rfl rfl (works q) (works t) (works u) (stamp q)
    (stamp t) (stamp u) hi (B.a.budget m) rfl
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
  nlinarith
end level

/-! ## Every run -/

section run
open YM.PhysicalNext.Repeat.Legato
variable {G : Gauge} (R : Run G)

/-- **`cost_local` for every published run.** All hypotheses of `family_cost_local` are fields of the run. -/
theorem run_cost_local {N m q t : ℕ} (hm : m < N) (hqt : q ≤ t) {X : RG.Rep G (R.alloy.B.a.S.side (m + 1) q)}
    (hX : Lives R.alloy.B.bake N (m + 1) q X) (hx : X.beta ∈ band R.alloy.B.a (m + 1)) :
    costGap R.alloy.B X t ≤ levelSize R.alloy.B R.kit.shape m * Real.exp (-(levelRate R.alloy.B R.kit.shape m *
      (((R.alloy.B.a.S.period q).val : ℝ) * (R.alloy.B.a.S.denominator m).val))) :=
  family_cost_local R.alloy.B R.kit.shape R.kit.pledging.conducts.income.grow.1 R.kit.pledging.conducts.full R.kit.floor
    hm hqt hX hx

/-- The schedule of a run contains a common multiple of any two periods. -/
theorem run_divisors : AsDivisors R.family.path.levels.S := R.kit.floor

/-- The published trajectory itself is such an input. -/
theorem run_trajectory {N m q : ℕ} (hm : m ≤ N) :
    Lives R.alloy.B.bake N m q (R.family.path.rep N q m) ∧ (R.family.path.rep N q m).beta ∈ band R.alloy.B.a m := by
  have h := R.tuning.central q N
  have h1 := ((R.tuning.arc q N).trials _ (R.tuning.found q N)).prices m (Nat.zero_le _) hm
  rw [h] at h1
  exact ⟨(YM.FullVolume.lives R.kit).1 h1.1, h1.2⟩

end run
end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.book_exists
#print axioms YangMills.Locality.Source.level_cost_local
#print axioms YangMills.Locality.Source.run_cost_local
#print axioms YangMills.Locality.Source.run_trajectory
