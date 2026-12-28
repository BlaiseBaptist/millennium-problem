import StepHome
import StepCone

/-! # The vacuum constant of a step is Lipschitz in the state

`StepHome.lean` treats the activities (`out_lip`) and the correction of the coupling (`drum_lip`). Here is the third output of a
published step, the new vacuum constant per site (`stepCost`). The source does not state how it depends on the state.

* `line_cost`: on a line of inputs it is a part that depends only on the coupling (`weighty`), minus an analytic function with
  the published bound `gross ≤ 1`, minus a number.
* `cost_lip`, `cost_near_units`: it is Lipschitz, for any two states. The constant depends only on the block, the kernel and
  the group. This is the field `cost_near` of `TorusFlow.OneTorus`.
* `weighty_below`: a lower bound for the part that depends only on the coupling, free of the path letters. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Step
open YM YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Muse
open Function Filter Lattice RG Pressure Tree Wilson
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Animals
open MeasureTheory ProbabilityTheory Gas Ursell Trees Blaze March
open AnalyticBridge VerifiedReset Collection Quotes Next.Scheduling Extra.Iteration Song Geo RG.Shoot
open Height Input Org Supply Pane Slide
open Push.PriceCompiler Progress.DirectedRecipe Jams Apse Empire Time Roof Chord Ovens
open FullVolume.Ray FullVolume.Urns FullVolume.Amp Pass Tent
open scoped Topology BigOperators Classical Matrix.Norms.Frobenius ContDiff Interval InnerProductSpace
open UniformSpace Greenbelt
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

/-! ## Sums at the trivial field -/

section Flat
variable {G : Gauge} {c : Side}

/-- The value at the trivial field of the exponent of a listing. The last two terms do not depend on the source. -/
theorem early_flat (X : Collection.Listing G c) (R : PathData G) (b : Clip) (p : BudgetPoint) (v : Collection.Source G c)
    (β τ α : ℝ) : earlyValue X R b p v β τ α 1 =
      Real.exp (τ * Fintype.card (Site c) - ∑' i, v.logRead i 1 - α * receipt R b p (1 : Config G c)) := by
  have h1 : (frozen X R b p v β τ).activities.gas p (1 : Config G c) = 1 :=
    Activities.gas_one _ _ (UVNext.CouplingReset.flags_one p)
  have h2 : R.inChannels b p β (1 : Config G c) = 0 := by
    rw [Push.BetaTransport.channels_split, UVNext.CouplingReset.loop_one, Push.BetaTransport.kinetic_one]; ring
  have h3 : (X.read v).additive p (1 : Config G c) = ∑' i, v.logRead i 1 := by
    refine tsum_congr fun i => ?_
    exact masked_eq _ _ _ _ (flat_ok p _)
  unfold earlyValue
  change Real.exp (τ * Fintype.card (Site c) - R.inChannels b p β (1 : Config G c) - (X.read v).additive p (1 : Config G c)) *
    (frozen X R b p v β τ).activities.gas p (1 : Config G c) * _ = _
  rw [h1, h2, h3, mul_one, ← Real.exp_add]; congr 1; ring

variable {P : BudgetPoint} {ι : Type} {X : ι → RegularAddress c} {f : ι → Config G c → ℝ} {k : ℝ}

/-- The values at the trivial field are summable, and their sum is at most the budget per site times the number of sites. -/
theorem budget_flat (h : Meadow.Budget P X f k) :
    Summable (fun i => f i 1) ∧ |∑' i, f i 1| ≤ k * Fintype.card (Site c) := by
  obtain ⟨w, hw, hf⟩ := h
  have h0 : ∀ i, 0 ≤ w i := fun i => (hf i).2.1
  have h1 : ∀ i, |f i 1| ≤ w i := fun i => (hf i).2.2 1 (flat_ok P _) [] (by simp) (by simp)
  have key : ∀ o : Site c, SumBudget (fun i => if (X i).site = o then w i else 0) k := fun o => by
    refine budget_mono (hw o) (fun i => by split; exacts [h0 i, le_rfl]) fun i => ?_
    split
    · refine le_mul_of_one_le_right (h0 i) (Real.one_le_exp ?_)
      exact mul_nonneg (by unfold preExponent; linarith [P.exponent_pos]) (Nat.cast_nonneg _)
    · exact le_rfl
  have e : ∀ i, w i = ∑ o : Site c, if (X i).site = o then w i else 0 := fun i => by simp
  have hs : Summable w := (summable_sum (s := Finset.univ) fun o _ => (key o).2.1).congr fun i => (e i).symm
  have ht : ∑' i, w i ≤ k * Fintype.card (Site c) := by
    rw [tsum_congr e, Summable.tsum_finsetSum fun o _ => (key o).2.1]
    refine (Finset.sum_le_sum fun o _ => (key o).2.2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hf' : Summable fun i => f i 1 := Summable.of_norm_bounded hs h1
  exact ⟨hf', (norm_tsum_le_tsum_norm hf'.norm).trans ((Summable.tsum_le_tsum h1 hf'.norm hs).trans ht)⟩

/-- The same for a family on a line: the sums per site have the analytic bound of the family. -/
theorem sanction_flat [Nonempty (Site c)] {F : sun → ι → Config G c → ℝ} {q : ℝ} (hq : 1 ≤ q) (hk : 0 ≤ k)
    (h : sanction P X F q k) :
    Rebar q (phraseS fun i : sun => (∑' j, F i j 1) / (Fintype.card (Site c) : ℝ)) k := by
  have hc : (0 : ℝ) < Fintype.card (Site c) := by exact_mod_cast Fintype.card_pos
  refine ⟨hq, hk, fun w η hw => ?_⟩
  have hs : ∀ i : sun, Summable fun j => F i j 1 := fun i => by
    have := (budget_flat (h _ _ (stripe_one hq i))).1
    refine this.congr fun j => ?_
    unfold mix; rw [Finsupp.support_single _ one_ne_zero]; simp
  have h1 := (budget_flat (h w η hw)).2
  have e : (∑' j, mix w F j 1) = ∑ i ∈ w.support, w i * ∑' j, F i j 1 := by
    have : ∀ j, mix w F j 1 = ∑ i ∈ w.support, w i * F i j 1 := fun j => by
      rw [mix_eval, mix_eval]; rfl
    rw [tsum_congr this, Summable.tsum_finsetSum fun i _ => (hs i).mul_left _]
    exact Finset.sum_congr rfl fun i _ => tsum_mul_left
  rw [mix_made]
  have e' : mix w (fun i : sun => (∑' j, F i j 1) / (Fintype.card (Site c) : ℝ)) =
      (∑' j, mix w F j 1) / (Fintype.card (Site c) : ℝ) := by
    rw [e, Finset.sum_div]; unfold mix
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_div_assoc]
  rw [e', Real.norm_eq_abs, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  exact h1
end Flat

/-! ## The part that depends only on the coupling -/

section Coupling
variable {G : Gauge} {c f : Side} {S : StepData c f}

theorem penaltyZ_ratio (hκ : 0 ≤ S.kernel.penalty) (β β' : ℝ) :
    S.penaltyZ β G ≤ Real.exp (2 * S.kernel.penalty * |β - β'|) * S.penaltyZ β' G := by
  have int (b : ℝ) : Integrable (S.penaltyWeight b) G.probHaar :=
    (S.penaltyWeight_cont b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold StepData.penaltyZ
  rw [← integral_const_mul]
  refine integral_mono (int β) ((int β').const_mul _) fun v => ?_
  unfold StepData.penaltyWeight
  dsimp only
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  obtain ⟨h1, h2⟩ := G.price_range v
  have h3 : (β' - β) * G.price v ≤ |β - β'| * 2 := by
    refine (mul_le_mul_of_nonneg_right ?_ h1).trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    rw [abs_sub_comm]; exact le_abs_self _
  nlinarith [mul_le_mul_of_nonneg_left h3 hκ]

theorem penaltyZ_lip (hκ : 0 ≤ S.kernel.penalty) (β β' : ℝ) :
    |Real.log (S.penaltyZ β G) - Real.log (S.penaltyZ β' G)| ≤ 2 * S.kernel.penalty * |β - β'| := by
  have key (b b' : ℝ) : Real.log (S.penaltyZ b G) - Real.log (S.penaltyZ b' G) ≤ 2 * S.kernel.penalty * |b - b'| := by
    have h := Real.log_le_log (S.penaltyZ_pos (G := G) b) (penaltyZ_ratio (G := G) hκ b b')
    rw [Real.log_mul (Real.exp_pos _).ne' (S.penaltyZ_pos b').ne', Real.log_exp] at h
    linarith
  rw [abs_le]
  have := key β' β
  rw [abs_sub_comm] at this
  exact ⟨by linarith, key β β'⟩

theorem log_lip {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) : |Real.log x - Real.log y| ≤ 2 * |x - y| := by
  have key {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) : Real.log x - Real.log y ≤ 2 * |x - y| := by
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    rw [← Real.log_div hx0.ne' hy0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx0 hy0)).trans ?_
    rw [div_sub_one hy0.ne', div_le_iff₀ hy0]
    nlinarith [le_abs_self (x - y), abs_nonneg (x - y)]
  rw [abs_le]
  have := key hy hx
  rw [abs_sub_comm] at this
  exact ⟨by linarith, key hx hy⟩

variable {P : Teller G} {T : Tube G S} {W s μ α : ℝ} {L : Side} {Q : ConnectedActivityE6.Target G P}
variable {o : ConnectedActivityE6.Target.Order G W} {R R' : RG.Rep G f}

/-- The part of the vacuum constant that depends only on the coupling, written out. -/
theorem weighty_form (J : Cash W s μ L Q o α T R) (χ : Chi) (F : Tree.Forest S.ratio) (h : 1 / 2 ≤ R.beta) :
    weighty J χ F = -4 * Real.log (S.penaltyZ R.beta G) + R.v * Fintype.card (Site f) / Fintype.card (Site c) +
      (3 * (S.patch.L.val : ℝ) ^ 4 + 1) * (Real.log Q.table.scale + Fintype.card G.ColorIndex *
        (Real.log (Real.sqrt (2 * Real.pi)) - Real.log R.beta / 2)) -
      Real.log (prism T s χ o.K 1 F).blank.plate.det / 2 / Fintype.card (Site c) := by
  have hc : (0 : ℝ) < Fintype.card (Site c) := by exact_mod_cast Fintype.card_pos
  have hf : (Fintype.card F.Free : ℝ) = (3 * (S.patch.L.val : ℝ) ^ 4 + 1) * Fintype.card (Site c) := by
    have h := SectorNext.Vacuum.bonds_nt F
    unfold SectorNext.Vacuum.nt at h
    have h2 : (Fintype.card (Site f) : ℝ) = (S.patch.L.val : ℝ) ^ 4 * Fintype.card (Site c) := by
      simp only [site_card, S.sizes, Nat.cast_pow, Nat.cast_mul]; ring
    rw [h]; push_cast; rw [h2]; ring
  have hB : (Fintype.card (Bond c) : ℝ) = 4 * Fintype.card (Site c) := by
    simp only [Axis, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; push_cast; ring
  have hb : 0 < R.beta := by linarith
  have hz := S.penaltyZ_pos (G := G) R.beta
  have hs := Q.table_exists.scale
  have hr : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hg : 0 < gStep R.beta := by unfold gStep; positivity
  have hm : 0 < measure_g Q.table R.beta := by unfold measure_g; positivity
  have hl : Real.log (measure_g Q.table R.beta) = Real.log Q.table.scale + Fintype.card G.ColorIndex *
      (Real.log (Real.sqrt (2 * Real.pi)) - Real.log R.beta / 2) := by
    unfold measure_g
    rw [Real.log_mul hs.ne' (by positivity), Real.log_pow, Real.log_mul hr.ne' hg.ne']
    unfold gStep
    rw [Real.log_inv, Real.log_sqrt hb.le]; ring
  unfold weighty token deducted
  have hp := Next.Fluctuations.Sector.prefactor_pos (S := S) (G := G) R.beta
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, hl]
  unfold Next.Fluctuations.Sector.prefactor
  rw [Real.log_pow, Real.log_inv, hB, hf]
  field_simp
  ring

/-- **The part of the vacuum constant that depends only on the coupling is Lipschitz**, with a constant that depends
only on the patch, the kernel and the group. -/
theorem weighty_lip (J : Cash W s μ L Q o α T R) (J' : Cash W s μ L Q o α T R') (χ : Chi) (F : Tree.Forest S.ratio)
    (hκ : 0 ≤ S.kernel.penalty) (hv : R.v = R'.v) (h : 1 / 2 ≤ R.beta) (h' : 1 / 2 ≤ R'.beta) :
    |weighty J χ F - weighty J' χ F| ≤ (8 * S.kernel.penalty +
      (3 * (S.patch.L.val : ℝ) ^ 4 + 1) * Fintype.card G.ColorIndex) * |R.beta - R'.beta| := by
  rw [weighty_form J χ F h, weighty_form J' χ F h', hv]
  have h1 := penaltyZ_lip (G := G) hκ R.beta R'.beta
  have h2 := log_lip h h'
  have h3 : (0 : ℝ) ≤ (3 * (S.patch.L.val : ℝ) ^ 4 + 1) * Fintype.card G.ColorIndex := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  have e : ∀ a a' b c d e n l x y : ℝ, (-4 * a + b + l * (c + n * (d - x / 2)) - e) -
      (-4 * a' + b + l * (c + n * (d - y / 2)) - e) = -4 * (a - a') - l * n * (x - y) / 2 := by intros; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg h3, abs_of_neg (by norm_num : (-4 : ℝ) < 0), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- **A lower bound that does not depend on the paths**: only the coupling, the patch, the group and the size of the torus. -/
theorem weighty_below (J : Cash W s μ L Q o α T R) (χ : Chi) (F : Tree.Forest S.ratio)
    (hκ : 0 ≤ S.kernel.penalty) (hv : R.v = 0) (h : 1 / 2 ≤ R.beta) {b : ℝ} (hb : R.beta ≤ b) :
    (3 * (S.patch.L.val : ℝ) ^ 4 + 1) * (Real.log Q.table.scale + Fintype.card G.ColorIndex *
        (Real.log (Real.sqrt (2 * Real.pi)) - Real.log b / 2)) -
      Fintype.card (Tubular f G) * o.ample / 2 / Fintype.card (Site c) ≤ weighty J χ F := by
  have hc : (0 : ℝ) < Fintype.card (Site c) := by exact_mod_cast Fintype.card_pos
  have h1 : Real.log (S.penaltyZ R.beta G) ≤ 0 := by
    refine Real.log_nonpos (S.penaltyZ_pos _).le ?_
    unfold StepData.penaltyZ
    have int : Integrable (S.penaltyWeight R.beta) G.probHaar :=
      (S.penaltyWeight_cont R.beta).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (integral_mono int (integrable_const (1 : ℝ)) fun v => ?_).trans (by simp)
    unfold StepData.penaltyWeight
    refine Real.exp_le_one_iff.2 ?_
    have := (G.price_range v).1
    have hb' : 0 ≤ R.beta := by linarith
    have := mul_nonneg (mul_nonneg hb' hκ) this
    linarith
  have h2 : Real.log (prism T s χ o.K 1 F).blank.plate.det ≤ Fintype.card (Tubular f G) * o.ample := by
    have hm : (prism T s χ o.K (1 : Config G c) F).manifest := by
      refine Eq.symm (Finset.eq_empty_iff_forall_notMem.2 fun x hx => ?_)
      obtain ⟨p, -, hk⟩ := (flags_spec ..).mp hx
      have hz : G.chord (faceValue (1 : Config G c) p) = 0 := by
        unfold faceValue
        change G.chord (travel _ _ [_, _, _, _]) = _
        simp [travel, Step.read, G.chord_one]
      change _ < G.chord (faceValue (1 : Config G c) p) at hk
      rw [hz] at hk
      exact hk.not_ge (temp_nonneg _)
    have he := (J.laws.data.localP F (prism T s χ o.K 1 F) rfl rfl hm).empty.scale
    refine AnalyticBridge.MarginalMultiplier3b1d.FiniteMatrix.log_le (fun j => ?_) he.fuel.le
      (Control.definite he.symmetry he.ground he.down).det_pos
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) ((he.price j).trans (le_add_of_nonneg_left zero_le_one))
    rw [show (prism T s χ o.K 1 F).blank.plate i j = (prism T s χ o.K 1 F).blank.plate j i from he.symmetry.apply j i]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg he.eta.le (Nat.cast_nonneg _)))
  rw [weighty_form J χ F h, hv]
  have h3 : Real.log R.beta ≤ Real.log b := Real.log_le_log (by linarith) hb
  have h4 : (0 : ℝ) ≤ (3 * (S.patch.L.val : ℝ) ^ 4 + 1) * Fintype.card G.ColorIndex := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  have h6 : Real.log (prism T s χ o.K 1 F).blank.plate.det / 2 / Fintype.card (Site c) ≤
      Fintype.card (Tubular f G) * o.ample / 2 / Fintype.card (Site c) := by gcongr
  rw [zero_mul, zero_div]
  nlinarith
end Coupling

/-! ## A line of inputs -/

section Line
variable {G : Gauge} {X : Metals G} {D : Rolls X.p} {A : Alloy X D} {R : Roost.Factor A}
variable {v q d t t' : ℝ} {N n m : ℕ} (H : Chord R N m n t t) (h : Degree R.shape R.scout A.delay)

/-- **The new vacuum constant of a step**, per site, for one input. -/
def stepCost (U : RG.Rep G (A.B.a.S.side (m + 1) n)) : ℝ :=
  Real.log ((A.B.a.clock.op m n).push U.beta U.eval (1 : Config G (A.B.a.S.side m n))) /
    (Fintype.card (Site (A.B.a.S.side m n)) : ℝ)

/-- The published bound of the regular part of one step. -/
def gross (A : Alloy X D) (m : ℕ) : ℝ :=
  Jams.wind G (D.L (A.B.a.clock.J (m + 1))) (X.p.profile (A.B.a.clock.J m)) (A.B.a.clock.hatBeta m)

include H h in
/-- The published bound is at most `1`. -/
theorem gross_le : gross A m ≤ 1 := by
  have h1 := (setting H h).pace
  have h2 : 1 ≤ betaF G (A.B.a.clock.hatBeta m) (D.L (A.B.a.clock.J (m + 1))) := by
    rw [← beta_eq A.B.valid m]; linarith [A.B.a.fits.delayed (m + 1)]
  have h3 : good_gross G (D.L (A.B.a.clock.J (m + 1))) (A.B.a.clock.hatBeta m) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h2 (by norm_num)
  have h4 : 0 ≤ gross A m := by
    have hb : 0 < Height.away (X.p.profile (A.B.a.clock.J m)) := turnFee_pos (days (X.p.profile (A.B.a.clock.J m)))
    have hx := zero_lt_one.trans_le h2
    unfold gross Jams.wind Empire.pottery; positivity
  refine le_trans ?_ (h1.trans h3)
  unfold abundantP Jams.torusP
  refine le_add_of_nonneg_right (mul_nonneg (turnFee_pos _).le (mul_nonneg ?_ (Real.exp_pos _).le))
  unfold Trio.oroW Trio.tilt
  refine Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) ?_)
  exact mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) h4)

/-- The value at the trivial field of the part that the published reset subtracts. It does not depend on the input. -/
def ground (A : Alloy X D) (N m n : ℕ) : ℝ :=
  A.B.kin.alpha N m * receipt (A.B.kin.path N m) (A.B.a.params m).clip (A.B.a.budget m) (1 : Config G (A.B.a.S.side m n)) /
    (Fintype.card (Site (A.B.a.S.side m n)) : ℝ)

include H h in
/-- On a line of inputs the vacuum constant is the part `weighty` of the coupling, minus an analytic function with a bound
that does not depend on the period, minus a number. -/
theorem line_cost {Y} {F : sun → Chord.Flight A N m n} (hV : SectorOn (A := A) F Y) (O : Return.Wood A.B m n) :
    ∃ s : sun → ℝ, Rebar (fire G (D.L (A.B.a.clock.J (m + 1))) (A.B.a.clock.hatBeta m) / 2) (phraseS s) (gross A m) ∧
      ∀ i : sun, stepCost (F i).val = weighty (H.sight (F i)) Chi.canonical O - s i - ground A N m n := by
  let C := guitar H hV
  let γ := A.B.kin.alpha N m
  have h4 : 4 ≤ fire G (D.L (A.B.a.clock.J (m + 1))) (A.B.a.clock.hatBeta m) := (setting H h).height
  have h1 := (pocket H h (A.B.a.S.oneStep m n).exact_size _ (H.sight _) C 0).1
  have h0 : 0 ≤ gross A m := by
    have hb : 0 < Height.away (X.p.profile (A.B.a.clock.J m)) := turnFee_pos (days (X.p.profile (A.B.a.clock.J m)))
    have hx : 0 < betaF G (A.B.a.clock.hatBeta m) (D.L (A.B.a.clock.J (m + 1))) := by
      rw [← beta_eq A.B.valid m]; linarith [A.B.a.fits.delayed (m + 1)]
    unfold gross Jams.wind Empire.pottery; positivity
  have hc : (0 : ℝ) < Fintype.card (Site (A.B.a.S.side m n)) := by exact_mod_cast Fintype.card_pos
  refine ⟨fun i => (∑' j, (plays C Chi.canonical γ i).logRead j 1) / (Fintype.card (Site (A.B.a.S.side m n)) : ℝ),
    sanction_flat (by linarith) h0 h1, fun i => ?_⟩
  have hi : gate F Y i = F i := gatestone i
  have k1 := (Boulevard.lays R.shape A (A.B.a.S.oneStep m n).exact_size (Y := H.sight (gate F Y i)) (Y' := H.sight _)
    (recital C i) R.inn.chip H.paid R.pledging.jewels R.pledging.conducts.full
    (R.pledging.agenda _ _ (step_paid A.B.a m)).1 (decentA H h) (H.capacity (gate F Y i)) O).2 1
  rw [early_flat] at k1
  have k2 : (A.B.a.clock.op m n).push (gate F Y i).val.beta (gate F Y i).val.eval (1 : Config G (A.B.a.S.side m n)) = _ := k1
  have k3 : stepCost (gate F Y i).val = weighty (H.sight (gate F Y i)) Chi.canonical O -
      (∑' j, (plays C Chi.canonical γ i).logRead j 1) / (Fintype.card (Site (A.B.a.S.side m n)) : ℝ) -
      γ * receipt (A.B.kin.path N m) (A.B.a.params m).clip (A.B.a.budget m) (1 : Config G (A.B.a.S.side m n)) /
      (Fintype.card (Site (A.B.a.S.side m n)) : ℝ) := by
    unfold stepCost
    refine (congrArg (fun x => Real.log x / (Fintype.card (Site (A.B.a.S.side m n)) : ℝ)) k2).trans ?_
    dsimp only
    rw [Real.log_exp, sub_div, sub_div, mul_div_cancel_right₀ _ hc.ne']
    rfl
  rw [hi] at k3
  exact k3

variable {T : Team (stageP A.B.a (m + 1) n)}

/-- The published input for a coupling and activities, as a line. -/
theorem line_sector (ht : Climate (A.B.a.clock.hatBeta (m + 1))) (z w : ℝ × Home T)
    (he : emcee (A.B.a.clock.hatBeta (m + 1)) z.1) (hw : |w.1| ≤ 1) (hv : ∀ i : sun, ‖(z + i.val • w).2‖ ≤ 1) :
    ∃ Y, SectorOn (A := A) (fun i : sun => (invitation H (z + i.val • w)).val) Y := by
  obtain ⟨W, hW⟩ := Pass.priced A.B.a ht he hw
  have hb := band_full A.B.a ht he hw
  have hL := beta_eq A.B.valid m
  have e1 : grand (A.B.a.clock.hatBeta (m + 1)) = fire G (D.L (A.B.a.clock.J (m + 1))) (A.B.a.clock.hatBeta m) :=
    congrArg grand hL
  have e2 : joy (A.B.a.clock.hatBeta (m + 1)) = thaw G (D.L (A.B.a.clock.J (m + 1))) (A.B.a.clock.hatBeta m) :=
    congrArg joy hL
  have hf (i : sun) : invitation H (z + i.val • w) = teacher (z + i.val • w).2 (hv i) H.paid ⟨_, hb i⟩ 0 := vers ..
  have hY : ∃ Y : Mist A.B.a m (grand (A.B.a.clock.hatBeta (m + 1))) (joy (A.B.a.clock.hatBeta (m + 1))),
      ∀ i : sun, (Y.peak i).val = fromLambda (A.B.a.clock.hatBeta (m + 1)) (z.1 + i.val * w.1) :=
    ⟨⟨W.knot, W.flow, W.poses, W.move⟩, fun i => hW _ (s1 i _ ht.grade)⟩
  rw [e1, e2] at hY
  obtain ⟨Y, hY⟩ := hY
  have linear {f : Home T → ℝ} (f0 : ∃ a b : ℝ, ∀ i : sun, f (z.2 + i.val • w.2) = a + b * i.val) :
      ∃ p : ℝ → ℝ, FullVolume.Ray.ink 2 p ∧ ∀ i : sun, p i = f (z.2 + i.val • w.2) := by
    obtain ⟨a, b, h⟩ := f0
    exact ⟨fun x => a + b * x, (FullVolume.Ray.ink.straight a b).rise (by norm_num), fun i => (h i).symm⟩
  refine ⟨Y, fun i => ?_, fun i j => prier, fun U j => ?_, fun U j => ?_⟩
  · rw [hf]; exact (hY i).symm
  · obtain ⟨p, hp, h⟩ := linear (f := fun x => (observe T x).regularOccurrence (A.B.a.budget (m + 1)) j U) (by
      by_cases hh : Healthy (A.B.a.budget (m + 1)).threshold ((layout G (A.B.a.S.side (m + 1) n) (A.B.a.budget (m + 1))).reg j).support U
      · refine ⟨(observe T z.2).E j U, (observe T w.2).E j U, fun i => ?_⟩
        refine (masked_eq _ _ _ _ hh).trans ?_
        rw [mul_comm]; rfl
      · exact ⟨0, 0, fun i => (masked_ne _ _ _ _ hh).trans (by ring)⟩)
    exact ⟨p, hp, fun i => by rw [h, hf]; rfl⟩
  · obtain ⟨p, hp, h⟩ := linear (f := fun x => (observe T x).K j U)
      ⟨(observe T z.2).K j U, (observe T w.2).K j U, fun i => by rw [mul_comm]; rfl⟩
    exact ⟨p, hp, fun i => by rw [h, hf]; rfl⟩

/-- **The new vacuum constant as a function of the state.** `x` is the coupling in the published unit. -/
def costLevel (H : Chord R N m n t t) (x : ℝ) (a : Level (stageP A.B.a (m + 1) n)) : ℝ :=
  stepCost (A := A) (invitation H (x, (⟨a.1, a.2.2.choose_spec⟩ : Home a.2.2.choose))).val.val

theorem costLevel_eq (x : ℝ) (a : Level (stageP A.B.a (m + 1) n)) (ha : a.1 ∈ Home T) :
    costLevel H x a = stepCost (A := A) (invitation H (x, (⟨a.1, ha⟩ : Home T))).val.val :=
  congrArg (fun F : Chord.Flight A N m n => stepCost (A := A) F.val) (invitation_eq H x _ ha)

/-- How fast the part of the vacuum constant that depends only on the coupling can change at level `m`. It does not depend
on the period, the cutoff or the state. -/
def couplingRate (A : Alloy X D) (m : ℕ) : ℝ :=
  8 * A.B.a.clock.kernel.penalty + (3 * ((A.B.a.S.block m).val : ℝ) ^ 4 + 1) * Fintype.card G.ColorIndex

theorem couplingRate_nonneg : 0 ≤ couplingRate A m := by
  have := A.B.a.clock.kernel.penalty_pos
  unfold couplingRate; positivity

/-- A number for each input: the part of the vacuum constant that depends on the activities. -/
def fieldPart (O : Return.Wood A.B m n) (F : Chord.Flight A N m n) : ℝ :=
  weighty (H.sight F) Chi.canonical O - stepCost F.val - ground A N m n

theorem weighty_flights (O : Return.Wood A.B m n) (F F' : Chord.Flight A N m n) (hv : F.val.v = F'.val.v) :
    |weighty (H.sight F) Chi.canonical O - weighty (H.sight F') Chi.canonical O| ≤
      couplingRate A m * |F.val.beta - F'.val.beta| := by
  have hb (F : Chord.Flight A N m n) : 1 / 2 ≤ F.val.beta := by
    have h1 : A.B.a.clock.hatBeta (m + 1) / 2 ≤ F.val.beta := F.property.2.1
    linarith [A.B.a.fits.delayed (m + 1)]
  exact weighty_lip (H.sight F) (H.sight F') Chi.canonical O A.B.a.clock.kernel.penalty_pos.le hv (hb F) (hb F')

include h in
theorem fieldPart_lip (ht : Climate (A.B.a.clock.hatBeta (m + 1))) (O : Return.Wood A.B m n) {x y : ℝ × Home T}
    (hx : mild (A.B.a.clock.hatBeta (m + 1)) x.1) (hy : mild (A.B.a.clock.hatBeta (m + 1)) y.1)
    (hx' : ‖x.2‖ ≤ 1 / 8) (hy' : ‖y.2‖ ≤ 1 / 8) :
    |fieldPart H O (invitation H y).val - fieldPart H O (invitation H x).val| ≤ 4 * ‖y - x‖ := by
  have hg := gross_le H h
  -- on a line through a state
  have line (z w : ℝ × Home T) (hz : mild (A.B.a.clock.hatBeta (m + 1)) z.1) (hz' : ‖z.2‖ ≤ 1 / 8) (hw : ‖w‖ ≤ 1 / 2) :
      Rebar 2 (phraseS fun i : sun => fieldPart H O (invitation H (z + i.val • w)).val) 1 := by
    have he : emcee (A.B.a.clock.hatBeta (m + 1)) z.1 := Pass.samples ht hz (by simp)
    have h1 : |w.1| ≤ 1 := (norm_fst_le w).trans (hw.trans (by norm_num))
    have h2 (i : sun) : ‖(z + i.val • w).2‖ ≤ 1 := by
      change ‖z.2 + i.val • w.2‖ ≤ 1
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      have h3 : ‖i.val‖ ≤ 1 := abs_le.mpr i.property
      have h4 := (norm_snd_le w).trans hw
      nlinarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg w.2)]
    obtain ⟨Y, hY⟩ := line_sector H ht z w he h1 h2
    obtain ⟨s, hs, e⟩ := line_cost H h hY O
    have e' : (fun i : sun => fieldPart H O (invitation H (z + i.val • w)).val) = s := by
      funext i
      have := e i
      unfold fieldPart; rw [this]; ring
    rw [e']
    have h4 : 4 ≤ fire G (D.L (A.B.a.clock.J (m + 1))) (A.B.a.clock.hatBeta m) := (setting H h).height
    refine ⟨by norm_num, zero_le_one, fun W η hW => ?_⟩
    exact (hs.beam W η (stripe_down hW two_pos (by linarith))).trans
      (mul_le_mul_of_nonneg_left hg (stripe_pos hW))
  by_cases hd : ‖y - x‖ ≤ 1 / 2
  · have key (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1 / 2) (hr : ‖y - x‖ ≤ r) :
        |fieldPart H O (invitation H y).val - fieldPart H O (invitation H x).val| ≤ 2 * r := by
      let i : sun := ⟨2 * r, ⟨by linarith, by linarith⟩⟩
      have hw : ‖(2 * r)⁻¹ • (y - x)‖ ≤ 1 / 2 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
        linarith
      have h1 := (line x ((2 * r)⁻¹ • (y - x)) hx hx' hw).beam _ _ (snap le_rfl (i := i))
      rw [mix_made, ← combo_eq, map_sub] at h1
      simp only [combo, Finsupp.linearCombination_single, one_smul] at h1
      have e1 : x + i.val • ((2 * r)⁻¹ • (y - x)) = y := by
        rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]; abel
      have e2 : x + (tip : sun).val • ((2 * r)⁻¹ • (y - x)) = x := by
        change x + (0 : ℝ) • _ = x; rw [zero_smul, add_zero]
      rw [e1, e2, Real.norm_eq_abs, mul_one] at h1
      exact h1.trans_eq (abs_of_pos (by positivity))
    rcases (norm_nonneg (y - x)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := key (min (ε / 2) (1 / 2)) (by positivity) (min_le_right _ _) (h0.symm.trans_le (by positivity))
      linarith [min_le_left (ε / 2) (1 / 2)]
    · linarith [key _ h0 hd le_rfl]
  · push Not at hd
    have one (z : ℝ × Home T) (hz : mild (A.B.a.clock.hatBeta (m + 1)) z.1) (hz' : ‖z.2‖ ≤ 1 / 8) :
        |fieldPart H O (invitation H z).val| ≤ 1 := by
      have := solo (line z 0 hz hz' (by simp)) tip
      simpa using this
    refine (abs_sub _ _).trans ?_
    linarith [one x hx hx', one y hy hy']

include h in
/-- **The new vacuum constant is Lipschitz in the state.** The constants depend only on the block, the kernel and the group,
not on the period or the cutoff. -/
theorem cost_lip (ht : Climate (A.B.a.clock.hatBeta (m + 1))) {x y : ℝ}
    (hx : mild (A.B.a.clock.hatBeta (m + 1)) x) (hy : mild (A.B.a.clock.hatBeta (m + 1)) y)
    (a b : Level (stageP A.B.a (m + 1) n)) :
    |costLevel H x a - costLevel H y b| ≤ couplingRate A m *
        |fromLambda (A.B.a.clock.hatBeta (m + 1)) x - fromLambda (A.B.a.clock.hatBeta (m + 1)) y| +
      4 * (|x - y| + dist a b) := by
  letI O : Return.Wood A.B m n := Classical.choice (Tree.select _ (A.B.a.clock.op m n).patch.odd_side)
  have val {T : Team (stageP A.B.a (m + 1) n)} (z : ℝ × Home T) (hz : mild (A.B.a.clock.hatBeta (m + 1)) z.1)
      (hz' : ‖z.2‖ ≤ 1 / 8) : (invitation H z).val.val.beta = fromLambda (A.B.a.clock.hatBeta (m + 1)) z.1 ∧
        (invitation H z).val.val.v = 0 := by
    have hb := simple_full A.B.a ht (Pass.samples ht hz (show |z.1 - z.1| ≤ 2 by simp))
    have hw : ‖z.2‖ ≤ 1 := hz'.trans (by norm_num)
    have e : invitation H z = teacher z.2 hw H.paid ⟨_, hb⟩ 0 := vers ..
    rw [e]; exact ⟨rfl, rfl⟩
  -- two states with the same symmetry
  have same {x y : ℝ} (hx : mild (A.B.a.clock.hatBeta (m + 1)) x) (hy : mild (A.B.a.clock.hatBeta (m + 1)) y)
      {a b : Level (stageP A.B.a (m + 1) n)} {T : Team (stageP A.B.a (m + 1) n)} (ha : a.1 ∈ Home T) (hb : b.1 ∈ Home T) :
      |costLevel H x a - costLevel H y b| ≤ couplingRate A m *
          |fromLambda (A.B.a.clock.hatBeta (m + 1)) x - fromLambda (A.B.a.clock.hatBeta (m + 1)) y| +
        4 * max |x - y| ‖a.1 - b.1‖ := by
    let X : ℝ × Home T := (x, ⟨a.1, ha⟩)
    let Y : ℝ × Home T := (y, ⟨b.1, hb⟩)
    have h1 := fieldPart_lip H h ht O (x := Y) (y := X) hy hx b.2.1 a.2.1
    have e : ‖X - Y‖ = max |x - y| ‖a.1 - b.1‖ := rfl
    rw [e] at h1
    obtain ⟨p1, p2⟩ := val X hx a.2.1
    obtain ⟨q1, q2⟩ := val Y hy b.2.1
    have h2 := weighty_flights H O (invitation H X).val (invitation H Y).val (p2.trans q2.symm)
    rw [p1, q1] at h2
    rw [costLevel_eq H x a ha, costLevel_eq H y b hb]
    have e2 : stepCost (A := A) (invitation H X).val.val - stepCost (A := A) (invitation H Y).val.val =
        (weighty (H.sight (invitation H X).val) Chi.canonical O - weighty (H.sight (invitation H Y).val) Chi.canonical O) -
          (fieldPart H O (invitation H X).val - fieldPart H O (invitation H Y).val) := by unfold fieldPart; ring
    refine (congrArg abs e2).trans_le ((abs_sub _ _).trans (add_le_add h2 h1))
  -- one coupling, any two states
  have any : (4 : ℝ)⁻¹ * |costLevel H y a - costLevel H y b| ≤ dist a b := by
    refine le_chain gap gap_self gap_comm (ρ := fun a b => (4 : ℝ)⁻¹ * |costLevel H y a - costLevel H y b|)
      (fun a b c => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by norm_num)) (fun a b => ?_) a b
    rw [inv_mul_le_iff₀ (by norm_num)]
    have near {a b : Level (stageP A.B.a (m + 1) n)} {T} (ha : a.1 ∈ Home T) (hb : b.1 ∈ Home T) :
        |costLevel H y a - costLevel H y b| ≤ 4 * ‖a.1 - b.1‖ := by
      have := same hy hy ha hb
      rwa [sub_self, sub_self, abs_zero, mul_zero, zero_add, max_eq_right (norm_nonneg _)] at this
    unfold gap; split
    · next hT => obtain ⟨T, ha, hb⟩ := hT; exact near ha hb
    · obtain ⟨T, ha⟩ := a.2.2
      obtain ⟨T', hb⟩ := b.2.2
      have k1 := near (b := Level.zero T) ha (Home T).zero_mem
      have k2 := near (a := Level.zero T) (T := T') (Home T').zero_mem hb
      change _ ≤ _ * ‖a.1 - 0‖ at k1
      change _ ≤ _ * ‖0 - b.1‖ at k2
      rw [sub_zero] at k1; rw [zero_sub, norm_neg] at k2
      rw [NNReal.coe_add, coe_nnnorm, coe_nnnorm, mul_add]
      exact (abs_sub_le _ _ _).trans (add_le_add k1 k2)
  rw [inv_mul_le_iff₀ (by norm_num)] at any
  obtain ⟨T, ha⟩ := a.2.2
  have h1 := same hx hy ha ha
  rw [sub_self, norm_zero, max_eq_left (abs_nonneg _)] at h1
  have := (abs_sub_le (costLevel H x a) (costLevel H y a) (costLevel H y b)).trans (add_le_add h1 any)
  linarith

include h in
/-- **`cost_near` in the units of the flow**: the distance of two states is the larger of the difference of the couplings and
the distance of the activities times the published unit of the coupling. -/
theorem cost_near_units (ht : Climate (A.B.a.clock.hatBeta (m + 1))) {x y : ℝ}
    (hx : mild (A.B.a.clock.hatBeta (m + 1)) x) (hy : mild (A.B.a.clock.hatBeta (m + 1)) y)
    (a b : Level (stageP A.B.a (m + 1) n)) :
    |costLevel H x a - costLevel H y b| ≤ (couplingRate A m + 8) *
      max |fromLambda (A.B.a.clock.hatBeta (m + 1)) x - fromLambda (A.B.a.clock.hatBeta (m + 1)) y|
        (Muse.brace A.B.a (m + 1) * dist a b) := by
  have h1 := cost_lip H h ht hx hy a b
  set z := A.B.a.clock.hatBeta (m + 1) with hz
  have z1 : 1 ≤ z := (A.B.a.fits.delayed (m + 1)).le
  have w0 := widthP ht.floor
  have hw : 1 ≤ Muse.brace A.B.a (m + 1) := by
    unfold Muse.brace Pass.salary Pass.normedWidth
    rw [← hz]
    nth_rw 2 [← Real.rpow_one z]
    rw [← Real.rpow_add ht.floor]
    exact Real.one_le_rpow z1 (by norm_num)
  have e : fromLambda z x - fromLambda z y = Muse.brace A.B.a (m + 1) * (x - y) * (normedWidth z * x + normedWidth z * y) := by
    unfold fromLambda Muse.brace Pass.salary; rw [← hz]; ring
  have h2 : |x - y| ≤ |fromLambda z x - fromLambda z y| := by
    have h3 : 1 ≤ Muse.brace A.B.a (m + 1) * (normedWidth z * x + normedWidth z * y) := by
      have := hx.1; have := hy.1; nlinarith
    rw [e, show Muse.brace A.B.a (m + 1) * (x - y) * (normedWidth z * x + normedWidth z * y) =
      (Muse.brace A.B.a (m + 1) * (normedWidth z * x + normedWidth z * y)) * (x - y) by ring, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (h3.trans (le_abs_self _))
  have h3 : dist a b ≤ Muse.brace A.B.a (m + 1) * dist a b := le_mul_of_one_le_left dist_nonneg hw
  have h4 := le_max_left |fromLambda z x - fromLambda z y| (Muse.brace A.B.a (m + 1) * dist a b)
  have h5 := le_max_right |fromLambda z x - fromLambda z y| (Muse.brace A.B.a (m + 1) * dist a b)
  have h6 := mul_le_mul_of_nonneg_left h4 (couplingRate_nonneg (A := A) (m := m))
  linarith
end Line

end YangMills.Locality.Step

#print axioms YangMills.Locality.Step.cost_lip
#print axioms YangMills.Locality.Step.cost_near_units
