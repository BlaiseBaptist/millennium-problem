import Translation.Full
import MassGap.AssemblySU2
import YM.Independent.ConstructionRun
import Solution.Research.IssuedRuns.FinalWilsonData
import Solution.Research.IssuedRuns.CutoffTrajectory
import YangMills.MaxwellReference

/-! # Do the couplings of the published SU(2) construction follow the two-loop law?

**Calibration is not proved here.** This file says, about the couplings inside the published proof,
what is known, what is missing, and that the known step bounds do not give the missing part.

`C.path.β N p m` is the coupling at level `m` of the published history with cutoff `N` and period
`p`; the bare coupling is `β N p N`, and `β N p 0` is one constant.

* `calibrated_iff_excess`: calibration holds exactly when the sum over the levels of
  "step minus two-loop step" is bounded above.
* `uncalibrated_path`: couplings with all published bounds on single steps, on the band and on the
  slope, that are not calibrated.
* `calibrated_of_missing`: calibration follows from `OneLoopConstant` and `TwoLoopRemainder`. Both are
  hypotheses about published objects. **Neither is proved, here or in the published source.** -/

set_option autoImplicit false
noncomputable section
namespace YangMills.CouplingLaw
open Filter Finset PerturbativeMatching
open scoped Topology

abbrev SU2 : GaugeGroup := Sanity.SU2

/-- The one-loop slope of SU(2). -/
def slope : ℝ := 11 / (3 * Real.pi ^ 2)

theorem slope_pos : 0 < slope := by unfold slope; positivity

theorem slope_lt_one : slope < 1 := by
  unfold slope
  rw [div_lt_one (by positivity)]
  nlinarith [Real.pi_gt_three]

theorem slope_gt : 1 / 16 < slope := by
  unfold slope
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [Real.pi_lt_four, Real.pi_pos]

/-- The slope inside the published proof is ours. -/
theorem slopeConstant_eq : SU2.core.slopeConstant = slope :=
  (IssuedBank.WilsonSlope.original (maxwellReference SU2) Sanity.SU2_isSimple).symm.trans
    (oneLoop_SU2 (Translation.colorFrame (maxwellReference SU2)))

theorem regular (C : YM.Family SU2.core) (h : C.Makes) : OurWilsonRegularity (wilsonFamily C) :=
  (Translation.latticeData (IssuedRuns.FinalWilsonData.latticeData C h Sanity.SU2_isSimple
    (maxwellReference SU2))).regular

theorem scale_eq (C : YM.Family SU2.core) (N : ℕ) :
    C.S.scale N = Real.log (((wilsonFamily C).denominator N : ℕ) : ℝ) := by
  simp only [YM.Schedule.scale, YM.Schedule.a, inv_inv]
  rfl

/-! ## What calibration says about the steps -/

/-- One step of the coupling minus the two-loop step. -/
def excessStep (C : YM.Family SU2.core) (N p m : ℕ) : ℝ :=
  C.path.β N p (m + 1) - C.path.β N p m - slope * (Real.log (C.S.block m).val +
    51 / 121 * (Real.log (C.path.β N p (m + 1)) - Real.log (C.path.β N p m)))

def excess (C : YM.Family SU2.core) (N p : ℕ) : ℝ := ∑ m ∈ range N, excessStep C N p m

/-- The bare coupling is the two-loop value plus the excess. -/
theorem excess_eq (C : YM.Family SU2.core) (h : C.Makes) (N p : ℕ) :
    excess C N p = C.beta N p - C.path.levels.clock.bar - slope * (C.S.scale N +
      51 / 121 * (Real.log (C.beta N p) - Real.log C.path.levels.clock.bar)) := by
  have key (n : ℕ) : ∑ m ∈ range n, excessStep C N p m =
      C.path.β N p n - C.path.β N p 0 - slope * (C.S.scale n +
        51 / 121 * (Real.log (C.path.β N p n) - Real.log (C.path.β N p 0))) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, YM.Schedule.scale_succ, excessStep]; ring
  rw [excess, key N, h.wilson.reaches N p]

/-- **Calibration is a bounded sum of one-sided step errors**, for every family of the published
kind. -/
theorem calibrated_iff_excess (C : YM.Family SU2.core) (h : C.Makes) :
    (wilsonFamily C).Calibrated twoLoopLength ↔
      ∃ E : ℝ, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, excess C N p ≤ E := by
  rw [calibrated_twoLoop_iff (regular C h)]
  have hs := slope_pos
  set b := C.path.levels.clock.bar
  have e (N p : ℕ) (B : ℝ) : (wilsonFamily C).beta N p ≤ 11 / (3 * Real.pi ^ 2) *
      (Real.log (((wilsonFamily C).denominator N : ℕ) : ℝ) +
        51 / 121 * Real.log ((wilsonFamily C).beta N p) + B) ↔
      excess C N p ≤ slope * (B + 51 / 121 * Real.log b) - b := by
    rw [excess_eq C h, ← scale_eq]
    change C.beta N p ≤ slope * (C.S.scale N + 51 / 121 * Real.log (C.beta N p) + B) ↔ _
    constructor <;> intro k <;> nlinarith
  constructor
  · rintro ⟨B, k⟩
    exact ⟨_, k.mono fun p q => q.mono fun N r => (e N p B).1 r⟩
  · rintro ⟨E, k⟩
    refine ⟨(E + b) / slope - 51 / 121 * Real.log b,
      k.mono fun p q => q.mono fun N r => (e N p _).2 (r.trans_eq ?_)⟩
    field_simp
    ring

/-! ## The two missing statements -/

open YM.PhysicalNext.Repeat.Legato in
/-- **Missing, part 1: one loop.** `alpha N m` is the published one-loop shift of the step from
level `m + 1` to `m`. The published bound (`YM/PCalc/Loop.lean:112`) allows an error of size
`drift ≥ 1` in every step; this asks for a bounded error in the sum, on one side. -/
def OneLoopConstant (R : Run SU2.core) : Prop := ∃ A : ℝ, ∀ N : ℕ, ∑ m ∈ range N,
  (-R.alloy.B.kin.alpha N m - slope * Real.log (R.family.S.block m).val) ≤ A

open YM.PhysicalNext.Repeat.Legato in
/-- **Missing, part 2: two loops.** What the steps add beyond the one-loop shifts is, in the sum, at
most the two-loop term plus a constant. The error may depend on the cutoff `N`: a bound by `e m`
alone, as in `calibrated_of_steps`, would also have to cover the steps next to the cutoff for every
`N`, where lattice effects of size `1 / β` are expected, and these have no bounded sum over `m`. -/
def TwoLoopRemainder (R : Run SU2.core) : Prop := ∃ E : ℝ, ∀ N p : ℕ, ∑ m ∈ range N,
  (R.family.path.β N p (m + 1) - R.family.path.β N p m + R.alloy.B.kin.alpha N m -
    slope * (51 / 121 *
      (Real.log (R.family.path.β N p (m + 1)) - Real.log (R.family.path.β N p m)))) ≤ E

open YM.PhysicalNext.Repeat.Legato in
/-- **The two missing statements give calibration.** -/
theorem calibrated_of_missing (R : Run SU2.core) (one : OneLoopConstant R)
    (two : TwoLoopRemainder R) : (wilsonFamily R.family).Calibrated twoLoopLength := by
  obtain ⟨A, hA⟩ := one
  obtain ⟨E, hE⟩ := two
  refine (calibrated_iff_excess R.family R.makes).2 ⟨A + E,
    Eventually.of_forall fun p => Frequently.of_forall fun N => ?_⟩
  refine le_trans (le_of_eq ?_) (add_le_add (hA N) (hE N p))
  rw [excess, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by rw [excessStep]; ring

/-! ## The published step bounds are not enough -/

open YM.PhysicalNext.Repeat.Legato

/-- The allowed error of a step is at least one. -/
theorem one_le_drift (R : Run SU2.core) (m : ℕ) : 1 ≤ (R.family.path.levels.params (m + 1)).drift := by
  have h := R.alloy.B.support.kinetic (m + 1) m m.lt_succ_self
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans h

theorem log_block_pos (C : YM.Family SU2.core) (m : ℕ) : 0 < Real.log (C.S.block m).val :=
  Real.log_pos (by exact_mod_cast (show 1 < (C.S.block m).val from
    lt_of_lt_of_le (by norm_num) (C.S.block_large m)))

/-- So the blocks are large: `log (block m) ≥ J²`. -/
theorem sq_le_log_block (R : Run SU2.core) (m : ℕ) :
    (R.family.path.levels.clock.J (m + 1) : ℝ) ^ 2 ≤ Real.log (R.family.S.block m).val := by
  have hJ : (0 : ℝ) < (R.family.path.levels.clock.J (m + 1) : ℝ) ^ 2 := by
    have := R.family.path.levels.clock.adm (m + 1)
    have : (0 : ℝ) < (R.family.path.levels.clock.J (m + 1) : ℝ) := by exact_mod_cast (by omega)
    positivity
  have h1 := (div_le_iff₀ (log_block_pos R.family m)).1 (R.family.path.levels.fits.driftSmall m)
  have h2 := (one_le_drift R m).trans h1
  rwa [inv_mul_eq_div, le_div_iff₀ hJ, one_mul] at h2

theorem le_scale (R : Run SU2.core) (m : ℕ) : 16 * (m : ℝ) ≤ R.family.S.scale m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h4 : (4 : ℝ) ≤ (R.family.path.levels.clock.J (m + 1) : ℝ) := by
      exact_mod_cast R.family.path.levels.clock.adm (m + 1)
    have := sq_le_log_block R m
    rw [YM.Schedule.scale_succ]
    push_cast
    nlinarith

/-- The number of levels is small against the logarithm of the cutoff. -/
theorem levels_small (R : Run SU2.core) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (m : ℝ) ≤ ε * R.family.S.scale m := by
  have hJ : Tendsto (fun m => (R.family.path.levels.clock.J (m + 1) : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp
      (R.family.path.levels.fits.deep.comp (tendsto_add_atTop_nat 1)))
  obtain ⟨j, hj⟩ := eventually_atTop.1 (hJ.eventually_ge_atTop (2 / ε))
  have grow (i : ℕ) (hi : j ≤ i) : (i : ℝ) ≤ j + ε / 2 * R.family.S.scale i := by
    induction i, hi using Nat.le_induction with
    | base =>
      have := le_scale R j
      have : 0 ≤ R.family.S.scale j := le_trans (by positivity) this
      nlinarith
    | succ i hi ih =>
      have h := (hj i hi).trans (sq_le_log_block R i)
      rw [div_le_iff₀ hε] at h
      rw [YM.Schedule.scale_succ]
      push_cast
      nlinarith
  filter_upwards [eventually_ge_atTop j,
    (R.family.S.divergent.const_mul_atTop (half_pos hε)).eventually_ge_atTop (j : ℝ)] with i h1 h2
  linarith [grow i h1]

/-- The logarithm of the cutoff at most doubles from level to level, in the end. -/
theorem scale_growth (C : YM.Family SU2.core) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ m : ℕ in atTop, C.S.scale m ≤ c * 2 ^ m := by
  have nonneg (m : ℕ) : 0 ≤ C.S.scale m := by
    rw [scale_eq]
    exact Real.log_nonneg (by exact_mod_cast ((wilsonFamily C).denominator m).pos)
  have hg : Tendsto (fun m => Real.log (C.S.block m).val / C.S.scale m) atTop (𝓝 0) :=
    C.path.levels.fits.mesh
  obtain ⟨j, hj⟩ := eventually_atTop.1 ((hg.eventually (gt_mem_nhds one_pos)).and
    (C.S.divergent.eventually_gt_atTop 0))
  refine ⟨C.S.scale j, nonneg j, eventually_atTop.2 ⟨j, fun i hi => ?_⟩⟩
  induction i, hi using Nat.le_induction with
  | base => exact le_mul_of_one_le_right (nonneg j) (one_le_pow₀ one_le_two)
  | succ i hi ih =>
    have h := (div_lt_one (hj i hi).2).1 (hj i hi).1
    rw [YM.Schedule.scale_succ, pow_succ]
    linarith

/-- **The published bounds on the couplings allow an uncalibrated path.** On the schedule of any
published run, the couplings `b` start at the published constant, obey the published bound on each
step (`History.Transfer`), stay in the published band (`History.Conv.band`), and have the published
slope with the published meaning of the error (`History.Running`). The family with these bare
couplings is not calibrated. This does not say that a published run is uncalibrated: `b` is not
claimed to come from a renormalization step. -/
theorem uncalibrated_path (R : Run SU2.core) :
    ∃ b : ℕ → ℕ → ℕ → ℝ,
      (∀ N p, b N p 0 = R.family.path.levels.clock.bar) ∧
      (∀ N p m, m < N → |b N p (m + 1) - b N p m -
        SU2.core.slopeConstant * Real.log (R.family.S.block m).val| ≤
          (R.family.path.levels.params (m + 1)).drift) ∧
      (∀ N p m, m ≤ N → b N p m ∈ Set.Icc (R.family.path.levels.clock.hatBeta m / 2)
        (2 * R.family.path.levels.clock.hatBeta m)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ N p, m ≤ N →
        |b N p m - R.family.path.levels.clock.hatBeta m| ≤ ε * R.family.S.scale m) ∧
      ¬ WilsonFamily.Calibrated { wilsonFamily R.family with beta := fun N p => b N p N }
        twoLoopLength := by
  set K := R.family.path.levels.clock
  have hs := slope_pos
  have hbar : 0 < K.bar := K.bar_pos
  have hat (m : ℕ) : K.hatBeta m = K.bar + slope * R.family.S.scale m := by
    rw [← slopeConstant_eq]; rfl
  have small (m : ℕ) : (m : ℝ) ≤ slope * R.family.S.scale m := by
    have h1 := le_scale R m
    have h2 := slope_gt
    have h3 : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith
  refine ⟨fun _ _ m => K.hatBeta m + m, fun N p => ?_, fun N p m _ => ?_, fun N p m _ => ?_,
    fun ε hε => ?_, fun cal => ?_⟩
  · simp [hat]
  · have e : K.hatBeta (m + 1) + ((m + 1 : ℕ) : ℝ) - (K.hatBeta m + m) -
        SU2.core.slopeConstant * Real.log (R.family.S.block m).val = 1 := by
      rw [hat, hat, YM.Schedule.scale_succ, slopeConstant_eq]; push_cast; ring
    rw [e, abs_one]
    exact one_le_drift R m
  · have h1 := small m
    have h2 : (0 : ℝ) ≤ m := m.cast_nonneg
    change K.hatBeta m + (m : ℝ) ∈ _
    rw [hat]
    constructor <;> linarith
  · filter_upwards [levels_small R ε hε] with m hm N p _
    rw [add_sub_cancel_left, abs_of_nonneg m.cast_nonneg]
    exact hm
  · have reg : OurWilsonRegularity
        { wilsonFamily R.family with beta := fun N _ => K.hatBeta N + (N : ℝ) } := by
      have old := regular R.family R.makes
      refine ⟨⟨slope, hs, fun ε hε => ?_⟩, old.continuous, old.invariant, old.localSupport⟩
      filter_upwards [levels_small R (ε / 3) (by positivity),
        R.family.S.divergent.eventually_gt_atTop 0,
        (R.family.S.divergent.const_mul_atTop (show 0 < ε / 3 by positivity)).eventually_ge_atTop
          K.bar] with N h1 h2 h3 p
      have em : Real.log (WilsonFamily.mesh
          { wilsonFamily R.family with beta := fun N _ => K.hatBeta N + (N : ℝ) } N)⁻¹ =
          R.family.S.scale N := by
        rw [scale_eq]; simp only [WilsonFamily.mesh, inv_inv]
      rw [em]
      change |(K.hatBeta N + (N : ℝ)) / R.family.S.scale N - slope| < ε
      have e : (K.hatBeta N + (N : ℝ)) / R.family.S.scale N - slope =
          (K.bar + N) / R.family.S.scale N := by rw [hat]; field_simp; ring
      rw [e, abs_of_nonneg (by positivity), div_lt_iff₀ h2]
      nlinarith
    obtain ⟨B, hB⟩ := (calibrated_twoLoop_iff reg).1 cal
    obtain ⟨p, hp⟩ := hB.exists
    obtain ⟨c, hc, grow⟩ := scale_growth R.family
    let d : ℝ := K.bar + slope * c + 1
    have hd : 0 < d := by positivity
    obtain ⟨N, h1, h2, h3⟩ := (hp.and_eventually (grow.and
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop
        (2 * (|Real.log d| + |B|))))).exists
    have h1' : K.hatBeta N + (N : ℝ) ≤ slope * (R.family.S.scale N +
        51 / 121 * Real.log (K.hatBeta N + (N : ℝ)) + B) := by
      rw [scale_eq]; exact h1
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have h2p : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two
    have hN2 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast N.lt_two_pow_self.le
    have hpos : 0 < K.hatBeta N + (N : ℝ) := by
      have := small N
      rw [hat]; linarith
    have up : K.hatBeta N + (N : ℝ) ≤ d * 2 ^ N := by
      have := mul_le_mul_of_nonneg_left h2 hs.le
      have := mul_le_mul_of_nonneg_left h2p hbar.le
      rw [hat]; simp only [d]; nlinarith
    have lg : Real.log (K.hatBeta N + (N : ℝ)) ≤ |Real.log d| + N := by
      refine (Real.log_le_log hpos up).trans ?_
      rw [Real.log_mul hd.ne' (by positivity), Real.log_pow]
      have h5 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have := mul_le_mul_of_nonneg_left h5 hN
      linarith [le_abs_self (Real.log d)]
    rw [hat] at h1'
    have key : K.bar + N ≤ slope * (51 / 121 * (|Real.log d| + N) + |B|) := by
      have := mul_le_mul_of_nonneg_left (show 51 / 121 * Real.log (K.bar + slope *
        R.family.S.scale N + (N : ℝ)) + B ≤ 51 / 121 * (|Real.log d| + N) + |B| by
          rw [hat] at lg; linarith [le_abs_self B]) hs.le
      nlinarith
    have bound : slope * (51 / 121 * (|Real.log d| + N) + |B|) ≤
        51 / 121 * (|Real.log d| + N) + |B| :=
      mul_le_of_le_one_left (by positivity) slope_lt_one.le
    linarith [abs_nonneg (Real.log d), abs_nonneg B]

end YangMills.CouplingLaw
