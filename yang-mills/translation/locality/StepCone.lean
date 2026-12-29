import YM.FullVolume.Gain.Cannon

/-! # A run is known from its coupling

Two runs of the published recursion with the same cutoff and period: at every level the activities differ by at most the
difference of the couplings, in the units of the source (`cone`) and in the units of the coupling itself (`cone_beta`). This is
the hypothesis `Runs.cone` of `StepRun.lean`, with `K = 1`.

Induction from the top. The start depends on the coupling only (`bootD`). A step contracts the difference of the activities by a small
factor (`ticket`) and changes the difference of the couplings by a small multiple of it. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Step
open YM YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Muse
open Function Filter Set Lattice RG Pressure Tree Wilson Finset
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Animals
open MeasureTheory ProbabilityTheory Gas Ursell Trees Blaze March
open AnalyticBridge VerifiedReset Collection Quotes Next.Scheduling Extra.Iteration Song Geo RG.Shoot
open Height Input Org Supply Pane Slide
open Push.PriceCompiler Progress.DirectedRecipe Jams Apse Empire Time Roof Chord Ovens
open FullVolume.Ray FullVolume.Urns FullVolume.Amp Pass Tent Contest
open scoped Topology BigOperators Classical Matrix.Norms.Frobenius ContDiff Interval InnerProductSpace
variable {G : Gauge} {X : Metals G} {D : Rolls X.p} {A : Alloy X D} {R : Roost.Factor A}
variable {v q d t t' : ℝ} {N n : ℕ} {L : Lyrics R t t}
open UniformSpace
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable (Φ : Plato L q v d t') (O : Ops L N n) (p p' : Contest N n L)

include Φ in
/-- The unit of the coupling grows with the level. -/
theorem brace_rise (i : ℕ) : Muse.brace A.B.a i ≤ Muse.brace A.B.a (i + 1) := by
  have h0 := (Φ.largeG.scale i).floor
  have h1 : A.B.a.clock.hatBeta i ≤ A.B.a.clock.hatBeta (i + 1) := by
    unfold Calendar.hatBeta
    rw [Schedule.scale_succ]
    have h2 := (Gauge.slopeConstant_pos Φ.SimpleR).le
    have h3 : 0 ≤ Real.log ((A.B.a.clock.schedule.block i).val : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (A.B.a.clock.schedule.block i).pos)
    nlinarith [mul_nonneg h2 h3]
  have key (x : ℝ) (hx : 0 < x) : Pass.salary x = x ^ (31 / 32 : ℝ) := by
    unfold Pass.salary Pass.normedWidth
    nth_rw 2 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]; norm_num
  unfold Muse.brace
  rw [key _ h0, key _ (h0.trans_le h1)]
  exact Real.rpow_le_rpow h0.le h1 (by norm_num)

/-- **The difference of the activities is at most the difference of the couplings**, at every level. -/
theorem cone (i : Fin (N + 1)) : ‖jar Φ O p p' i‖ ≤ ‖ran p p' i‖ := by
  induction i using Fin.reverseInduction with
  | last =>
    unfold jar realm
    rw [← p'.nestTop Φ O, ← p.nestTop Φ O]
    refine (bootD R O.receives Φ.Lead Φ.Clever Φ.voices (Φ.largeG.scale _) (Φ.largeG.radiusY _) Φ.gate
      (p.mildS Φ _ le_rfl) (p'.mildS Φ _ le_rfl)).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num [glint])
  | cast i ih =>
    have hd : ‖p'.pose Φ O i.succ - p.pose Φ O i.succ‖ = ‖ran p p' i.succ‖ := by
      rw [hope Φ O p p' i.succ]; exact max_eq_left ih
    obtain ⟨h1, h2⟩ := ticket Φ.SimpleR (L.prim N i n i.isLt) Φ.Shears Φ.Saved (O.walks i i.isLt) (Φ.largeG.scale _)
      Φ.voices Φ.earn (x := p.pose Φ O i.succ) (p.mildS Φ _ i.isLt) (p.sparkN Φ O i.succ) (p'.pose Φ O i.succ)
      (p'.mildS Φ _ i.isLt) (p'.sparkN Φ O i.succ)
    replace h1 := h1.trans_eq (congrArg (8 * glint * ·) hd)
    replace h2 := h2.trans_eq (congrArg (8 * fn A.B.a i v * ·) hd)
    have a1 : ‖jar Φ O p p' i.castSucc‖ ≤ 8 * glint * ‖ran p p' i.succ‖ := by
      unfold jar realm; rw [← (p'.forthB Φ O i).1, ← (p.forthB Φ O i).1]; exact h1
    have a2 : ‖p'.owed i - p.owed i‖ ≤ 8 * fn A.B.a i v * ‖ran p p' i.succ‖ := by
      rw [← (p'.forthB Φ O i).2, ← (p.forthB Φ O i).2]; exact h2
    set x := ‖ran p p' i.succ‖ with hx
    have hx0 : 0 ≤ x := norm_nonneg _
    -- the correction is small in the unit of the coupling
    have a3 : 2 * fn A.B.a i v ≤ glint * Muse.brace A.B.a (i.val + 1) := by
      refine le_trans ?_ (Φ.largeG.radiusB (i.val + 1))
      exact Finset.single_le_sum (f := fun k => stow A.B.a v k)
        (fun k hk => (shinePoint Φ O p ⟨k, (Finset.mem_range.mp hk).trans_le i.isLt⟩).2.choose.cost)
        (Finset.mem_range.mpr (Nat.lt_succ_self _))
    have b0 := braceP Φ i.val
    have b1 := braceP Φ (i.val + 1)
    have b2 := brace_rise Φ i.val
    have e0 := riseB Φ p p' i.castSucc
    have e1 := riseB Φ p p' i.succ
    have e2 : (p'.beta i.castSucc - p.beta i.castSucc) - (p'.beta i.succ - p.beta i.succ) = p'.owed i - p.owed i := by
      unfold owed Contest.beta; simp only [Fin.val_castSucc, Fin.val_succ]; ring
    have d0 := dueP Φ p i.castSucc
    have d0' := dueP Φ p' i.castSucc
    have d1 := dueP Φ p i.succ
    have d1' := dueP Φ p' i.succ
    have f0 : ‖p'.beta i.castSucc - p.beta i.castSucc‖ ≤ Muse.brace A.B.a i.val * ‖ran p p' i.castSucc‖ * (23 / 10) := by
      rw [e0, Fin.val_castSucc, norm_mul, norm_mul, Real.norm_of_nonneg b0.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [d0.1, d0'.1])]; linarith [d0.2, d0'.2]
    have f1 : Muse.brace A.B.a (i.val + 1) * x * (17 / 10) ≤ ‖p'.beta i.succ - p.beta i.succ‖ := by
      rw [e1, Fin.val_succ, norm_mul, norm_mul, Real.norm_of_nonneg b1.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [d1.1, d1'.1])]; linarith [d1.1, d1'.1]
    have f2 : ‖p'.beta i.succ - p.beta i.succ‖ ≤ ‖p'.beta i.castSucc - p.beta i.castSucc‖ + ‖p'.owed i - p.owed i‖ := by
      rw [← e2]
      have := norm_sub_le (p'.beta i.castSucc - p.beta i.castSucc)
        ((p'.beta i.castSucc - p.beta i.castSucc) - (p'.beta i.succ - p.beta i.succ))
      simpa using this
    have f3 : 8 * fn A.B.a i v * x ≤ 4 * (glint * Muse.brace A.B.a (i.val + 1)) * x :=
      mul_le_mul_of_nonneg_right (by linarith) hx0
    have hg : (glint : ℝ) = 1 / 128 := rfl
    rw [hg] at f3 a1
    have f4 : Muse.brace A.B.a (i.val + 1) * x ≤ Muse.brace A.B.a (i.val + 1) * (2 * ‖ran p p' i.castSucc‖) := by
      have := mul_le_mul_of_nonneg_right b2 (norm_nonneg (ran p p' i.castSucc))
      nlinarith
    have f5 := le_of_mul_le_mul_left f4 b1
    linarith [norm_nonneg (ran p p' i.castSucc)]

/-- The same with the distance between two states. -/
theorem cone_pose (i : Fin (N + 1)) : ‖p'.pose Φ O i - p.pose Φ O i‖ = ‖ran p p' i‖ := by
  rw [hope Φ O p p' i]; exact max_eq_left (cone Φ O p p' i)

/-- The same in the units of the coupling. -/
theorem cone_beta (i : Fin (N + 1)) :
    Muse.brace A.B.a i * ‖jar Φ O p p' i‖ ≤ |p'.beta i - p.beta i| := by
  have b0 := braceP Φ i.val
  have d0 := dueP Φ p i
  have d1 := dueP Φ p' i
  rw [← Real.norm_eq_abs, riseB Φ p p' i, norm_mul, norm_mul, Real.norm_of_nonneg b0.le]
  refine (mul_le_mul_of_nonneg_left (cone Φ O p p' i) b0.le).trans (le_mul_of_one_le_right (by positivity) ?_)
  rw [Real.norm_eq_abs]
  exact le_trans (by linarith [d0.1, d1.1]) (le_abs_self _)

end YangMills.Locality.Step

#print axioms YangMills.Locality.Step.cone
#print axioms YangMills.Locality.Step.cone_pose
#print axioms YangMills.Locality.Step.cone_beta
