import MassGap.UltraJoint
import MassGap.UltraClustering
import MassGap.Ultra

/-! # The graded criterion alone gives `LocalDecay`

**The mass gap is not proved.** `GradedCondition C (whole C)` is **open**. For one sector it gives `LocalDecay` with no second clause:
no `SmoothInBoxes`, no `SlabGrowth`, no `HalfDefect`, no bound for a partition function.

* `two_slices_of_graded`: the slices at times `0` and `P/2` are independent up to `jointError`, in total variation;
* `physicalPeriodGap_of_graded`: so the thermal excess at length `P` is at most `exp (-m P)`, `m = boxRate R (healRate δ c₀) / 4`;
* `localDecay_of_graded_only`, `su2_massGapStrong_of_graded_only`: the conclusion.

`GapCondition` (relaxation in mean square) is not enough for the first step: independent rings satisfy it (paper argument,
`Ultra.md` section 6). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Ultra
open MeasureTheory Filter Finset BoxBridge
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {N p : ℕ}

/-- **Two slices at half the period are nearly independent in total variation.** -/
theorem two_slices_of_graded {R : ℕ} {δ c₀ B φ₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B) (hφ : 0 ≤ φ₀)
    (small : amplify R c₀ * B * φ₀ ≤ δ) (hR : 2 * R + 4 ≤ (C.period p : ℕ)) (gr : (wholeSector C N p).Graded R δ c₀ B φ₀)
    {s : ℕ} (hs : (C.period p : ℕ) = 2 * s)
    {F : SConfigG (toUGroup g) (Sl (side C N p)) × SConfigG (toUGroup g) (Sl (side C N p)) → ℝ} (mF : Measurable F)
    (hF : ∀ q, |F q| ≤ 1) :
    |(∫ V, F (slice 0 V, slice ((s * C.denominator N : ℕ) : ZMod (side C N p).val) V)
        ∂wilsonLaw g (side C N p) (C.beta N p) C.haar) -
      ∫ U, (∫ V, F (slice 0 U, slice ((s * C.denominator N : ℕ) : ZMod (side C N p).val) V)
        ∂wilsonLaw g (side C N p) (C.beta N p) C.haar) ∂wilsonLaw g (side C N p) (C.beta N p) C.haar| ≤
      jointError (C.period p) R δ c₀ s := by
  haveI := C.probability
  haveI := measurableEq_image g
  obtain ⟨r, rough, near, h1, h2⟩ := gr
  let S := wholeSector C N p
  let c : ZMod (side C N p).val := ((s * C.denominator N : ℕ) : ZMod (side C N p).val)
  let H : Configuration g (side C N p) → Configuration g (side C N p) → ℂ := fun U V => ((F (slice 0 U, slice c V) : ℝ) : ℂ)
  have j : Joint H := ⟨Complex.measurable_ofReal.comp (mF.comp
    (((measurable_slice 0).comp measurable_fst).prodMk ((measurable_slice c).comp measurable_snd))), fun U V => by
      show ‖((F _ : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real]; exact hF _⟩
  have n0 := (C.denominator N).pos
  have s0 : 0 < s := by have := (C.period p).pos; omega
  have cval : c.val = s * C.denominator N := by
    refine ZMod.val_natCast_of_lt ?_
    show _ < ((side C N p : ℕ+) : ℕ)
    rw [PNat.mul_coe, hs]
    exact Nat.mul_lt_mul_of_pos_right (by omega) n0
  have cell : ∀ (x : SSite (Sl (side C N p))) (i : Axis), linkCell (C.period p) (C.denominator N) (at' (side C N p) c x, i) timeAxis = (s : ℕ) := fun x i => by
    show ((((at' (side C N p) c x) timeAxis).val / (C.denominator N : ℕ) : ℕ) : ZMod (C.period p).val) = _
    rw [show at' (side C N p) c x timeAxis = c from by simp [at', timeAxis], cval, Nat.mul_div_cancel _ n0]
  have cell' : ∀ (x : SSite (Sl (side C N p))) (i : Axis), linkCell (C.period p) (C.denominator N) (at' (side C N p) 0 x, i) timeAxis = 0 := fun x i => by
    show ((((at' (side C N p) 0 x) timeAxis).val / (C.denominator N : ℕ) : ℕ) : ZMod (C.period p).val) = _
    rw [show at' (side C N p) 0 x timeAxis = 0 from by simp [at', timeAxis], ZMod.val_zero, Nat.zero_div, Nat.cast_zero]
  have key := joint_mixing (w := S.weight) (by omega) (fun i => S.splits i hR)
    (fun i U hU => boxesPositive_whole C N p () R i U hU) rough near hδ hc hc1 hB hφ small h1 h2 j (a := 0) (t := s) (d := s)
    (by omega) (by omega)
    (fun U U' V h => by
      show ((F (slice 0 U, _) : ℝ) : ℂ) = ((F (slice 0 U', _) : ℝ) : ℂ)
      rw [show slice 0 U = slice 0 U' from funext fun e => congrArg (imageEquiv g) (h _ (mem_timeSlab.2 (by
        rw [cell']; simp [cdist])))])
    (fun U V V' h => by
      show ((F (_, slice c V) : ℝ) : ℂ) = ((F (_, slice c V') : ℝ) : ℂ)
      rw [show slice c V = slice c V' from funext fun e => congrArg (imageEquiv g) (h _ (mem_timeSlab.2 (by
        rw [cell]; simp [cdist])))])
  have m1 : (S.weight.mean fun U => H U U) = ((∫ V, F (slice 0 V, slice c V) ∂wilsonLaw g (side C N p) (C.beta N p) C.haar : ℝ) : ℂ) :=
    (mean_whole C N p _).trans integral_complex_ofReal
  have m2 : ∀ U, S.weight.mean (H U) = ((∫ V, F (slice 0 U, slice c V) ∂wilsonLaw g (side C N p) (C.beta N p) C.haar : ℝ) : ℂ) := fun U =>
    (mean_whole C N p _).trans integral_complex_ofReal
  have m3 : (S.weight.mean fun U => S.weight.mean (H U)) = ((∫ U, (∫ V, F (slice 0 U, slice c V)
      ∂wilsonLaw g (side C N p) (C.beta N p) C.haar) ∂wilsonLaw g (side C N p) (C.beta N p) C.haar : ℝ) : ℂ) := by
    simp_rw [m2]
    exact (mean_whole C N p _).trans integral_complex_ofReal
  rw [m1, m3, ← Complex.ofReal_sub, Complex.norm_real] at key
  exact key

theorem tendsto_pow_exp {b : ℝ} (hb : 0 < b) (k : ℕ) : Tendsto (fun x : ℝ => x ^ k * Real.exp (-(b * x))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop hb)).const_mul ((b ^ k)⁻¹)
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  simp only [Function.comp, id]
  rw [mul_pow]; field_simp

/-- The error at half the period is absorbed by half of the rate. -/
theorem jointError_small (R : ℕ) {δ c₀ : ℝ} (hδ : 0 < δ) (hc1 : c₀ < 1) : ∀ᶠ x : ℝ in atTop,
    4 * (2 * x ^ 4 * (Real.exp (healRate δ c₀) * (2 + 2 * x ^ 4 / (1 - c₀)) + 1) *
      Real.exp (-(boxRate R (healRate δ c₀) / 4 * x))) ≤ 1 := by
  have hb : 0 < boxRate R (healRate δ c₀) / 4 := by have := boxRate_pos R (healRate_pos hδ hc1); positivity
  have h := ((tendsto_pow_exp hb 4).const_mul (8 * (Real.exp (healRate δ c₀) * 2 + 1))).add
    ((tendsto_pow_exp hb 8).const_mul (8 * (Real.exp (healRate δ c₀) * 2 / (1 - c₀))))
  rw [mul_zero, mul_zero, add_zero] at h
  filter_upwards [h.eventually_le_const one_pos] with x hx
  refine le_trans (le_of_eq ?_) hx
  ring

/-- **The thermal excess at length `P` is exponentially small**, from the graded criterion alone. -/
theorem physicalPeriodGap_of_graded (even : ∀ p, 2 ∣ (C.period p : ℕ)) {R : ℕ} {δ c₀ B φ₀ : ℝ}
    (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify R c₀ * B * φ₀ ≤ δ)
    (gr : ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, (wholeSector C N p).Graded R δ c₀ B φ₀) :
    PhysicalPeriodGap C (boxRate R (healRate δ c₀) / 4) := by
  haveI := C.probability; haveI := C.invariantHaar
  set L := boxRate R (healRate δ c₀) with hL
  have L0 : 0 < L := boxRate_pos R (healRate_pos hδ hc1)
  have hper : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  filter_upwards [gr, C.periodStrict.tendsto_atTop.eventually_ge_atTop (2 * R + 4), hper.eventually (jointError_small R hδ hc1)]
    with p gr hR sm
  have hR : 2 * R + 4 ≤ (C.period p : ℕ) := hR
  refine gr.mono fun N hN hβ => ?_
  obtain ⟨s, hs⟩ := even p
  have s0 : 0 < s := by omega
  have n0 := (C.denominator N).pos
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = s * C.denominator N := ⟨s * C.denominator N - 1, Nat.sub_add_cancel (Nat.mul_pos s0 n0)⟩
  have hl : (side C N p).val = 2 * (m + 1) := by
    show ((side C N p : ℕ+) : ℕ) = _
    rw [hm, PNat.mul_coe, hs, mul_assoc]
  set P : ℝ := ((C.period p : ℕ) : ℝ) with hP
  have sP : (s : ℝ) = P / 2 := by rw [hP, hs]; push_cast; ring
  set η := jointError (C.period p) R δ c₀ s with hη
  set x := Real.exp (-(L / 4 * P)) with hx
  have x0 : 0 < x := Real.exp_pos _
  have P0 : 0 ≤ P := by rw [hP]; positivity
  have x1 : x ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 ≤ L / 4 * P := by positivity
                                               linarith)
  have hηx : 4 * η ≤ x := by
    have e : Real.exp (-(L * s)) = Real.exp (-(L / 4 * P)) * x := by rw [hx, ← Real.exp_add, sP]; congr 1; ring
    have : 4 * η = 4 * (2 * P ^ 4 * (Real.exp (healRate δ c₀) * (2 + 2 * P ^ 4 / (1 - c₀)) + 1) * Real.exp (-(L / 4 * P))) * x := by
      rw [hη]; unfold jointError; rw [← hL, e, ← hP]; ring
    rw [this]
    exact mul_le_of_le_one_left x0.le sm
  have t := partition_le_of_near_product (l := side C N p) C.haar hβ hl (η := η) (by linarith) fun F mF hF => by
    rw [hm]
    exact two_slices_of_graded hδ hc hc1 hB hφ small hR hN hs mF hF
  have rx : Real.exp (-(L / 4 * C.mesh N)) ^ ((C.period p * C.denominator N : ℕ+) : ℕ) = x := by
    rw [← Real.exp_nat_mul, hx, PNat.mul_coe]
    congr 1
    rw [show C.mesh N = ((C.denominator N : ℕ) : ℝ)⁻¹ from rfl]
    have : ((C.denominator N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n0.ne'
    push_cast; rw [← hP]; field_simp
  rw [rx]
  have Z0 : 0 ≤ partitionFunction g C.haar (C.beta N p) (fun _ => side C N p) :=
    (YangMills.partitionFunction_pos C.haar hβ _).le
  have q : 1 ≤ (1 + x) * (1 - η) ^ 2 := by nlinarith [mul_nonneg x0.le (sub_nonneg.2 x1), sq_nonneg η, mul_nonneg x0.le (sq_nonneg η)]
  calc partitionFunction g C.haar (C.beta N p) (fun _ => side C N p)
      ≤ (1 + x) * (1 - η) ^ 2 * partitionFunction g C.haar (C.beta N p) (fun _ => side C N p) := le_mul_of_one_le_left Z0 q
    _ = (1 + x) * ((1 - η) ^ 2 * partitionFunction g C.haar (C.beta N p) (fun _ => side C N p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left t (by linarith)

/-- **`LocalDecay` from the graded criterion alone**, for one sector of a published family. The criterion is **open**. -/
theorem localDecay_of_graded_only (real : Upstream.Realizes C) (graded : GradedCondition C (whole C)) :
    ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨R, δ, c₀, B, φ₀, hδ, hc, hc1, hB, hφ, small, h⟩ := graded
  have hm : 0 < boxRate R (healRate δ c₀) / 4 := by have := boxRate_pos R (healRate_pos hδ hc1); positivity
  exact ⟨_, hm, localDecay_of_periodGap real hm (physicalPeriodGap_of_graded (even_period real) hδ hc hc1 hB
    hφ small (h.mono fun p hp => hp.mono fun N hN => hN ()))⟩

/-- **SU(2)**, from the published existence theorem (not verified here) and one **open** clause, the graded criterion. -/
theorem su2_massGapStrong_of_graded_only (published : UpstreamFullExistence)
    (openBox : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C →
      GradedCondition C (whole C)) : YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C hC => localDecay_of_graded_only hC.upstream (openBox B C hC)

end YangMills.Ultra

#print axioms YangMills.Ultra.physicalPeriodGap_of_graded
#print axioms YangMills.Ultra.localDecay_of_graded_only
#print axioms YangMills.Ultra.su2_massGapStrong_of_graded_only
