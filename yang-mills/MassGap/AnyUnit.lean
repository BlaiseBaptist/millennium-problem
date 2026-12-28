import MassGap.AnyUnitCells

/-! # The averaged criterion with no unit of length

**The mass gap is not proved.** `FreeUnit C` is **open**. It is `AveragedCondition` for a torus divided into any number `Q` of cells in each
direction. `Q` may depend on the period and the spacing. It is only asked that a cell has at most a fixed physical size, `a * P ≤ Q`. `Q` need
not divide anything, so nothing is asked of the periods.

* `excess_of_test`: one torus with even side, any `Q`: the thermal excess at the length of the torus is at most `exp (-r Q)`;
* `physicalPeriodGap_of_freeUnit`, `localDecay_of_freeUnit`, `su2_massGapStrong_of_freeUnit`: the conclusions;
* `freeUnit_of_anyUnit`, `freeUnit_of_averaged`, `freeUnit_of_graded`: it is implied by the older forms;
* `freeUnit_of_length`: the form with cells of about `ℓ` units, `Q = P / ℓ`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Ultra
open MeasureTheory Filter Finset BoxBridge
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox
open scoped Topology

variable {g : GaugeGroup}

/-- The hypotheses of the averaged criterion on the torus of side `l`, divided into `Q` cells in each direction. For `l = P * D` and `Q = P`
this is `AveragedOn` (`cellTest_of_averagedOn`). -/
def CellTest (haar : Measure g.image) (β : ℝ) (l Q : ℕ+) (R : ℕ) (δ c₀ B φ₀ M q : ℝ) : Prop :=
  ∃ (h : Site Q → Configuration g l → ℝ) (G : Set (Configuration g l)),
    (∀ y, Rough (h y)) ∧ ReadsNear (shareLink l Q) h ∧ MeasurableSet G ∧
    (∀ y, ∫ U, h y U ∂wilsonLaw g l β haar ≤ M) ∧ (wilsonLaw g l β haar).real Gᶜ ≤ q ∧
    ContractsOn haar (shareLink l Q) (boltzmann β) G (fun i : Site Q => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h δ φ₀ ∧
    HealsOn haar (shareLink l Q) (boltzmann β) G (fun i : Site Q => ball i R) (touching R) (Reaches R) h B c₀

/-- **OPEN for every group at weak coupling.** The averaged criterion for cells of any size up to a fixed physical one, `1 / a` units.
The constants come before the period and the spacing. The number of cells may depend on both. -/
def FreeUnit (C : WilsonFamily g) : Prop :=
  ∃ (R : ℕ) (δ c₀ B φ₀ M θ a : ℝ), 0 < δ ∧ 0 ≤ c₀ ∧ c₀ < 1 ∧ 0 < B ∧ 0 ≤ φ₀ ∧ 0 ≤ M ∧ 0 < θ ∧ 0 < a ∧ amplify R c₀ * B * φ₀ ≤ δ ∧
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ Q : ℕ+, a * (C.period p : ℕ) ≤ (Q : ℕ) ∧ (Q : ℕ) ≤ (Transfer.side C N p : ℕ) ∧
      CellTest C.haar (C.beta N p) (Transfer.side C N p) Q R δ c₀ B φ₀ M (Real.exp (-(θ * (Q : ℕ))))

/-! ## The older forms are special cases -/

theorem cellTest_of_averagedOn {C : WilsonFamily g} {N p R : ℕ} {δ c₀ B φ₀ M q : ℝ} (h : AveragedOn C N p R δ c₀ B φ₀ M q) :
    CellTest C.haar (C.beta N p) (Transfer.side C N p) (C.period p) R δ c₀ B φ₀ M q := by
  have e : shareLink (Transfer.side C N p) (C.period p) = linkCell (C.period p) (C.denominator N) := shareLink_mul _ _
  have w : (wholeSector C N p).density = boltzmann (C.beta N p) := density_whole C N p ()
  unfold AveragedOn at h
  rw [w] at h
  unfold CellTest
  rw [e]
  exact h

/-- The criterion for cells of `ℓ` units, `ℓ` a divisor of all periods. -/
theorem freeUnit_of_anyUnit {C : WilsonFamily g} (h : AnyUnit C) : FreeUnit C := by
  obtain ⟨ℓ, C', r, R, δ, c₀, B, φ₀, M, θ, hδ, hc, hc1, hB, hφ, hM, hθ, small, h⟩ := h
  have hℓ : (0 : ℝ) < (ℓ : ℕ) := by exact_mod_cast ℓ.pos
  refine ⟨R, δ, c₀, B, φ₀, M, θ, 1 / (ℓ : ℕ), hδ, hc, hc1, hB, hφ, hM, hθ, by positivity, small, h.mono fun p hp => hp.mono fun N hN => ?_⟩
  have t := cellTest_of_averagedOn hN
  have e : Transfer.side C' N p = Transfer.side C N p := r.side_eq N p
  rw [r.haar, r.beta, e] at t
  refine ⟨C'.period p, le_of_eq ?_, ?_, t⟩
  · rw [← r.period p, PNat.mul_coe]; push_cast; field_simp
  · rw [← e]
    show (C'.period p : ℕ) ≤ ((C'.period p * C'.denominator N : ℕ+) : ℕ)
    rw [PNat.mul_coe]
    exact Nat.le_mul_of_pos_right _ (C'.denominator N).pos

theorem freeUnit_of_averaged {C : WilsonFamily g} (even : ∀ p, 2 ∣ (C.period p : ℕ)) (h : AveragedCondition C) : FreeUnit C :=
  freeUnit_of_anyUnit (anyUnit_of_averaged even h)

theorem freeUnit_of_graded {C : WilsonFamily g} (even : ∀ p, 2 ∣ (C.period p : ℕ)) (h : GradedCondition C (whole C)) : FreeUnit C :=
  freeUnit_of_averaged even (averaged_of_graded h)

/-- The number of cells of about `ℓ` units on a torus of period `P`; the size of a cell is between `ℓ` and `2 ℓ` units. -/
def number (P ℓ : ℕ+) : ℕ+ := ⟨max 1 ((P : ℕ) / (ℓ : ℕ)), lt_max_of_lt_left one_pos⟩

/-- **The plain form: cells of about `ℓ` units**, for one whole number `ℓ`. The period need not be a multiple of `ℓ`. -/
theorem freeUnit_of_length {C : WilsonFamily g} (ℓ : ℕ+) {R : ℕ} {δ c₀ B φ₀ M θ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B)
    (hφ : 0 ≤ φ₀) (hM : 0 ≤ M) (hθ : 0 < θ) (small : amplify R c₀ * B * φ₀ ≤ δ)
    (h : ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, CellTest C.haar (C.beta N p) (Transfer.side C N p) (number (C.period p) ℓ) R δ c₀ B φ₀ M
      (Real.exp (-(θ * (number (C.period p) ℓ : ℕ))))) : FreeUnit C := by
  have hℓ : 0 < (ℓ : ℕ) := ℓ.pos
  have hℓ' : (0 : ℝ) < (ℓ : ℕ) := by exact_mod_cast hℓ
  refine ⟨R, δ, c₀, B, φ₀, M, θ, 1 / (2 * (ℓ : ℕ)), hδ, hc, hc1, hB, hφ, hM, hθ, by positivity, small, h.mono fun p hp => hp.mono fun N hN =>
    ⟨_, ?_, ?_, hN⟩⟩
  · have h1 : (C.period p : ℕ) ≤ 2 * (ℓ : ℕ) * (number (C.period p) ℓ : ℕ) := by
      show (C.period p : ℕ) ≤ 2 * (ℓ : ℕ) * max 1 ((C.period p : ℕ) / (ℓ : ℕ))
      have a1 := Nat.div_add_mod (C.period p : ℕ) (ℓ : ℕ)
      have a2 := Nat.mod_lt (C.period p : ℕ) hℓ
      have a3 := Nat.mul_le_mul_left (ℓ : ℕ) (le_max_right 1 ((C.period p : ℕ) / (ℓ : ℕ)))
      have a4 := Nat.mul_le_mul_left (ℓ : ℕ) (le_max_left 1 ((C.period p : ℕ) / (ℓ : ℕ)))
      rw [mul_assoc]; omega
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast h1
  · show max 1 ((C.period p : ℕ) / (ℓ : ℕ)) ≤ ((C.period p * C.denominator N : ℕ+) : ℕ)
    refine max_le (PNat.pos _) ((Nat.div_le_self _ _).trans ?_)
    rw [PNat.mul_coe]
    exact Nat.le_mul_of_pos_right _ (C.denominator N).pos

/-! ## One torus -/

/-- The error at half the number of cells is absorbed, also for an odd number. -/
theorem averagedError_half (R : ℕ) (A : ℝ) {δ c₀ θ : ℝ} (hδ : 0 < δ) (hc1 : c₀ < 1) (hθ : 0 < θ) : ∀ᶠ Q : ℕ in atTop,
    4 * averagedError Q R δ c₀ A (Real.exp (-(θ * Q))) (Q / 2) ≤ Real.exp (-(averagedRate R δ c₀ θ * Q)) := by
  set L := boxRate R (healRate δ c₀) with hL
  have L0 : 0 < L := boxRate_pos R (healRate_pos hδ hc1)
  have L1 : L ≤ 1 / 2 := min_le_right _ _
  have h := ((tendsto_pow_exp (show 0 < L / 4 by positivity) 4).const_mul (8 * (Real.exp (healRate δ c₀) + 1))).add
    ((tendsto_pow_exp (show 0 < L / 4 by positivity) 8).const_mul (16 * Real.exp (healRate δ c₀) * A))
  have h' := (tendsto_pow_exp (half_pos hθ) 5).const_mul 16
  rw [mul_zero, mul_zero, add_zero] at h
  rw [mul_zero] at h'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h.eventually_le_const (show (0 : ℝ) < 1 / 6 by norm_num)),
    tendsto_natCast_atTop_atTop.eventually (h'.eventually_le_const one_half_pos)] with Q h1 h2
  set x : ℝ := (Q : ℝ) with hx
  have x0 : 0 ≤ x := Nat.cast_nonneg _
  set s := Q / 2 with hs
  have s1 : x - 1 ≤ 2 * s := by
    have : (Q : ℝ) ≤ 2 * s + 1 := by exact_mod_cast (by omega : Q ≤ 2 * s + 1)
    linarith
  have sw : (sweeps R s : ℝ) ≤ x := by
    have : sweeps R s ≤ Q := (Nat.div_le_self _ _).trans (Nat.div_le_self Q 2)
    exact Nat.cast_le.2 this
  set y := Real.exp (-(averagedRate R δ c₀ θ * x)) with hy
  have y0 : 0 < y := Real.exp_pos _
  have y1 : Real.exp (-(L / 4 * x)) ≤ y := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) x0))
  have y2 : Real.exp (-(θ / 2 * x)) ≤ y := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) x0))
  have e3 : Real.exp (-(L * s)) ≤ 3 * (Real.exp (-(L / 4 * x)) * Real.exp (-(L / 4 * x))) := by
    have : Real.exp (-(L * s)) ≤ Real.exp 1 * (Real.exp (-(L / 4 * x)) * Real.exp (-(L / 4 * x))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity))
  have e4 : Real.exp (-(θ * x)) = Real.exp (-(θ / 2 * x)) * Real.exp (-(θ / 2 * x)) := by rw [← Real.exp_add]; congr 1; ring
  by_cases hA : 0 ≤ 2 * x ^ 4 * (Real.exp (healRate δ c₀) * (1 + 2 * x ^ 4 * A) + 1)
  · have t1 : 4 * (2 * x ^ 4 * (Real.exp (healRate δ c₀) * (1 + 2 * x ^ 4 * A) + 1) * Real.exp (-(L * s))) ≤ 1 / 2 * y := by
      calc _ ≤ 4 * (2 * x ^ 4 * (Real.exp (healRate δ c₀) * (1 + 2 * x ^ 4 * A) + 1) *
            (3 * (Real.exp (-(L / 4 * x)) * Real.exp (-(L / 4 * x))))) := by gcongr
        _ = 3 * (8 * (Real.exp (healRate δ c₀) + 1) * (x ^ 4 * Real.exp (-(L / 4 * x))) +
            16 * Real.exp (healRate δ c₀) * A * (x ^ 8 * Real.exp (-(L / 4 * x)))) * Real.exp (-(L / 4 * x)) := by ring
        _ ≤ 1 / 2 * Real.exp (-(L / 4 * x)) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ ≤ _ := by linarith
    have t2 : 4 * (4 * (x ^ 4 * sweeps R s) * Real.exp (-(θ * x))) ≤ 1 / 2 * y := by
      rw [e4]
      calc _ ≤ 4 * (4 * (x ^ 4 * x) * (Real.exp (-(θ / 2 * x)) * Real.exp (-(θ / 2 * x)))) := by gcongr
        _ = 16 * (x ^ 5 * Real.exp (-(θ / 2 * x))) * Real.exp (-(θ / 2 * x)) := by ring
        _ ≤ 1 / 2 * Real.exp (-(θ / 2 * x)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ ≤ _ := by linarith
    unfold averagedError
    rw [← hL, ← hx]
    linarith
  · have t1 : 2 * x ^ 4 * (Real.exp (healRate δ c₀) * (1 + 2 * x ^ 4 * A) + 1) * Real.exp (-(L * s)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.1 hA).le (Real.exp_pos _).le
    have t2 : 4 * (4 * (x ^ 4 * sweeps R s) * Real.exp (-(θ * x))) ≤ 1 / 2 * y := by
      rw [e4]
      calc _ ≤ 4 * (4 * (x ^ 4 * x) * (Real.exp (-(θ / 2 * x)) * Real.exp (-(θ / 2 * x)))) := by gcongr
        _ = 16 * (x ^ 5 * Real.exp (-(θ / 2 * x))) * Real.exp (-(θ / 2 * x)) := by ring
        _ ≤ 1 / 2 * Real.exp (-(θ / 2 * x)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ ≤ _ := by linarith
    unfold averagedError
    rw [← hL, ← hx]
    linarith

/-- **Two slices half way round are nearly independent in total variation**, for any number of cells. -/
theorem two_slices_of_test {C : WilsonFamily g} {N p : ℕ} {Q : ℕ+} (hQ : (Q : ℕ) ≤ (Transfer.side C N p : ℕ)) {R : ℕ} {δ c₀ B φ₀ M q : ℝ}
    (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B) (hφ : 0 ≤ φ₀) (hM0 : 0 ≤ M) (small : amplify R c₀ * B * φ₀ ≤ δ)
    (hR : 2 * R + 4 ≤ (Q : ℕ)) (gr : CellTest C.haar (C.beta N p) (Transfer.side C N p) Q R δ c₀ B φ₀ M q) {m : ℕ} (hm : 0 < m)
    (hl : (Transfer.side C N p : ℕ) = 2 * m)
    {F : SConfigG (toUGroup g) (Sl (Transfer.side C N p)) × SConfigG (toUGroup g) (Sl (Transfer.side C N p)) → ℝ} (mF : Measurable F)
    (hF : ∀ q, |F q| ≤ 1) :
    |(∫ V, F (slice 0 V, slice ((m : ℕ) : ZMod (Transfer.side C N p).val) V) ∂wilsonLaw g (Transfer.side C N p) (C.beta N p) C.haar) -
      ∫ U, (∫ V, F (slice 0 U, slice ((m : ℕ) : ZMod (Transfer.side C N p).val) V)
        ∂wilsonLaw g (Transfer.side C N p) (C.beta N p) C.haar) ∂wilsonLaw g (Transfer.side C N p) (C.beta N p) C.haar| ≤
      averagedError Q R δ c₀ (M / B) q ((Q : ℕ) / 2) := by
  haveI := C.probability
  haveI := measurableEq_image g
  obtain ⟨r, G, rough, near, hG, hM, hq, h1, h2⟩ := gr
  let S := wholeSector C N p
  have w : S.density = boltzmann (C.beta N p) := density_whole C N p ()
  let l := Transfer.side C N p
  let c : ZMod l.val := ((m : ℕ) : ZMod l.val)
  let H : Configuration g l → Configuration g l → ℂ := fun U V => ((F (slice 0 U, slice c V) : ℝ) : ℂ)
  have j : Joint H := ⟨Complex.measurable_ofReal.comp (mF.comp
    (((measurable_slice 0).comp measurable_fst).prodMk ((measurable_slice c).comp measurable_snd))), fun U V => by
      show ‖((F _ : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real]; exact hF _⟩
  have cell : ∀ (x : SSite (Sl l)) (i : Axis), shareLink l Q (at' l c x, i) timeAxis = (((Q : ℕ) / 2 : ℕ) : ZMod Q.val) := fun x i => by
    show share l Q (at' l c x timeAxis) = _
    rw [show at' l c x timeAxis = c from by simp [at', timeAxis]]
    exact share_half hm hl
  have cell' : ∀ (x : SSite (Sl l)) (i : Axis), shareLink l Q (at' l 0 x, i) timeAxis = 0 := fun x i => by
    show share l Q (at' l 0 x timeAxis) = _
    rw [show at' l 0 x timeAxis = 0 from by simp [at', timeAxis], share_zero]
  have hq' : S.weight.meanR (Gᶜ.indicator fun _ => 1) ≤ q := by
    rw [meanR_whole]
    exact (integral_indicator_one hG.compl).trans_le hq
  have sp : ∀ i : Site Q, Split (shareLink l Q) S.weight.toFun (ball i R) (thick (ball i R)) := fun i => by
    show Split _ S.density _ _
    rw [w]
    exact splitCells (shareCell_close hQ) (C.beta N p) (ball i R)
  have key := joint_rare (w := S.weight) hG (by omega) sp
    (fun i U hU => by
      show 0 < ∫ W, S.density (glue (shareLink l Q) (ball i R) U W) ∂_
      rw [w]
      exact integral_glue_pos (splitCells (shareCell_close hQ) (C.beta N p) (ball i R)) (fun _ => Real.exp_pos _) U)
    rough near hδ hc hc1 hB hφ small hM0 (fun y => (meanR_whole C N p _).trans_le (hM y)) hq'
    (by show ContractsOn _ _ S.density _ _ _ _ _ _ _; rw [w]; exact h1) (by show HealsOn _ _ S.density _ _ _ _ _ _ _; rw [w]; exact h2)
    j (a := 0) (t := (Q : ℕ) / 2) (d := (Q : ℕ) / 2) (by omega) (by omega)
    (fun U U' V h => by
      show ((F (slice 0 U, _) : ℝ) : ℂ) = ((F (slice 0 U', _) : ℝ) : ℂ)
      rw [show slice 0 U = slice 0 U' from funext fun e => congrArg (imageEquiv g) (h _ (mem_timeSlab.2 (by
        rw [cell']; simp [cdist])))])
    (fun U V V' h => by
      show ((F (_, slice c V) : ℝ) : ℂ) = ((F (_, slice c V') : ℝ) : ℂ)
      rw [show slice c V = slice c V' from funext fun e => congrArg (imageEquiv g) (h _ (mem_timeSlab.2 (by
        rw [cell]; simp [cdist])))])
  have m1 : (S.weight.mean fun U => H U U) = ((∫ V, F (slice 0 V, slice c V) ∂wilsonLaw g l (C.beta N p) C.haar : ℝ) : ℂ) :=
    (mean_whole C N p _).trans integral_complex_ofReal
  have m2 : ∀ U, S.weight.mean (H U) = ((∫ V, F (slice 0 U, slice c V) ∂wilsonLaw g l (C.beta N p) C.haar : ℝ) : ℂ) := fun U =>
    (mean_whole C N p _).trans integral_complex_ofReal
  have m3 : (S.weight.mean fun U => S.weight.mean (H U)) = ((∫ U, (∫ V, F (slice 0 U, slice c V)
      ∂wilsonLaw g l (C.beta N p) C.haar) ∂wilsonLaw g l (C.beta N p) C.haar : ℝ) : ℂ) := by
    simp_rw [m2]
    exact (mean_whole C N p _).trans integral_complex_ofReal
  rw [m1, m3, ← Complex.ofReal_sub, Complex.norm_real] at key
  exact key

/-- **One torus.** The thermal excess at the length of the torus is at most `x`, if the error of `Q` cells is at most `x / 4`. -/
theorem excess_of_test {C : WilsonFamily g} {N p : ℕ} (hβ : 0 ≤ C.beta N p) {Q : ℕ+} (hQ : (Q : ℕ) ≤ (Transfer.side C N p : ℕ)) {R : ℕ}
    {δ c₀ B φ₀ M q x : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B) (hφ : 0 ≤ φ₀) (hM0 : 0 ≤ M) (small : amplify R c₀ * B * φ₀ ≤ δ)
    (hR : 2 * R + 4 ≤ (Q : ℕ)) (gr : CellTest C.haar (C.beta N p) (Transfer.side C N p) Q R δ c₀ B φ₀ M q)
    (even : 2 ∣ (Transfer.side C N p : ℕ)) (x0 : 0 ≤ x) (x1 : x ≤ 1) (hx : 4 * averagedError Q R δ c₀ (M / B) q ((Q : ℕ) / 2) ≤ x) :
    partitionFunction g C.haar (C.beta N p) (fun _ => Transfer.side C N p) ≤
      (1 + x) * ‖Tr g (Transfer.side C N p) hβ‖ ^ (Transfer.side C N p : ℕ) := by
  haveI := C.probability; haveI := C.invariantHaar
  obtain ⟨s, hs⟩ := even
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by have := (Transfer.side C N p).pos; omega⟩
  set η := averagedError Q R δ c₀ (M / B) q ((Q : ℕ) / 2) with hη
  have t := partition_le_of_near_product (l := Transfer.side C N p) C.haar hβ hs (η := η) (by linarith) fun F mF hF =>
    two_slices_of_test hQ hδ hc hc1 hB hφ hM0 small hR gr (Nat.succ_pos m) hs mF hF
  have Z0 : 0 ≤ partitionFunction g C.haar (C.beta N p) (fun _ => Transfer.side C N p) :=
    (YangMills.partitionFunction_pos C.haar hβ _).le
  have q : 1 ≤ (1 + x) * (1 - η) ^ 2 := by nlinarith [mul_nonneg x0 (sub_nonneg.2 x1), sq_nonneg η, mul_nonneg x0 (sq_nonneg η)]
  calc partitionFunction g C.haar (C.beta N p) (fun _ => Transfer.side C N p)
      ≤ (1 + x) * (1 - η) ^ 2 * partitionFunction g C.haar (C.beta N p) (fun _ => Transfer.side C N p) := le_mul_of_one_le_left Z0 q
    _ = (1 + x) * ((1 - η) ^ 2 * partitionFunction g C.haar (C.beta N p) (fun _ => Transfer.side C N p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left t (by linarith)

/-! ## The limits -/

/-- **The thermal excess at length `P` is exponentially small**, from the criterion in any unit. The rate is per old unit. -/
theorem physicalPeriodGap_of_freeUnit {C : WilsonFamily g} (even : ∀ p, 2 ∣ (C.period p : ℕ)) (h : FreeUnit C) :
    ∃ m : ℝ, 0 < m ∧ PhysicalPeriodGap C m := by
  obtain ⟨R, δ, c₀, B, φ₀, M, θ, a, hδ, hc, hc1, hB, hφ, hM, hθ, ha, small, h⟩ := h
  have r0 := averagedRate_pos R hδ hc1 hθ
  set r := averagedRate R δ c₀ θ with hr
  refine ⟨r * a, by positivity, ?_⟩
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.1 (averagedError_half R (M / B) hδ hc1 hθ)
  have hper : Tendsto (fun p => a * ((C.period p : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop).const_mul_atTop ha
  filter_upwards [h, hper.eventually_ge_atTop ((max Q₀ (2 * R + 4) : ℕ) : ℝ)] with p hp big
  refine hp.mono fun N ⟨Q, q1, q2, t⟩ hβ => ?_
  have b1 : max Q₀ (2 * R + 4) ≤ (Q : ℕ) := by exact_mod_cast big.trans q1
  have l2 : 2 ∣ (Transfer.side C N p : ℕ) := by
    show 2 ∣ ((C.period p * C.denominator N : ℕ+) : ℕ)
    rw [PNat.mul_coe]; exact (even p).mul_right _
  have main := excess_of_test hβ q2 hδ hc hc1 hB hφ hM small ((le_max_right _ _).trans b1) t l2 (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (hQ₀ _ ((le_max_left _ _).trans b1))
  have n0 : ((C.denominator N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (C.denominator N).ne_zero
  have rx : Real.exp (-(r * a * C.mesh N)) ^ ((C.period p * C.denominator N : ℕ+) : ℕ) = Real.exp (-(r * (a * (C.period p : ℕ)))) := by
    rw [← Real.exp_nat_mul, PNat.mul_coe]
    congr 1
    rw [show C.mesh N = ((C.denominator N : ℕ) : ℝ)⁻¹ from rfl]
    push_cast; field_simp
  rw [rx]
  refine main.trans (mul_le_mul_of_nonneg_right (add_le_add_right (Real.exp_le_exp.2 (neg_le_neg ?_)) _) (by positivity))
  exact mul_le_mul_of_nonneg_left q1 r0.le

/-- **`LocalDecay` from the criterion in any unit.** The criterion is **open**. -/
theorem localDecay_of_freeUnit {C : WilsonFamily g} (real : Upstream.Realizes C) (h : FreeUnit C) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨m, hm, gap⟩ := physicalPeriodGap_of_freeUnit (even_period real) h
  exact ⟨m, hm, localDecay_of_periodGap real hm gap⟩

/-- **SU(2)**, from the published existence theorem (not verified here) and the **open** criterion in any unit. -/
theorem su2_massGapStrong_of_freeUnit (published : UpstreamFullExistence)
    (openBox : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C → FreeUnit C) :
    YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C hC => localDecay_of_freeUnit hC.upstream (openBox B C hC)

end YangMills.Ultra

#print axioms YangMills.Ultra.freeUnit_of_anyUnit
#print axioms YangMills.Ultra.localDecay_of_freeUnit
#print axioms YangMills.Ultra.su2_massGapStrong_of_freeUnit
