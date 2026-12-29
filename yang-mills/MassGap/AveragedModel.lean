import MassGap.AveragedCore
import MassGap.UltraJoint

/-! # A bound on the mean roughness cannot replace healing

**The mass gap is not proved.** The model `twoPhase` lives on the torus of cells, with values `false` and `true`. All cells agree. The
probability of the phase `true` is `ε`. The constraint is local, so the heat baths are local. But no block that leaves a cell outside can
change the phase.

* `mean_bound_not_enough`: take as roughness the indicator of `true` at the cell. Then `GradedContracts` holds at **every** boundary
  condition with `δ = 1` and `φ₀ = 1`, and the mean roughness is `ε`, as small as one likes. Only `Heals` fails. Two slices at any distance
  keep the correlation `ε (1 - ε)`.
* `rare_set_is_charged`: with `G` the complement of the phase `true` and no roughness, boxes contract and heal on `G`, and `Gᶜ` has
  probability `ε`. So the error in `joint_rare` must be at least of the order of that probability. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset

/-- A fair coin. -/
def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

theorem coin_real (b : Bool) : coin.real {b} = 1 / 2 := by
  unfold coin
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp

variable {P : ℕ+} {ε : ℝ}

/-- The density: `1 - ε` if all cells are `false`, `ε` if all are `true`, zero otherwise. -/
def phase (P : ℕ+) (ε : ℝ) (U : Site P → Bool) : ℝ :=
  if U = fun _ => false then 1 - ε else if U = fun _ => true then ε else 0

theorem phase_ff : phase P ε (fun _ => false) = 1 - ε := if_pos rfl

theorem tt_ne_ff : (fun _ : Site P => true) ≠ fun _ => false := fun h => by simpa using congrFun h 0

theorem phase_tt : phase P ε (fun _ => true) = ε := by unfold phase; rw [if_neg tt_ne_ff, if_pos rfl]

theorem phase_cases {U : Site P → Bool} (h : phase P ε U ≠ 0) : U = (fun _ => false) ∨ U = fun _ => true := by
  unfold phase at h
  split_ifs at h with h1 h2
  exacts [.inl h1, .inr h2, absurd rfl h]

theorem integral_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (F : (Site P → Bool) → E)
    (h : ∀ U, phase P ε U = 0 → F U = 0) : ∫ U, F U ∂(Measure.pi fun _ : Site P => coin) =
      ((1 / 2 : ℝ) ^ Fintype.card (Site P)) • (F (fun _ => false) + F fun _ => true) := by
  classical
  have a : ∀ U : Site P → Bool, (Measure.pi fun _ : Site P => coin).real {U} = (1 / 2 : ℝ) ^ Fintype.card (Site P) := fun U => by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    simp_rw [← measureReal_def, coin_real]
    rw [prod_const, card_univ]
  rw [integral_fintype .of_finite]
  simp_rw [a]
  rw [← smul_sum, ← sum_subset (subset_univ {fun _ => false, fun _ => true}) fun U _ hU => h U ?_, sum_pair tt_ne_ff.symm]
  by_contra h0
  rcases phase_cases h0 with h1 | h1 <;> simp [h1] at hU

theorem half_pow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ Fintype.card (Site P) := by positivity

/-- The model. -/
def twoPhase (P : ℕ+) (h0 : 0 < ε) (h1 : ε < 1) : Weight (Site P) coin where
  toFun := phase P ε
  meas := measurable_of_finite _
  nonneg U := by unfold phase; split_ifs <;> linarith
  bdd := ⟨1, fun U => by unfold phase; split_ifs <;> linarith⟩
  pos := by
    rw [integral_phase (ε := ε) _ fun _ h => h, phase_ff, phase_tt, sub_add_cancel, smul_eq_mul, mul_one]
    exact half_pow_pos

theorem twoPhase_mean (h0 : 0 < ε) (h1 : ε < 1) (F : (Site P → Bool) → ℂ) :
    (twoPhase P h0 h1).mean F = (1 - ε) * F (fun _ => false) + ε * F fun _ => true := by
  have hc := (half_pow_pos (P := P)).ne'
  have hc' : ((((1 / 2 : ℝ) ^ Fintype.card (Site P) : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hc
  unfold Weight.mean
  show (∫ U, F U * (phase P ε U : ℂ) ∂_) / ((∫ U, phase P ε U ∂_ : ℝ) : ℂ) = _
  rw [integral_phase (ε := ε) _ fun U h => by rw [h]; simp, integral_phase (ε := ε) _ fun _ h => h, phase_ff, phase_tt,
    sub_add_cancel, smul_eq_mul, mul_one, Complex.real_smul, mul_div_cancel_left₀ _ hc']
  push_cast; ring

/-! ## Blocks cannot change the phase -/

/-- A cell next to the block of radius `R` around `i`, but not in it. -/
def beside (R : ℕ) (i : Site P) : Site P := i + Pi.single timeAxis ((R + 1 : ℕ) : ZMod P.val)

theorem cdist_add (x : ZMod P.val) {n : ℕ} (hn : 2 * n ≤ (P : ℕ)) : cdist (x + (n : ZMod P.val)) x = n := by
  unfold cdist
  rw [add_sub_cancel_left, ZMod.valMinAbs_natCast_of_le_half (by show n ≤ (P : ℕ) / 2; omega), Int.natAbs_natCast]

variable {R : ℕ} (hP : 2 * R + 2 ≤ (P : ℕ))
include hP

theorem beside_notMem (i : Site P) : beside R i ∉ ball i R := fun h => by
  have := mem_ball.1 h timeAxis
  have e : beside R i timeAxis = i timeAxis + ((R + 1 : ℕ) : ZMod P.val) := by simp [beside]
  rw [e, cdist_add _ (by omega)] at this
  omega

theorem beside_mem (i : Site P) : beside R i ∈ thick (ball i R) := by
  refine mem_thick.2 ⟨(i + Pi.single timeAxis ((R : ℕ) : ZMod P.val) : Site P), mem_ball.2 fun a => ?_, mem_ball.2 fun a => ?_⟩
  · by_cases h : a = timeAxis
    · subst h
      rw [show (i + Pi.single timeAxis ((R : ℕ) : ZMod P.val) : Site P) timeAxis = i timeAxis + ((R : ℕ) : ZMod P.val) by simp,
        cdist_add _ (by omega)]
    · simp [h, cdist]
  · by_cases h : a = timeAxis
    · subst h
      rw [show beside R i timeAxis = (i + Pi.single timeAxis ((R : ℕ) : ZMod P.val) : Site P) timeAxis + ((1 : ℕ) : ZMod P.val) by
        simp [beside, add_assoc], cdist_add _ (by omega)]
    · simp [beside, h, cdist]

theorem frozen {i : Site P} {U W : Site P → Bool} (hU : phase P ε U ≠ 0) (h : phase P ε (glue id (ball i R) U W) ≠ 0) :
    glue id (ball i R) U W = U := by
  have e : glue id (ball i R) U W (beside R i) = U (beside R i) := if_neg (beside_notMem hP i)
  rcases phase_cases hU with h1 | h1 <;> rcases phase_cases h with h2 | h2 <;> rw [h2] at e ⊢ <;> rw [h1] at e ⊢ <;> simp at e

theorem heat_frozen {i : Site P} {U : Site P → Bool} (hU : phase P ε U ≠ 0) (f : (Site P → Bool) → ℂ) :
    heat coin id (phase P ε) (ball i R) f U = f U := by
  unfold heat
  split_ifs with h
  · rfl
  · have e : ∀ W, f (glue id (ball i R) U W) * (phase P ε (glue id (ball i R) U W) : ℂ) =
        f U * (phase P ε (glue id (ball i R) U W) : ℂ) := fun W => by
      by_cases h' : phase P ε (glue id (ball i R) U W) = 0
      · rw [h']; simp
      · rw [frozen hP hU h']
    simp_rw [e]
    rw [integral_const_mul, integral_complex_ofReal, mul_div_assoc, div_self (by exact_mod_cast h), mul_one]

theorem coupling_frozen {i : Site P} {U V : Site P → Bool} (hU : 0 < phase P ε U) (hV : 0 < phase P ε V) :
    Coupling coin id (phase P ε) (ball i R) U V (Measure.dirac (U, V)) where
  prob := inferInstance
  left f _ := by rw [integral_dirac, heat_frozen hP hU.ne']
  right f _ := by rw [integral_dirac, heat_frozen hP hV.ne']
  left_out := by rw [ae_dirac_eq]; exact fun _ _ => rfl
  right_out := by rw [ae_dirac_eq]; exact fun _ _ => rfl
  left_pos := by rw [ae_dirac_eq]; exact hU
  right_pos := by rw [ae_dirac_eq]; exact hV

/-- The constraint is local. -/
def phaseSplit (h0 : 0 < ε) (h1 : ε < 1) (i : Site P) : Split id (phase P ε) (ball i R) (thick (ball i R)) := by
  classical
  let o := beside R i
  refine
  { inner := fun U => if ∀ e ∈ thick (ball i R), U e = U o then 1 else 0
    outer := fun U => if ∀ e, e ∉ ball i R → U e = U o then (if U o then ε else 1 - ε) else 0
    inner_meas := measurable_of_finite _
    outer_meas := measurable_of_finite _
    inner_nonneg := fun U => by split_ifs <;> norm_num
    outer_nonneg := fun U => by split_ifs <;> linarith
    inner_bdd := ⟨1, fun U => by split_ifs <;> norm_num⟩
    outer_bdd := ⟨1, fun U => by split_ifs <;> linarith⟩
    eq := fun U => ?_
    inner_local := fun U V h => ?_
    outer_local := fun U V h => ?_ }
  · by_cases a : ∀ e, U e = U o
    · have b : U = fun _ => U o := funext a
      rw [if_pos fun e _ => a e, if_pos fun e _ => a e, one_mul]
      cases hb : U o with
      | false => rw [b, hb, phase_ff]; simp
      | true => rw [b, hb, phase_tt]; simp
    · have z : phase P ε U = 0 := by
        by_contra h
        rcases phase_cases h with h | h <;> exact a fun e => by rw [h]
      rw [z]
      push Not at a
      obtain ⟨e, he⟩ := a
      by_cases hb : e ∈ ball i R
      · rw [if_neg fun h => he (h e (subset_thick _ hb)), zero_mul]
      · rw [if_neg (c := ∀ e, e ∉ ball i R → U e = U o) fun h => he (h e hb), mul_zero]
  · have ho := h o (beside_mem hP i)
    have : (∀ e ∈ thick (ball i R), U e = U o) ↔ ∀ e ∈ thick (ball i R), V e = V o :=
      forall₂_congr fun e he => by rw [h e he, ho]
    simp only [this]
  · have ho := h o (beside_notMem hP i)
    have : (∀ e, e ∉ ball i R → U e = V o) ↔ ∀ e, e ∉ ball i R → V e = V o :=
      forall₂_congr fun e he => by rw [h e he]
    simp only [ho, this]

omit hP in
theorem phase_boxes {i : Site P} {U : Site P → Bool} (h0 : 0 < ε) (h1 : ε < 1) (hU : 0 < phase P ε U) :
    0 < ∫ W, phase P ε (glue id (ball i R) U W) ∂(Measure.pi fun _ : Site P => coin) := by
  have nn : ∀ W, 0 ≤ phase P ε W := (twoPhase P h0 h1).nonneg
  rw [integral_pos_iff_support_of_nonneg (fun W => nn _) .of_finite]
  refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.2 (show U ∈ _ from ?_)))
  · rw [Measure.pi_singleton]
    refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun e _ h => ?_)
    have := coin_real (U e)
    rw [measureReal_def, h] at this
    norm_num at this
  · rw [Function.mem_support, show glue id (ball i R) U U = U from funext fun e => by simp [glue]]
    exact hU.ne'

omit hP in
/-- Two slices at any distance see the same phase. -/
theorem phase_joint (h0 : 0 < ε) (h1 : ε < 1) (t : ℕ) : ∃ H : (Site P → Bool) → (Site P → Bool) → ℂ, Joint H ∧
    (∀ U U' V : Site P → Bool, (∀ e, id e ∈ timeSlab P 0 0 → U e = U' e) → H U V = H U' V) ∧
    (∀ U V V' : Site P → Bool, (∀ e, id e ∈ timeSlab P t 0 → V e = V' e) → H U V = H U V') ∧
    ((twoPhase P h0 h1).mean fun U => H U U) - ((twoPhase P h0 h1).mean fun U => (twoPhase P h0 h1).mean (H U)) = ε * (1 - ε) := by
  refine ⟨fun U V => if U 0 ∧ V (timeCell P t) then 1 else 0, ⟨measurable_of_finite _, fun U V => by split_ifs <;> simp⟩,
    fun U U' V h => ?_, fun U V V' h => ?_, ?_⟩
  · dsimp only; rw [h 0 (mem_timeSlab.2 (by simp [cdist]))]
  · dsimp only; rw [h (timeCell P t) (mem_timeSlab.2 (by simp [timeCell, cdist]))]
  · simp only [twoPhase_mean]; simp; ring

/-- **Healing cannot be replaced by a bound on the mean roughness.** All other hypotheses of `joint_mixing` hold, at every boundary
condition, with `δ = φ₀ = 1`, and every cell has mean roughness `ε`. But the slices at times `0` and `t` stay correlated. -/
theorem mean_bound_not_enough (h0 : 0 < ε) (h1 : ε < 1) : ∃ (w : Weight (Site P) coin) (h : Site P → (Site P → Bool) → ℝ),
    Nonempty (∀ i : Site P, Split id w.toFun (ball i R) (thick (ball i R))) ∧
    (∀ (i : Site P) U, 0 < w.toFun U → 0 < ∫ W, w.toFun (glue id (ball i R) U W) ∂(Measure.pi fun _ : Site P => coin)) ∧
    (∀ y, Rough (h y)) ∧ ReadsNear id h ∧
    GradedContracts coin id w.toFun (fun i : Site P => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h 1 1 ∧
    (∀ y, w.meanR (h y) = ε) ∧
    ∀ t : ℕ, ∃ H : (Site P → Bool) → (Site P → Bool) → ℂ, Joint H ∧
      (∀ U U' V : Site P → Bool, (∀ e, id e ∈ timeSlab P 0 0 → U e = U' e) → H U V = H U' V) ∧
      (∀ U V V' : Site P → Bool, (∀ e, id e ∈ timeSlab P t 0 → V e = V' e) → H U V = H U V') ∧
      (w.mean fun U => H U U) - (w.mean fun U => w.mean (H U)) = ε * (1 - ε) := by
  classical
  refine ⟨twoPhase P h0 h1, fun y U => if U y then 1 else 0, ⟨phaseSplit hP h0 h1⟩, fun i U => phase_boxes h0 h1,
    fun y => ⟨measurable_of_finite _, fun U => by dsimp only; split_ifs <;> norm_num, 1, fun U => by dsimp only; split_ifs <;> norm_num⟩,
    fun y U V h => ?_, ⟨fun _ _ _ => 0, fun _ j z => if j = z then 1 else 0, fun _ _ _ => le_rfl,
      fun _ j z => by dsimp only; split_ifs <;> norm_num, fun i U V hU hV _ => ⟨_, coupling_frozen hP hU hV, fun z hz => ?_⟩,
      fun z => by simp, fun z => ?_⟩, fun y => ?_, phase_joint h0 h1⟩
  · dsimp only; rw [h y (mem_ball.2 fun a => by simp [cdist])]
  · have hz' : z ∈ ball i (R + 2) := ball_mono (by omega) hz
    rw [integral_dirac]
    simp only [zero_mul, sum_const_zero, zero_add, ite_mul, one_mul]
    rw [sum_ite_eq' _ z, if_pos hz']
    by_cases h : U z = V z
    · rw [dis_eq_zero fun e he => by rw [show e = z from he]; exact h]
      split_ifs <;> norm_num
    · refine dis_le_one.trans ?_
      cases hu : U z <;> cases hv : V z <;> simp_all
  · rw [one_mul, card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun i hi => ?_
    rw [sum_ite_eq' _ z]
    split_ifs <;> norm_num
  · unfold Weight.meanR; rw [twoPhase_mean]; simp

/-- **The exceptional set must be paid for.** Boxes contract and heal for boundary conditions in `G`, without any roughness, and `Gᶜ` has
probability `ε`. The slices keep the correlation `ε (1 - ε)`. -/
theorem rare_set_is_charged (h0 : 0 < ε) (h1 : ε < 1) : ∃ (w : Weight (Site P) coin) (G : Set (Site P → Bool)),
    Nonempty (∀ i : Site P, Split id w.toFun (ball i R) (thick (ball i R))) ∧
    (∀ (i : Site P) U, 0 < w.toFun U → 0 < ∫ W, w.toFun (glue id (ball i R) U W) ∂(Measure.pi fun _ : Site P => coin)) ∧
    MeasurableSet G ∧ w.meanR (Gᶜ.indicator fun _ => 1) = ε ∧
    ContractsOn coin id w.toFun G (fun i : Site P => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2))
      (fun _ _ => 0) 1 0 ∧
    HealsOn coin id w.toFun G (fun i : Site P => ball i R) (touching R) (Reaches R) (fun _ _ => 0) 1 0 ∧
    ∀ t : ℕ, ∃ H : (Site P → Bool) → (Site P → Bool) → ℂ, Joint H ∧
      (∀ U U' V : Site P → Bool, (∀ e, id e ∈ timeSlab P 0 0 → U e = U' e) → H U V = H U' V) ∧
      (∀ U V V' : Site P → Bool, (∀ e, id e ∈ timeSlab P t 0 → V e = V' e) → H U V = H U V') ∧
      (w.mean fun U => H U U) - (w.mean fun U => w.mean (H U)) = ε * (1 - ε) := by
  classical
  refine ⟨twoPhase P h0 h1, {fun _ => true}ᶜ, ⟨phaseSplit hP h0 h1⟩, fun i U => phase_boxes h0 h1, (Set.toFinite _).measurableSet, ?_,
    ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun i U V gU gV hU hV hd => ?_, fun z => by simp,
      fun z => by simp⟩,
    ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ h => absurd rfl h, fun _ => by simp, fun y U _ hU => ?_⟩, phase_joint h0 h1⟩
  · unfold Weight.meanR; rw [twoPhase_mean, compl_compl]; simp [tt_ne_ff.symm]
  · have e : ∀ {W : Site P → Bool}, W ∈ ({fun _ => true}ᶜ : Set (Site P → Bool)) → 0 < phase P ε W → W = fun _ => false :=
      fun hW h => (phase_cases h.ne').resolve_right hW
    obtain ⟨d, -, -, h⟩ := hd
    exact absurd (by rw [e gU hU, e gV hV]) h
  · have e : ∀ i, heatR coin id (twoPhase P h0 h1).toFun (ball i R) (fun _ => 0) U = 0 := fun i => by unfold heatR heat; simp
    simp [e]

end YangMills.LocalBox

#print axioms YangMills.LocalBox.mean_bound_not_enough
#print axioms YangMills.LocalBox.rare_set_is_charged
