import MassGap.GradedFlux

/-! # Referee's report on the graded criterion in several flux sectors

**Warning.** `RuleGradedCore C κ` is **false** for every double cover (`AveragedSector.lean`, `not_ruleGradedCore`). So `exists_localDecay_of_rule` is
vacuous.

**The mass gap is not proved.** Everything here is about the hypotheses.

* `sectors_graded_of_rule`: in a box that does not wind, the conditional law of a class is that of the rule alone. So the graded
  criterion for the one density `rule * Boltzmann` gives it in every class, with the same roughness and the same constants;
* `sref`, `sref_small`, `sref_agree`, `sref_flux`: smooth references. Every plaquette of the cover is within `π / D ^ 2` of a sign,
  and they are `1` in the group within a quarter period of the origin;
* `gradedCore_of_rule`: hence `Calm` follows from a bound for the roughness on flat configurations, and `GradedCore` from a
  statement without sectors (`RuleGradedCore`);
* `not_coreRare_of_empty`: no sectors, or an empty core, contradicts `CoreRare`;
* `no_doubleCover_of_comm`: the flux theorem does not apply to `U(1)`;
* `slabGrowth_of_coreSlow`: for one sector the cube clause implies the slab clause.

`RefereeGraded.md` has the arguments on paper. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxReach.RefereeGraded
open MeasureTheory Filter Finset Function
open YangMills.Transfer YangMills.LocalBox YangMills.FluxReach
open scoped Topology Quaternion

variable {g : GaugeGroup}

/-! ## One statement for all sectors -/

section Rule
variable {C : WilsonFamily g} {N p : ℕ} (R : CellRule g (C.period p) (C.denominator N))

/-- The Boltzmann weight on the allowed configurations, all classes together. -/
def ruleDensity (U : Configuration g (side C N p)) : ℝ :=
  R.good.indicator (fun _ => (1 : ℝ)) U * boltzmann (C.beta N p) U

/-- The graded criterion for the rule, without classes. -/
def RuleGraded (r : ℕ) (δ c₀ B φ₀ : ℝ) (h : Site (C.period p) → Configuration g (side C N p) → ℝ) : Prop :=
  (∀ y, Rough (h y)) ∧ ReadsNear (linkCell (C.period p) (C.denominator N)) h ∧
    GradedContracts C.haar (linkCell (C.period p) (C.denominator N)) (ruleDensity R)
      (fun i : Site (C.period p) => ball i r) (fun i => thick (ball i r)) (fun i => ball i (r + 2)) h δ φ₀ ∧
    Heals C.haar (linkCell (C.period p) (C.denominator N)) (ruleDensity R) (fun i : Site (C.period p) => ball i r)
      (touching r) (Reaches r) h B c₀

variable {R} {G : Set (Configuration g (side C N p))} (j : (R.sectors G).J) {i : Site (C.period p)} {r : ℕ}

/-- A change inside a box that does not wind cannot leave the class without breaking the rule. -/
theorem density_eq_rule (hr : 2 * r + 4 ≤ (C.period p : ℕ)) {U V : Configuration g (side C N p)}
    (hU : 0 < ((R.sectors G).sector j).density U)
    (h : ∀ e, linkCell (C.period p) (C.denominator N) e ∉ ball i r → U e = V e) :
    ((R.sectors G).sector j).density V = ruleDensity R V := by
  classical
  have hc := (density_pos_iff R G j U).1 hU
  have key : V ∈ R.cls j.1 ↔ V ∈ R.good := ⟨fun h => h.1, fun hV =>
    ⟨hV, (Quot.sound ⟨hc.1, hV, i, r, hr, h⟩ : Quot.mk R.Step U = _).symm.trans hc.2⟩⟩
  show (R.cls j.1).indicator (fun _ => (1 : ℝ)) V * _ = R.good.indicator (fun _ => (1 : ℝ)) V * _
  simp only [Set.indicator, key]

theorem rule_pos {U : Configuration g (side C N p)} (hU : 0 < ((R.sectors G).sector j).density U) : 0 < ruleDensity R U := by
  classical
  have hc := (density_pos_iff R G j U).1 hU
  show 0 < R.good.indicator (fun _ => (1 : ℝ)) U * Real.exp _
  simp [hc.1, Real.exp_pos]

/-- **The conditional law in a box is the same in all classes.** -/
theorem heat_eq_rule (hr : 2 * r + 4 ≤ (C.period p : ℕ)) {U : Configuration g (side C N p)}
    (hU : 0 < ((R.sectors G).sector j).density U) (f : Configuration g (side C N p) → ℂ) :
    heat C.haar (linkCell (C.period p) (C.denominator N)) ((R.sectors G).sector j).density (ball i r) f U =
      heat C.haar (linkCell (C.period p) (C.denominator N)) (ruleDensity R) (ball i r) f U := by
  have e : ∀ V, ((R.sectors G).sector j).density (glue (linkCell (C.period p) (C.denominator N)) (ball i r) U V) =
      ruleDensity R (glue (linkCell (C.period p) (C.denominator N)) (ball i r) U V) := fun V =>
    density_eq_rule (i := i) j hr hU fun e he => by simp [glue, he]
  unfold heat
  simp only [e]

/-- **The graded criterion for the rule gives it in every class**, with the same roughness and the same constants. -/
theorem sectors_graded_of_rule (hr : 2 * r + 4 ≤ (C.period p : ℕ)) {δ c₀ B φ₀ : ℝ}
    {h : Site (C.period p) → Configuration g (side C N p) → ℝ} (gr : RuleGraded R r δ c₀ B φ₀ h) :
    ((R.sectors G).sector j).Graded r δ c₀ B φ₀ h := by
  obtain ⟨rough, near, ⟨k, φ, k0, φ0, h1, h2, h3⟩, ⟨c, c0, cr, c1, h4⟩⟩ := gr
  refine ⟨rough, near, ⟨k, φ, k0, φ0, fun i U V hU hV hd => ?_, h2, h3⟩, ⟨c, c0, cr, c1, fun y U hU => ?_⟩⟩
  · obtain ⟨γ, cp, hγ⟩ := h1 i U V (rule_pos j hU) (rule_pos j hV) hd
    refine ⟨γ, ⟨cp.prob, fun f hf => ?_, fun f hf => ?_, cp.left_out, cp.right_out, ?_, ?_⟩, hγ⟩
    · rw [heat_eq_rule j hr hU]; exact cp.left f hf
    · rw [heat_eq_rule j hr hV]; exact cp.right f hf
    · filter_upwards [cp.left_out, cp.left_pos] with q h5 h6
      rw [density_eq_rule j hr hU fun e he => (h5 e he).symm]; exact h6
    · filter_upwards [cp.right_out, cp.right_pos] with q h5 h6
      rw [density_eq_rule j hr hV fun e he => (h5 e he).symm]; exact h6
  · refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (h4 y U (rule_pos j hU))
    unfold heatR
    rw [heat_eq_rule j hr hU]

end Rule

/-! ## Smooth references -/

section Smooth
variable (P D : ℕ+)

/-- The increment of the ramp, without the jump at the end of the period. -/
def bump (y : ZMod (P * D : ℕ+).val) : ℝ := if y.val + 1 = (P * D : ℕ+).val then 0 else ramp P D (y + 1) - ramp P D y

/-- The angle of one unit of flux in the plane `p`: spread over a cell, and a compensation on the last layer, which is `0` or
`-π` outside one cell. -/
def fang (p : Directions) (x : Site (P * D)) (c : Axis) : ℝ :=
  if c = p.val.1 then bump P D (x p.val.1) * ramp P D (x p.val.2)
  else if c = p.val.2 then (if (x p.val.2).val + 1 = (P * D : ℕ+).val then -ramp P D (x p.val.1) else 0) else 0

/-- The smooth reference of flux `φ`, in `SU(2)`. -/
def sref (φ : Directions → ZMod 2) (e : Site (P * D) × Axis) : SU :=
  rot (∑ p : Directions, if φ p ≠ 0 then Real.pi * fang P D p e.1 e.2 else 0)

/-- The curl of `fang`. -/
def fcurl (p : Directions) (x : Site (P * D)) : ℝ :=
  if (x p.val.1).val + 1 = (P * D : ℕ+).val ∧ (x p.val.2).val + 1 = (P * D : ℕ+).val then 1
  else -(bump P D (x p.val.1) * bump P D (x p.val.2))

variable {P D}

theorem fang_off {p : Directions} {c : Axis} (h1 : c ≠ p.val.1) (h2 : c ≠ p.val.2) (x : Site (P * D)) : fang P D p x c = 0 := by
  rw [fang, if_neg h1, if_neg h2]

theorem fang_step {p : Directions} {c : Axis} (h1 : c ≠ p.val.1) (h2 : c ≠ p.val.2) (x : Site (P * D)) (b : Axis) :
    fang P D p (x + Pi.single c 1) b = fang P D p x b := by
  unfold fang; rw [step_ne x h1.symm, step_ne x h2.symm]

theorem ramp_wrap (hP : 4 ≤ (P : ℕ)) {y : ZMod (P * D : ℕ+).val} (h : y.val + 1 = (P * D : ℕ+).val) :
    ramp P D (y + 1) - ramp P D y = -1 := by
  rcases ramp_step hP y with ⟨-, h1⟩ | ⟨h1, -⟩
  · linarith
  · exact absurd h h1

theorem fang_curl (hP : 4 ≤ (P : ℕ)) (p q : Directions) (x : Site (P * D)) :
    fang P D p x q.val.1 + fang P D p (x + Pi.single q.val.1 1) q.val.2 - fang P D p (x + Pi.single q.val.2 1) q.val.1 -
      fang P D p x q.val.2 = if p = q then fcurl P D p x else 0 := by
  have hq := q.2
  have hp := p.2
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl]
    have n1 : p.val.2 ≠ p.val.1 := hp.ne'
    unfold fang
    simp only [if_true, if_neg n1, step_same, step_ne x n1, step_ne x hp.ne]
    unfold fcurl
    by_cases hb : (x p.val.2).val + 1 = (P * D : ℕ+).val
    · have rb := ramp_wrap hP hb
      have e : ramp P D (x p.val.2 + 1) = ramp P D (x p.val.2) - 1 := by linarith
      by_cases ha : (x p.val.1).val + 1 = (P * D : ℕ+).val
      · have ra := ramp_wrap hP ha
        rw [if_pos hb, if_pos hb, if_pos ⟨ha, hb⟩, bump, if_pos ha]
        linarith
      · rw [if_pos hb, if_pos hb, if_neg fun h => ha h.1, e, bump, if_neg ha, bump, if_pos hb]
        ring
    · rw [if_neg hb, if_neg hb, if_neg fun h => hb h.2, show bump P D (x p.val.2) = _ from if_neg hb]
      ring
  · rw [if_neg hpq]
    by_cases h1 : q.val.1 ≠ p.val.1 ∧ q.val.1 ≠ p.val.2
    · rw [fang_off h1.1 h1.2, fang_off h1.1 h1.2, fang_step h1.1 h1.2]; ring
    · have h2 : q.val.2 ≠ p.val.1 ∧ q.val.2 ≠ p.val.2 := by
        rw [not_and_or, not_ne_iff, not_ne_iff] at h1
        rcases h1 with h1 | h1
        · exact ⟨fun h => absurd hq (by rw [h1, h]; exact lt_irrefl _), fun h => hpq (Subtype.ext (Prod.ext h1.symm h.symm))⟩
        · have h3 : p.val.1 < q.val.2 := hp.trans (h1 ▸ hq)
          exact ⟨h3.ne', fun h => absurd hq (by rw [h1, h]; exact lt_irrefl _)⟩
      rw [fang_off h2.1 h2.2, fang_off h2.1 h2.2, fang_step h2.1 h2.2]; ring

theorem plaq_sref (hP : 4 ≤ (P : ℕ)) (φ : Directions → ZMod 2) (x : Site (P * D)) (q : Directions) :
    coverPlaq (sref P D φ) (x, q) = rot (if φ q ≠ 0 then Real.pi * fcurl P D q x else 0) := by
  simp only [coverPlaq, sref]
  rw [← rot_neg, ← rot_neg, ← rot_add, ← rot_add, ← rot_add]
  congr 1
  have e : ∑ p : Directions, (if φ p ≠ 0 then Real.pi * (if p = q then fcurl P D p x else 0) else 0) =
      if φ q ≠ 0 then Real.pi * fcurl P D q x else 0 := by
    rw [sum_eq_single q]
    · simp
    · intro p _ hp; simp [hp]
    · exact fun h => absurd (mem_univ _) h
  rw [← e, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← fang_curl hP p q x]
  split_ifs <;> ring

theorem abs_bump_le (hP : 4 ≤ (P : ℕ)) (y : ZMod (P * D : ℕ+).val) : |bump P D y| ≤ 1 / D := by
  unfold bump
  split_ifs with h
  · rw [abs_zero]; positivity
  · rcases ramp_step hP y with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd h1 h
    · rw [abs_sub_comm]; exact h1

/-- The sign of a plaquette. -/
def ssign (φ : Directions → ZMod 2) (x : Site (P * D)) (p : Directions) : ZMod 2 :=
  if (x p.val.1).val + 1 = (P * D : ℕ+).val ∧ (x p.val.2).val + 1 = (P * D : ℕ+).val then φ p else 0

/-- **The references are smooth**: up to a sign the plaquettes are within `π / D ^ 2` of `1`, a field strength at most `π`. -/
theorem sref_small (hP : 4 ≤ (P : ℕ)) (φ : Directions → ZMod 2) (x : Site (P * D)) (p : Directions) :
    dist (quat (coverPlaq (sref P D φ) (x, p))) (quat (sg (ssign φ x p))) ≤ Real.pi / ((D : ℕ) : ℝ) ^ 2 := by
  have h0 : 0 ≤ Real.pi / ((D : ℕ) : ℝ) ^ 2 := by positivity
  rw [plaq_sref hP, ssign, fcurl]
  by_cases h2 : φ p = 0
  · rw [if_neg fun h => h h2, h2, ite_self, rot_zero, quat_one, quat_sg, if_pos rfl, dist_self]; exact h0
  · rw [if_pos h2]
    by_cases h : (x p.val.1).val + 1 = (P * D : ℕ+).val ∧ (x p.val.2).val + 1 = (P * D : ℕ+).val
    · rw [if_pos h, if_pos h, mul_one]
      have := rot_pi (φ p); rw [if_neg h2] at this
      rw [this, dist_self]; exact h0
    · rw [if_neg h, if_neg h, quat_sg, if_pos rfl]
      refine (dist_rot _).trans ?_
      rw [abs_mul, abs_of_pos Real.pi_pos, abs_neg, abs_mul, div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      calc _ ≤ 1 / ((D : ℕ) : ℝ) * (1 / ((D : ℕ) : ℝ)) :=
            mul_le_mul (abs_bump_le hP _) (abs_bump_le hP _) (abs_nonneg _) (by positivity)
        _ = _ := by rw [div_mul_div_comm, one_mul, sq]

theorem small_lt (hD : 4 ≤ (D : ℕ)) : Real.pi / ((D : ℕ) : ℝ) ^ 2 < 1 := by
  have h4 : (4 : ℝ) ≤ ((D : ℕ) : ℝ) := by exact_mod_cast hD
  rw [div_lt_one (by positivity)]; nlinarith [Real.pi_lt_d2]

theorem sref_period (hP : 4 ≤ (P : ℕ)) (hD : 4 ≤ (D : ℕ)) (φ : Directions → ZMod 2) (p : Directions) :
    Cochain.period (n := (P * D : ℕ+).val) (sgn (sref P D φ)) {p.val.1, p.val.2} = φ p := by
  have hl := (P * D : ℕ+).pos
  have hv : (((P * D : ℕ+).val - 1 : ℕ) : ZMod (P * D : ℕ+).val).val = (P * D : ℕ+).val - 1 :=
    ZMod.val_natCast_of_lt (by change 0 < (P * D : ℕ+).val at hl; omega)
  change 0 < (P * D : ℕ+).val at hl
  let x0 : Site (P * D) := fun c => if c = p.val.1 ∨ c = p.val.2 then (((P * D : ℕ+).val - 1 : ℕ) : ZMod (P * D : ℕ+).val) else 0
  have x1 : x0 p.val.1 = (((P * D : ℕ+).val - 1 : ℕ) : ZMod (P * D : ℕ+).val) := if_pos (Or.inl rfl)
  have x2 : x0 p.val.2 = (((P * D : ℕ+).val - 1 : ℕ) : ZMod (P * D : ℕ+).val) := if_pos (Or.inr rfl)
  have hs : ∀ x : Site (P * D), sgn (sref P D φ) x {p.val.1, p.val.2} = ssign φ x p := fun x => by
    rw [sgn_pair]; exact (sign_of_near (small_lt hD) (sref_small hP φ x p)).2
  unfold Cochain.period
  rw [sum_congr rfl fun x _ => hs x, sum_eq_single x0]
  · rw [ssign, x1, x2, hv, if_pos ⟨by omega, by omega⟩]
  · intro x hx hne
    rw [ssign, if_neg]
    rintro ⟨h1, h2⟩
    refine hne (funext fun c => ?_)
    have hx' : ∀ c ∉ ({p.val.1, p.val.2} : Finset Axis), x c = 0 := by
      simp only [Cochain.plane, mem_filter, mem_univ, true_and] at hx; exact hx
    by_cases c1 : c = p.val.1
    · rw [c1, x1]; exact ZMod.val_injective _ (by rw [hv]; omega)
    · by_cases c2 : c = p.val.2
      · rw [c2, x2]; exact ZMod.val_injective _ (by rw [hv]; omega)
      · rw [hx' c (by simp [c1, c2])]; simp [x0, c1, c2]
  · intro h
    refine absurd ?_ h
    simp only [Cochain.plane, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    exact fun c hc => by simp [x0, hc.1, hc.2]

/-- The smooth reference in the group. -/
def sconf (κ : DoubleCover g) (P D : ℕ+) (φ : Directions → ZMod 2) : Configuration g (P * D) := fun e => κ.π (sref P D φ e)

/-- The ramp is `0` or `1` outside the cell in the middle. -/
theorem ramp_far {y : ZMod (P * D : ℕ+).val} (h : cdist ((y.val / (D : ℕ) : ℕ) : ZMod P.val) 0 ≤ (P : ℕ) / 4) (hP : 4 ≤ (P : ℕ)) :
    (ramp P D y = 0 ∨ ramp P D y = 1) ∧ bump P D y = 0 := by
  have hD : (0 : ℝ) < ((D : ℕ) : ℝ) := by exact_mod_cast D.pos
  have hDp := D.pos
  have hm := mid_le (D := D) hP
  have hne : y.val / (D : ℕ) ≠ (P : ℕ) / 2 := fun h2 => by
    rw [h2, cdist, sub_zero, ZMod.valMinAbs_natCast_of_le_half (le_refl _), Int.natAbs_natCast] at h
    omega
  have low : ∀ z : ZMod (P * D : ℕ+).val, z.val ≤ mid P D → ramp P D z = 0 := fun z hz => by
    rw [ramp, Nat.sub_eq_zero_of_le hz]; simp
  have high : ∀ z : ZMod (P * D : ℕ+).val, mid P D + D ≤ z.val → ramp P D z = 1 := fun z hz => by
    rw [ramp, min_eq_left]
    rw [le_div_iff₀ hD, one_mul]; exact_mod_cast (by omega : (D : ℕ) ≤ z.val - mid P D)
  have hs : y.val + 1 ≠ (P * D : ℕ+).val → (y + 1).val = y.val + 1 := fun hw => by
    have hy := ZMod.val_lt y
    rw [add_one_cast y, ZMod.val_natCast_of_lt (by omega)]
  rcases Nat.lt_or_ge (y.val / (D : ℕ)) ((P : ℕ) / 2) with h1 | h1
  · have h2 : y.val < mid P D := (Nat.div_lt_iff_lt_mul hDp).1 h1
    refine ⟨Or.inl (low y h2.le), ?_⟩
    unfold bump
    split_ifs with hw
    · rfl
    · rw [low y h2.le, low (y + 1) (by rw [hs hw]; omega), sub_self]
  · have h2 : mid P D + D ≤ y.val := by
      have h3 : (P : ℕ) / 2 + 1 ≤ y.val / (D : ℕ) := by omega
      have := (Nat.le_div_iff_mul_le hDp).1 h3
      rwa [Nat.succ_mul] at this
    refine ⟨Or.inr (high y h2), ?_⟩
    unfold bump
    split_ifs with hw
    · rfl
    · rw [high y h2, high (y + 1) (by rw [hs hw]; omega), sub_self]

/-- **In the group the references are `1` within a quarter period of the origin.** -/
theorem sref_agree (κ : DoubleCover g) (hP : 4 ≤ (P : ℕ)) (φ : Directions → ZMod 2) (e : Site (P * D) × Axis)
    (he : linkCell P D e ∈ ball 0 ((P : ℕ) / 4)) : sconf κ P D φ e = 1 := by
  have hf := fun a => ramp_far (D := D) (y := e.1 a) (mem_ball.1 he a) hP
  have one : ∀ p, κ.π (rot (if φ p ≠ 0 then Real.pi * fang P D p e.1 e.2 else 0)) = 1 := fun p => by
    have h1 : fang P D p e.1 e.2 = 0 ∨ fang P D p e.1 e.2 = -1 := by
      unfold fang
      split_ifs
      · left; rw [(hf _).2, zero_mul]
      · rcases (hf p.val.1).1 with h | h <;> rw [h] <;> simp
      · exact Or.inl rfl
      · exact Or.inl rfl
    split_ifs
    · rcases h1 with h | h
      · rw [h, mul_zero, rot_zero, map_one]
      · have h2 := rot_pi 1
        rw [if_neg one_ne_zero] at h2
        rw [h, mul_neg_one, rot_neg, map_inv, h2, pi_eq_one κ (Or.inr (by rw [quat_sg, if_neg one_ne_zero])), inv_one]
    · rw [rot_zero, map_one]
  show κ.π (rot _) = 1
  have : ∀ s : Finset Directions, κ.π (rot (∑ p ∈ s, if φ p ≠ 0 then Real.pi * fang P D p e.1 e.2 else 0)) = 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty, rot_zero, map_one]
    | insert p s hp ih => rw [sum_insert hp, rot_add, map_mul, one p, ih, one_mul]
  exact this univ

/-! ### The class of a smooth reference -/

/-- `clean_of_near` for the cover with the smaller neighbourhood of `1`. -/
theorem clean_of_near_at (κ : DoubleCover g) {δ : ℝ} (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ l : ℕ+, 2 ≤ l.val →
    ∀ (U : Configuration g l) (u : Site l × Axis → SU), (∀ e, κ.π (u e) = U e) →
      ∀ c, (∀ p ∈ faces c, ∃ z, dist (quat (coverPlaq u p)) (quat (sg z)) < ε) → U ∈ clean (κ.coverAt δ) c := by
  haveI := (κ.roundAt hδ).compact
  haveI : CompactSpace SU := compactSpace_image Sanity.SU2
  obtain ⟨t, ht, hcl⟩ := clean_of_small (κ.coverAt δ) (κ.roundAt hδ).one (κ.roundAt hδ).conj
  let f : SU → ℝ := fun a => LocalBox.act (κ.π a)
  have hf : Continuous f := continuous_act.comp κ.continuous
  let m : SU → ℝ := fun a => min (dist (quat a) (quat (sg 0))) (dist (quat a) (quat (sg 1)))
  have hm : Continuous m := (continuous_quat.dist continuous_const).min (continuous_quat.dist continuous_const)
  have key : ∃ ε : ℝ, 0 < ε ∧ ∀ a, m a < ε → f a < t := by
    rcases {a | t ≤ f a}.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun a _ => ?_⟩
      by_contra hn
      exact (h ▸ (not_lt.1 hn : a ∈ {a | t ≤ f a}) : a ∈ (∅ : Set SU))
    · obtain ⟨a, ha, hmin⟩ := (isClosed_le continuous_const hf).isCompact.exists_isMinOn h hm.continuousOn
      refine ⟨m a, ?_, fun b hb => ?_⟩
      · refine lt_min ?_ ?_ <;> refine dist_pos.2 fun h => ?_
        all_goals
          have h1 : κ.π a = 1 := pi_eq_one κ (by rw [h, quat_sg]; simp)
          have h2 : f a = 0 := by
            show LocalBox.act (κ.π a) = 0
            rw [h1]
            have : ((1 : g.image).val.val.trace).re = ((g.n + 1 : ℕ) : ℝ) := by
              change ((1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ).trace).re = _
              rw [Matrix.trace_one, Fintype.card_fin]; simp
            rw [LocalBox.act, this, div_self (by positivity), sub_self]
          have h3 : t ≤ f a := ha
          linarith
      · by_contra hn
        exact absurd (hmin (not_lt.1 hn : b ∈ {a | t ≤ f a})) (not_le.2 hb)
  obtain ⟨ε, hε, h⟩ := key
  refine ⟨ε, hε, fun l hl U u hu c hc => hcl l hl U c fun p hp => ?_⟩
  obtain ⟨z, hz⟩ := hc p hp
  have h1 : κ.π (coverPlaq u p) = plaquette U p.1 p.2.val.1 p.2.val.2 := by
    simp only [coverPlaq, map_mul, map_inv, hu, plaquette]
  have h2 : f (coverPlaq u p) < t := h _ (by
    have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases this z with rfl | rfl
    · exact (min_le_left _ _).trans_lt hz
    · exact (min_le_right _ _).trans_lt hz)
  have h3 : LocalBox.act (κ.π (coverPlaq u p)) < t := h2
  rw [h1] at h3; exact h3

/-- The flux of a smooth reference. -/
theorem sref_flux (κ : DoubleCover g) (hP : 4 ≤ (P : ℕ)) (hD : 4 ≤ (D : ℕ)) (φ : Directions → ZMod 2)
    (hB : ∀ c, sconf κ P D φ ∈ clean κ.toCover c) (p : Directions) :
    flux κ (sconf κ P D φ) {p.val.1, p.val.2} = φ p := by
  classical
  have hB : Bad κ.toCover (sconf κ P D φ) = ∅ := by
    ext c
    simp only [Bad, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact hB c
  have hpt : parts (∅ : Set (Cube (P * D))) = ∅ := by
    ext K; simp [mem_parts]
  obtain ⟨τ, hτ⟩ := exists_tw κ (u := sref P D φ) (u' := lft κ (sconf κ P D φ)) fun e => (lft_spec κ (sconf κ P D φ) e).symm
  have h1 : Cochain.period (n := (P * D : ℕ+).val) (sgn (tw τ (sref P D φ))) {p.val.1, p.val.2} =
      Cochain.period (n := (P * D : ℕ+).val) (sgn (sref P D φ) + Cochain.d τ) {p.val.1, p.val.2} := sum_congr rfl fun x _ =>
    sgn_tw τ _ x p (sign_of_near (small_lt hD) (sref_small hP φ x p)).1
  rw [flux, hB, Fl, hpt, sum_empty, add_zero, hτ, h1, Cochain.period_add, Cochain.period_d, add_zero, sref_period hP hD]

/-- **Flat**: in some lift every plaquette is within `π / D ^ 2` of a sign. In physical units the field strength is at most a
constant. The set is invariant under gauge transformations. -/
def Flat (κ : DoubleCover g) (P D : ℕ+) (U : Configuration g (P * D)) : Prop :=
  ∃ u : Site (P * D) × Axis → SU, (∀ e, κ.π (u e) = U e) ∧
    ∀ q, ∃ z, dist (quat (coverPlaq u q)) (quat (sg z)) ≤ Real.pi / ((D : ℕ) : ℝ) ^ 2

theorem sconf_flat (κ : DoubleCover g) (hP : 4 ≤ (P : ℕ)) (φ : Directions → ZMod 2) : Flat κ P D (sconf κ P D φ) :=
  ⟨sref P D φ, fun _ => rfl, fun q => ⟨_, sref_small hP φ q.1 q.2⟩⟩

theorem linked_mk {R : CellRule g P D} (h4 : 4 ≤ (P : ℕ)) {M : ℕ} {U V : Configuration g (P * D)}
    (h : Linked (linkCell P D) R.good M U V) : Quot.mk R.Step U = Quot.mk R.Step V ∧ U ∈ R.good ∧ V ∈ R.good := by
  obtain ⟨path, p0, pM, pw, pj⟩ := h
  have hU : U ∈ R.good := p0 ▸ pw 0
  have := (R.linked_cls h4 ⟨path, p0, pM, pw, pj⟩ (q := Quot.mk R.Step U) ⟨hU, rfl⟩).1
  exact ⟨this.2.symm, hU, this.1⟩

/-- **Every configuration of the core lies in the class of a smooth reference.** -/
theorem exists_smooth_class (κ : DoubleCover g) : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧ ∃ D₀ L₀ : ℕ, ∀ P D : ℕ+,
    4 ≤ (P : ℕ) → D₀ ≤ (D : ℕ) → ∀ L : ℕ, L₀ ≤ L → L ≤ D → ∀ U ∈ sparseBy c (κ.coverAt δ) P D L,
      U ∈ (lineRule κ.toCover P D (D / 2)).good ∧ ∃ φ : Directions → ZMod 2,
        sconf κ P D φ ∈ (lineRule κ.toCover P D (D / 2)).cls (Quot.mk _ U) := by
  obtain ⟨δ, hδ, -, c, R, L₀, D₀, hc, hreach⟩ := reach κ
  obtain ⟨ε₁, hε₁, hcl₁⟩ := clean_of_near κ
  obtain ⟨ε₂, hε₂, hcl₂⟩ := clean_of_near_at κ hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.pi / min ε₁ ε₂)
  refine ⟨δ, c, hδ, hc, D₀ + 24 + M, L₀, fun P D hP hD L hL hLD U hU => ?_⟩
  have hside : (P * D : ℕ+).val = (P : ℕ) * D := rfl
  have hl2 : 2 ≤ (P * D : ℕ+).val := by rw [hside]; nlinarith
  have hm : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hD1 : (1 : ℝ) ≤ ((D : ℕ) : ℝ) := by exact_mod_cast D.pos
  have hr : Real.pi / ((D : ℕ) : ℝ) < min ε₁ ε₂ := by
    have h1 : (M : ℝ) ≤ ((D : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ (D : ℕ))
    rw [div_lt_iff₀ (by linarith)]
    have := (div_lt_iff₀ hm).1 (hM.trans_le h1)
    linarith
  have hr2 : Real.pi / ((D : ℕ) : ℝ) ^ 2 < min ε₁ ε₂ := by
    refine lt_of_le_of_lt (div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) ?_) hr
    nlinarith
  have s1 : ∀ φ c, sconf κ P D φ ∈ clean κ.toCover c := fun φ c =>
    hcl₁ _ hl2 _ (sref P D φ) (fun _ => rfl) c fun q _ =>
      ⟨_, (sref_small hP φ q.1 q.2).trans_lt (hr2.trans_le (min_le_left _ _))⟩
  have s2 : ∀ φ, sconf κ P D φ ∈ sparseBy c (κ.coverAt δ) P D L := fun φ x A _ hA => by
    obtain ⟨e, he⟩ : A.Nonempty := card_pos.1 (Nat.pos_of_ne_zero fun h => by rw [h] at hA; omega)
    exact ⟨e, he, hcl₂ _ hl2 _ (sref P D φ) (fun _ => rfl) e fun q _ =>
      ⟨_, (sref_small hP φ q.1 q.2).trans_lt (hr2.trans_le (min_le_right _ _))⟩⟩
  have fl : ∀ {A B : Configuration g (P * D)}, Quot.mk (lineRule κ.toCover P D (D / 2)).Step A = Quot.mk _ B →
      ∀ S, flux κ A S = flux κ B S := fun h S =>
    congrArg (Quot.lift (fun U : Configuration g (P * D) => flux κ U S) fun U V h => flux_step κ (by omega) h S) h
  obtain ⟨φ, hφ⟩ := hreach P D hP (by omega) L hL hLD U hU
  obtain ⟨u1, u2, -⟩ := linked_mk hP hφ
  obtain ⟨ψ, hψ⟩ := hreach P D hP (by omega) L hL hLD _ (s2 φ)
  obtain ⟨v1, v2, -⟩ := linked_mk hP hψ
  have e : ψ = φ := funext fun q => by
    rw [← flux_ref κ hcl₁ hP (by omega) (hr.trans_le (min_le_left _ _)) ψ q, ← fl v1, sref_flux κ hP (by omega) φ (s1 φ)]
  exact ⟨u2, φ, v2, by rw [v1, e, u1]⟩

end Smooth

/-! ## `GradedCore` from a statement without sectors -/

/-- **OPEN. The graded criterion for the rule**: one density, one roughness, no classes. The last part is the only one that
replaces `Calm`: the roughness of flat configurations is at most polynomial in the period. -/
def RuleGradedCore (C : WilsonFamily g) (κ : DoubleCover g) : Prop :=
  ∃ (r : ℕ) (δ c₀ B φ₀ : ℝ) (K : ℕ), 0 < δ ∧ 0 ≤ c₀ ∧ c₀ < 1 ∧ 0 < B ∧ 0 ≤ φ₀ ∧ amplify r c₀ * B * φ₀ ≤ δ ∧
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      ∃ h : Site (C.period p) → Configuration g (side C N p) → ℝ,
        RuleGraded (fluxRule C κ.toCover N p) r δ c₀ B φ₀ h ∧
          ∀ U, Flat κ (C.period p) (C.denominator N) U → ∀ y, h y U ≤ K * ((C.period p : ℕ) : ℝ) ^ K

/-- **`Calm` for the flux sectors**, for every roughness bounded on flat configurations. -/
theorem calm_of_flat (κ : DoubleCover g) : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧ ∀ C : WilsonFamily g,
    ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, (∀ U ∈ fluxCoreBy c C (κ.coverAt δ) N p, ∃ j, 0 < ((reachSectors C κ δ c N p).sector j).density U) ∧
      ∀ (L : ℝ) (h : (reachSectors C κ δ c N p).J → Site (C.period p) → Configuration g (side C N p) → ℝ),
        (∀ j U, Flat κ (C.period p) (C.denominator N) U → ∀ y, h j y U ≤ L) →
          (reachSectors C κ δ c N p).Calm h ((C.period p : ℕ) / 4) L := by
  classical
  obtain ⟨δ, c, hδ, hc, D₀, L₀, H⟩ := exists_smooth_class κ
  refine ⟨δ, c, hδ, hc, fun C => ?_⟩
  have hDn : Tendsto (fun N => ((C.denominator N : ℕ))) atTop atTop := C.denominatorStrict.tendsto_atTop
  filter_upwards [C.periodStrict.tendsto_atTop.eventually_ge_atTop 4] with p hp
  have hP : 4 ≤ (C.period p : ℕ) := hp
  filter_upwards [hDn.eventually_ge_atTop (D₀ + 24 + 2 ^ L₀)] with N hN
  have hD : D₀ + 24 + 2 ^ L₀ ≤ (C.denominator N : ℕ) := hN
  have h2L : 0 < 2 ^ L₀ := by positivity
  have hL : L₀ ≤ Nat.log 2 (C.denominator N) ^ 2 := by
    have h1 : L₀ ≤ Nat.log 2 (C.denominator N) := (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 (by omega)
    exact h1.trans (Nat.le_self_pow two_ne_zero _)
  have H' := H (C.period p) (C.denominator N) hP (by omega) _ hL (log_sq_le (by omega))
  have go : ∀ U ∈ fluxCoreBy c C (κ.coverAt δ) N p, U ∈ (fluxRule C κ.toCover N p).good ∧ ∃ φ : Directions → ZMod 2,
      sconf κ (C.period p) (C.denominator N) φ ∈ (fluxRule C κ.toCover N p).cls (Quot.mk _ U) := H'
  have fin : Finite {q : Quot (fluxRule C κ.toCover N p).Step //
      ∃ U ∈ fluxCoreBy c C (κ.coverAt δ) N p, U ∈ (fluxRule C κ.toCover N p).cls q} := by
    choose φ hφ using fun q : {q : Quot (fluxRule C κ.toCover N p).Step //
        ∃ U ∈ fluxCoreBy c C (κ.coverAt δ) N p, U ∈ (fluxRule C κ.toCover N p).cls q} =>
      (show ∃ φ, sconf κ (C.period p) (C.denominator N) φ ∈ (fluxRule C κ.toCover N p).cls q.1 by
        obtain ⟨U, hU, hUq⟩ := q.2
        rw [← hUq.2]; exact (go U hU).2)
    exact Finite.of_injective φ fun a b hab => Subtype.ext ((hφ a).2.symm.trans (hab ▸ (hφ b).2))
  refine ⟨fun U hU => ⟨⟨Quot.mk _ U, hP, ⟨U, hU, (go U hU).1, rfl⟩, fin⟩, (density_pos_iff _ _ _ _).2 ⟨(go U hU).1, rfl⟩⟩,
    fun L h hh i j => ?_⟩
  have pick : ∀ j : (reachSectors C κ δ c N p).J, ∃ φ, 0 < ((reachSectors C κ δ c N p).sector j).density
      (sconf κ (C.period p) (C.denominator N) φ) := fun j => by
    obtain ⟨U, hU, hUq⟩ := j.2.2.1
    obtain ⟨φ, hφ⟩ := (go U hU).2
    exact ⟨φ, (density_pos_iff _ _ _ _).2 (hUq.2 ▸ hφ)⟩
  obtain ⟨φ, hφ⟩ := pick i
  obtain ⟨ψ, hψ⟩ := pick j
  exact ⟨_, _, hφ, hψ, fun e he => (sref_agree κ hP φ e he).trans (sref_agree κ hP ψ e he).symm,
    fun y => ⟨hh i _ (sconf_flat κ hP φ) y, hh j _ (sconf_flat κ hP ψ) y⟩⟩

/-- **`LocalDecay` from the criterion without sectors.** The open inputs are `RuleGradedCore`, `CoreGrowth`, and
`PowerInsertions` (a theorem for the published family). -/
theorem exists_localDecay_of_rule (κ : DoubleCover g) : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧
    ∀ C : WilsonFamily g, Upstream.Realizes C → (RuleGradedCore C κ → GradedCore C (reachSectors C κ δ c)) ∧
      (RuleGradedCore C κ → CoreGrowth C (reachSectors C κ δ c) → PowerInsertions C → ∃ m : ℝ, 0 < m ∧ C.LocalDecay m) := by
  obtain ⟨δ, c, hδ, hc, H⟩ := calm_of_flat κ
  refine ⟨δ, c, hδ, hc, fun C real => ?_⟩
  have core : RuleGradedCore C κ → GradedCore C (reachSectors C κ δ c) := by
    rintro ⟨r, δ₀, c₀, B, φ₀, K, h1, h2, h3, h4, h5, h6, box⟩
    refine ⟨r, δ₀, c₀, B, φ₀, K, h1, h2, h3, h4, h5, h6, ?_⟩
    filter_upwards [box, H C, C.periodStrict.tendsto_atTop.eventually_ge_atTop (2 * r + 4)] with p box calm hp
    refine (box.and_eventually calm).mono ?_
    rintro N ⟨⟨h, gr, flat⟩, -, calm⟩
    exact ⟨fun _ => h, fun j => sectors_graded_of_rule j hp gr, calm _ _ fun _ => flat⟩
  refine ⟨core, fun box grow ins => ?_⟩
  have even : ∀ p, Even (C.period p).val := by
    obtain ⟨_, tr, _⟩ := real
    exact fun p => even_iff_two_dvd.2 (dvd_trans (by norm_num) (tr.periodFour p))
  have hG : ∀ N p, MeasurableSet (fluxCoreBy c C (κ.coverAt δ) N p) := fun N p =>
    haveI := borel_configuration (g := g) (side C N p)
    (isOpen_sparseBy c (κ.coverAt δ) _ _ _).measurableSet
  have pos : CorePositive C (reachSectors C κ δ c) := corePositive_rule _ _
  have cov : CoreCovered C (reachSectors C κ δ c) (fluxCoreBy c C (κ.coverAt δ)) :=
    (H C).mono fun p h => h.mono fun N h => h.1
  have rare := coreRare_of_power ins (powerRare_fluxCoreBy hc real.construction.1 even _ (κ.roundAt hδ))
  rcases grow with smooth | slow
  · exact localDecay_of_gradedCore real hG pos (core box) smooth cov rare
  · exact localDecay_of_gradedCore_slow real hG pos (core box) slow cov rare

/-! ## Vacuity -/

/-- **Without sectors the core is empty, and that contradicts `CoreRare`.** So a rule that allows too little does not help. -/
theorem not_coreRare_of_empty {C : WilsonFamily g} {S : ∀ N p, LocalSectors C N p}
    {G : ∀ N p, Set (Configuration g (side C N p))} (covered : CoreCovered C S G)
    (empty : ∃ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, IsEmpty (S N p).J) (f : WilsonFamily.SeparatedTest 0) (hf : PosTime f) :
    ¬ CoreRare C G := fun rare => by
  obtain ⟨p, h1, h2, h3⟩ := (empty.and_eventually (covered.and (rare 0 (fun i => i.elim0) f hf 0))).exists
  obtain ⟨N, h1, h2, b, -, -, h3⟩ := (h1.and_eventually (h2.and (h3 (1 / 2) (by norm_num)))).exists
  have hG : G N p = ∅ := Set.eq_empty_iff_forall_notMem.2 fun U hU => h1.elim (h2 U hU).choose
  have : offCore C N p (G N p) = 1 := by
    rw [hG, offCore, Weight.gap, Set.compl_empty, Set.indicator_univ]
    exact div_self (wholeSector C N p).weight.pos.ne'
  rw [this] at h3
  norm_num at h3

/-- **An abelian group has no double cover by `SU(2)`**, so `exists_localDecay_of_gradedFlux` says nothing about `U(1)`. -/
theorem no_doubleCover_of_comm (comm : ∀ a b : g.image, a * b = b * a) : IsEmpty (DoubleCover g) := ⟨fun κ => by
  obtain ⟨b, hb⟩ : ∃ b : SU, quat b = ⟨0, 0, 1, 0⟩ := exists_quat (norm_of_sq _ (by simp))
  have h1 : b * rot (-(Real.pi / 4)) = rot (Real.pi / 4) * b := quat_inj (by
    rw [quat_mul, quat_mul, hb, quat_rot, quat_rot, Real.cos_neg, Real.sin_neg]
    ext <;> simp)
  have h2 : κ.π (rot (Real.pi / 2)) = 1 := by
    have e : rot (Real.pi / 2) = rot (Real.pi / 4) * (b * (rot (Real.pi / 4))⁻¹ * b⁻¹) := by
      rw [← rot_neg, h1, mul_inv_cancel_right, ← rot_add]; congr 1; ring
    rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, comm (κ.π b), mul_inv_cancel_right, mul_inv_cancel]
  have h3 : (quat (rot (Real.pi / 2))).imI = 1 := by rw [quat_rot]; exact Real.sin_pi_div_two
  have h4 : (quat (rot (Real.pi / 2))).imI = ((rot (Real.pi / 2)).val.val 0 0).im := rfl
  rw [h4] at h3
  rcases (κ.kernel _).1 h2 with h | h <;> rw [h] at h3 <;> simp at h3⟩

/-! ## Cubes and slabs -/

theorem ball_image {P : ℕ+} (r : ℕ) (b : Site P) : (ball (0 : Site P) r).image (· + b) = ball b r := by
  ext z
  simp only [Finset.mem_image, mem_ball]
  constructor
  · rintro ⟨x, hx, rfl⟩ a
    have := hx a
    simpa [cdist] using this
  · intro h
    exact ⟨z - b, fun a => by have := h a; simpa [cdist] using this, sub_add_cancel z b⟩

/-- **The cube clause is the stronger one.** If one of the sectors is the whole Wilson law, `CoreSlow` gives `SlabGrowth`. -/
theorem slabGrowth_of_coreSlow {C : WilsonFamily g} {S : ∀ N p, LocalSectors C N p} {κ ε : ℝ}
    (whole : ∀ N p, ∃ j, ((S N p).sector j).chi = fun _ => 1) (slow : CoreSlow C S κ ε) : SlabGrowth C κ ε := by
  intro n v f hf
  refine (slow n v f hf).mono fun p h => h.mono fun N h => ?_
  obtain ⟨r, hr, h1, h2⟩ := h
  obtain ⟨j, hj⟩ := whole N p
  have hd : ((S N p).sector j).density = (wholeSector C N p).density := by
    funext U; show ((S N p).sector j).chi U * _ = 1 * _; rw [hj]
  have hs : ((S N p).sector j).share = 1 := by
    unfold LocalSector.share; rw [hd]
    have : (∫ U, boltzmann (C.beta N p) U ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar)) =
        ∫ U, (wholeSector C N p).density U ∂(Measure.pi fun _ => C.haar) := by
      congr 1; funext U; exact (one_mul _).symm
    rw [this]; exact div_self (wholeSector C N p).weight.pos.ne'
  have nn : ∀ i (F : Configuration g (side C N p) → ℂ), 0 ≤ ((S N p).sector i).share * meanSq C.haar ((S N p).sector i).density F :=
    fun i F => mul_nonneg ((S N p).sector i).share_pos.le (div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (((S N p).sector i).weight.nonneg U)) ((S N p).sector i).pos.le)
  have hsub : ball (0 : Site (C.period p)) r ⊆ timeSlab _ 0 ⌊κ * (C.period p : ℕ)⌋₊ := fun z hz =>
    mem_timeSlab.2 (by rw [Nat.cast_zero]; exact (mem_ball.1 hz timeAxis).trans hr)
  have a1 := (single_le_sum (fun i _ => nn i (((S N p).sector i).average (ball 0 r) (early C N p (word C N p v f))))
    (mem_univ j)).trans h1
  have a2 := (single_le_sum (fun i _ => nn i (((S N p).sector i).average (ball (timeCell _ ((C.period p : ℕ) / 2)) r)
    (late C N p ((C.period p : ℕ) / 2) (word C N p v f)))) (mem_univ j)).trans h2
  unfold LocalSector.average at a1 a2
  rw [hs, one_mul, hd] at a1 a2
  refine ⟨ball 0 r, ball 0 r, hsub, hsub, a1, ?_⟩
  rw [← meanSq_translate ((C.period p : ℕ) / 2), ball_image]
  exact a2

end YangMills.FluxReach.RefereeGraded

#print axioms YangMills.FluxReach.RefereeGraded.sectors_graded_of_rule
#print axioms YangMills.FluxReach.RefereeGraded.sref_small
#print axioms YangMills.FluxReach.RefereeGraded.sref_agree
#print axioms YangMills.FluxReach.RefereeGraded.exists_smooth_class
#print axioms YangMills.FluxReach.RefereeGraded.calm_of_flat
#print axioms YangMills.FluxReach.RefereeGraded.exists_localDecay_of_rule
#print axioms YangMills.FluxReach.RefereeGraded.not_coreRare_of_empty
#print axioms YangMills.FluxReach.RefereeGraded.no_doubleCover_of_comm
#print axioms YangMills.FluxReach.RefereeGraded.slabGrowth_of_coreSlow
