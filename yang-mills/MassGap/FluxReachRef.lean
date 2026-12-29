import MassGap.FluxReachCount

/-! # The 64 reference configurations

Rotations about one axis. For `φ : Directions → ZMod 2` the links along `a` at one value of `x a`, half a period away from
the origin, turn by the angle `π φ (a, b)` in `SU(2)`, a full turn in `SO(3)`, while `x b` crosses one unit cell half a
period away.

* `ref_small`: all lifted plaquettes are within `π / D` of `1` or `-1`;
* `ref_period`: the flux is `φ`;
* `ref_agree`: near the origin all references are `1`;
* `clean_of_near`: a cube whose lifted plaquettes are near `±1` is clean. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxReach
open Function Finset Cochain
open YangMills.LocalBox
open scoped Quaternion

variable {g : GaugeGroup}

/-! ## Clean cubes -/

theorem continuous_quat : Continuous quat := by
  have h : ∀ i j, Continuous fun u : SU => (SO3.mat u i j : ℂ) := fun i j =>
    (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i j
  have h0 := h 0 0
  have h1 := h 0 1
  have e : quat = fun u => Quaternion.linearIsometryEquivTuple.symm
      (WithLp.toLp 2 ![(SO3.mat u 0 0).re, (SO3.mat u 0 0).im, (SO3.mat u 0 1).re, (SO3.mat u 0 1).im]) := by
    funext u; ext <;> simp [quat]
  rw [e]
  refine Quaternion.linearIsometryEquivTuple.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp ?_)
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem pi_eq_one (κ : DoubleCover g) {a : SU} (h : quat a = 1 ∨ quat a = -1) : κ.π a = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, m = exists_neg.choose := ⟨_, rfl⟩
  rcases h with h | h
  · rw [quat_inj (h.trans quat_one.symm), map_one]
  · refine (κ.kernel a).2 (Or.inr ?_)
    have h2 : SO3.mat a 1 1 = star (SO3.mat a 0 0) ∧ SO3.mat a 1 0 = -star (SO3.mat a 0 1) := a.2
    have a0 := congrArg QuaternionAlgebra.re h
    have a1 := congrArg QuaternionAlgebra.imI h
    have a2 := congrArg QuaternionAlgebra.imJ h
    have a3 := congrArg QuaternionAlgebra.imK h
    simp [quat] at a0 a1 a2 a3
    change SO3.mat a = -1
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [h2, a0, a1, a2, a3]

theorem clean_of_near (κ : DoubleCover g) : ∃ ε : ℝ, 0 < ε ∧ ∀ l : ℕ+, 2 ≤ l.val → ∀ (U : Configuration g l)
    (u : Site l × Axis → SU), (∀ e, κ.π (u e) = U e) → ∀ c, (∀ p ∈ faces c, ∃ z, dist (quat (coverPlaq u p)) (quat (sg z)) < ε) →
      U ∈ clean κ.toCover c := by
  haveI := κ.round.compact
  haveI : CompactSpace SU := compactSpace_image Sanity.SU2
  obtain ⟨t, ht, hcl⟩ := clean_of_small κ.toCover κ.round.one κ.round.conj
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

/-! ## Rotations about one axis -/

theorem exists_rot (θ : ℝ) : ∃ r : SU, quat r = ⟨Real.cos θ, Real.sin θ, 0, 0⟩ :=
  exists_quat (norm_of_sq _ (by simp))

def rot (θ : ℝ) : SU := (exists_rot θ).choose
theorem quat_rot (θ : ℝ) : quat (rot θ) = ⟨Real.cos θ, Real.sin θ, 0, 0⟩ := (exists_rot θ).choose_spec

theorem rot_add (θ θ' : ℝ) : rot (θ + θ') = rot θ * rot θ' := quat_inj (by
  rw [quat_mul, quat_rot, quat_rot, quat_rot, Real.cos_add, Real.sin_add]
  ext <;> simp <;> ring)

theorem rot_zero : rot 0 = 1 := quat_inj (by rw [quat_rot, quat_one]; ext <;> simp)

theorem rot_neg (θ : ℝ) : rot (-θ) = (rot θ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← rot_add, neg_add_cancel, rot_zero]

theorem rot_pi (z : ZMod 2) : rot (if z = 0 then 0 else Real.pi) = sg z := quat_inj (by
  rw [quat_rot, quat_sg]; split_ifs <;> (ext <;> simp))

theorem dist_rot (θ : ℝ) : dist (quat (rot θ)) 1 ≤ |θ| := by
  refine abs_le_of_sq_le_sq ?_ (abs_nonneg _) |>.trans' (le_abs_self _)
  rw [dist_one_sq, quat_rot, sq_abs]
  have := Real.one_sub_sq_div_two_le_cos (x := θ)
  simp only; linarith

/-! ## The references -/

section Ref
variable (P D : ℕ+)

/-- The place of the twist. -/
def mid : ℕ := (P : ℕ) / 2 * D

/-- From 0 to 1 across the cell in the middle. -/
def ramp (y : ZMod (P * D : ℕ+).val) : ℝ := min 1 (((y.val - mid P D : ℕ) : ℝ) / D)

def angle (φ : Directions → ZMod 2) (x : Site (P * D)) (a : Axis) : ℝ :=
  if (x a).val = mid P D then ∑ p : Directions, if p.val.1 = a ∧ φ p ≠ 0 then Real.pi * ramp P D (x p.val.2) else 0 else 0

def vref (φ : Directions → ZMod 2) (e : Site (P * D) × Axis) : SU := rot (angle P D φ e.1 e.2)

variable {P D}

theorem step_ne {l : ℕ+} (x : Site l) {a b : Axis} (h : b ≠ a) : (x + Pi.single a 1 : Site l) b = x b := by simp [h]
theorem step_same {l : ℕ+} (x : Site l) (a : Axis) : (x + Pi.single a 1 : Site l) a = x a + 1 := by simp

theorem plaq_ref (φ : Directions → ZMod 2) (x : Site (P * D)) (p : Directions) :
    coverPlaq (vref P D φ) (x, p) = rot (if (x p.val.1).val = mid P D ∧ φ p ≠ 0 then
      Real.pi * (ramp P D (x p.val.2) - ramp P D (x p.val.2 + 1)) else 0) := by
  have hab := p.2
  have h1 : angle P D φ (x + Pi.single p.val.1 1) p.val.2 = angle P D φ x p.val.2 := by
    unfold angle
    rw [step_ne x hab.ne']
    congr 1
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : q.val.1 = p.val.2
    · rw [step_ne x (hab.trans (hq ▸ q.2)).ne']
    · simp [hq]
  have h2 : angle P D φ (x + Pi.single p.val.2 1) p.val.1 = angle P D φ x p.val.1 -
      (if (x p.val.1).val = mid P D ∧ φ p ≠ 0 then Real.pi * (ramp P D (x p.val.2) - ramp P D (x p.val.2 + 1)) else 0) := by
    unfold angle
    rw [step_ne x hab.ne]
    by_cases hx : (x p.val.1).val = mid P D
    · rw [if_pos hx, if_pos hx, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← sum_sub_distrib]
      rw [sum_eq_single p]
      · simp only [true_and, hx, step_same]
        split_ifs <;> ring
      · intro q _ hq
        by_cases hq1 : q.val.1 = p.val.1
        · have : q.val.2 ≠ p.val.2 := fun h => hq (Subtype.ext (Prod.ext hq1 h))
          rw [step_ne x this, sub_self]
        · simp [hq1]
      · exact fun h => absurd (mem_univ _) h
    · rw [if_neg hx, if_neg hx, if_neg fun h => hx h.1, sub_zero]
  simp only [coverPlaq, vref, h1, h2]
  rw [← rot_neg, ← rot_neg, ← rot_add, ← rot_add, ← rot_add]
  congr 1; ring

theorem side_eq : (P * D : ℕ+).val = (P : ℕ) * D := rfl

theorem mid_le (hP : 4 ≤ (P : ℕ)) : mid P D + 2 * D ≤ (P * D : ℕ+).val := by
  rw [side_eq, mid, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)

theorem add_one_cast {l : ℕ+} (y : ZMod l.val) : y + 1 = ((y.val + 1 : ℕ) : ZMod l.val) := by
  push_cast; rw [ZMod.natCast_zmod_val]

theorem ramp_step (hP : 4 ≤ (P : ℕ)) (y : ZMod (P * D : ℕ+).val) :
    (y.val + 1 = (P * D : ℕ+).val ∧ ramp P D y - ramp P D (y + 1) = 1) ∨
    (y.val + 1 ≠ (P * D : ℕ+).val ∧ |ramp P D y - ramp P D (y + 1)| ≤ 1 / D) := by
  have hD : (0 : ℝ) < ((D : ℕ) : ℝ) := by exact_mod_cast D.pos
  have hm := mid_le (D := D) hP
  have hDp := D.pos
  have hy := ZMod.val_lt y
  by_cases h : y.val + 1 = (P * D : ℕ+).val
  · refine Or.inl ⟨h, ?_⟩
    have h1 : y + 1 = 0 := by
      have : ((y.val + 1 : ℕ) : ZMod (P * D : ℕ+).val) = 0 := by rw [h]; exact ZMod.natCast_self _
      rw [← this]; exact add_one_cast y
    have h2 : (1 : ℝ) ≤ ((y.val - mid P D : ℕ) : ℝ) / (D : ℕ) := by
      rw [le_div_iff₀ hD, one_mul]; exact_mod_cast (by omega : (D : ℕ) ≤ y.val - mid P D)
    rw [h1, ramp, ramp, min_eq_left h2, ZMod.val_zero]; simp
  · refine Or.inr ⟨h, ?_⟩
    have h1 : (y + 1).val = y.val + 1 := by
      rw [add_one_cast y, ZMod.val_natCast_of_lt (by omega)]
    rw [ramp, ramp, h1]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hD]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have : |(((y.val - mid P D : ℕ) : ℤ) : ℝ) - ((y.val + 1 - mid P D : ℕ) : ℤ)| ≤ 1 := by
      rw [← Int.cast_sub, ← Int.cast_abs]; exact_mod_cast (by rw [abs_le]; omega :
        |((y.val - mid P D : ℕ) : ℤ) - ((y.val + 1 - mid P D : ℕ) : ℤ)| ≤ 1)
    simpa using this

/-- The sign of a plaquette of a reference. -/
def refSign (φ : Directions → ZMod 2) (x : Site (P * D)) (p : Directions) : ZMod 2 :=
  if (x p.val.1).val = mid P D ∧ (x p.val.2).val + 1 = (P * D : ℕ+).val then φ p else 0

/-- **All plaquettes are near a sign.** -/
theorem ref_small (hP : 4 ≤ (P : ℕ)) (φ : Directions → ZMod 2) (x : Site (P * D)) (p : Directions) :
    dist (quat (coverPlaq (vref P D φ) (x, p))) (quat (sg (refSign φ x p))) ≤ Real.pi / D := by
  have hD : (0 : ℝ) < ((D : ℕ) : ℝ) := by exact_mod_cast D.pos
  have h0 : 0 ≤ Real.pi / ((D : ℕ) : ℝ) := by positivity
  rw [plaq_ref, refSign]
  by_cases h1 : (x p.val.1).val = mid P D
  · by_cases h2 : φ p = 0
    · rw [if_neg fun h => h.2 h2, h2, ite_self, rot_zero, quat_one, quat_sg, if_pos rfl, dist_self]; exact h0
    · rcases ramp_step hP (x p.val.2) with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, h3⟩, h4, mul_one]
        have := rot_pi (φ p); rw [if_neg h2] at this
        rw [this, dist_self]; exact h0
      · rw [if_pos ⟨h1, h2⟩, if_neg fun h => h3 h.2, quat_sg, if_pos rfl]
        refine (dist_rot _).trans ?_
        rw [abs_mul, abs_of_pos Real.pi_pos, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left h4 Real.pi_pos.le
  · rw [if_neg fun h => h1 h.1, if_neg fun h => h1 h.1, rot_zero, quat_one, quat_sg, if_pos rfl, dist_self]; exact h0

/-- Near a sign, that is the sign of the trace. -/
theorem sign_of_near {a : SU} {z : ZMod 2} {r : ℝ} (hr : r < 1) (h : dist (quat a) (quat (sg z)) ≤ r) :
    (quat a).re ≠ 0 ∧ ((if (quat a).re < 0 then 1 else 0 : ZMod 2) = z) := by
  have h1 : |(quat a - quat (sg z)).re| ≤ r := by
    rw [dist_eq_norm] at h
    refine le_trans (abs_le_of_sq_le_sq ?_ (norm_nonneg (quat a - quat (sg z)))) h
    rw [sq ‖quat a - quat (sg z)‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    nlinarith [sq_nonneg (quat a - quat (sg z)).imI, sq_nonneg (quat a - quat (sg z)).imJ, sq_nonneg (quat a - quat (sg z)).imK]
  rw [Quaternion.re_sub, quat_sg, abs_le] at h1
  have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases this z with rfl | rfl
  · rw [if_pos rfl, Quaternion.re_one] at h1
    exact ⟨by intro h; linarith, if_neg (by linarith)⟩
  · rw [if_neg one_ne_zero, Quaternion.re_neg, Quaternion.re_one] at h1
    exact ⟨by intro h; linarith, if_pos (by linarith)⟩

theorem ref_sgn (hP : 4 ≤ (P : ℕ)) (hD : 4 ≤ (D : ℕ)) (φ : Directions → ZMod 2) (x : Site (P * D)) (p : Directions) :
    sgn (vref P D φ) x {p.val.1, p.val.2} = refSign φ x p := by
  rw [sgn_pair]
  refine (sign_of_near (r := Real.pi / D) ?_ (ref_small hP φ x p)).2
  have h4 : (4 : ℝ) ≤ ((D : ℕ) : ℝ) := by exact_mod_cast hD
  rw [div_lt_one (by linarith)]; linarith [Real.pi_lt_d2]

/-- **The flux of a reference.** -/
theorem ref_period (hP : 4 ≤ (P : ℕ)) (hD : 4 ≤ (D : ℕ)) (φ : Directions → ZMod 2) (p : Directions) :
    period (n := (P * D : ℕ+).val) (sgn (vref P D φ)) {p.val.1, p.val.2} = φ p := by
  have hm := mid_le (D := D) hP
  have hDp := D.pos
  have hv1 : ((mid P D : ℕ) : ZMod (P * D : ℕ+).val).val = mid P D := ZMod.val_natCast_of_lt (by omega)
  have hv2 : (((P * D : ℕ+).val - 1 : ℕ) : ZMod (P * D : ℕ+).val).val = (P * D : ℕ+).val - 1 :=
    ZMod.val_natCast_of_lt (by omega)
  let x0 : Site (P * D) := fun c => if c = p.val.1 then ((mid P D : ℕ) : ZMod (P * D : ℕ+).val) else
    if c = p.val.2 then (((P * D : ℕ+).val - 1 : ℕ) : ZMod (P * D : ℕ+).val) else 0
  have x1 : x0 p.val.1 = ((mid P D : ℕ) : ZMod (P * D : ℕ+).val) := if_pos rfl
  have x2 : x0 p.val.2 = (((P * D : ℕ+).val - 1 : ℕ) : ZMod (P * D : ℕ+).val) := by
    exact (if_neg p.2.ne').trans (if_pos rfl)
  unfold period
  rw [sum_congr rfl fun x _ => ref_sgn hP hD φ x p, sum_eq_single x0]
  · rw [refSign, x1, x2, hv1, hv2, if_pos ⟨rfl, by omega⟩]
  · intro x hx hne
    rw [refSign, if_neg]
    rintro ⟨h1, h2⟩
    refine hne (funext fun c => ?_)
    have hx' : ∀ c ∉ ({p.val.1, p.val.2} : Finset Axis), x c = 0 := by
      simp only [plane, mem_filter, mem_univ, true_and] at hx; exact hx
    by_cases c1 : c = p.val.1
    · rw [c1, x1]; exact ZMod.val_injective _ (h1.trans hv1.symm)
    · by_cases c2 : c = p.val.2
      · rw [c2, x2]; exact ZMod.val_injective _ (by rw [hv2]; omega)
      · rw [hx' c (by simp [c1, c2])]; simp [x0, c1, c2]
  · intro h
    refine absurd ?_ h
    simp only [plane, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    exact fun c hc => by simp [x0, hc.1, hc.2]

/-- **The references agree near the origin.** -/
theorem ref_agree (hP : 4 ≤ (P : ℕ)) (φ : Directions → ZMod 2) (e : Site (P * D) × Axis)
    (he : linkCell P D e ∈ ball 0 ((P : ℕ) / 4)) : vref P D φ e = 1 := by
  rw [vref, angle, if_neg, rot_zero]
  intro h
  have h1 := mem_ball.1 he e.2
  have h2 : linkCell P D e e.2 = (((P : ℕ) / 2 : ℕ) : ZMod P.val) := by
    show ((((e.1 e.2).val / (D : ℕ) : ℕ)) : ZMod P.val) = _
    rw [h, mid, Nat.mul_div_cancel _ D.pos]
  rw [h2, cdist, Pi.zero_apply, sub_zero, ZMod.valMinAbs_natCast_of_le_half (le_refl _), Int.natAbs_natCast] at h1
  have : (P : ℕ) / 2 ≤ (P : ℕ) / 4 := h1
  omega

end Ref

end YangMills.FluxReach

#print axioms YangMills.FluxReach.clean_of_near
#print axioms YangMills.FluxReach.ref_period
