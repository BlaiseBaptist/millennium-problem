import MassGap.GradedCore

/-! # The front on a torus

`front`: from the cell `y`, look at all windows of `2R + 3` cells. Each window that contains a difference counts with a
weight that falls off with its distance from `y`, and the mean is raised to a small power. An update of a block adds
only windows that meet the block, and it adds none unless the window around the block is already occupied. So one sweep
multiplies the sum by a number that **does not depend on `R`**, and the power need not depend on `R` either. The sum of the
weights is then of order `R ^ 4`, the volume of a box.

`graded_torus`: relaxation, if `amplify R c₀ * B * φ₀ ≤ δ`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset

variable {P : ℕ+}

/-- Balls that do not wrap around have the full size. -/
theorem card_ball_ge (c : Site P) (r : ℕ) (h : 2 * r + 1 ≤ (P : ℕ)) : (2 * r + 1) ^ 4 ≤ #(ball c r) := by
  let f : (Axis → Fin (2 * r + 1)) → Site P := fun t a => c a + (((t a : ℕ) : ZMod P.val) - (r : ZMod P.val))
  have inj : Function.Injective f := fun t t' hh => by
    funext a
    have h1 : ((t a : ℕ) : ZMod P.val) = ((t' a : ℕ) : ZMod P.val) := by
      have := congrFun hh a
      simpa [f] using this
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
    rw [Nat.mod_eq_of_lt ((t a).2.trans_le h), Nat.mod_eq_of_lt ((t' a).2.trans_le h)] at h2
    exact Fin.ext h2
  have h3 : univ.map ⟨f, inj⟩ ⊆ ball c r := fun x hx => by
    obtain ⟨t, -, rfl⟩ := mem_map.1 hx
    exact mem_ball.2 fun a => cdist_shift (c a) (t a)
  have h4 := card_le_card h3
  rw [card_map, card_univ] at h4
  simpa using h4

/-! ## Constants -/

/-- The small power. It does not depend on `R`. -/
def gentle (c₀ : ℝ) : ℝ := (1 - c₀) / (64 * Real.exp 1)

/-- Sum of the weights. Of order `R ^ 4`. -/
def weights (R : ℕ) (c₀ : ℝ) : ℝ := (2 + 2 / (gentle c₀ * (8 * R + 12 : ℝ)⁻¹)) ^ 4

/-- **How much the mean of `φ` is amplified.** Of order `R ^ 4` for fixed `c₀`. -/
def amplify (R : ℕ) (c₀ : ℝ) : ℝ := 24 * weights R c₀ / (1 - c₀)

theorem gentle_pos {c₀ : ℝ} (h : c₀ < 1) : 0 < gentle c₀ := div_pos (by linarith) (by positivity)

theorem weights_pos (R : ℕ) {c₀ : ℝ} (h : c₀ < 1) : 0 < weights R c₀ := by
  have := gentle_pos h; unfold weights; positivity

theorem amplify_pos (R : ℕ) {c₀ : ℝ} (h : c₀ < 1) : 0 < amplify R c₀ := by
  have := weights_pos R h
  have : 0 < 1 - c₀ := by linarith
  unfold amplify; positivity

/-- **The amplification is of order `R ^ 4`.** -/
theorem amplify_le (R : ℕ) {c₀ : ℝ} (hc : 0 ≤ c₀) (h : c₀ < 1) :
    amplify R c₀ ≤ 24 * (3000 / (1 - c₀)) ^ 4 / (1 - c₀) * (R + 2) ^ 4 := by
  have u : 0 < 1 - c₀ := by linarith
  have e1 : 2 + 2 / (gentle c₀ * (8 * R + 12 : ℝ)⁻¹) ≤ 3000 / (1 - c₀) * (R + 2) := by
    have e2 : 2 / (gentle c₀ * (8 * R + 12 : ℝ)⁻¹) = 128 * Real.exp 1 * (8 * R + 12) / (1 - c₀) := by
      unfold gentle; field_simp; ring
    have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    rw [e2, div_mul_eq_mul_div, ← sub_nonneg]
    have e3 : 3000 * ((R : ℝ) + 2) / (1 - c₀) - (2 + 128 * Real.exp 1 * (8 * R + 12) / (1 - c₀)) =
        (3000 * (R + 2) - 2 * (1 - c₀) - 128 * Real.exp 1 * (8 * R + 12)) / (1 - c₀) := by field_simp; ring
    rw [e3]
    refine div_nonneg ?_ u.le
    have e4 := Real.exp_one_lt_d9
    nlinarith
  have g := gentle_pos h
  unfold amplify weights
  rw [mul_div_assoc, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [div_mul_eq_mul_div, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) e1 4) u.le

/-! ## The occupied windows -/

section Occupied

/-- The weight of a window. -/
def far (R : ℕ) (c y : Site P) : ℝ := Real.exp (-((8 * R + 12 : ℝ)⁻¹ * l1 c y))

theorem far_pos (R : ℕ) (c y : Site P) : 0 < far R c y := Real.exp_pos _

theorem far_le {R : ℕ} {x z : Site P} (h : l1 x z ≤ 8 * R + 12) (y : Site P) :
    far R z y ≤ Real.exp 1 * far R x y := by
  unfold far
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have t : (l1 x y : ℝ) ≤ l1 x z + l1 z y := by exact_mod_cast l1_triangle x z y
  have u : (8 * R + 12 : ℝ)⁻¹ * l1 x z ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact_mod_cast h
  have := mul_le_mul_of_nonneg_left t (show 0 ≤ (8 * R + 12 : ℝ)⁻¹ by positivity)
  linarith

/-- The windows that contain a cell of `E`. -/
def occupied (R : ℕ) (E : Finset (Site P)) : Finset (Site P) := {c | ¬ Disjoint E (ball c (R + 1))}

theorem mem_occupied {R : ℕ} {E : Finset (Site P)} {c : Site P} :
    c ∈ occupied R E ↔ ∃ x ∈ E, x ∈ ball c (R + 1) := by
  simp only [occupied, mem_filter, mem_univ, true_and, not_disjoint_iff]

/-- The mean of the weights of the occupied windows. -/
def crowd (R : ℕ) (y : Site P) (E : Finset (Site P)) : ℝ := ((2 * R + 3 : ℝ) ^ 4)⁻¹ * ∑ c ∈ occupied R E, far R c y

variable {R : ℕ} {y : Site P} {E E' : Finset (Site P)}

theorem crowd_nonneg : 0 ≤ crowd R y E :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => (far_pos _ _ _).le)

theorem occupied_mono (h : E ⊆ E') : occupied R E ⊆ occupied R E' := fun c hc => by
  obtain ⟨x, hx, hxc⟩ := mem_occupied.1 hc
  exact mem_occupied.2 ⟨x, h hx, hxc⟩

theorem crowd_mono (h : E ⊆ E') : crowd R y E ≤ crowd R y E' :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (occupied_mono h) fun _ _ _ => (far_pos _ _ _).le)
    (by positivity)

/-- One difference near the window `i` occupies `(2R + 3) ^ 4` windows. -/
theorem crowd_ge (hP : 2 * R + 3 ≤ (P : ℕ)) {i : Site P} (hi : i ∈ occupied R E) :
    far R i y ≤ Real.exp 1 * crowd R y E := by
  obtain ⟨x, hx, hxi⟩ := mem_occupied.1 hi
  have sub : ball x (R + 1) ⊆ occupied R E := fun c hc => mem_occupied.2 ⟨x, hx, mem_ball_comm.1 hc⟩
  have card : (2 * R + 3 : ℝ) ^ 4 ≤ #(ball x (R + 1)) := by
    have := card_ball_ge x (R + 1) (by omega)
    calc (2 * R + 3 : ℝ) ^ 4 = ((2 * (R + 1) + 1) ^ 4 : ℕ) := by push_cast; ring
      _ ≤ _ := by exact_mod_cast this
  have low : (2 * R + 3 : ℝ) ^ 4 * far R i y ≤ Real.exp 1 * ∑ c ∈ occupied R E, far R c y := by
    calc _ ≤ #(ball x (R + 1)) * far R i y := mul_le_mul_of_nonneg_right card (far_pos _ _ _).le
      _ = ∑ _c ∈ ball x (R + 1), far R i y := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ ball x (R + 1), Real.exp 1 * far R c y := sum_le_sum fun c hc => far_le
          ((l1_le (n := 2 * R + 2) fun a => (cdist_triangle (c a) (x a) (i a)).trans
            ((Nat.add_le_add (mem_ball.1 hc a) (mem_ball.1 hxi a)).trans (by omega))).trans (by omega)) y
      _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (far_pos _ _ _).le)
            (Real.exp_pos _).le
  unfold crowd
  rw [mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith

/-- Filling a block adds little. -/
theorem crowd_union (i : Site P) :
    crowd R y (E ∪ ball i R) ≤ crowd R y E + 16 * Real.exp 1 * far R i y := by
  have sub : occupied R (E ∪ ball i R) ⊆ occupied R E ∪ ball i (2 * R + 1) := fun c hc => by
    obtain ⟨x, hx, hxc⟩ := mem_occupied.1 hc
    rcases mem_union.1 hx with h | h
    · exact mem_union_left _ (mem_occupied.2 ⟨x, h, hxc⟩)
    · refine mem_union_right _ (mem_ball.2 fun a => ?_)
      have := ball_near (mem_ball_comm.1 hxc) (mem_ball_comm.1 h) a
      omega
  have card : (#(ball i (2 * R + 1)) : ℝ) ≤ 16 * (2 * R + 3) ^ 4 := by
    refine (card_ball' i (2 * R + 1) (4 * R + 3) (by push_cast; ring)).trans ?_
    calc (4 * R + 3 : ℝ) ^ 4 ≤ (2 * (2 * R + 3)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = _ := by ring
  have b1 : ∑ c ∈ occupied R (E ∪ ball i R), far R c y ≤
      ∑ c ∈ occupied R E, far R c y + 16 * (2 * R + 3) ^ 4 * (Real.exp 1 * far R i y) := by
    calc _ ≤ ∑ c ∈ occupied R E ∪ ball i (2 * R + 1), far R c y :=
          sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (far_pos _ _ _).le
      _ ≤ ∑ c ∈ occupied R E, far R c y + ∑ c ∈ ball i (2 * R + 1), far R c y := by
          rw [← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun _ _ => (far_pos _ _ _).le)
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          calc _ ≤ ∑ _c ∈ ball i (2 * R + 1), Real.exp 1 * far R i y := sum_le_sum fun c hc => far_le
                ((l1_le fun a => by rw [cdist_comm]; exact mem_ball.1 hc a).trans (by omega)) y
            _ = #(ball i (2 * R + 1)) * (Real.exp 1 * far R i y) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right card (mul_nonneg (Real.exp_pos _).le (far_pos _ _ _).le)
  unfold crowd
  refine (mul_le_mul_of_nonneg_left b1 (by positivity)).trans (le_of_eq ?_)
  field_simp

theorem crowd_le_sum : crowd R y E ≤ ∑ x ∈ E, Real.exp 1 * far R x y := by
  have b1 : ∑ c ∈ occupied R E, far R c y ≤ ∑ x ∈ E, ∑ c ∈ ball x (R + 1), far R c y := by
    have e1 : ∀ x, ∑ c ∈ ball x (R + 1), far R c y = ∑ c, if c ∈ ball x (R + 1) then far R c y else 0 := fun x =>
      sum_mem_ite _ _
    simp_rw [e1]
    rw [sum_comm]
    have pos : ∀ c x, 0 ≤ if c ∈ ball x (R + 1) then far R c y else 0 := fun c x => by
      split_ifs; exacts [(far_pos _ _ _).le, le_rfl]
    refine (sum_le_sum fun c hc => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ (occupied R E))
      fun c _ _ => sum_nonneg fun x _ => pos c x)
    obtain ⟨x, hx, hxc⟩ := mem_occupied.1 hc
    refine le_trans (le_of_eq ?_) (single_le_sum (fun x _ => pos c x) hx)
    rw [if_pos (mem_ball_comm.1 hxc)]
  unfold crowd
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity), sum_mul]
  refine b1.trans (sum_le_sum fun x _ => ?_)
  calc _ ≤ ∑ _c ∈ ball x (R + 1), Real.exp 1 * far R x y := sum_le_sum fun c hc => far_le
        ((l1_le fun a => by rw [cdist_comm]; exact mem_ball.1 hc a).trans (by omega)) y
    _ = #(ball x (R + 1)) * (Real.exp 1 * far R x y) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * R + 3) ^ 4 * (Real.exp 1 * far R x y) := mul_le_mul_of_nonneg_right
        (card_ball' x (R + 1) _ (by push_cast; ring)) (mul_nonneg (Real.exp_pos _).le (far_pos _ _ _).le)
    _ = _ := mul_comm _ _

theorem crowd_far {j : Site P} (h : j ∈ ball y (2 * R + 3)) : crowd R y E ≤ Real.exp 1 * crowd R j E := by
  have t : ∀ c, far R c y ≤ Real.exp 1 * far R c j := fun c => by
    have := far_le (R := R) (x := j) (z := y) ((l1_le fun a => mem_ball.1 h a).trans (by omega)) c
    unfold far at this ⊢
    rwa [l1_comm c y, l1_comm c j]
  unfold crowd
  calc _ ≤ ((2 * R + 3 : ℝ) ^ 4)⁻¹ * ∑ c ∈ occupied R E, Real.exp 1 * far R c j :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => t c) (by positivity)
    _ = _ := by rw [← mul_sum]; ring

end Occupied

/-! ## The front -/

theorem meets_occupied {R : ℕ} {E : Finset (Site P)} {i : Site P} (h : ¬ Disjoint E (thick (ball i R))) :
    i ∈ occupied R E := by
  obtain ⟨x, hx, hxi⟩ := not_disjoint_iff.1 h
  exact mem_occupied.2 ⟨x, hx, thick_ball i R hxi⟩

/-- **The front on a torus.** -/
def front (P : ℕ+) (R : ℕ) (hP : 2 * R + 3 ≤ (P : ℕ)) {c₀ : ℝ} (hc : 0 ≤ c₀) (h1 : c₀ < 1) :
    Front (fun i : Site P => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) (touching R) (Reaches R) := by
  have α0 := gentle_pos h1
  have α1 : gentle c₀ ≤ 1 := by
    unfold gentle; rw [div_le_one (by positivity)]
    linarith [Real.one_le_exp (zero_le_one (α := ℝ))]
  have q0 := Real.exp_pos (1 : ℝ)
  have q1 : 1 ≤ Real.exp (1 : ℝ) := Real.one_le_exp zero_le_one
  -- one update
  have one : ∀ (y i : Site P) (E : Finset (Site P)), ¬ Disjoint E (thick (ball i R)) →
      crowd R y (up (fun i : Site P => ball i R) (fun i => thick (ball i R)) i E) ≤
        crowd R y E + 16 * Real.exp 1 * far R i y := fun y i E hE => by
    unfold up; rw [if_neg hE]; exact crowd_union i
  exact
  { F := fun y E => crowd R y E ^ gentle c₀
    g := fun x y => (Real.exp 1 * far R x y) ^ gentle c₀
    ε := 16 * Real.exp 1 * gentle c₀
    lift := (1 + 16 * Real.exp 1 ^ 2) ^ gentle c₀
    κ := (Real.exp 1 ^ 2) ^ gentle c₀
    W := Real.exp 1 ^ gentle c₀ * weights R c₀
    nonneg := fun y E => Real.rpow_nonneg crowd_nonneg _
    mono := fun y E E' h => Real.rpow_le_rpow crowd_nonneg (crowd_mono h) α0.le
    g_nonneg := fun x y => Real.rpow_nonneg (mul_nonneg q0.le (far_pos _ _ _).le) _
    ε_nonneg := by positivity
    lift_nonneg := by positivity
    κ_nonneg := by positivity
    slow := fun y E => by
      set S := crowd R y E with hS
      have S0 : 0 ≤ S := crowd_nonneg
      have V : (2 * R + 3 : ℝ) ^ 4 ≤ #(touching R y) := by
        have := card_ball_ge y (R + 1) (by omega)
        calc (2 * R + 3 : ℝ) ^ 4 = ((2 * (R + 1) + 1) ^ 4 : ℕ) := by push_cast; ring
          _ ≤ _ := by exact_mod_cast this
      have t : ∀ i, crowd R y (up (fun i : Site P => ball i R) (fun i => thick (ball i R)) i E) ^ gentle c₀ -
          S ^ gentle c₀ ≤ if i ∈ occupied R E then S ^ gentle c₀ / S * (gentle c₀ * (16 * Real.exp 1)) * far R i y
            else 0 := fun i => by
        by_cases hE : Disjoint E (thick (ball i R))
        · have : up (fun i : Site P => ball i R) (fun i => thick (ball i R)) i E = E := if_pos hE
          rw [this, sub_self]
          split_ifs
          · have := (far_pos R i y).le; have := Real.rpow_nonneg S0 (gentle c₀); positivity
          · exact le_rfl
        · have hi := meets_occupied hE
          rw [if_pos hi]
          have Sp : 0 < S := by
            have := (far_pos R i y).trans_le (crowd_ge (y := y) hP hi)
            exact pos_of_mul_pos_right this q0.le
          have f0 := (far_pos R i y).le
          have b1 : crowd R y (up (fun i : Site P => ball i R) (fun i => thick (ball i R)) i E) ^ gentle c₀ ≤
              S ^ gentle c₀ * (1 + gentle c₀ * (16 * Real.exp 1 * far R i y / S)) := by
            refine (Real.rpow_le_rpow crowd_nonneg (one y i E hE) α0.le).trans ?_
            have : S + 16 * Real.exp 1 * far R i y = S * (1 + 16 * Real.exp 1 * far R i y / S) := by field_simp
            rw [← hS, this, Real.mul_rpow S0 (by positivity)]
            exact mul_le_mul_of_nonneg_left (rpow_one_add_le_one_add_mul_self
              (by have : 0 ≤ 16 * Real.exp 1 * far R i y / S := by positivity
                  linarith) α0.le α1) (Real.rpow_nonneg S0 _)
          calc _ ≤ S ^ gentle c₀ * (1 + gentle c₀ * (16 * Real.exp 1 * far R i y / S)) - S ^ gentle c₀ :=
                sub_le_sub_right b1 _
            _ = _ := by ring
      refine (sum_le_sum fun i _ => t i).trans ?_
      rw [← sum_mem_ite, ← mul_sum]
      have e1 : ∑ i ∈ occupied R E, far R i y = (2 * R + 3 : ℝ) ^ 4 * S := by
        rw [hS]; unfold crowd; field_simp
      rw [e1]
      have p0 := Real.rpow_nonneg S0 (gentle c₀)
      have c1 : S ^ gentle c₀ / S * S ≤ S ^ gentle c₀ := by
        rcases S0.eq_or_lt with h | h
        · rw [← h, mul_zero]; exact Real.rpow_nonneg le_rfl _
        · rw [div_mul_cancel₀ _ h.ne']
      have k0 : 0 ≤ 16 * Real.exp 1 * gentle c₀ := by positivity
      calc _ = 16 * Real.exp 1 * gentle c₀ * (2 * R + 3) ^ 4 * (S ^ gentle c₀ / S * S) := by ring
        _ ≤ 16 * Real.exp 1 * gentle c₀ * (2 * R + 3) ^ 4 * S ^ gentle c₀ :=
            mul_le_mul_of_nonneg_left c1 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left V k0) p0
    fast := fun y i E => by
      have S0 : 0 ≤ crowd R y E := crowd_nonneg
      rw [← Real.mul_rpow (by positivity) S0]
      refine Real.rpow_le_rpow crowd_nonneg ?_ α0.le
      by_cases hE : Disjoint E (thick (ball i R))
      · have : up (fun i : Site P => ball i R) (fun i => thick (ball i R)) i E = E := if_pos hE
        rw [this]
        exact le_mul_of_one_le_left S0 (by nlinarith)
      · have b2 := crowd_ge (y := y) hP (meets_occupied hE)
        refine (one y i E hE).trans ?_
        have := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 16 * Real.exp 1 by positivity)
        linarith
    seen := fun i E hE j hj => by
      have b2 := crowd_ge (y := j) hP (meets_occupied hE)
      have b3 := far_le (R := R) (x := i) (z := j) ((l1_le (n := R + 2) fun a => by
        rw [cdist_comm]; exact mem_ball.1 hj a).trans (by omega)) j
      have e1 : far R j j = 1 := by simp [far, l1, cdist]
      rw [e1] at b3
      rw [← Real.mul_rpow (by positivity) crowd_nonneg]
      refine Real.one_le_rpow ?_ α0.le
      have := mul_le_mul_of_nonneg_left b2 q0.le
      linarith
    far := fun y j hj E => by
      rw [← Real.mul_rpow (by positivity) crowd_nonneg]
      refine Real.rpow_le_rpow crowd_nonneg ((crowd_far hj).trans ?_) α0.le
      exact mul_le_mul_of_nonneg_right (by nlinarith) crowd_nonneg
    sum_le := fun y E => (Real.rpow_le_rpow crowd_nonneg crowd_le_sum α0.le).trans
      (rpow_sum_le _ _ (fun x => mul_nonneg q0.le (far_pos _ _ _).le) α0 α1)
    sum := fun y => by
      have e1 : ∀ x : Site P, (Real.exp 1 * far R x y) ^ gentle c₀ =
          Real.exp 1 ^ gentle c₀ * Real.exp (-(gentle c₀ * (8 * R + 12 : ℝ)⁻¹ * l1 x y)) := fun x => by
        rw [Real.mul_rpow q0.le (far_pos _ _ _).le]; unfold far
        congr 1
        rw [← Real.exp_mul]; congr 1; ring
      simp_rw [e1]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (torus_sum (by positivity) y) (by positivity) }

section Relax
variable {T X : Type*} [Fintype T] [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsProbabilityMeasure μ]
  {cell : T → Site P} {w : Weight T μ} {h : Site P → (T → X) → ℝ}

/-- **Graded contraction and healing give relaxation on a torus**, if the mean of `φ` is below `δ / (amplify R c₀ * B)`.
There is no level `K`. -/
theorem graded_torus {R : ℕ} (hP : 2 * R + 3 ≤ (P : ℕ))
    (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    (pos : ∀ i U, 0 < w.toFun U → 0 < ∫ W, w.toFun (glue cell (ball i R) U W) ∂(Measure.pi fun _ : T => μ))
    (rough : ∀ y, Rough (h y)) (near : ReadsNear cell h) {B δ φ₀ c₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify R c₀ * B * φ₀ ≤ δ)
    (h1 : GradedContracts μ cell w.toFun (fun i : Site P => ball i R) (fun i => thick (ball i R))
      (fun i => ball i (R + 2)) h δ φ₀)
    (h2 : Heals μ cell w.toFun (fun i : Site P => ball i R) (touching R) (Reaches R) h B c₀) :
    Relaxes w s (healRate δ c₀) := by
  have u : 0 < 1 - c₀ := by linarith
  have W0 := weights_pos R hc1
  have α0 := gentle_pos hc1
  have q0 := Real.exp_pos (1 : ℝ)
  have q2 := Real.exp_one_gt_d9
  let e := front P R hP hc hc1
  -- all the factors with the small power are close to one
  have loss : e.lift * e.κ * Real.exp 1 ^ gentle c₀ ≤ 1 + (1 - c₀) / 8 := by
    show (1 + 16 * Real.exp 1 ^ 2) ^ gentle c₀ * (Real.exp 1 ^ 2) ^ gentle c₀ * Real.exp 1 ^ gentle c₀ ≤ _
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) q0.le]
    have b1 : (1 + 16 * Real.exp 1 ^ 2) * Real.exp 1 ^ 2 * Real.exp 1 ≤ Real.exp 1 ^ 8 := by
      have c1 : (19 : ℝ) ≤ Real.exp 1 ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (a := (2.7 : ℝ)) (by norm_num) (by linarith) 3)
      have c2 : (7 : ℝ) ≤ Real.exp 1 ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (a := (2.7 : ℝ)) (by norm_num) (by linarith) 2)
      have c3 : 1 + 16 * Real.exp 1 ^ 2 ≤ Real.exp 1 ^ 5 := by
        have : Real.exp 1 ^ 5 = Real.exp 1 ^ 3 * Real.exp 1 ^ 2 := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_right c1 (show 0 ≤ Real.exp 1 ^ 2 by positivity)
        linarith
      calc _ ≤ Real.exp 1 ^ 5 * Real.exp 1 ^ 2 * Real.exp 1 := by gcongr
        _ = _ := by ring
    have b2 : Real.exp 1 ^ 8 = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    refine (Real.rpow_le_rpow (by positivity) b1 α0.le).trans ?_
    rw [b2, ← Real.exp_mul]
    have b3 : 8 * gentle c₀ ≤ (1 - c₀) / 16 := by
      unfold gentle
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have b4 := Real.abs_exp_sub_one_le (x := 8 * gentle c₀) (by rw [abs_of_pos (by positivity)]; linarith)
    rw [abs_of_pos (show 0 < 8 * gentle c₀ by positivity)] at b4
    linarith [(abs_le.1 b4).2]
  have q1 : 1 ≤ Real.exp 1 ^ gentle c₀ := Real.one_le_rpow (Real.one_le_exp zero_le_one) α0.le
  have lk0 : 0 ≤ e.lift * e.κ := mul_nonneg e.lift_nonneg e.κ_nonneg
  have loss' : e.lift * e.κ ≤ 1 + (1 - c₀) / 8 := (le_mul_of_one_le_right lk0 q1).trans loss
  have eε : e.ε = (1 - c₀) / 4 := by
    show 16 * Real.exp 1 * gentle c₀ = _
    unfold gentle; field_simp; norm_num
  have eW : e.W = Real.exp 1 ^ gentle c₀ * weights R c₀ := rfl
  have lift0 : 0 < e.lift := by
    show 0 < (1 + 16 * Real.exp 1 ^ 2) ^ gentle c₀
    positivity
  refine graded_relaxes e (fun i => subset_thick _) s (fun i U hU => (s i).Z_pos (pos i U hU)) rough hB hδ hc1
    (fun y i hi W W' hW => near y W W' fun d hd => hW d fun hd' => hi ?_) h1 h2
    (fun z => ⟨z, mem_ball.2 fun a => by simp [cdist]⟩) (fun y => ⟨y, mem_ball.2 fun a => by simp [cdist]⟩) ?_ ?_ ?_
  · refine mem_ball.2 fun a => ?_
    have := ball_near (mem_ball_comm.1 hd') (mem_ball_comm.1 hd) a
    omega
  · rw [eε]
    have := mul_le_mul_of_nonneg_right loss' hc
    nlinarith
  · rw [eW]; positivity
  · have a1 : e.lift * e.κ * e.W ≤ 3 / 2 * weights R c₀ := by
      rw [eW, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (loss.trans (by linarith)) W0.le
    have a2 : 24 * weights R c₀ * B * φ₀ ≤ (1 - c₀) * δ := by
      have : amplify R c₀ * B * φ₀ = 24 * weights R c₀ * B * φ₀ / (1 - c₀) := by unfold amplify; ring
      rw [this, div_le_iff₀ u] at small
      linarith
    have a3 := mul_le_mul_of_nonneg_right a1 (mul_nonneg hB.le hφ)
    linarith

end Relax

end YangMills.LocalBox
