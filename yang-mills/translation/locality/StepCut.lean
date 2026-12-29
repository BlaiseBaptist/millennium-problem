import YM.FullVolume.Table.Vars

/-! # Cutting a state of the published recursion by the size of the supports

The published norm of a state (`Show`, `YM/FullVolume/Table/Tabs.lean`) weighs a label by
`exp (κ · coverNumber)`. Here labels are selected by the size of their support (`pick`). The selection
keeps all structural properties and never raises the bounds. If the bounds hold with a larger exponent
`κ + θ`, the labels of size at least `s` have norm at most `exp (-θ s)` (`rest_state`), both for the regular
part, which is measured with field derivatives, and for the large-field part `K`. The correction of
the coupling changes by the same amount (`delta_cut`).

A larger exponent is needed: at the exponent of the norm itself nothing is gained. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Step
open YM YM.Lattice YM.RG YM.Wilson YM.FullVolume.Urns YM.AnalyticBridge.VerifiedReset
open YM.AnalyticBridge.VerifiedReset.Averaging YM.PhysicalNext.Repeat.Apse
open scoped Classical

variable {G : Gauge} {n : Side} {p : BudgetPoint} {A : Activities G n}

/-- The same budget with exponent larger by `θ`. -/
def heavier (p : BudgetPoint) (θ : ℝ) (hθ : 0 ≤ θ) : BudgetPoint :=
  { p with supportExponent := p.supportExponent + θ
           exponent_pos := by have := p.exponent_pos; linarith }

/-- Keep the regular labels in `P` and the large-field labels in `Q`; set the others to zero. -/
def pick (P Q : ℕ → Prop) (A : Activities G n) : Activities G n :=
  { A with E := fun i => if P i then A.E i else fun _ => 0
           K := fun i => if Q i then A.K i else fun _ => 0 }

variable {P Q : ℕ → Prop}

theorem pick_E_pos {i : ℕ} (h : P i) : (pick P Q A).E i = A.E i := if_pos h
theorem pick_E_neg {i : ℕ} (h : ¬ P i) : (pick P Q A).E i = fun _ => 0 := if_neg h
theorem pick_K_pos {i : ℕ} (h : Q i) : (pick P Q A).K i = A.K i := if_pos h
theorem pick_K_neg {i : ℕ} (h : ¬ Q i) : (pick P Q A).K i = fun _ => 0 := if_neg h

theorem pick_regular (h : A.RegularFamily p) : (pick P Q A).RegularFamily p := by
  refine ⟨fun i => ?_, fun i => ?_, fun i hi x y hx hy => ?_⟩
  · change p.Regular _ (if P i then A.E i else fun _ => 0)
    split
    · exact h.smooth i
    · exact reg_const 0
  · change (if P i then A.E i else fun _ => 0) 1 = 0
    split
    · exact h.at_flat i
    · rfl
  · change logHessian (if P i then A.E i else fun _ => 0) x y = 0
    split
    · exact h.vanish i hi x y hx hy
    · exact hessian_zero 0 x y

theorem pick_forced (h : A.ForcedFamily p) : (pick P Q A).ForcedFamily p := by
  refine ⟨fun i => ?_, h.symtest, fun i => ?_, h.meas_test, fun i => ?_, h.reads_test, fun i U hU => ?_⟩
  · change GaugeInvariant (if Q i then A.K i else fun _ => 0)
    split
    · exact h.sym i
    · exact fun _ _ => rfl
  · change Measurable (if Q i then A.K i else fun _ => 0)
    split
    · exact h.meas i
    · exact measurable_const
  · change UsesFinal _ _ (if Q i then A.K i else fun _ => 0)
    split
    · exact h.reads i
    · exact fun _ _ _ _ => rfl
  · refine h.permit i U fun h0 => hU ?_
    change (if Q i then A.K i else fun _ => 0) U = 0
    split
    · exact h0
    · rfl

/-- **Cut of the regular part**, in the norm with field derivatives. With `θ = 0` nothing is raised; with
`θ > 0` the labels of size at least `s` gain `exp (-θ s)`. -/
theorem pick_E {θ b : ℝ} {s : ℕ} (hθ : 0 ≤ θ) (hP : ∀ i, P i → s ≤ coverNumber p.B (A.reg i).support)
    (h : A.EBound (heavier p θ hθ) b) : (pick P Q A).EBound p (Real.exp (-(θ * s)) * b) := by
  obtain ⟨u, hu, hs⟩ := h
  refine ⟨fun i => if P i then u i else 0, fun i => ?_, fun x => ?_⟩
  · change p.supBounds _ _ (if P i then A.E i else fun _ => 0) (if P i then u i else 0)
    split
    · exact hu i
    · exact sup_le (sup_const 0) abs_zero.le
  · refine Extra.Iteration.Cost.mono (Extra.Iteration.Cost.scale (hs x) (Real.exp (-(θ * s))) (Real.exp_pos _).le) (fun i => ?_) fun i => ?_
    · split
      · refine mul_nonneg (Real.exp_pos _).le ?_
        dsimp only; split
        · exact (hu i).1
        · exact le_rfl
      · exact le_rfl
    · change (if (A.reg i).site = x then p.mass (A.reg i).support (if P i then u i else 0) else 0) ≤ _
      have h0 := (hu i).1
      by_cases hx : (A.reg i).site = x
      · rw [if_pos hx, if_pos hx]
        by_cases hi : P i
        · rw [if_pos hi]
          have h1 : (s : ℝ) ≤ coverNumber p.B (A.reg i).support := by exact_mod_cast hP i hi
          unfold BudgetPoint.mass heavier
          rw [← mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h0
          have := mul_le_mul_of_nonneg_left h1 hθ
          simp only; linarith
        · rw [if_neg hi]
          unfold BudgetPoint.mass
          rw [mul_zero]; positivity
      · rw [if_neg hx, if_neg hx, mul_zero]

/-- **Cut of the large-field part `K`**, in its weighted norm. -/
theorem pick_K {θ b : ℝ} {s : ℕ} (hθ : 0 ≤ θ)
    (hQ : ∀ i, Q i → s ≤ coverNumber p.B (A.forced i).support)
    (h : A.KBound (heavier p θ hθ) b) : (pick P Q A).KBound p (Real.exp (-(θ * s)) * b) := by
  obtain ⟨u, hu, hs⟩ := h
  refine ⟨fun i => if Q i then u i else 0, fun i => ⟨?_, fun U => ?_⟩, fun x => ?_⟩
  · dsimp only; split
    · exact (hu i).1
    · exact le_rfl
  · change ‖(if Q i then A.K i else fun _ => 0) U‖ ≤ if Q i then u i else 0
    split
    · exact (hu i).2 U
    · exact norm_zero.le
  · refine Extra.Iteration.Cost.mono (Extra.Iteration.Cost.scale (hs x) (Real.exp (-(θ * s))) (Real.exp_pos _).le) (fun i => ?_) fun i => ?_
    · split
      · refine mul_nonneg (Real.exp_pos _).le ?_
        dsimp only; split
        · exact (hu i).1
        · exact le_rfl
      · exact le_rfl
    · change (if x ∈ (A.forced i).support then p.mass (A.forced i).support (if Q i then u i else 0) else 0) ≤ _
      have h0 := (hu i).1
      by_cases hx : x ∈ (A.forced i).support
      · rw [if_pos hx, if_pos hx]
        by_cases hi : Q i
        · rw [if_pos hi]
          have h1 : (s : ℝ) ≤ coverNumber p.B (A.forced i).support := by exact_mod_cast hQ i hi
          unfold BudgetPoint.mass heavier
          rw [← mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h0
          have := mul_le_mul_of_nonneg_left h1 hθ
          simp only; linarith
        · rw [if_neg hi]
          unfold BudgetPoint.mass
          rw [mul_zero]; positivity
      · rw [if_neg hx, if_neg hx, mul_zero]

theorem heavier_zero (p : BudgetPoint) : heavier p 0 le_rfl = p := by
  cases p; simp [heavier]

/-- Selecting labels does not raise the bounds. -/
theorem pick_bounds {b k : ℝ} (hE : A.EBound p b) (hK : A.KBound p k) :
    (pick P Q A).EBound p b ∧ (pick P Q A).KBound p k := by
  constructor
  · have h := pick_E (P := P) (Q := Q) (s := 0) le_rfl (fun _ _ => Nat.zero_le _)
      ((heavier_zero p).symm ▸ hE)
    simpa using h
  · have h := pick_K (P := P) (Q := Q) (s := 0) le_rfl (fun _ _ => Nat.zero_le _)
      ((heavier_zero p).symm ▸ hK)
    simpa using h

/-! ## States -/

variable {S : Price G n}

/-- The labels of a state. -/
def pickM (P Q : ℕ → Prop) (R : MatrixP G n) : MatrixP G n :=
  (fun i => if P i then R.1 i else fun _ => 0, fun i => if Q i then R.2 i else fun _ => 0)

theorem issue_pick (R : MatrixP G n) : issue p (pickM P Q R) = pick P Q (issue p R) := rfl

theorem pick_cash {R : MatrixP G n} {b k : ℝ} (h : Cash p R b k) : Cash p (pickM P Q R) b k := by
  obtain ⟨h1, h2⟩ := pick_bounds (P := P) (Q := Q) h.2.2.1 h.2.2.2
  exact ⟨pick_regular h.1, pick_forced h.2.1, h1, h2⟩

/-- Selection of labels, on states. -/
def pickS (P Q : ℕ → Prop) (f : Show S) : Show S :=
  Show.peek.symm ⟨pickM P Q (Show.peek f).val, by
    obtain ⟨u, v, h⟩ := (Show.peek f).property
    exact ⟨u, v, pick_cash h⟩⟩

theorem proper_pick (f : Show S) : (pickS P Q f).proper = pick P Q f.proper := rfl

/-- Selecting labels does not raise the norm. -/
theorem norm_pick_le (f : Show S) : ‖pickS P Q f‖ ≤ ‖f‖ :=
  (Show.budget _ _).2 (pick_cash ((Show.budget f ‖f‖).1 le_rfl))

/-- What is left out is the selection of the other labels. -/
theorem sub_pick (f : Show S) : f - pickS P Q f = pickS (fun i => ¬ P i) (fun i => ¬ Q i) f := by
  apply Show.peek.injective
  apply Subtype.ext
  rw [map_sub]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change f.proper.E i - (pick P Q f.proper).E i =
      (pick (fun i => ¬ P i) (fun i => ¬ Q i) f.proper).E i
    by_cases h : P i
    · rw [pick_E_pos h, pick_E_neg (not_not.2 h), sub_self]; rfl
    · rw [pick_E_neg h, pick_E_pos h]; exact sub_zero _
  · change f.proper.K i - (pick P Q f.proper).K i =
      (pick (fun i => ¬ P i) (fun i => ¬ Q i) f.proper).K i
    by_cases h : Q i
    · rw [pick_K_pos h, pick_K_neg (not_not.2 h), sub_self]; rfl
    · rw [pick_K_neg h, pick_K_pos h]; exact sub_zero _

/-- Labels of size below `s`. -/
def smallE (G : Gauge) (n : Side) (p : BudgetPoint) (s i : ℕ) : Prop :=
  coverNumber p.B ((layout G n p).reg i).support < s
def smallK (G : Gauge) (n : Side) (p : BudgetPoint) (s i : ℕ) : Prop :=
  coverNumber p.B ((layout G n p).hard i).support < s

/-- **The cut of a state**: the labels of size below `s`. -/
def cutS (s : ℕ) (f : Show S) : Show S := pickS (smallE G n S.p s) (smallK G n S.p s) f

theorem norm_cut_le (s : ℕ) (f : Show S) : ‖cutS s f‖ ≤ ‖f‖ := norm_pick_le f

/-- **The rest of a state is small if the state is bounded with a larger exponent.** -/
theorem rest_state (s : ℕ) (f : Show S) {θ v : ℝ} (hθ : 0 ≤ θ)
    (hE : f.proper.EBound (heavier S.p θ hθ) (v * S.b))
    (hK : f.proper.KBound (heavier S.p θ hθ) (v * S.k)) :
    ‖f - cutS s f‖ ≤ Real.exp (-(θ * s)) * v := by
  have e : f - cutS s f = pickS (fun i => ¬ smallE G n S.p s i) (fun i => ¬ smallK G n S.p s i) f :=
    sub_pick f
  rw [e]
  refine (Show.budget _ _).2 ?_
  have h := (Show.budget f ‖f‖).1 le_rfl
  have h1 := pick_E (A := f.proper) (P := fun i => ¬ smallE G n S.p s i)
    (Q := fun i => ¬ smallK G n S.p s i) hθ (fun i hi => not_lt.1 hi) hE
  have h2 := pick_K (A := f.proper) (P := fun i => ¬ smallE G n S.p s i)
    (Q := fun i => ¬ smallK G n S.p s i) hθ (fun i hi => not_lt.1 hi) hK
  rw [← mul_assoc] at h1 h2
  exact ⟨pick_regular h.1, pick_forced h.2.1, h1, h2⟩

/-! ## The correction of the coupling -/

theorem projection_zero (hG : G.Simple) (a : RegularAddress n) (i j : PlaqAxes) :
    projection a (fun _ : Config G n => (0 : ℝ)) i j = 0 := by
  let q : BudgetPoint := ⟨2, 6, 1, 1, 1, le_rfl, le_rfl, one_pos, one_pos, one_pos, le_rfl⟩
  have h := projection_bound (p := q) a hG (reg_const 0) (sup_const 0) i j
  have h1 : |projection a (fun _ : Config G n => (0 : ℝ)) i j| ≤ 0 := by simpa [q] using h
  exact abs_nonpos_iff.1 h1

/-- **The correction of the coupling is local.** It changes by at most the bound on the labels left out,
in the units of the coupling. For any family of activities, so also before the output is relabelled. -/
theorem delta_cut (hG : G.Simple) {b c θ : ℝ} {s : ℕ} (hθ : 0 ≤ θ) (h : Projects A p c)
    (hE : A.EBound (heavier p θ hθ) b) :
    p.threshold ^ 2 *
      |delta A - delta (pick (fun i => coverNumber p.B (A.reg i).support < s) Q A)| ≤
        Real.exp (-(θ * s)) * b := by
  set P : ℕ → Prop := fun i => coverNumber p.B (A.reg i).support < s
  have reg (P' : ℕ → Prop) (i : ℕ) : p.Regular ((pick P' Q A).reg i).support ((pick P' Q A).E i) := by
    change p.Regular (A.reg i).support (if P' i then A.E i else fun _ => 0)
    split
    · exact h.regular i
    · exact reg_const 0
  have h1 : Projects (pick P Q A) p (Real.exp (-(θ * (0 : ℕ))) * b) :=
    ⟨reg P, pick_E hθ (fun _ _ => Nat.zero_le _) hE⟩
  have h2 : Projects (pick (fun i => ¬ P i) Q A) p (Real.exp (-(θ * s)) * b) :=
    ⟨reg _, pick_E hθ (fun i hi => not_lt.1 hi) hE⟩
  have key : delta A - delta (pick P Q A) = delta (pick (fun i => ¬ P i) Q A) := by
    rw [sub_eq_iff_eq_add]
    unfold delta total
    rw [← (h2.seriesAt hG _ _ _).tsum_add (h1.seriesAt hG _ _ _)]
    refine tsum_congr fun i => ?_
    unfold censusAt
    have e1 (P' : ℕ → Prop) : (pick P' Q A).reg i = A.reg i := rfl
    rw [e1, e1]
    by_cases hi : P i
    · rw [pick_E_neg (P := fun i => ¬ P i) (not_not.2 hi), pick_E_pos hi, projection_zero hG]; simp
    · rw [pick_E_pos (P := fun i => ¬ P i) hi, pick_E_neg hi, projection_zero hG]; simp
  rw [key]
  exact delta_bound hG h2

end YangMills.Locality.Step

#print axioms YangMills.Locality.Step.rest_state
#print axioms YangMills.Locality.Step.delta_cut
