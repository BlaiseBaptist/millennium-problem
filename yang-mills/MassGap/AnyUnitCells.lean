import MassGap.ScepticUnit

/-! # A torus divided into any number of cells

**The mass gap is not proved.** `shareCell l Q` divides the `l` positions on each axis into `Q ≤ l` consecutive cells whose sizes differ by
at most one. `Q` need not divide `l`. The proofs behind the box criteria use of the cells only that neighbours go to neighbours (`Close`).

* `shareCell_close`: so do these cells; `shareCell_near`: the same for cells made of cells;
* `splitCells`: the Markov property of the Wilson weight, for any `Close` cells;
* `shareCell_mul`: with `Q ∣ l` these are the old cells `cellOf`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset
open YangMills.Transfer

variable {g : GaugeGroup} {l Q : ℕ+}

/-- The cell of a position: the floor of `x * Q / l`. -/
def share (l Q : ℕ+) (x : ZMod l.val) : ZMod Q.val := ((x.val * (Q : ℕ) / (l : ℕ) : ℕ) : ZMod Q.val)

/-- The cell of a site. -/
def shareCell (l Q : ℕ+) (x : Site l) : Site Q := fun a => share l Q (x a)

/-- The cell of a link. -/
def shareLink (l Q : ℕ+) (e : Site l × Axis) : Site Q := shareCell l Q e.1

theorem share_intCast {x : ZMod l.val} {t : ℤ} (h : x = (t : ZMod l.val)) :
    share l Q x = ((t * (Q : ℕ) / (l : ℕ) : ℤ) : ZMod Q.val) := by
  have hl : ((l : ℕ) : ℤ) ≠ 0 := by exact_mod_cast l.ne_zero
  have h1 : ((x.val : ℕ) : ℤ) = t % (l : ℕ) := by rw [h, ZMod.val_intCast]
  have h2 : ((x.val * (Q : ℕ) / (l : ℕ) : ℕ) : ℤ) = t * (Q : ℕ) / (l : ℕ) - (Q : ℕ) * (t / (l : ℕ)) := by
    rw [Int.natCast_div, Nat.cast_mul, h1, Int.emod_def,
      show (t - (l : ℕ) * (t / (l : ℕ))) * ((Q : ℕ) : ℤ) = t * (Q : ℕ) + (l : ℕ) * (-((Q : ℕ) * (t / (l : ℕ)))) by ring,
      Int.add_mul_ediv_left _ _ hl]
    ring
  show ((x.val * (Q : ℕ) / (l : ℕ) : ℕ) : ZMod Q.val) = _
  rw [← Int.cast_natCast (R := ZMod Q.val), h2]
  push_cast
  rw [show ((Q : ℕ) : ZMod Q.val) = 0 from ZMod.natCast_self _, zero_mul, sub_zero]

theorem share_zero : share l Q 0 = 0 := by simp [share]

/-- The cell of the position half way round. -/
theorem share_half {m : ℕ} (hm : 0 < m) (hl : (l : ℕ) = 2 * m) : share l Q ((m : ℕ) : ZMod l.val) = (((Q : ℕ) / 2 : ℕ) : ZMod Q.val) := by
  have : ((m : ℕ) : ZMod l.val).val = m := ZMod.val_natCast_of_lt (show m < (l : ℕ) by omega)
  rw [share, this, hl, mul_comm 2 m, Nat.mul_div_mul_left _ _ hm]

/-- Positions at distance `ε ≤ 1` have cells at distance at most one. -/
theorem share_step (hQ : (Q : ℕ) ≤ l) {x y : ZMod l.val} {t ε ε' : ℤ} (hx : x = ((t + ε : ℤ) : ZMod l.val))
    (hy : y = ((t + ε' : ℤ) : ZMod l.val)) (h : ε = 0 ∨ ε = 1) (h' : ε' = 0 ∨ ε' = 1) : cdist (share l Q x) (share l Q y) ≤ 1 := by
  rw [share_intCast hx, share_intCast hy]
  refine (cdist_le_of_eq (Int.cast_sub _ _).symm).trans ?_
  have hl : (0 : ℤ) < (l : ℕ) := by exact_mod_cast l.pos
  have q0 : (0 : ℤ) < (Q : ℕ) := by exact_mod_cast Q.pos
  have q1 : ((Q : ℕ) : ℤ) ≤ (l : ℕ) := by exact_mod_cast hQ
  have key : ∀ e : ℤ, e = 0 ∨ e = 1 → t * (Q : ℕ) / (l : ℕ) ≤ (t + e) * (Q : ℕ) / (l : ℕ) ∧
      (t + e) * (Q : ℕ) / (l : ℕ) ≤ t * (Q : ℕ) / (l : ℕ) + 1 := fun e he => by
    refine ⟨Int.ediv_le_ediv hl (by rcases he with rfl | rfl <;> nlinarith), ?_⟩
    have : (t + e) * (Q : ℕ) / (l : ℕ) ≤ (t * (Q : ℕ) + (l : ℕ) * 1) / (l : ℕ) :=
      Int.ediv_le_ediv hl (by rcases he with rfl | rfl <;> nlinarith)
    rwa [Int.add_mul_ediv_left _ _ hl.ne'] at this
  have := key ε h; have := key ε' h'
  omega

/-- Neighbours go to neighbours: the links of a plaquette lie in equal or neighbouring cells. -/
def Close (c : Site l → Site Q) : Prop := ∀ (p : Site l × Directions) (x y : Site l), x ∈ corners p → y ∈ corners p → c x ∈ ball (c y) 1

theorem corner_coord (p : Site l × Directions) {z : Site l} (hz : z ∈ corners p) (a : Axis) :
    ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧ z a = (((p.1 a).val + ε : ℤ) : ZMod l.val) := by
  have h0 : p.1 a = (((p.1 a).val : ℤ) : ZMod l.val) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [corners, mem_insert, mem_singleton] at hz
  have one : ∀ i : Axis, ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧ (p.1 + Pi.single i 1 : Site l) a =
      (((p.1 a).val + ε : ℤ) : ZMod l.val) := fun i => by
    by_cases hi : a = i
    · subst hi
      exact ⟨1, Or.inr rfl, by rw [Int.cast_add, ← h0, Pi.add_apply, Pi.single_eq_same, Int.cast_one]⟩
    · exact ⟨0, Or.inl rfl, by rw [add_zero, ← h0, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]⟩
  rcases hz with rfl | rfl | rfl
  · exact ⟨0, Or.inl rfl, by rw [add_zero]; exact h0⟩
  · exact one _
  · exact one _

theorem shareCell_close (hQ : (Q : ℕ) ≤ l) : Close (shareCell l Q) := fun p x y hx hy => mem_ball.2 fun a => by
  obtain ⟨ε, h, e⟩ := corner_coord p hx a
  obtain ⟨ε', h', e'⟩ := corner_coord p hy a
  exact share_step hQ e e' h h'

/-- Neighbouring cells lie in neighbouring cells of cells. -/
theorem shareCell_near (hQ : (Q : ℕ) ≤ l) {x y : Site l} (h : x ∈ ball y 1) : shareCell l Q x ∈ ball (shareCell l Q y) 1 := by
  refine mem_ball.2 fun a => ?_
  have h1 := mem_ball.1 h a
  have ex : x a = y a + (((x a - y a).valMinAbs : ℤ) : ZMod l.val) := by rw [ZMod.coe_valMinAbs]; ring
  have ey : y a = (((y a).val : ℤ) : ZMod l.val) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  unfold cdist at h1
  set v : ℤ := (x a - y a).valMinAbs
  have ex' : x a = (((y a).val + v : ℤ) : ZMod l.val) := by rw [Int.cast_add, ← ey]; exact ex
  rcases (show v = 0 ∨ v = 1 ∨ v = -1 by omega) with hv | hv | hv
  · exact share_step hQ (t := (y a).val) ex' (ε' := 0) (by rw [add_zero]; exact ey) (Or.inl hv) (Or.inl rfl)
  · exact share_step hQ (t := (y a).val) ex' (ε' := 0) (by rw [add_zero]; exact ey) (Or.inr hv) (Or.inl rfl)
  · exact share_step hQ (t := (y a).val - 1) (ε := 0) (ε' := 1) (by rw [ex', hv]; congr 1; ring) (by rw [sub_add_cancel]; exact ey)
      (Or.inl rfl) (Or.inr rfl)

theorem shareCell_ball (hQ : (Q : ℕ) ≤ l) {c : Site l} : ∀ {r : ℕ} {x : Site l}, x ∈ ball c r → shareCell l Q x ∈ ball (shareCell l Q c) r := by
  intro r x hx
  refine mem_ball.2 fun a => ?_
  suffices H : ∀ (r : ℕ) (u v : ZMod l.val), cdist u v ≤ r → cdist (share l Q u) (share l Q v) ≤ r from H r _ _ (mem_ball.1 hx a)
  intro r
  induction r with
  | zero =>
    intro u v h
    have : u = v := by
      have h0 : (u - v).valMinAbs = 0 := Int.natAbs_eq_zero.1 (Nat.le_zero.1 h)
      exact sub_eq_zero.1 ((ZMod.valMinAbs_eq_zero _).1 h0)
    rw [this]; simp [cdist]
  | succ r ih =>
    intro u v h
    by_cases h' : cdist u v ≤ r
    · exact (ih u v h').trans (Nat.le_succ r)
    unfold cdist at h h'
    set w : ℤ := (u - v).valMinAbs with hw
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℤ, s.natAbs = 1 ∧ (w - s).natAbs = r := by
      rcases le_total 0 w with h0 | h0
      · exact ⟨1, rfl, by omega⟩
      · exact ⟨-1, rfl, by omega⟩
    have e1 : u - v = (w : ZMod l.val) := (ZMod.coe_valMinAbs _).symm
    have near : cdist (share l Q u) (share l Q (u - (s : ZMod l.val))) ≤ 1 := by
      have := mem_ball.1 (shareCell_near hQ (x := fun _ => u) (y := fun _ => u - (s : ZMod l.val)) (mem_ball.2 fun _ => by
        refine (cdist_le_of_eq (m := s) (by ring)).trans hs.le)) a
      exact this
    have rest := ih (u - (s : ZMod l.val)) v ((cdist_le_of_eq (m := w - s) (by push_cast; rw [← e1]; ring)).trans hs'.le)
    exact (cdist_triangle _ (share l Q (u - (s : ZMod l.val))) _).trans (by omega)

/-- With `Q ∣ l` the cells are the old ones. -/
theorem shareCell_mul (P D : ℕ+) : shareCell (P * D) P = cellOf P D := by
  funext x a
  show ((((x a).val * (P : ℕ) / ((P * D : ℕ+) : ℕ) : ℕ)) : ZMod P.val) = (((x a).val / (D : ℕ) : ℕ) : ZMod P.val)
  congr 1
  calc (x a).val * (P : ℕ) / ((P * D : ℕ+) : ℕ) = (P : ℕ) * (x a).val / ((P : ℕ) * (D : ℕ)) :=
        congrArg₂ (· / ·) (mul_comm _ _) (PNat.mul_coe P D)
    _ = _ := Nat.mul_div_mul_left _ _ P.pos

theorem shareLink_mul (P D : ℕ+) : shareLink (P * D) P = linkCell P D := by
  funext e; exact congrFun (shareCell_mul P D) e.1

theorem shareCell_self (P : ℕ+) (x : Site P) : shareCell P P x = x := by
  funext a
  show (((x a).val * (P : ℕ) / (P : ℕ) : ℕ) : ZMod P.val) = x a
  rw [Nat.mul_div_cancel _ P.pos, ZMod.natCast_zmod_val]

/-- **The Markov property of the Wilson weight**, for any `Close` cells. The proof is that of `splitWilson`. -/
def splitCells {c : Site l → Site Q} (hc : Close c) (β : ℝ) (Y : Finset (Site Q)) :
    Split (fun e : Site l × Axis => c e.1) (boltzmann (g := g) (l := l) β) Y (thick Y) := by
  let A : Set (Site l × Directions) := {p | ∃ x ∈ corners p, c x ∈ Y}
  exact
  { inner := partDensity β A
    outer := partDensity β Aᶜ
    inner_meas := haveI := borel_configuration (g := g) l
      (continuous_partDensity β A).measurable
    outer_meas := haveI := borel_configuration (g := g) l
      (continuous_partDensity β Aᶜ).measurable
    inner_nonneg := fun _ => (Real.exp_pos _).le
    outer_nonneg := fun _ => (Real.exp_pos _).le
    inner_bdd := bdd_of_continuous (continuous_partDensity β A)
    outer_bdd := bdd_of_continuous (continuous_partDensity β Aᶜ)
    eq := fun U => by
      unfold boltzmann partDensity
      rw [← Real.exp_add, ← mul_add, energy_eq, ← sum_add_distrib]
      congr 2
      exact sum_congr rfl fun p _ => (Set.indicator_self_add_compl_apply A (fun p => plaqTerm p U) p).symm
    inner_local := fun U V h => by
      unfold partDensity
      congr 2
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : p ∈ A
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        obtain ⟨x, hx, hxY⟩ := hp
        exact plaqTerm_congr p fun e he => h e (mem_thick.2 ⟨_, hxY, hc p _ _ he hx⟩)
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
    outer_local := fun U V h => by
      unfold partDensity
      congr 2
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : p ∈ Aᶜ
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        exact plaqTerm_congr p fun e he => h e fun hY => hp ⟨e.1, he, hY⟩
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp] }

end YangMills.LocalBox

#print axioms YangMills.LocalBox.shareCell_ball
#print axioms YangMills.LocalBox.splitCells
