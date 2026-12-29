import MassGap.Graded

/-! # An explicit roughness

**The mass gap is not proved.** `rough q y U` is one explicit function of the lattice field, a candidate for the function whose
existence `GradedCondition` asks for. With `D` lattice steps in a cell, `J = log₂ D`, a scale `ρ = 2 ^ j`, `m = J - j`:

`rough q y U = (max over x in the cell y, j ≤ J, boxes of n = s₀ s₁ s₂ s₃ blocks of side ρ, at most one cell long, of
(1 + m) / (n + m) * cost j s x U) ^ q`.

* `cost 0 s x U` is the action of `U` in the box with sides `s` at `x`;
* for `j ≥ 1`, `cost j s x U` is the least value over all lattice fields `V` of: the action of `V` in the box with sides `s ρ`, plus, summed
  over the `n` blocks, the size of the difference `U V⁻¹` averaged over thin boxes (`noise`).

The bare coupling does not occur. The threshold `n + m` divides; it is not subtracted. `Roughness.md` has the reasons.

Here: the definition, `rough_rough`, `rough_near`, and a lower bound `le_rough`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox.Roughness
open MeasureTheory Finset
open YangMills.LocalBox YangMills.Transfer
open scoped Matrix.Norms.Frobenius

variable {g : GaugeGroup}

/-- The matrix of a group element. -/
def mtx (u : g.image) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ := u.val.val

theorem continuous_mtx : Continuous (mtx : g.image → _) := continuous_subtype_val.comp continuous_subtype_val

/-- Squared distance from `1`. -/
def far (u : g.image) : ℝ := ‖1 - mtx u‖ ^ 2

theorem far_nonneg (u : g.image) : 0 ≤ far u := sq_nonneg _

theorem continuous_far : Continuous (far : g.image → ℝ) := (continuous_const.sub continuous_mtx).norm.pow 2

section Field
variable {l : ℕ+}

/-- The site `x + v`. -/
def walk (x : Site l) (v : Axis → ℕ) : Site l := fun a => x a + (v a : ZMod l.val)

/-- The offsets in a box with sides `r`. -/
def box (r : Axis → ℕ) : Finset (Axis → ℕ) := Fintype.piFinset fun a => range (r a)

theorem mem_box {r v : Axis → ℕ} : v ∈ box r ↔ ∀ a, v a < r a := by simp [box]

/-- The action of `U` in the box with sides `S` and corner `x`. -/
def action (S : Axis → ℕ) (x : Site l) (U : Configuration g l) : ℝ :=
  ∑ v ∈ box S, ∑ d : Directions, far (plaquette U (walk x v) d.val.1 d.val.2)

/-- The transport of `V` along `n` steps in direction `a`. -/
def line (V : Configuration g l) (x : Site l) (a : Axis) : ℕ → g.image
  | 0 => 1
  | n + 1 => line V x a n * V (x + Pi.single a (n : ZMod l.val), a)

/-- The transport of `V` from `x` to `x + v`, one direction after the other. -/
def stair (V : Configuration g l) (x : Site l) (v : Axis → ℕ) : g.image :=
  line V x 0 (v 0) * (line V (walk x ![v 0, 0, 0, 0]) 1 (v 1) *
    (line V (walk x ![v 0, v 1, 0, 0]) 2 (v 2) * line V (walk x ![v 0, v 1, v 2, 0]) 3 (v 3)))

/-- The antihermitian part, up to a factor 2. It drops the shrinking of the mean, which is of second order in the noise. -/
def skew (u : g.image) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ := mtx u - mtx u⁻¹

/-- The mean of `U V⁻¹` over the links of direction `c` in the box `r` at `z`, transported to `z` by `V`. -/
def mean (U V : Configuration g l) (z : Site l) (r : Axis → ℕ) (c : Axis) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ :=
  (((∏ a, r a : ℕ) : ℝ)⁻¹ : ℝ) • ∑ v ∈ box r,
    mtx (stair V z v) * skew (U (walk z v, c) * (V (walk z v, c))⁻¹) * mtx (stair V z v)⁻¹

/-- Boxes in a block of side `ρ`: a corner, the sides less one, and the direction of the links. -/
abbrev Thin (ρ : ℕ) := (Axis → Fin ρ) × (Axis → Fin ρ) × Axis

/-- The sides of the box. -/
def Thin.sides {ρ : ℕ} (t : Thin ρ) (a : Axis) : ℕ := (t.2.1 a : ℕ) + 1

/-- The box lies in the block and in one layer of the lattice. -/
def Thin.Fits {ρ : ℕ} (t : Thin ρ) : Prop := (∀ a, (t.1 a : ℕ) + t.sides a ≤ ρ) ∧ ∃ a, t.sides a = 1

open Classical in
/-- What one box contributes: `ρ² (|box| / ρ³) ^ (3/4) ‖mean‖²`. The power `3/4` lies between `2/3`, which typical fields need,
and `2`, which the seam needs. -/
def piece (ρ : ℕ) (U V : Configuration g l) (z : Site l) (t : Thin ρ) : ℝ :=
  if t.Fits then (ρ : ℝ) ^ 2 * (((∏ a, t.sides a : ℕ) : ℝ) / (ρ : ℝ) ^ 3) ^ (3 / 4 : ℝ) *
    ‖mean U V (walk z fun a => t.1 a) t.sides t.2.2‖ ^ 2 else 0

/-- The size of the noise `U V⁻¹` in one block. -/
def noise (j : ℕ) (U V : Configuration g l) (z : Site l) : ℝ :=
  haveI : Nonempty (Thin (2 ^ j)) := ⟨fun _ => ⟨0, by positivity⟩, fun _ => ⟨0, by positivity⟩, 0⟩
  univ.sup' univ_nonempty (piece (2 ^ j) U V z)

/-- The energy of `U` as noise on top of `V`. -/
def split (j : ℕ) (s : Axis → ℕ) (x : Site l) (U V : Configuration g l) : ℝ :=
  action (fun a => s a * 2 ^ j) x V + ∑ c ∈ box s, noise j U V (walk x fun a => 2 ^ j * c a)

/-- The cost of `U` at the scale `2 ^ j` in a box of blocks with sides `s`. -/
def cost (j : ℕ) (s : Axis → ℕ) (x : Site l) (U : Configuration g l) : ℝ :=
  if j = 0 then action s x U else ⨅ V, split j s x U V

/-! ## Nonnegative and continuous -/

theorem action_nonneg (S : Axis → ℕ) (x : Site l) (U : Configuration g l) : 0 ≤ action S x U :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => far_nonneg _

theorem piece_nonneg (ρ : ℕ) (U V : Configuration g l) (z : Site l) (t : Thin ρ) : 0 ≤ piece ρ U V z t := by
  unfold piece; split_ifs <;> positivity

theorem noise_nonneg (j : ℕ) (U V : Configuration g l) (z : Site l) : 0 ≤ noise j U V z := by
  haveI : Nonempty (Thin (2 ^ j)) := ⟨fun _ => ⟨0, by positivity⟩, fun _ => ⟨0, by positivity⟩, 0⟩
  exact (piece_nonneg _ U V z (Classical.arbitrary _)).trans (le_sup' (piece (2 ^ j) U V z) (mem_univ _))

theorem split_nonneg (j : ℕ) (s : Axis → ℕ) (x : Site l) (U V : Configuration g l) : 0 ≤ split j s x U V :=
  add_nonneg (action_nonneg _ _ _) (sum_nonneg fun _ _ => noise_nonneg _ _ _ _)

theorem cost_nonneg (j : ℕ) (s : Axis → ℕ) (x : Site l) (U : Configuration g l) : 0 ≤ cost j s x U := by
  unfold cost; split_ifs
  · exact action_nonneg _ _ _
  · exact Real.iInf_nonneg fun V => split_nonneg _ _ _ _ _

theorem cost_le_action (j : ℕ) (s : Axis → ℕ) (x : Site l) (U : Configuration g l) : cost j s x U ≤ action (fun a => s a * 2 ^ j) x U := by
  unfold cost; split_ifs with h
  · subst h; simp
  · refine (ciInf_le ⟨0, by rintro _ ⟨V, rfl⟩; exact split_nonneg _ _ _ _ _⟩ U).trans (le_of_eq ?_)
    have h0 : ∀ z, noise j U U z = 0 := fun z => by
      refine le_antisymm (sup'_le _ _ fun t _ => ?_) (noise_nonneg _ _ _ _)
      have : mean U U (walk z fun a => t.1 a) t.sides t.2.2 = 0 := by simp [mean, skew]
      unfold piece; split_ifs
      · rw [this]; simp
      · exact le_rfl
    simp [split, h0]

theorem continuous_plaquette (x : Site l) (i j : Axis) : Continuous fun U : Configuration g l => plaquette U x i j := by
  unfold plaquette; fun_prop

theorem continuous_action (S : Axis → ℕ) (x : Site l) : Continuous (action (g := g) S x) := by
  unfold action
  refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun d _ => ?_
  exact continuous_far.comp (continuous_plaquette (g := g) (walk x v) d.val.1 d.val.2)

theorem continuous_line (x : Site l) (a : Axis) (n : ℕ) : Continuous fun V : Configuration g l => line V x a n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.mul (continuous_apply _)

theorem continuous_stair (x : Site l) (v : Axis → ℕ) : Continuous fun V : Configuration g l => stair V x v :=
  (continuous_line _ _ _).mul ((continuous_line _ _ _).mul ((continuous_line _ _ _).mul (continuous_line _ _ _)))

theorem continuous_mean (z : Site l) (r : Axis → ℕ) (c : Axis) :
    Continuous fun q : Configuration g l × Configuration g l => mean q.1 q.2 z r c := by
  unfold mean
  suffices h : Continuous fun q : Configuration g l × Configuration g l => ∑ v ∈ box r,
      mtx (stair q.2 z v) * skew (q.1 (walk z v, c) * (q.2 (walk z v, c))⁻¹) * mtx (stair q.2 z v)⁻¹ from
    h.const_smul (((∏ a, r a : ℕ) : ℝ)⁻¹ : ℝ)
  refine continuous_finsetSum _ fun v _ => ?_
  have h1 : Continuous fun q : Configuration g l × Configuration g l => stair q.2 z v := (continuous_stair z v).comp continuous_snd
  have h2 : Continuous fun q : Configuration g l × Configuration g l => q.1 (walk z v, c) * (q.2 (walk z v, c))⁻¹ :=
    ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd).inv
  exact ((continuous_mtx.comp h1).mul ((continuous_mtx.comp h2).sub (continuous_mtx.comp h2.inv))).mul
    (continuous_mtx.comp h1.inv)

theorem continuous_split (j : ℕ) (s : Axis → ℕ) (x : Site l) :
    Continuous fun q : Configuration g l × Configuration g l => split j s x q.1 q.2 := by
  have h1 : Continuous fun q : Configuration g l × Configuration g l => action (fun a => s a * 2 ^ j) x q.2 :=
    (continuous_action _ _).comp continuous_snd
  refine h1.add (continuous_finsetSum _ fun c _ => ?_)
  unfold noise
  refine Continuous.finset_sup'_apply _ fun t _ => ?_
  unfold piece
  split_ifs
  · exact continuous_const.mul ((continuous_mean _ _ _).norm.pow 2)
  · exact continuous_const

theorem continuous_cost (j : ℕ) (s : Axis → ℕ) (x : Site l) : Continuous (cost (g := g) j s x) := by
  haveI := Transfer.compactSpace_configuration (g := g) l
  unfold cost
  by_cases h : j = 0
  · simpa only [if_pos h] using continuous_action s x
  · simp only [if_neg h]
    have := isCompact_univ.continuous_sInf (f := fun U V : Configuration g l => split j s x U V) (continuous_split j s x)
    simpa only [Set.image_univ, sInf_range] using this

/-! ## Which links are read -/

theorem walk_step (x : Site l) (v : Axis → ℕ) (b : Axis) : walk x v + Pi.single b 1 = walk x (v + Pi.single b 1) := by
  funext a; by_cases hab : a = b
  · subst hab; simp [walk, add_assoc]
  · simp [walk, hab]

theorem action_congr {S : Axis → ℕ} {x : Site l} {U U' : Configuration g l}
    (h : ∀ v : Axis → ℕ, (∀ a, v a ≤ S a) → ∀ c, U (walk x v, c) = U' (walk x v, c)) : action S x U = action S x U' := by
  refine sum_congr rfl fun v hv => sum_congr rfl fun d _ => ?_
  have hv := mem_box.1 hv
  have h0 : ∀ c, U (walk x v, c) = U' (walk x v, c) := h v fun a => (hv a).le
  have h1 : ∀ b c, U (walk x v + Pi.single b 1, c) = U' (walk x v + Pi.single b 1, c) := fun b c => by
    rw [walk_step]
    refine h _ (fun a => ?_) c
    have := hv a
    by_cases hab : a = b
    · subst hab; simp; omega
    · simp [hab]; omega
  simp only [plaquette, h0, h1]

theorem walk_walk (x : Site l) (v w : Axis → ℕ) : walk (walk x v) w = walk x (v + w) := by
  funext a; simp [walk, add_assoc]

theorem mean_congr {z : Site l} {r : Axis → ℕ} {c : Axis} {U U' V : Configuration g l}
    (h : ∀ v ∈ box r, U (walk z v, c) = U' (walk z v, c)) : mean U V z r c = mean U' V z r c := by
  unfold mean
  rw [sum_congr rfl fun v hv => by rw [h v hv]]

theorem noise_congr {j : ℕ} {z : Site l} {U U' V : Configuration g l}
    (h : ∀ v : Axis → ℕ, (∀ a, v a < 2 ^ j) → ∀ c, U (walk z v, c) = U' (walk z v, c)) : noise j U V z = noise j U' V z := by
  have e : piece (2 ^ j) U V z = piece (2 ^ j) U' V z := by
    funext t
    unfold piece
    by_cases fit : t.Fits
    · rw [if_pos fit, if_pos fit, mean_congr fun v hv => ?_]
      rw [walk_walk]
      refine h _ (fun a => ?_) _
      have h1 := fit.1 a
      have h2 := mem_box.1 hv a
      show (t.1 a : ℕ) + v a < _
      omega
    · rw [if_neg fit, if_neg fit]
  unfold noise; rw [e]

theorem cost_congr {j : ℕ} {s : Axis → ℕ} {x : Site l} {U U' : Configuration g l}
    (h : ∀ v : Axis → ℕ, (∀ a, v a ≤ s a * 2 ^ j) → ∀ c, U (walk x v, c) = U' (walk x v, c)) : cost j s x U = cost j s x U' := by
  unfold cost
  split_ifs with hj
  · subst hj; exact action_congr (by simpa using h)
  · refine congrArg iInf (funext fun V => ?_)
    unfold split
    refine congrArg (action (fun a => s a * 2 ^ j) x V + ·) ?_
    refine sum_congr rfl fun c hc => ?_
    have hc := mem_box.1 hc
    refine noise_congr fun v hv b => ?_
    have key := h ((fun a => 2 ^ j * c a) + v) (fun a => ?_) b
    · rw [walk_walk]; exact key
    have h2 := hv a
    have h3 : 2 ^ j * c a + 2 ^ j ≤ s a * 2 ^ j := by
      calc 2 ^ j * c a + 2 ^ j = (c a + 1) * 2 ^ j := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (hc a)
    show 2 ^ j * c a + v a ≤ _
    omega

end Field

/-! ## The roughness -/

section Torus
variable {P D : ℕ+}

/-- The number of dyadic scales between the spacing and the cell. -/
def scales (D : ℕ+) : ℕ := Nat.log 2 D

/-- The places where the cost is measured: a corner, a scale, and the sides of a box of blocks. -/
abbrev Spot (P D : ℕ+) := Site (P * D) × Fin (scales D + 1) × (Axis → Fin (D + 1))

/-- The sides of the box, in blocks. -/
def Spot.sides (t : Spot P D) (a : Axis) : ℕ := t.2.2 a

/-- The box starts in the cell `y` and is at most one cell long. -/
def Spot.At (t : Spot P D) (y : Site P) : Prop :=
  cellOf P D t.1 = y ∧ (∀ a, 1 ≤ t.sides a) ∧ ∀ a, t.sides a * 2 ^ (t.2.1 : ℕ) ≤ D

/-- The coupling at the scale `2 ^ j`, up to constants, over the threshold for `n` blocks: `(1 + m) / (n + m)`,
`m = scales D - j`. -/
def rate (D : ℕ+) (j n : ℕ) : ℝ := (1 + ((scales D - j : ℕ) : ℝ)) / ((n : ℝ) + ((scales D - j : ℕ) : ℝ))

theorem rate_nonneg (j n : ℕ) : 0 ≤ rate D j n := by unfold rate; positivity

open Classical in
/-- What one spot contributes to the cell `y`. -/
def entry (y : Site P) (t : Spot P D) (U : Configuration g (P * D)) : ℝ :=
  if t.At y then rate D t.2.1 (∏ a, t.sides a) * cost t.2.1 t.sides t.1 U else 0

/-- The largest cost, in units of what a typical field may have. -/
def level (y : Site P) (U : Configuration g (P * D)) : ℝ :=
  univ.sup' univ_nonempty fun t : Spot P D => entry y t U

/-- **The roughness.** -/
def rough (q : ℕ) (y : Site P) (U : Configuration g (P * D)) : ℝ := level y U ^ q

theorem level_nonneg (y : Site P) (U : Configuration g (P * D)) : 0 ≤ level y U := by
  classical
  refine le_trans ?_ (le_sup' (fun t => entry y t U) (mem_univ (Classical.arbitrary (Spot P D))))
  unfold entry; split_ifs
  · exact mul_nonneg (rate_nonneg _ _) (cost_nonneg _ _ _ _)
  · exact le_rfl

theorem level_le {y : Site P} {U : Configuration g (P * D)} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x j s, cellOf P D x = y → (∀ a, 1 ≤ s a) → (∀ a, s a * 2 ^ j ≤ (D : ℕ)) → j ≤ scales D →
      rate D j (∏ a, s a) * cost j s x U ≤ L) : level y U ≤ L := by
  classical
  refine sup'_le _ _ fun t _ => ?_
  unfold entry; split_ifs with ht
  · exact h _ _ _ ht.1 ht.2.1 ht.2.2 (Nat.lt_succ_iff.1 t.2.1.2)
  · exact hL

theorem le_level {y : Site P} (U : Configuration g (P * D)) {x : Site (P * D)} {j : ℕ} {s : Axis → ℕ} (hx : cellOf P D x = y)
    (hs : ∀ a, 1 ≤ s a) (hD : ∀ a, s a * 2 ^ j ≤ (D : ℕ)) : rate D j (∏ a, s a) * cost j s x U ≤ level y U := by
  classical
  have h1 : 2 ^ j ≤ (D : ℕ) := (Nat.le_mul_of_pos_left _ (hs 0)).trans (hD 0)
  have h2 : ∀ a, s a ≤ (D : ℕ) := fun a => (Nat.le_mul_of_pos_right _ (by positivity)).trans (hD a)
  have h3 : j ≤ scales D := (Nat.le_log_iff_pow_le one_lt_two D.ne_zero).2 h1
  let t : Spot P D := ⟨x, ⟨j, Nat.lt_succ_of_le h3⟩, fun a => ⟨s a, Nat.lt_succ_of_le (h2 a)⟩⟩
  have ht : t.At y := ⟨hx, hs, hD⟩
  refine le_trans (le_of_eq ?_) (le_sup' (fun t => entry y t U) (mem_univ t))
  unfold entry; rw [if_pos ht]; rfl

theorem continuous_level (y : Site P) : Continuous (level (g := g) (D := D) y) := by
  classical
  unfold level
  refine Continuous.finset_sup'_apply _ fun t _ => ?_
  unfold entry; split_ifs
  · exact continuous_const.mul (continuous_cost _ _ _)
  · exact continuous_const

/-- **Measurable, nonnegative, bounded** on each torus. -/
theorem rough_rough (q : ℕ) (y : Site P) : Rough (rough (g := g) (D := D) q y) := by
  haveI := borel_configuration (g := g) (P * D)
  have c : Continuous (rough (g := g) (D := D) q y) := (continuous_level y).pow q
  exact ⟨c.measurable, fun U => pow_nonneg (level_nonneg _ _) _, bdd_of_continuous c⟩

/-- A walk of at most one cell in each direction ends in a neighbour. -/
theorem cell_walk (x : Site (P * D)) {v : Axis → ℕ} (hv : ∀ a, v a ≤ (D : ℕ)) : cellOf P D (walk x v) ∈ ball (cellOf P D x) 1 := by
  refine mem_ball.2 fun a => ?_
  have hD : (0 : ℤ) < (D : ℕ) := by exact_mod_cast D.pos
  have h1 := cell_intCast (walk x v) a (t := (x a).val + v a) (by
    rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]; rfl)
  have h2 := cell_intCast x a (t := (x a).val) (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  have b1 : (((x a).val : ℕ) : ℤ) / (D : ℕ) ≤ (((x a).val : ℕ) + (v a : ℤ)) / (D : ℕ) := Int.ediv_le_ediv hD (by omega)
  have b2 : (((x a).val : ℕ) + (v a : ℤ)) / (D : ℕ) ≤ (((x a).val : ℕ) : ℤ) / (D : ℕ) + 1 := by
    have := hv a
    calc _ ≤ ((((x a).val : ℕ) : ℤ) + (D : ℕ) * 1) / (D : ℕ) := Int.ediv_le_ediv hD (by omega)
      _ = _ := Int.add_mul_ediv_left _ _ hD.ne'
  refine (cdist_le_of_eq (m := (((x a).val : ℕ) + (v a : ℤ)) / (D : ℕ) - (((x a).val : ℕ) : ℤ) / (D : ℕ)) ?_).trans (by omega)
  rw [h1, h2]; push_cast; ring

/-- **It reads only the cell `y` and its neighbours.** -/
theorem rough_near (q : ℕ) : ReadsNear (linkCell P D) (rough (g := g) q) := by
  classical
  intro y U U' h
  have e : (fun t : Spot P D => entry y t U) = fun t => entry y t U' := funext fun t => by
    unfold entry
    by_cases ht : t.At y
    · rw [if_pos ht, if_pos ht, cost_congr fun v hv c => h _ ?_]
      show cellOf P D _ ∈ _
      rw [← ht.1]
      exact cell_walk _ fun a => (hv a).trans (ht.2.2 a)
    · rw [if_neg ht, if_neg ht]
  unfold rough level; rw [e]

/-- **Lower bound.** Many plaquettes far from `1` in a box of the lattice make the field rough. The comparison field does not enter. -/
theorem le_rough (q : ℕ) {y : Site P} (U : Configuration g (P * D)) {x : Site (P * D)} {s : Axis → ℕ} (hx : cellOf P D x = y)
    (hs : ∀ a, 1 ≤ s a) (hD : ∀ a, s a ≤ (D : ℕ)) {A : Finset (Axis → ℕ)} (hA : ∀ v ∈ A, ∀ a, v a < s a) (d : Directions) {c : ℝ}
    (hc : ∀ v ∈ A, c ≤ far (plaquette U (walk x v) d.val.1 d.val.2)) :
    rate D 0 (∏ a, s a) * (#A * c) ≤ level y U ∧ (0 ≤ c → (rate D 0 (∏ a, s a) * (#A * c)) ^ q ≤ rough q y U) := by
  have h1 : #A * c ≤ cost 0 s x U := by
    unfold cost; rw [if_pos rfl]
    calc (#A * c : ℝ) = ∑ _v ∈ A, c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ A, ∑ d : Directions, far (plaquette U (walk x v) d.val.1 d.val.2) := sum_le_sum fun v hv =>
          (hc v hv).trans (single_le_sum (f := fun d : Directions => far (plaquette U (walk x v) d.val.1 d.val.2))
            (fun _ _ => far_nonneg _) (mem_univ d))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun v hv => mem_box.2 (hA v hv)) fun _ _ _ => sum_nonneg fun _ _ => far_nonneg _
  have h2 := (mul_le_mul_of_nonneg_left h1 (rate_nonneg (D := D) 0 (∏ a, s a))).trans (le_level U (j := 0) hx hs (by simpa using hD))
  exact ⟨h2, fun hc => pow_le_pow_left₀ (mul_nonneg (rate_nonneg _ _) (by positivity)) h2 q⟩

end Torus
end YangMills.LocalBox.Roughness
