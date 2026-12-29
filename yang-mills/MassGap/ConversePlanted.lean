import MassGap.FiniteCriterion

/-! # Exact independence does not give contraction between typical boundaries

A lattice model on the torus of cells, with range one. A cell carries spins `c` and signs `J` with values in `ℤ₂`: one of each for every face direction (six) and every scale `m`. The weight is a product
over bonds. A bond is **broken** if `c(x) + c(x + e) + J ≠ 0`, and then its factor is `2⁻ᵐ`. The sign `J` of the bond at `x` sits in the neighbour of `x` across the face. So a block does not hold the signs
of the bonds that run along its own faces: they are part of its boundary.

* `planted_indep`: any two sets of cells at distance at least `3` are **exactly independent**, jointly;
* `plantedSplit`: the Markov property that `slabs_local` asks for. The weight is positive;
* `not_contractsAt_planted`: still no block **of any radius** contracts in the sense of `ContractsAt`, for any margin `δ ≥ 0` and any choice of the sets `G i` with exceptional probability at most `10⁻⁴`;
* `independent_not_blocksGood`: the same on the torus of `FiniteCriterion`, with `cells R δ` and `badBlock R δ`, for every `R` and `δ`.

The reason: a line of spins along a face, with its ends held, moves a broken bond freely. One changed sign in a typical boundary forces one broken bond, and the block chooses its place uniformly on the
line. The pattern is one unusual sign, of probability about `1 / r` for the range `r`. A rare event cannot exclude it (`card_fails`).

This is not a statement on gauge theory. It shows that near independence at a distance does not imply the finite criterion by a general argument. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Converse
open MeasureTheory Finset YangMills.LocalBox

/-! ## Weights on a finite product of `ℤ₂` -/

section Law
variable {T Q : Type*} [Fintype T] [DecidableEq T] [DecidableEq Q]

/-- The uniform law on `ℤ₂`. -/
def coin : Measure (ZMod 2) := (PMF.uniformOfFintype (ZMod 2)).toMeasure

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

/-- The mass of one configuration. -/
def atom (T : Type*) [Fintype T] : ℝ := (1 / 2) ^ Fintype.card T

theorem atom_pos : 0 < atom T := by unfold atom; positivity

theorem int_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : (T → ZMod 2) → E) :
    ∫ U, f U ∂(Measure.pi fun _ : T => coin) = atom T • ∑ U, f U := by
  rw [integral_fintype (Integrable.of_finite), smul_sum]
  refine sum_congr rfl fun U _ => ?_
  congr 1
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  have : ∀ x : ZMod 2, (coin {x}).toReal = 1 / 2 := fun x => by
    rw [coin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.uniformOfFintype_apply, ZMod.card]
    norm_num
  simp only [this, prod_const, card_univ]
  rfl

variable (cell : T → Q) (w : (T → ZMod 2) → ℝ) (D : Finset Q)

open Classical in
/-- The probability of the event `E` in the heat bath of `D` with boundary condition `U`. -/
def law (U : T → ZMod 2) (E : (T → ZMod 2) → Prop) : ℝ := (∑ W, if E (glue cell D U W) then w (glue cell D U W) else 0) / ∑ W, w (glue cell D U W)

variable {cell w D} (hw : ∀ U, 0 < w U)
include hw

theorem norm_pos (U : T → ZMod 2) : 0 < ∑ W, w (glue cell D U W) := sum_pos (fun _ _ => hw _) univ_nonempty

theorem law_nonneg (U : T → ZMod 2) (E : (T → ZMod 2) → Prop) : 0 ≤ law cell w D U E :=
  div_nonneg (sum_nonneg fun _ _ => by split_ifs; exacts [(hw _).le, le_rfl]) (norm_pos hw U).le

theorem law_le_one (U : T → ZMod 2) (E : (T → ZMod 2) → Prop) : law cell w D U E ≤ 1 :=
  div_le_one_of_le₀ (sum_le_sum fun _ _ => by split_ifs; exacts [le_rfl, (hw _).le]) (norm_pos hw U).le

/-- **A shift inside the block compares two events.** -/
theorem law_shift {U : T → ZMod 2} {E E' : (T → ZMod 2) → Prop} {h : T → ZMod 2} (hh : ∀ e, cell e ∉ D → h e = 0) {c : ℝ} (hc : 0 ≤ c)
    (H : ∀ W, E W → E' (W + h) ∧ w W ≤ c * w (W + h)) : law cell w D U E ≤ c * law cell w D U E' := by
  classical
  have g : ∀ W, glue cell D U (W + h) = glue cell D U W + h := fun W => funext fun e => by
    by_cases he : cell e ∈ D
    · simp [glue, he]
    · simp [glue, he, hh e he]
  unfold law
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (norm_pos hw U).le
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight h) (fun W => c * if E' (glue cell D U W) then w (glue cell D U W) else 0)]
  refine sum_le_sum fun W _ => ?_
  simp only [Equiv.coe_addRight, g]
  by_cases hE : E (glue cell D U W)
  · obtain ⟨a, b⟩ := H _ hE
    rw [if_pos hE, if_pos a]; exact b
  · rw [if_neg hE]
    split_ifs
    · exact mul_nonneg hc (hw _).le
    · rw [mul_zero]

/-- The marginals of a coupling. -/
theorem heat_law (U : T → ZMod 2) (E : (T → ZMod 2) → Prop) [DecidablePred E] :
    heat coin cell w D (fun W => ((if E W then 1 else 0 : ℝ) : ℂ)) U = (law cell w D U E : ℂ) := by
  classical
  have n0 : ∫ V, w (glue cell D U V) ∂(Measure.pi fun _ : T => coin) = atom T * ∑ W, w (glue cell D U W) := int_sum _
  have a0 := (atom_pos (T := T)).ne'
  have s0 := (norm_pos (cell := cell) (D := D) hw U).ne'
  unfold heat
  rw [if_neg (by rw [n0]; exact mul_ne_zero a0 s0), n0, int_sum, law]
  have : ∑ V, (((if E (glue cell D U V) then 1 else 0 : ℝ) : ℂ) * (w (glue cell D U V) : ℂ)) =
      ((∑ W, if E (glue cell D U W) then w (glue cell D U W) else 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun V _ => ?_
    split_ifs <;> simp
  rw [this, Complex.real_smul]
  push_cast
  have a1 : (atom T : ℂ) ≠ 0 := by exact_mod_cast a0
  rw [mul_div_mul_left _ _ a1]
  congr 1
  refine sum_congr rfl fun V _ => ?_
  split_ifs <;> simp

theorem coupling_law {U V : T → ZMod 2} {γ : Measure ((T → ZMod 2) × (T → ZMod 2))} (h : Coupling coin cell w D U V γ) (E : (T → ZMod 2) → Prop)
    [DecidablePred E] : (∫ q, (if E q.1 then 1 else 0 : ℝ) ∂γ = law cell w D U E) ∧ ∫ q, (if E q.2 then 1 else 0 : ℝ) ∂γ = law cell w D V E := by
  have mb : (fun W => ((if E W then 1 else 0 : ℝ) : ℂ)) ∈ bounded T (ZMod 2) := ⟨measurable_of_finite _, 1, fun W => by dsimp only; split_ifs <;> simp⟩
  constructor
  · have := h.left _ mb
    rw [heat_law hw, integral_complex_ofReal] at this
    exact_mod_cast this
  · have := h.right _ mb
    rw [heat_law hw, integral_complex_ofReal] at this
    exact_mod_cast this

end Law

/-! ## The model -/

/-- The six faces: an axis across, and a side. -/
abbrev Face := Fin 3 × Bool

/-- A face and a scale. -/
abbrev Label (P : ℕ+) := Face × Fin ((P : ℕ) + 1)

/-- A bond along axis `0`, from its first end. -/
abbrev Bond (P : ℕ+) := Site P × Label P

/-- Spins and signs. -/
abbrev Idx (P : ℕ+) := Bond P ⊕ Bond P

instance (P : ℕ+) : DecidableEq (Bond P) := inferInstance
instance (P : ℕ+) : Fintype (Bond P) := inferInstance
instance (P : ℕ+) : DecidableEq (Idx P) := inferInstance
instance (P : ℕ+) : Fintype (Idx P) := inferInstance
instance (P : ℕ+) : Fintype (Idx P → ZMod 2) := Pi.instFintype

variable {P : ℕ+}

/-- The sign of a side. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- The step across a face. -/
def out (P : ℕ+) (f : Face) : Site P := Pi.single f.1.succ ((sgn f.2 : ℤ) : ZMod P.val)

/-- The step along a line. -/
def along (P : ℕ+) : Site P := Pi.single 0 1

/-- The cell of a spin, and of the sign of a bond: across the face. -/
def place : Idx P → Site P
  | .inl b => b.1
  | .inr b => b.1 + out P b.2.1

/-- The next bond on the line. -/
def next (b : Bond P) : Bond P := (b.1 + along P, b.2)

theorem next_injective : Function.Injective (next (P := P)) := fun a b h => by
  have := Prod.ext_iff.1 h
  exact Prod.ext (add_right_cancel this.1) this.2

/-- `1` if the bond is broken. -/
def viol (U : Idx P → ZMod 2) (b : Bond P) : ZMod 2 := U (.inl b) + U (.inl (next b)) + U (.inr b)

theorem viol_add (U V : Idx P → ZMod 2) : viol (U + V) = viol U + viol V := by
  funext b; simp only [viol, Pi.add_apply]; ring

/-- The factor of a broken bond at scale `m` is `2⁻ᵐ`. -/
def rate (b : Bond P) : ℝ := (1 / 2) ^ (b.2.2 : ℕ)

theorem rate_pos (b : Bond P) : 0 < rate b := by unfold rate; positivity

theorem rate_le (b : Bond P) : rate b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem fac_pos (v : Bond P → ZMod 2) (b : Bond P) : 0 < if v b = 0 then 1 else rate b := by split_ifs; exacts [one_pos, rate_pos b]

theorem fac_le (v : Bond P → ZMod 2) (b : Bond P) : (if v b = 0 then 1 else rate b) ≤ 1 := by split_ifs; exacts [le_rfl, rate_le b]

/-- The weight of a pattern of broken bonds. -/
def wt (v : Bond P → ZMod 2) : ℝ := ∏ b, if v b = 0 then 1 else rate b

/-- The weight. -/
def pw (U : Idx P → ZMod 2) : ℝ := wt (viol U)

section Weight

theorem wt_pos (v : Bond P → ZMod 2) : 0 < wt v := prod_pos fun b _ => fac_pos v b

theorem pw_pos (U : Idx P → ZMod 2) : 0 < pw U := wt_pos _

theorem wt_le (v : Bond P → ZMod 2) : wt v ≤ 1 := prod_le_one (fun b _ => (fac_pos v b).le) fun b _ => fac_le v b

theorem two_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- Mending one broken bond gains a factor. -/
theorem wt_mend {v : Bond P → ZMod 2} {b : Bond P} (hb : v b = 1) : wt v = rate b * wt (v + Pi.single b 1) := by
  have e0 := mul_prod_erase univ (fun x => if (v + Pi.single b 1 : Bond P → ZMod 2) x = 0 then 1 else rate x) (mem_univ b)
  unfold wt
  rw [← mul_prod_erase _ _ (mem_univ b), ← e0]
  have e1 : (v + Pi.single b 1 : Bond P → ZMod 2) b = 0 := by rw [Pi.add_apply, Pi.single_eq_same, hb]; decide
  rw [if_pos e1, if_neg (by rw [hb]; exact one_ne_zero), one_mul]
  congr 1
  refine prod_congr rfl fun x hx => ?_
  rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hx), add_zero]

theorem add_twice (v h : Bond P → ZMod 2) : v + h + h = v := by
  funext b; simp only [Pi.add_apply]
  have : ∀ x y : ZMod 2, x + y + y = x := by decide
  exact this _ _

/-- Breaking a bond costs its factor. -/
theorem wt_break {v : Bond P → ZMod 2} {b : Bond P} (h : v b = 0) : wt (v + Pi.single b 1) = rate b * wt v := by
  have := wt_mend (v := v + Pi.single b 1) (b := b) (by rw [Pi.add_apply, Pi.single_eq_same, h, zero_add])
  rwa [add_twice] at this

/-- The model as a weight. -/
def planted (P : ℕ+) : Weight (Idx P) coin where
  toFun := pw
  meas := measurable_of_finite _
  nonneg U := (pw_pos U).le
  bdd := ⟨1, fun _ => wt_le _⟩
  pos := by rw [int_sum]; exact mul_pos atom_pos (sum_pos (fun U _ => pw_pos U) univ_nonempty)

end Weight

/-! ## One line along a face -/

/-- What the argument reads of the block `D`: `L` spins in it, on a line of `L + 1` bonds whose signs and ends are outside. -/
structure Line (D : Finset (Site P)) (L : ℕ) (ℓ : ℕ → Bond P) : Prop where
  step : ∀ j, ℓ (j + 1) = next (ℓ j)
  inj : ∀ s s', s ≤ L → s' ≤ L → ℓ s = ℓ s' → s = s'
  spin : ∀ j, 1 ≤ j → j ≤ L → (ℓ j).1 ∈ D
  sign : ∀ s, s ≤ L → place (.inr (ℓ s)) ∉ D
  first : (ℓ 0).1 ∉ D
  last : (ℓ (L + 1)).1 ∉ D

section Line
variable {D : Finset (Site P)} {L : ℕ} {ℓ : ℕ → Bond P} (l : Line D L ℓ)

/-- The spins `s + 1, …, s'` of a line. -/
def seg (ℓ : ℕ → Bond P) (s s' : ℕ) : Idx P → ZMod 2 := ∑ j ∈ Ioc s s', Pi.single (.inl (ℓ j)) 1

include l

theorem viol_seg {s s' : ℕ} (h : s ≤ s') : viol (seg ℓ s s') = Pi.single (ℓ s) 1 + Pi.single (ℓ s') 1 := by
  induction s', h using Nat.le_induction with
  | base =>
    have := add_twice (0 : Bond P → ZMod 2) (Pi.single (ℓ s) 1)
    rw [zero_add] at this
    rw [this]; funext b; simp [seg, viol]
  | succ m hm ih =>
    have e : seg ℓ s (m + 1) = seg ℓ s m + Pi.single (.inl (ℓ (m + 1))) 1 := by
      unfold seg; rw [← sum_Ioc_consecutive _ hm (Nat.le_succ m), Nat.Ioc_succ_singleton, sum_singleton]
    have e2 : viol (Pi.single (.inl (ℓ (m + 1))) 1 : Idx P → ZMod 2) = Pi.single (ℓ (m + 1)) 1 + Pi.single (ℓ m) 1 := by
      funext b
      have a1 : (Pi.single (.inl (ℓ (m + 1))) 1 : Idx P → ZMod 2) (.inl b) = (Pi.single (ℓ (m + 1)) 1 : Bond P → ZMod 2) b := by
        simp only [Pi.single_apply, Sum.inl.injEq]
      have a2 : (Pi.single (.inl (ℓ (m + 1))) 1 : Idx P → ZMod 2) (.inl (next b)) = (Pi.single (ℓ m) 1 : Bond P → ZMod 2) b := by
        simp only [Pi.single_apply, Sum.inl.injEq]
        exact if_congr (by rw [l.step m, next_injective.eq_iff]) rfl rfl
      have a3 : (Pi.single (.inl (ℓ (m + 1))) 1 : Idx P → ZMod 2) (.inr b) = 0 := by simp
      rw [viol, a1, a2, a3, add_zero]; rfl
    rw [e, viol_add, ih, e2]
    have h2 := add_twice (Pi.single (ℓ s) 1) (Pi.single (ℓ m) (1 : ZMod 2))
    calc _ = (Pi.single (ℓ s) 1 + Pi.single (ℓ m) 1 + Pi.single (ℓ m) 1) + Pi.single (ℓ (m + 1)) 1 := by abel
      _ = _ := by rw [h2]

theorem seg_out {s s' : ℕ} (hs' : s' ≤ L) (e : Idx P) (he : place e ∉ D) : seg ℓ s s' e = 0 := by
  unfold seg
  rw [Finset.sum_apply]
  refine sum_eq_zero fun j hj => ?_
  rw [Pi.single_apply, if_neg]
  rintro rfl
  have := mem_Ioc.1 hj
  exact he (l.spin j (by omega) (by omega))

variable {ρ : ℝ} (hρ : ∀ s, rate (ℓ s) = ρ)

/-- Both bonds are broken. -/
def Both (ℓ : ℕ → Bond P) (s s' : ℕ) (W : Idx P → ZMod 2) : Prop := viol W (ℓ s) = 1 ∧ viol W (ℓ s') = 1

/-- On the line, only the bond `s` is broken. -/
def Only (ℓ : ℕ → Bond P) (L s : ℕ) (W : Idx P → ZMod 2) : Prop := ∀ r ≤ L, viol W (ℓ r) = if r = s then 1 else 0

include hρ

theorem both_le {s s' : ℕ} (h : s < s') (hs' : s' ≤ L) (U : Idx P → ZMod 2) : law place pw D U (Both ℓ s s') ≤ ρ ^ 2 := by
  have := law_shift (cell := place) (D := D) pw_pos (U := U) (E := Both ℓ s s') (E' := fun _ => True) (h := seg ℓ s s') (seg_out l hs') (sq_nonneg ρ)
    fun W hW => ⟨trivial, by
      have ne : ℓ s ≠ ℓ s' := fun e => h.ne (l.inj _ _ (by omega) hs' e)
      unfold pw
      rw [viol_add, viol_seg l h.le, wt_mend hW.1, hρ, wt_mend (v := viol W + Pi.single (ℓ s) 1) (b := ℓ s') (by
        rw [Pi.add_apply, Pi.single_eq_of_ne ne.symm, add_zero]; exact hW.2), hρ, add_assoc, sq, mul_assoc]⟩
  exact this.trans (mul_le_of_le_one_right (sq_nonneg ρ) (law_le_one pw_pos _ _))

theorem only_le {s s' : ℕ} (h : s ≤ L) (h' : s' ≤ L) (hs : s ≠ s') (U : Idx P → ZMod 2) :
    law place pw D U (Only ℓ L s) ≤ law place pw D U (Only ℓ L s') := by
  have key : ∀ g : Idx P → ZMod 2, (∀ e, place e ∉ D → g e = 0) → viol g = Pi.single (ℓ s) 1 + Pi.single (ℓ s') 1 →
      law place pw D U (Only ℓ L s) ≤ law place pw D U (Only ℓ L s') := fun g g1 g2 => by
    have := law_shift (cell := place) (D := D) pw_pos (U := U) (E := Only ℓ L s) (E' := Only ℓ L s') (h := g) g1 zero_le_one fun W hW => by
      have ne : ℓ s ≠ ℓ s' := fun e => hs (l.inj _ _ h h' e)
      constructor
      · intro r hr
        rw [viol_add, g2, Pi.add_apply, Pi.add_apply, hW r hr]
        have i1 : (Pi.single (ℓ s) 1 : Bond P → ZMod 2) (ℓ r) = if r = s then 1 else 0 := by
          rw [Pi.single_apply]; exact if_congr ⟨l.inj _ _ hr h, fun e => by rw [e]⟩ rfl rfl
        have i2 : (Pi.single (ℓ s') 1 : Bond P → ZMod 2) (ℓ r) = if r = s' then 1 else 0 := by
          rw [Pi.single_apply]; exact if_congr ⟨l.inj _ _ hr h', fun e => by rw [e]⟩ rfl rfl
        rw [i1, i2]
        have : ∀ x y : ZMod 2, x + (x + y) = y := by decide
        exact this _ _
      · unfold pw
        rw [viol_add, g2, one_mul, wt_mend (v := viol W) (b := ℓ s) (by rw [hW s h, if_pos rfl])]
        have := wt_mend (v := viol W + (Pi.single (ℓ s) 1 + Pi.single (ℓ s') 1)) (b := ℓ s') (by
          rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne ne.symm, Pi.single_eq_same, hW s' h', if_neg hs.symm]; decide)
        rw [this, hρ, hρ, ← add_assoc, add_twice]
    rwa [one_mul] at this
  rcases lt_or_gt_of_ne hs with h2 | h2
  · exact key _ (seg_out l h') (viol_seg l h2.le)
  · exact key _ (seg_out l h) (by rw [viol_seg l h2.le, add_comm])

omit hρ in
/-- The spins of the line from its first spin, the signs and the broken bonds. -/
theorem chain (U : Idx P → ZMod 2) (j : ℕ) : U (.inl (ℓ j)) = U (.inl (ℓ 0)) + ∑ s ∈ range j, (viol U (ℓ s) + U (.inr (ℓ s))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, viol, ← l.step j]
    have : ∀ x y z : ZMod 2, y = x + (x + y + z + z) := by decide
    exact this _ _ _

omit hρ in
/-- The parity of the number of broken bonds is known outside the block. -/
theorem parity {U W : Idx P → ZMod 2} (h : ∀ e, place e ∉ D → W e = U e) :
    ∑ s ∈ range (L + 1), viol W (ℓ s) = ∑ s ∈ range (L + 1), viol U (ℓ s) := by
  have a := chain l W (L + 1)
  have b := chain l U (L + 1)
  rw [h (.inl _) l.last, h (.inl _) l.first, sum_add_distrib, sum_congr rfl fun s hs => h _ (l.sign s (by have := mem_range.1 hs; omega))] at a
  rw [sum_add_distrib, a] at b
  have : ∀ x y z t : ZMod 2, x + (y + z) = x + (t + z) → y = t := by decide
  exact this _ _ _ _ b

/-- All pairs of bonds of the line. -/
def pairs (L : ℕ) : Finset (ℕ × ℕ) := {p ∈ range (L + 1) ×ˢ range (L + 1) | p.1 < p.2}

omit l hρ in
theorem card_pairs (L : ℕ) : (#(pairs L) : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by
  have : #(pairs L) ≤ (L + 1) * (L + 1) := (card_filter_le _ _).trans (by rw [card_product, card_range])
  calc (#(pairs L) : ℝ) ≤ ((L + 1) * (L + 1) : ℕ) := by exact_mod_cast this
    _ = _ := by push_cast; ring

omit l hρ in
theorem some_pair {W : Idx P → ZMod 2} {s s' : ℕ} (hs : s ≤ L) (hs' : s' ≤ L) (ne : s ≠ s') (h : viol W (ℓ s) = 1) (h' : viol W (ℓ s') = 1) :
    ∃ p ∈ pairs L, Both ℓ p.1 p.2 W := by
  rcases lt_or_gt_of_ne ne with h2 | h2
  · exact ⟨(s, s'), mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩, h2⟩, h, h'⟩
  · exact ⟨(s', s), mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩, h2⟩, h', h⟩

omit l hρ in
/-- One broken bond alone, or a pair. -/
theorem only_or_pair {W : Idx P → ZMod 2} {s : ℕ} (hs : s ≤ L) (h : viol W (ℓ s) = 1) : Only ℓ L s W ∨ ∃ p ∈ pairs L, Both ℓ p.1 p.2 W := by
  by_cases h2 : ∃ s' ≤ L, s' ≠ s ∧ viol W (ℓ s') = 1
  · obtain ⟨s', a, b, c⟩ := h2
    exact Or.inr (some_pair hs a b.symm h c)
  · push Not at h2
    refine Or.inl fun r hr => ?_
    split_ifs with e
    · rw [e]; exact h
    · exact (two_cases _).resolve_right (h2 r hr e)

omit l hρ in
theorem Only.sum {W : Idx P → ZMod 2} {s : ℕ} (hs : s ≤ L) (h : Only ℓ L s W) : ∑ r ∈ range (L + 1), viol W (ℓ r) = 1 := by
  rw [sum_congr rfl fun r hr => h r (by have := mem_range.1 hr; omega), sum_ite_eq', if_pos (mem_range.2 (by omega))]

/-- The bonds `s` that are separated from `t` by the spin `j`. -/
def across (L t j : ℕ) : Finset ℕ := {s ∈ range (L + 1) | (s < j) ≠ (t < j)}

open Classical in
/-- **One changed sign.** `U` has no broken bond on the line, and `V` is `U` with the sign of the bond `t` changed. Then every coupling of the two heat baths moves the spin `j` with probability at least
the share of the bonds on the other side of `j`, up to `n² ρ²`. -/
theorem steer {U V : Idx P → ZMod 2} {t : ℕ} (ht : t ≤ L) (hU : ∀ s ≤ L, viol U (ℓ s) = 0) (hV : V = U + Pi.single (.inr (ℓ t)) 1)
    {γ : Measure ((Idx P → ZMod 2) × (Idx P → ZMod 2))} (c : Coupling coin place pw D U V γ) {j : ℕ} (hj : j ≤ L) :
    #(across L t j) * ((1 - ((L : ℝ) + 1) ^ 2 * ρ ^ 2) / (L + 1)) - ((L : ℝ) + 1) ^ 2 * ρ ^ 2 ≤ ∫ q, dis place (ℓ j).1 q.1 q.2 ∂γ := by
  have := c.prob
  have hp := pw_pos (P := P)
  have vV : ∀ s ≤ L, viol V (ℓ s) = if s = t then 1 else 0 := fun s hs => by
    have e : viol (Pi.single (.inr (ℓ t)) 1 : Idx P → ZMod 2) (ℓ s) = if s = t then 1 else 0 := by
      simp only [viol, Pi.single_apply, reduceCtorEq, if_false, zero_add, Sum.inr.injEq]
      exact if_congr ⟨l.inj _ _ hs ht, fun e => by rw [e]⟩ rfl rfl
    rw [hV, viol_add, Pi.add_apply, hU s hs, zero_add, e]
  have sU : ∑ s ∈ range (L + 1), viol U (ℓ s) = 0 := sum_eq_zero fun s hs => hU s (by have := mem_range.1 hs; omega)
  have sV : ∑ s ∈ range (L + 1), viol V (ℓ s) = 1 := Only.sum ht vV
  have int : ∀ f : (Idx P → ZMod 2) × (Idx P → ZMod 2) → ℝ, Integrable f γ := fun f => Integrable.of_finite
  let one : Prop → ℝ := fun p => if p then 1 else 0
  have one0 : ∀ p, 0 ≤ one p := fun p => by simp only [one]; split_ifs <;> norm_num
  -- the share of one bond
  set u := law place pw D V (Only ℓ L 0) with hu
  have eq : ∀ s ≤ L, law place pw D V (Only ℓ L s) = u := fun s hs => by
    rcases eq_or_ne s 0 with rfl | h
    · rfl
    · exact le_antisymm (only_le l hρ hs (Nat.zero_le _) h V) (only_le l hρ (Nat.zero_le _) hs h.symm V)
  have psum : ∀ U', ∑ p ∈ pairs L, law place pw D U' (Both ℓ p.1 p.2) ≤ ((L : ℝ) + 1) ^ 2 * ρ ^ 2 := fun U' => by
    refine (sum_le_card_nsmul _ _ (ρ ^ 2) fun p hp => ?_).trans ?_
    · obtain ⟨a, b⟩ := mem_filter.1 hp
      exact both_le l hρ b (by have := mem_range.1 (mem_product.1 a).2; omega) U'
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (card_pairs L) (sq_nonneg ρ)
  have total : 1 ≤ (L + 1) * u + ((L : ℝ) + 1) ^ 2 * ρ ^ 2 := by
    have pt : ∀ᵐ q ∂γ, (1 : ℝ) ≤ ∑ s ∈ range (L + 1), one (Only ℓ L s q.2) + ∑ p ∈ pairs L, one (Both ℓ p.1 p.2 q.2) := by
      filter_upwards [c.right_out] with q hq
      have a := parity l hq
      rw [sV] at a
      obtain ⟨s, hs, hs1⟩ : ∃ s ∈ range (L + 1), viol q.2 (ℓ s) = 1 := by
        by_contra hn; push Not at hn
        rw [sum_eq_zero fun s hs => (two_cases _).resolve_right (hn s hs)] at a
        exact zero_ne_one a
      have sL : s ≤ L := by have := mem_range.1 hs; omega
      rcases only_or_pair sL hs1 with h | ⟨p, hp, h⟩
      · have a1 : one (Only ℓ L s q.2) ≤ _ := single_le_sum (f := fun s => one (Only ℓ L s q.2)) (fun s _ => one0 _) hs
        have e : one (Only ℓ L s q.2) = 1 := if_pos h
        have := sum_nonneg fun p (_ : p ∈ pairs L) => one0 (Both ℓ p.1 p.2 q.2)
        linarith
      · have a1 : one (Both ℓ p.1 p.2 q.2) ≤ _ := single_le_sum (f := fun p : ℕ × ℕ => one (Both ℓ p.1 p.2 q.2)) (fun s _ => one0 _) hp
        have e : one (Both ℓ p.1 p.2 q.2) = 1 := if_pos h
        have := sum_nonneg fun s (_ : s ∈ range (L + 1)) => one0 (Only ℓ L s q.2)
        linarith
    have := integral_mono_ae (int fun _ => 1) (int _) pt
    rw [integral_add (int _) (int _), integral_finsetSum _ fun _ _ => int _, integral_finsetSum _ fun _ _ => int _] at this
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    rw [sum_congr rfl fun s hs => ((coupling_law hp c (Only ℓ L s)).2.trans (eq s (by have := mem_range.1 hs; omega))),
      sum_congr rfl fun (p : ℕ × ℕ) _ => (coupling_law hp c (Both ℓ p.1 p.2)).2, sum_const, card_range, nsmul_eq_mul] at this
    push_cast at this
    linarith [psum V]
  -- the spin
  have pt : ∀ᵐ q ∂γ, ∑ s ∈ across L t j, one (Only ℓ L s q.2) - ∑ p ∈ pairs L, one (Both ℓ p.1 p.2 q.1) ≤ dis place (ℓ j).1 q.1 q.2 := by
    filter_upwards [c.left_out, c.right_out] with q hq1 hq2
    have p0 := sum_nonneg fun p (_ : p ∈ pairs L) => one0 (Both ℓ p.1 p.2 q.1)
    have d0 : 0 ≤ dis place (ℓ j).1 q.1 q.2 := dis_nonneg
    by_cases ho : ∃ s ∈ across L t j, Only ℓ L s q.2
    · obtain ⟨s, hs, h⟩ := ho
      have hs' := mem_filter.1 hs
      have sL : s ≤ L := by have := mem_range.1 hs'.1; omega
      have o1 : ∑ r ∈ across L t j, one (Only ℓ L r q.2) = 1 := by
        rw [sum_eq_single_of_mem s hs fun r hr ne => if_neg fun h2 => by
          have rL : r ≤ L := by have := mem_range.1 (mem_filter.1 hr).1; omega
          have := h r rL
          rw [h2 r rL, if_pos rfl, if_neg ne] at this
          exact one_ne_zero this]
        exact if_pos h
      by_cases hb : ∃ r ≤ L, viol q.1 (ℓ r) = 1
      · obtain ⟨r, hr, hr1⟩ := hb
        rcases only_or_pair hr hr1 with h2 | ⟨p, hp, h2⟩
        · have a := parity l hq1
          rw [sU, h2.sum hr] at a
          exact absurd a one_ne_zero
        · have a1 : one (Both ℓ p.1 p.2 q.1) ≤ _ := single_le_sum (f := fun p : ℕ × ℕ => one (Both ℓ p.1 p.2 q.1)) (fun s _ => one0 _) hp
          have e : one (Both ℓ p.1 p.2 q.1) = 1 := if_pos h2
          linarith
      · push Not at hb
        have : q.1 (.inl (ℓ j)) ≠ q.2 (.inl (ℓ j)) := by
          have z1 : ∀ r ∈ range j, viol q.1 (ℓ r) + q.1 (.inr (ℓ r)) = U (.inr (ℓ r)) := fun r hr => by
            have := mem_range.1 hr
            rw [(two_cases _).resolve_right (hb r (by omega)), zero_add, hq1 _ (l.sign r (by omega))]
          have z2 : ∀ r ∈ range j, viol q.2 (ℓ r) + q.2 (.inr (ℓ r)) = ((if r = s then 1 else 0) + if r = t then 1 else 0) + U (.inr (ℓ r)) := fun r hr => by
            have := mem_range.1 hr
            rw [h r (by omega), hq2 _ (l.sign r (by omega)), hV, Pi.add_apply, Pi.single_apply]
            have e : ((Sum.inr (ℓ r) : Idx P) = Sum.inr (ℓ t)) ↔ r = t := ⟨fun e => l.inj _ _ (by omega) ht (Sum.inr.inj e), fun e => by rw [e]⟩
            rw [if_congr e rfl rfl]; ring
          rw [chain l q.1 j, chain l q.2 j, hq1 (.inl _) l.first, hq2 (.inl _) l.first, sum_congr rfl z1, sum_congr rfl z2, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
          have f : V (.inl (ℓ 0)) = U (.inl (ℓ 0)) := by rw [hV, Pi.add_apply, Pi.single_apply, if_neg (by simp), add_zero]
          rw [f]
          simp only [mem_range]
          have ne := hs'.2
          by_cases c1 : s < j <;> by_cases c2 : t < j
          · exact absurd (by simp [c1, c2]) ne
          · rw [if_pos c1, if_neg c2]
            have : ∀ x y : ZMod 2, x + y ≠ x + (1 + 0 + y) := by decide
            exact this _ _
          · rw [if_neg c1, if_pos c2]
            have : ∀ x y : ZMod 2, x + y ≠ x + (0 + 1 + y) := by decide
            exact this _ _
          · exact absurd (by simp [c1, c2]) ne
        have e : dis place (ℓ j).1 q.1 q.2 = 1 := dis_eq_one (cell := place) this
        linarith
    · push Not at ho
      rw [sum_eq_zero fun s hs => if_neg (ho s hs)]
      linarith
  have := integral_mono_ae (int _) (int _) pt
  rw [integral_sub (int _) (int _), integral_finsetSum _ fun _ _ => int _, integral_finsetSum _ fun _ _ => int _] at this
  rw [sum_congr rfl fun s hs => ((coupling_law hp c (Only ℓ L s)).2.trans (eq s (by have := mem_range.1 (mem_filter.1 hs).1; omega))),
    sum_congr rfl fun (p : ℕ × ℕ) _ => (coupling_law hp c (Both ℓ p.1 p.2)).1, sum_const, nsmul_eq_mul] at this
  have low : (1 - ((L : ℝ) + 1) ^ 2 * ρ ^ 2) / (L + 1) ≤ u := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) #(across L t j))
  linarith [psum U]

end Line

/-! ## Geometry of the cells -/

/-- Integer coordinates. -/
def vec (P : ℕ+) (u : Axis → ℤ) : Site P := fun a => ((u a : ℤ) : ZMod P.val)

/-- The step across a face, in integers. -/
def outz (f : Face) : Axis → ℤ := Pi.single f.1.succ (sgn f.2)

theorem vec_add (u v : Axis → ℤ) : vec P (u + v) = vec P u + vec P v := by funext a; simp [vec]

theorem vec_zero : vec P 0 = 0 := by funext a; simp [vec]

theorem out_eq (f : Face) : out P f = vec P (outz f) := by
  funext a; unfold out vec outz
  by_cases h : a = f.1.succ
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Int.cast_zero]

theorem along_eq : along P = vec P (Pi.single 0 1) := by
  funext a; unfold along vec
  by_cases h : a = 0
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Int.cast_zero]

theorem cast_abs {m : ℤ} (h : 2 * m.natAbs ≤ P) : ((m : ZMod P.val)).valMinAbs.natAbs = m.natAbs := by
  have key : ((m.natAbs : ℕ) : ZMod P.val).valMinAbs = m.natAbs := ZMod.valMinAbs_natCast_of_le_half (by omega)
  rcases Int.natAbs_eq m with e | e
  · rw [e, Int.cast_natCast, key]
  · rw [e, Int.cast_neg, Int.cast_natCast, ZMod.natAbs_valMinAbs_neg, key]; simp

theorem in_ball {x : Site P} {u v : Axis → ℤ} {r : ℕ} (h : ∀ a, (u a - v a).natAbs ≤ r) : x + vec P u ∈ ball (x + vec P v) r :=
  mem_ball.2 fun a => (cdist_le_of_eq (m := u a - v a) (by simp [vec])).trans (h a)

theorem out_ball {x : Site P} {u v : Axis → ℤ} {r : ℕ} (a : Axis) (h : r < (u a - v a).natAbs) (h2 : 2 * (u a - v a).natAbs ≤ P) :
    x + vec P u ∉ ball (x + vec P v) r := fun hm => by
  have := mem_ball.1 hm a
  unfold cdist at this
  rw [show (x + vec P u) a - (x + vec P v) a = ((u a - v a : ℤ) : ZMod P.val) by simp [vec], cast_abs h2] at this
  omega

/-- The coordinates that a bond reads. -/
def Reads (b : Bond P) (e : Idx P) : Prop := e = .inl b ∨ e = .inl (next b) ∨ e = .inr b

theorem reads_near {b : Bond P} {e e' : Idx P} (h : Reads b e) (h' : Reads b e') : place e ∈ ball (place e') 1 := by
  have form : ∀ {e : Idx P}, Reads b e → ∃ u : Axis → ℤ, (u = 0 ∨ u = Pi.single 0 1 ∨ u = outz b.2.1) ∧ place e = b.1 + vec P u := fun {e} he => by
    rcases he with rfl | rfl | rfl
    · exact ⟨0, Or.inl rfl, by rw [vec_zero, add_zero]; rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), by simp [place, next, along_eq]⟩
    · exact ⟨_, Or.inr (Or.inr rfl), by simp [place, out_eq]⟩
  obtain ⟨u, hu, e1⟩ := form h
  obtain ⟨v, hv, e2⟩ := form h'
  rw [e1, e2]
  refine in_ball ?_
  have d1 : ∀ (f : Face) (a : Axis), (outz f a).natAbs ≤ 1 := by unfold outz sgn; decide
  have d2 : ∀ (f : Face) (a : Axis), ((Pi.single 0 1 : Axis → ℤ) a - outz f a).natAbs ≤ 1 := by unfold outz sgn; decide
  have d3 : ∀ (f : Face) (a : Axis), (outz f a - (Pi.single 0 1 : Axis → ℤ) a).natAbs ≤ 1 := by unfold outz sgn; decide
  have d4 : ∀ a : Axis, ((Pi.single 0 1 : Axis → ℤ) a).natAbs ≤ 1 := by decide
  intro a
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · simp
  · simpa using d4 a
  · simpa using d1 b.2.1 a
  · simpa using d4 a
  · simp
  · exact d2 b.2.1 a
  · simpa using d1 b.2.1 a
  · exact d3 b.2.1 a
  · simp

theorem viol_congr {U V : Idx P → ZMod 2} {b : Bond P} (h : ∀ e, Reads b e → U e = V e) : viol U b = viol V b := by
  unfold viol; rw [h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr rfl))]

open Classical in
/-- **The Markov property**, with range one. -/
def plantedSplit (Y : Finset (Site P)) : Split place (pw (P := P)) Y (thick Y) :=
  let A : Finset (Bond P) := {b | ∃ e, Reads b e ∧ place e ∈ Y}
  { inner := fun U => ∏ b ∈ A, if viol U b = 0 then 1 else rate b
    outer := fun U => ∏ b ∈ Aᶜ, if viol U b = 0 then 1 else rate b
    inner_meas := measurable_of_finite _
    outer_meas := measurable_of_finite _
    inner_nonneg := fun _ => prod_nonneg fun b _ => (fac_pos _ b).le
    outer_nonneg := fun _ => prod_nonneg fun b _ => (fac_pos _ b).le
    inner_bdd := ⟨1, fun _ => prod_le_one (fun b _ => (fac_pos _ b).le) fun b _ => fac_le _ b⟩
    outer_bdd := ⟨1, fun _ => prod_le_one (fun b _ => (fac_pos _ b).le) fun b _ => fac_le _ b⟩
    eq := fun U => (prod_mul_prod_compl A _).symm
    inner_local := fun U V h => prod_congr rfl fun b hb => by
      obtain ⟨e, he, hY⟩ := (mem_filter.1 hb).2
      rw [viol_congr fun e' he' => h e' (mem_thick.2 ⟨_, hY, reads_near he' he⟩)]
    outer_local := fun U V h => prod_congr rfl fun b hb => by
      rw [viol_congr fun e' he' => h e' fun hY => mem_compl.1 hb (mem_filter.2 ⟨mem_univ _, e', he', hY⟩)] }

/-! ## Exact independence -/

section Indep

theorem mean_sum (F : (Idx P → ZMod 2) → ℂ) : (planted P).mean F = (∑ U, F U * (pw U : ℂ)) / ∑ U : Idx P → ZMod 2, (pw U : ℂ) := by
  unfold Weight.mean
  rw [int_sum, int_sum]
  have a1 : (atom (Idx P) : ℂ) ≠ 0 := by exact_mod_cast (atom_pos (T := Idx P)).ne'
  rw [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, mul_div_mul_left _ _ a1, Complex.ofReal_sum]
  rfl

/-- New signs: the pattern of broken bonds. In these coordinates everything is independent. -/
def shear (U : Idx P → ZMod 2) : Idx P → ZMod 2
  | .inl b => U (.inl b)
  | .inr b => viol U b

theorem shear_shear (U : Idx P → ZMod 2) : shear (shear U) = U := by
  funext e
  rcases e with b | b
  · rfl
  · show U (.inl b) + U (.inl (next b)) + (U (.inl b) + U (.inl (next b)) + U (.inr b)) = _
    have : ∀ x y z : ZMod 2, x + y + (x + y + z) = z := by decide
    exact this _ _ _

/-- The weight in the new coordinates. -/
def free (U : Idx P → ZMod 2) : ℝ := wt fun b => U (.inr b)

theorem pw_shear (U : Idx P → ZMod 2) : pw (shear U) = free U := by
  unfold pw free
  congr 1; funext b
  exact congrFun (shear_shear U) (.inr b)

/-- **Any two sets of cells at distance at least `3` are exactly independent.** `H` is any function of the spins and signs in `A` (first place) and in `B` (second place). -/
theorem planted_indep {A B : Finset (Site P)} (far : ∀ a ∈ A, ∀ b ∈ B, b ∉ ball a 2) {H : (Idx P → ZMod 2) → (Idx P → ZMod 2) → ℂ}
    (hA : ∀ U U' V, (∀ e, place e ∈ A → U e = U' e) → H U V = H U' V) (hB : ∀ U V V', (∀ e, place e ∈ B → V e = V' e) → H U V = H U V') :
    (planted P).mean (fun U => H U U) = (planted P).mean fun U => (planted P).mean (H U) := by
  let Φ : Equiv.Perm (Idx P → ZMod 2) := Function.Involutive.toPerm shear shear_shear
  let gl := glue (X := ZMod 2) (place (P := P)) (thick B)
  have gg : ∀ U V, gl (gl U V) (gl V U) = U := fun U V => by
    funext e; by_cases h : place e ∈ thick B <;> simp [gl, glue, h]
  let τ : Equiv.Perm ((Idx P → ZMod 2) × (Idx P → ZMod 2)) := Function.Involutive.toPerm (fun q => (gl q.1 q.2, gl q.2 q.1)) fun q => by
    simp only [gg]
  have local_ : ∀ {U V : Idx P → ZMod 2} {C : Finset (Site P)}, (∀ e, place e ∈ thick C → U e = V e) → ∀ e, place e ∈ C → shear U e = shear V e :=
    fun {U V C} h e he => by
      rcases e with b | b
      · exact h _ (subset_thick C he)
      · exact viol_congr fun e' he' => h e' (mem_thick.2 ⟨_, he, reads_near he' (Or.inr (Or.inr rfl))⟩)
  have g1 : ∀ U V, H (shear (gl U V)) (shear (gl U V)) = H (shear U) (shear V) := fun U V => by
    refine (hA _ (shear U) _ (local_ (U := gl U V) (V := U) fun e he => if_neg fun hB' => ?_)).trans
      (hB _ _ (shear V) (local_ (U := gl U V) (V := V) fun e he => if_pos he))
    obtain ⟨a, ha, h2⟩ := mem_thick.1 he
    obtain ⟨b, hb, h3⟩ := mem_thick.1 hB'
    refine far a ha b hb (mem_ball.2 fun c => ?_)
    have t := cdist_triangle (b c) (place e c) (a c)
    rw [cdist_comm (b c) (place e c)] at t
    have := mem_ball.1 h2 c; have := mem_ball.1 h3 c; omega
  have g2 : ∀ U V, free (gl U V) * free (gl V U) = free U * free V := fun U V => by
    unfold free wt
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun b _ => ?_
    by_cases h : place (.inr b) ∈ thick B
    · simp only [gl, glue, h, if_true]; exact mul_comm _ _
    · simp only [gl, glue, h, if_false]
  have N0 : (∑ U : Idx P → ZMod 2, (pw U : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sum]; exact_mod_cast (sum_pos (fun U _ => pw_pos U) univ_nonempty).ne'
  have key : (∑ U, H U U * (pw U : ℂ)) * ∑ V : Idx P → ZMod 2, (pw V : ℂ) = ∑ U, (∑ V, H U V * (pw V : ℂ)) * (pw U : ℂ) := by
    rw [← Equiv.sum_comp Φ fun U => H U U * (pw U : ℂ), ← Equiv.sum_comp Φ fun V => (pw V : ℂ), ← Equiv.sum_comp Φ fun U => (∑ V, H U V * (pw V : ℂ)) * (pw U : ℂ)]
    have r1 : ∀ U, ∑ V, H (Φ U) V * (pw V : ℂ) = ∑ V, H (Φ U) (Φ V) * (pw (Φ V) : ℂ) := fun U =>
      (Equiv.sum_comp Φ fun V => H (Φ U) V * (pw V : ℂ)).symm
    simp_rw [r1]
    have r2 : ∀ U, pw (Φ U) = free U := pw_shear
    simp_rw [r2, sum_mul_sum, sum_mul]
    rw [← Fintype.sum_prod_type' fun U V => H (Φ U) (Φ U) * (free U : ℂ) * (free V : ℂ), ← Fintype.sum_prod_type' fun U V => H (Φ U) (Φ V) * (free V : ℂ) * (free U : ℂ)]
    refine (Equiv.sum_comp τ fun q : (Idx P → ZMod 2) × (Idx P → ZMod 2) => H (Φ q.1) (Φ q.1) * (free q.1 : ℂ) * (free q.2 : ℂ)).symm.trans ?_
    refine sum_congr rfl fun ⟨U, V⟩ _ => ?_
    show H (shear (gl U V)) (shear (gl U V)) * (free (gl U V) : ℂ) * (free (gl V U) : ℂ) = H (shear U) (shear V) * (free V : ℂ) * (free U : ℂ)
    rw [g1, mul_assoc, ← Complex.ofReal_mul, g2]
    push_cast; ring
  rw [mean_sum, mean_sum]
  simp_rw [mean_sum]
  rw [div_eq_div_iff N0 N0, key, sum_mul]
  refine sum_congr rfl fun U _ => ?_
  field_simp

end Indep

/-! ## A typical boundary to start from -/

section Typical

/-- The probability in the whole torus. -/
def pr (P : ℕ+) (E : (Idx P → ZMod 2) → Prop) : ℝ := law place pw univ 0 E

open Classical in
theorem pr_eq (E : (Idx P → ZMod 2) → Prop) : pr P E = (∑ W, if E W then pw W else 0) / ∑ W : Idx P → ZMod 2, pw W := by
  have : ∀ W, glue place univ (0 : Idx P → ZMod 2) W = W := fun W => funext fun e => if_pos (mem_univ _)
  unfold pr law; simp only [this]

theorem meanR_eq (G : Set (Idx P → ZMod 2)) : (planted P).meanR (Gᶜ.indicator fun _ => 1) = pr P fun W => W ∉ G := by
  classical
  unfold Weight.meanR
  rw [mean_sum, pr_eq]
  have : ∑ U, ((Gᶜ.indicator (fun _ => (1 : ℝ)) U : ℝ) : ℂ) * (pw U : ℂ) = ((∑ W, if W ∉ G then pw W else 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases h : U ∈ G
    · simp [h]
    · simp [h]
  rw [this, ← Complex.ofReal_sum, ← Complex.ofReal_div, Complex.ofReal_re]
  congr!

theorem pr_nonneg (E : (Idx P → ZMod 2) → Prop) : 0 ≤ pr P E := law_nonneg pw_pos _ _

theorem pr_le_one (E : (Idx P → ZMod 2) → Prop) : pr P E ≤ 1 := law_le_one pw_pos _ _

open Classical in
/-- `1` if the statement holds, else `0`. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_true {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num

theorem pr_form {α : Type*} (S : Finset α) (E : α → (Idx P → ZMod 2) → Prop) (a : α → ℝ) :
    ∑ x ∈ S, a x * pr P (E x) = (∑ W, (∑ x ∈ S, a x * ind (E x W)) * pw W) / ∑ W : Idx P → ZMod 2, pw W := by
  simp only [pr_eq]
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun W _ => sum_congr rfl fun x _ => ?_
  unfold ind; split_ifs <;> simp

/-- A pointwise inequality between sums of events gives one for the probabilities. -/
theorem pr_sum {α α' : Type*} (S : Finset α) (S' : Finset α') (E : α → (Idx P → ZMod 2) → Prop) (E' : α' → (Idx P → ZMod 2) → Prop) (a : α → ℝ) (a' : α' → ℝ)
    (h : ∀ W, ∑ x ∈ S, a x * ind (E x W) ≤ ∑ x ∈ S', a' x * ind (E' x W)) :
    ∑ x ∈ S, a x * pr P (E x) ≤ ∑ x ∈ S', a' x * pr P (E' x) := by
  rw [pr_form, pr_form]
  exact div_le_div_of_nonneg_right (sum_le_sum fun W _ => mul_le_mul_of_nonneg_right (h W) (pw_pos W).le)
    (sum_pos (fun U _ => pw_pos (P := P) U) univ_nonempty).le

theorem viol_sign (b : Bond P) : viol (Pi.single (.inr b) 1 : Idx P → ZMod 2) = Pi.single b 1 := by
  funext x; simp only [viol, Pi.single_apply, reduceCtorEq, if_false, zero_add, Sum.inr.injEq]

theorem triv (h : Idx P → ZMod 2) (e : Idx P) (he : place e ∉ (univ : Finset (Site P))) : h e = 0 := absurd (mem_univ _) he

theorem pr_viol (b : Bond P) : pr P (fun W => viol W b = 1) ≤ rate b :=
  (law_shift (E' := fun _ => True) pw_pos (triv (Pi.single (.inr b) 1)) (rate_pos b).le fun W hW =>
    ⟨trivial, by unfold pw; rw [viol_add, viol_sign]; exact (wt_mend hW).le⟩).trans (mul_le_of_le_one_right (rate_pos b).le (pr_le_one _))

theorem pr_viol2 {b b' : Bond P} (h : b ≠ b') : pr P (fun W => viol W b = 1 ∧ viol W b' = 1) ≤ rate b * rate b' :=
  (law_shift (E' := fun W => viol W b' = 1) pw_pos (triv (Pi.single (.inr b) 1)) (rate_pos b).le fun W hW =>
    ⟨by rw [viol_add, viol_sign, Pi.add_apply, Pi.single_eq_of_ne h.symm, add_zero]; exact hW.2, by unfold pw; rw [viol_add, viol_sign]; exact (wt_mend hW.1).le⟩).trans
      (mul_le_mul_of_nonneg_left (pr_viol b') (rate_pos b).le)

/-- No typical boundary with a clean line stays typical when the sign of the bond `b` changes. -/
def Fails (G : Set (Idx P → ZMod 2)) (line : Finset (Bond P)) (b : Bond P) : Prop :=
  ∀ U ∈ G, U + Pi.single (.inr b) 1 ∈ G → ¬ ∀ x ∈ line, viol U x = 0

/-- **A set of small probability cannot exclude many patterns.** Bonds of one scale with factor `ρ`; lines `line b ∋ b` of at most `1 / (8 ρ)` bonds. At most `1 / (48 ρ)` bonds fail. -/
theorem card_fails {G : Set (Idx P → ZMod 2)} (hG : pr P (fun W => W ∉ G) ≤ 1 / 10000) {ρ : ℝ} (r0 : 0 < ρ) (F : Finset (Bond P)) (line : Bond P → Finset (Bond P))
    (hr : ∀ b ∈ F, ∀ x ∈ line b, rate x = ρ) (hb : ∀ b ∈ F, b ∈ line b) (hn : ∀ b ∈ F, (#(line b) : ℝ) * ρ ≤ 1 / 8) (hF : ∀ b ∈ F, Fails G (line b) b) :
    (#F : ℝ) * ρ ≤ 1 / 48 := by
  classical
  have rF : ∀ b ∈ F, rate b = ρ := fun b h => hr b h b (hb b h)
  -- each bond that fails puts weight on the exceptional set
  have each : ∀ b ∈ F, ρ / 2 ≤ pr P fun W => W ∉ G ∧ viol W b = 1 := fun b h => by
    have a1 : pr P (fun W => W ∈ G ∧ ∀ x ∈ line b, viol W x = 0) ≤ ρ⁻¹ * pr P fun W => W ∉ G ∧ viol W b = 1 :=
      law_shift pw_pos (triv (Pi.single (.inr b) 1)) (inv_nonneg.2 r0.le) fun W hW =>
        ⟨⟨fun h2 => hF b h W hW.1 h2 hW.2, by rw [viol_add, viol_sign, Pi.add_apply, Pi.single_eq_same, hW.2 b (hb b h), zero_add]⟩, by
          unfold pw
          rw [viol_add, viol_sign, wt_break (hW.2 b (hb b h)), rF b h, ← mul_assoc, inv_mul_cancel₀ r0.ne', one_mul]⟩
    have a2 : 1 ≤ pr P (fun W => W ∈ G ∧ ∀ x ∈ line b, viol W x = 0) + pr P (fun W => W ∉ G) + ∑ x ∈ line b, pr P fun W => viol W x = 1 := by
      have := pr_sum (P := P) (univ : Finset Unit) (univ : Finset (Fin 2 ⊕ line b)) (fun _ _ => True)
        (Sum.elim ![fun W => W ∈ G ∧ ∀ x ∈ line b, viol W x = 0, fun W => W ∉ G] fun x W => viol W x.1 = 1) (fun _ => 1) (fun _ => 1) fun W => by
          simp only [univ_unique, sum_singleton, one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          have p3 := sum_nonneg fun (x : line b) (_ : x ∈ univ) => ind_nonneg (viol W x.1 = 1)
          have p1 := ind_nonneg (W ∈ G ∧ ∀ x ∈ line b, viol W x = 0)
          have p2 := ind_nonneg (W ∉ G)
          rw [ind_true trivial]
          by_cases g1 : W ∈ G
          · by_cases g2 : ∀ x ∈ line b, viol W x = 0
            · rw [ind_true ⟨g1, g2⟩]; linarith
            · push Not at g2
              obtain ⟨x, hx, hv⟩ := g2
              have := single_le_sum (fun (x : line b) (_ : x ∈ univ) => ind_nonneg (viol W x.1 = 1)) (mem_univ ⟨x, hx⟩)
              rw [ind_true ((two_cases _).resolve_left hv)] at this
              linarith
          · rw [ind_true g1]; linarith
      simp only [univ_unique, sum_singleton, one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      have t : pr P (fun _ => True) = 1 := by
        rw [pr_eq]; simp only [if_true]
        exact div_self (sum_pos (fun U _ => pw_pos (P := P) U) univ_nonempty).ne'
      rw [t] at this
      rwa [← sum_coe_sort (line b)]
    have a3 : ∑ x ∈ line b, pr P (fun W => viol W x = 1) ≤ 1 / 8 := by
      refine (sum_le_card_nsmul _ _ ρ fun x hx => (pr_viol x).trans_eq (hr b h x hx)).trans ?_
      rw [nsmul_eq_mul]; exact hn b h
    have a4 : (1 : ℝ) / 2 ≤ ρ⁻¹ * pr P fun W => W ∉ G ∧ viol W b = 1 := by linarith
    have := mul_le_mul_of_nonneg_left a4 r0.le
    rw [← mul_assoc, mul_inv_cancel₀ r0.ne', one_mul] at this
    linarith
  -- a second moment bounds the weight there
  set l := (#F : ℝ) * ρ with hl
  have l0 : 0 ≤ l := by positivity
  rcases l0.eq_or_lt with h | lp
  · rw [← h]; norm_num
  have up : ∑ b ∈ F, (100 * l) * pr P (fun W => W ∉ G ∧ viol W b = 1) ≤ (100 * l) ^ 2 * pr P (fun W => W ∉ G) + ∑ q ∈ F ×ˢ F, pr P fun W => viol W q.1 = 1 ∧ viol W q.2 = 1 := by
    have := pr_sum (P := P) F (univ.disjSum (F ×ˢ F) : Finset (Unit ⊕ (Bond P × Bond P))) (fun b W => W ∉ G ∧ viol W b = 1)
      (Sum.elim (fun _ W => W ∉ G) fun q W => viol W q.1 = 1 ∧ viol W q.2 = 1) (fun _ => 100 * l) (Sum.elim (fun _ => (100 * l) ^ 2) fun _ => 1) fun W => by
        rw [sum_disjSum]
        simp only [univ_unique, sum_singleton, Sum.elim_inl, Sum.elim_inr, one_mul]
        set N : ℝ := ∑ b ∈ F, ind (viol W b = 1) with hN
        have n2 : ∑ q ∈ F ×ˢ F, ind (viol W q.1 = 1 ∧ viol W q.2 = 1) = N ^ 2 := by
          rw [sum_product, sq, hN, sum_mul_sum]
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          by_cases h1 : viol W a = 1 <;> by_cases h2 : viol W b = 1 <;> simp [ind, h1, h2]
        rw [n2, ← mul_sum]
        by_cases g : W ∈ G
        · simp [ind, g]; positivity
        · have : ∑ b ∈ F, ind (W ∉ G ∧ viol W b = 1) = N := sum_congr rfl fun b _ => by simp [g]
          rw [this, ind_true g]
          nlinarith [sq_nonneg (100 * l - N), sq_nonneg (100 * l + N), sq_nonneg N, sq_nonneg (100 * l)]
    rw [sum_disjSum] at this
    simpa using this
  have second : ∑ q ∈ F ×ˢ F, pr P (fun W => viol W q.1 = 1 ∧ viol W q.2 = 1) ≤ l + l ^ 2 := by
    have : ∀ q ∈ F ×ˢ F, pr P (fun W => viol W q.1 = 1 ∧ viol W q.2 = 1) ≤ (if q.1 = q.2 then ρ else 0) + ρ ^ 2 := fun q hq => by
      obtain ⟨h1, h2⟩ := mem_product.1 hq
      by_cases h : q.1 = q.2
      · rw [if_pos h]
        have : pr P (fun W => viol W q.1 = 1 ∧ viol W q.2 = 1) ≤ rate q.2 := by rw [h]; simp only [and_self]; exact pr_viol _
        rw [rF _ h2] at this
        have := sq_nonneg ρ; linarith
      · rw [if_neg h, zero_add]
        have := pr_viol2 h
        rwa [rF _ h1, rF _ h2, ← sq] at this
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_product]
    simp only [sum_ite_eq, sum_ite_mem, inter_self, sum_const, card_product, nsmul_eq_mul, hl]
    push_cast; ring
  have low : 100 * l * (l / 2) ≤ ∑ b ∈ F, (100 * l) * pr P (fun W => W ∉ G ∧ viol W b = 1) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := card_nsmul_le_sum F _ (ρ / 2) each
    rw [nsmul_eq_mul] at this
    linarith
  have q0 := mul_le_mul_of_nonneg_left hG (sq_nonneg (100 * l))
  -- `50 l² ≤ l² + l + l²`
  nlinarith

end Typical

/-! ## The lines of a block -/

section Block
variable (i : Site P) (R : ℕ)

/-- The coordinates of the `j`-th spin on the line through `p`. -/
def lv (p : Axis → Fin (2 * R + 1)) (j : ℕ) : Axis → ℤ := fun a => if a = 0 then (j : ℤ) - (R + 1) else (p a : ℤ) - R

/-- The line through the cell `p` of the block, in the layer at the face `f`. -/
def lineAt (m : Fin ((P : ℕ) + 1)) (p : Axis → Fin (2 * R + 1)) (f : Face) (j : ℕ) : Bond P := (i + vec P (lv R p j), (f, m))

/-- The cell `p` lies next to the face `f`. -/
def Layer (p : Axis → Fin (2 * R + 1)) (f : Face) : Prop := p f.1.succ = if f.2 then Fin.last _ else 0

instance (p : Axis → Fin (2 * R + 1)) (f : Face) : Decidable (Layer R p f) := by unfold Layer; infer_instance

variable {i R}

theorem mem_ball_vec {u : Axis → ℤ} {r : ℕ} (h : ∀ a, (u a).natAbs ≤ r) : i + vec P u ∈ ball i r := by
  have := in_ball (x := i) (u := u) (v := 0) (r := r) (by simpa using h)
  rwa [show i + vec P 0 = i by funext a; simp [vec]] at this

theorem notMem_ball_vec {u : Axis → ℤ} {r : ℕ} (a : Axis) (h : r < (u a).natAbs) (h2 : 2 * (u a).natAbs ≤ P) : i + vec P u ∉ ball i r := by
  have := out_ball (x := i) (u := u) (v := 0) (r := r) a (by simpa using h) (by simpa using h2)
  rwa [show i + vec P 0 = i by funext a; simp [vec]] at this

theorem line_inj {p : Axis → Fin (2 * R + 1)} (hP : 2 * R + 2 ≤ (P : ℕ)) {s s' : ℕ} (hs : s ≤ 2 * R + 1) (hs' : s' ≤ 2 * R + 1)
    (h : ((lv R p s 0 : ℤ) : ZMod P.val) = ((lv R p s' 0 : ℤ) : ZMod P.val)) : s = s' := by
  have : ((s : ℕ) : ZMod P.val) = ((s' : ℕ) : ZMod P.val) := by
    simp only [lv, if_true] at h
    push_cast at h
    simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at this
  have hP' : 2 * R + 2 ≤ P.val := hP
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem line_of_layer (hP : 2 * R + 2 ≤ (P : ℕ)) (m : Fin ((P : ℕ) + 1)) {p : Axis → Fin (2 * R + 1)} {f : Face} (hf : Layer R p f) :
    Line (ball i R) (2 * R + 1) (lineAt i R m p f) where
  step j := by
    refine Prod.ext ?_ rfl
    show i + vec P (lv R p (j + 1)) = i + vec P (lv R p j) + along P
    rw [along_eq, add_assoc, ← vec_add]
    congr 2; funext a
    by_cases h : a = 0
    · subst h; simp [lv]; ring
    · simp [lv, h]
  inj s s' hs hs' h := by
    have := congrFun (add_left_cancel (Prod.ext_iff.1 h).1) 0
    exact line_inj hP hs hs' this
  spin j h h' := mem_ball_vec fun a => by
    have := (p a).2
    unfold lv; split_ifs <;> omega
  sign s hs := by
    show i + vec P (lv R p s) + out P f ∉ _
    rw [out_eq, add_assoc, ← vec_add]
    have e : ((lv R p s + outz f) f.1.succ).natAbs = R + 1 := by
      simp only [Pi.add_apply, lv, outz, Fin.succ_ne_zero, if_false, Pi.single_eq_same]
      rw [hf]; unfold sgn
      cases f.2
      · simp; omega
      · simp; omega
    exact notMem_ball_vec f.1.succ (by omega) (by omega)
  first := notMem_ball_vec 0 (by simp [lv]; omega) (by simp [lv]; omega)
  last := notMem_ball_vec 0 (by simp [lv]; omega) (by simp [lv]; omega)

/-- The boundary cell that holds the sign of the bond `t`. -/
def ycell (i : Site P) (R : ℕ) (p : Axis → Fin (2 * R + 1)) (q : Face × ℕ) : Site P := i + vec P (lv R p q.2) + out P q.1

/-- Different faces and different bonds give different boundary cells. -/
theorem ycell_inj (hP : 2 * R + 2 ≤ (P : ℕ)) (h4 : 4 ≤ (P : ℕ)) (p : Axis → Fin (2 * R + 1)) {q q' : Face × ℕ} (hq : q.2 ≤ 2 * R + 1) (hq' : q'.2 ≤ 2 * R + 1)
    (h : ycell i R p q = ycell i R p q') : q = q' := by
  have form : ∀ q, ycell i R p q = i + vec P (lv R p q.2 + outz q.1) := fun q => by
    unfold ycell
    rw [out_eq, add_assoc, ← vec_add]
  rw [form, form] at h
  have c := fun a => congrFun (add_left_cancel h) a
  have z : ∀ f : Face, outz f 0 = 0 := by unfold outz sgn; decide
  have t : q.2 = q'.2 := line_inj (p := p) hP hq hq' (by simpa [vec, z] using c 0)
  have d : ∀ (f f' : Face) (a : Axis), (outz f a - outz f' a).natAbs ≤ 2 := by unfold outz sgn; decide
  have inj : ∀ f f' : Face, (∀ a, outz f a = outz f' a) → f = f' := by unfold outz sgn; decide
  refine Prod.ext (inj _ _ fun a => ?_) t
  have ca := c a
  rw [t] at ca
  have ca' : ((outz q.1 a - outz q'.1 a : ℤ) : ZMod P.val) = 0 := by
    simp only [vec, Pi.add_apply, Int.cast_add] at ca
    push_cast; rw [sub_eq_zero]; exact add_left_cancel ca
  have := cast_abs (P := P) (m := outz q.1 a - outz q'.1 a) (by have := d q.1 q'.1 a; omega)
  rw [ca', ZMod.valMinAbs_zero] at this
  simp at this
  omega

theorem cell_inj (hP : 2 * R + 2 ≤ (P : ℕ)) {p p' : Axis → Fin (2 * R + 1)} (h : (i + vec P fun a => (p a : ℤ) - R) = i + vec P fun a => (p' a : ℤ) - R) : p = p' := by
  funext a
  have c := congrFun (add_left_cancel h) a
  simp only [vec] at c
  push_cast at c
  have c' : ((p a : ℕ) : ZMod P.val) = ((p' a : ℕ) : ZMod P.val) := by simpa using c
  rw [ZMod.natCast_eq_natCast_iff'] at c'
  have hP' : 2 * R + 2 ≤ P.val := hP
  have := (p a).2; have := (p' a).2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at c'
  exact Fin.ext c'

/-! ## Counting -/

theorem sum_across {L j : ℕ} (hj : j ≤ L) : ∑ t ∈ range (L + 1), (#(across L t j) : ℝ) = 2 * j * (L + 1 - j) := by
  have c1 : #{s ∈ range (L + 1) | s < j} = j := by
    rw [show ({s ∈ range (L + 1) | s < j} : Finset ℕ) = range j by ext; simp; omega, card_range]
  have c2 : #{s ∈ range (L + 1) | ¬ s < j} = L + 1 - j := by
    have := card_filter_add_card_filter_not (s := range (L + 1)) (fun s => s < j)
    rw [card_range] at this; omega
  have e : ∀ t, (#(across L t j) : ℝ) = if t < j then ((L + 1 - j : ℕ) : ℝ) else (j : ℝ) := fun t => by
    unfold across
    split_ifs with h
    · rw [filter_congr fun s _ => show (s < j) ≠ (t < j) ↔ ¬ s < j by simp [h], c2]
    · rw [filter_congr fun s _ => show (s < j) ≠ (t < j) ↔ s < j by simp [h], c1]
  rw [sum_congr rfl fun t _ => e t, sum_ite, sum_const, sum_const, c1, c2, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega)]
  push_cast; ring

theorem sum_line (L : ℕ) : ∑ x : Fin L, 2 * (((x : ℕ) : ℝ) + 1) * (L + 1 - ((x : ℕ) + 1)) = L * (L + 1) * (L + 2) / 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun x => 2 * ((x : ℝ) + 1) * (L + 1 - (x + 1))) L]
  have : ∀ m : ℕ, ∑ x ∈ range m, 2 * ((x : ℝ) + 1) * (L + 1 - (x + 1)) = (L + 1) * m * (m + 1) - m * (m + 1) * (2 * m + 1) / 3 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [this]; ring

/-- Each of the six layers has `(2 R + 1)²` lines. -/
theorem sum_layers (g : Fin (2 * R + 1) → ℝ) :
    ∑ p : Axis → Fin (2 * R + 1), ∑ f : Face, (if Layer R p f then g (p 0) else 0) = 6 * (2 * R + 1) ^ 2 * ∑ x, g x := by
  rw [sum_comm]
  have one : ∀ f : Face, ∑ p : Axis → Fin (2 * R + 1), (if Layer R p f then g (p 0) else 0) = (2 * R + 1) ^ 2 * ∑ x, g x := fun f => by
    let e : Fin (2 * R + 1) := if f.2 then Fin.last _ else 0
    let h : Axis → Fin (2 * R + 1) → ℝ := fun a x => if a = 0 then g x else if a = f.1.succ then (if x = e then 1 else 0) else 1
    have e1 : ∀ p : Axis → Fin (2 * R + 1), (if Layer R p f then g (p 0) else 0) = ∏ a, h a (p a) := fun p => by
      have hL : Layer R p f ↔ p f.1.succ = e := Iff.rfl
      rw [if_congr hL rfl rfl, Fin.prod_univ_four]
      obtain ⟨a, b⟩ := f
      fin_cases a <;> simp [h]
    have e2 := Finset.prod_univ_sum (fun _ : Axis => (univ : Finset (Fin (2 * R + 1)))) h
    rw [Fintype.piFinset_univ] at e2
    rw [sum_congr rfl fun p _ => e1 p, ← e2, Fin.prod_univ_four]
    obtain ⟨a, b⟩ := f
    fin_cases a <;> simp [h] <;> ring
  rw [sum_congr rfl fun f _ => one f, sum_const, card_univ, nsmul_eq_mul]
  simp [Face]; ring

end Block

/-! ## No contraction -/

/-- **The model does not contract, at any radius.** Far regions are exactly independent in it. The bounds hold for every margin `δ ≥ 0` and every choice of typical boundaries with
exceptional probability at most `10⁻⁴`. -/
theorem not_contractsAt_planted {R : ℕ} (hP : 2 * R + 2 ≤ (P : ℕ)) (h6 : 6 ≤ (P : ℕ)) {G : Site P → Set (Idx P → ZMod 2)}
    (hG : ∀ i, (planted P).meanR ((G i)ᶜ.indicator fun _ => 1) ≤ 1 / 10000) {δ : ℝ} (hδ : 0 ≤ δ) :
    ¬ ContractsAt coin place (planted P).toFun G (fun i => ball i R) (fun i => thick (ball i R)) δ := by
  classical
  rintro ⟨k, k0, hk, hsum⟩
  -- one block that is within the budget
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Site P)), ∑ z ∈ ball i R, ∑ y, k i y z ≤ (#(ball i R) : ℝ) := by
    refine exists_le_of_sum_le univ_nonempty ?_
    have a : ∑ z, ∑ i with z ∈ ball i R, ∑ y, k i y z ≤ ∑ z : Site P, (#{i | z ∈ ball i R} : ℝ) :=
      sum_le_sum fun z _ => (hsum z).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith))
    have b : ∀ f : Site P → Site P → ℝ, ∑ z, ∑ i with z ∈ ball i R, f i z = ∑ i, ∑ z ∈ ball i R, f i z := fun f => by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter]; congr 1; ext; simp
    rw [b] at a
    refine a.trans (le_of_eq ?_)
    have := b fun _ _ => 1
    simpa using this
  have hcard : (#(ball i R) : ℝ) ≤ (2 * R + 1) ^ 4 := by exact_mod_cast card_ball i R
  set L := 2 * R + 1 with hL
  have Lr : (L : ℝ) = 2 * R + 1 := by rw [hL]; push_cast; ring
  have L1 : (1 : ℝ) ≤ L := by rw [Lr]; have := Nat.cast_nonneg (α := ℝ) R; linarith
  -- the scale of this radius
  obtain ⟨m, m1, m2⟩ : ∃ m : Fin ((P : ℕ) + 1), 8 * (L + 1) ≤ 2 ^ (m : ℕ) ∧ 2 ^ (m : ℕ) ≤ 16 * (L + 1) := by
    refine ⟨⟨Nat.clog 2 (8 * (L + 1)), Nat.lt_succ_of_le (Nat.clog_le_of_le_pow ?_)⟩, Nat.le_pow_clog one_lt_two _, ?_⟩
    · have : ∀ n, 6 ≤ n → 8 * n ≤ 2 ^ n := fun n hn => by
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ n hn ih => rw [pow_succ]; omega
      exact (by omega : 8 * (L + 1) ≤ 8 * (P : ℕ)).trans (this _ h6)
    · have := Nat.pow_pred_clog_lt_self one_lt_two (show 1 < 8 * (L + 1) by omega)
      have c0 : 0 < Nat.clog 2 (8 * (L + 1)) := Nat.clog_pos one_lt_two (by omega)
      show 2 ^ Nat.clog 2 (8 * (L + 1)) ≤ _
      rw [← Nat.succ_pred_eq_of_pos c0, pow_succ]; omega
  set ρ : ℝ := (1 / 2) ^ (m : ℕ) with hρ'
  have r0 : 0 < ρ := by positivity
  have ρe : ρ * 2 ^ (m : ℕ) = 1 := by rw [hρ', ← mul_pow]; norm_num
  have n1 : ((L : ℝ) + 1) * ρ ≤ 1 / 8 := by
    have : 8 * ((L : ℝ) + 1) ≤ 2 ^ (m : ℕ) := by exact_mod_cast m1
    nlinarith
  have n2 : 1 ≤ 16 * ((L : ℝ) + 1) * ρ := by
    have : (2 : ℝ) ^ (m : ℕ) ≤ 16 * ((L : ℝ) + 1) := by exact_mod_cast m2
    nlinarith
  have hρ : ∀ p f s, rate (lineAt i R m p f s) = ρ := fun _ _ _ => rfl
  set ε := ((L : ℝ) + 1) ^ 2 * ρ ^ 2 with hε
  have ε1 : ε ≤ 1 / 64 := by
    rw [hε, ← mul_pow]
    calc _ ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) n1 2
      _ = _ := by norm_num
  have ε0 : 0 ≤ ε := by positivity
  set c := (1 - ε) / ((L : ℝ) + 1) with hc
  let z : (Axis → Fin (2 * R + 1)) → Site P := fun p => i + vec P fun a => (p a : ℤ) - R
  have zl : ∀ p f, (lineAt i R m p f (p 0 + 1)).1 = z p := fun p f => by
    show i + vec P _ = i + vec P _
    congr 2; funext a
    by_cases h : a = 0
    · subst h; simp [lv]
    · simp [lv, h]
  -- the line of a bond, and the bonds that fail
  let bad : (Axis → Fin (2 * R + 1)) → Face → ℕ → Prop := fun p f t => Fails (G i) ((range (L + 1)).image (lineAt i R m p f)) (lineAt i R m p f t)
  let T : Finset (((Axis → Fin (2 * R + 1)) × Face) × ℕ) := {q ∈ univ ×ˢ range (L + 1) | (Layer R q.1.1 q.1.2 ∧ q.1.1 0 = 0) ∧ bad q.1.1 q.1.2 q.2}
  have base : ∀ p f, lineAt i R m (Function.update p 0 0) f = lineAt i R m p f := fun p f => by
    funext j
    unfold lineAt
    congr 3; funext a
    by_cases h : a = 0
    · subst h; simp [lv]
    · simp [lv, h]
  have layer0 : ∀ p f, Layer R (Function.update p 0 0) f ↔ Layer R p f := fun p f => by
    unfold Layer; rw [Function.update_of_ne (Fin.succ_ne_zero _)]
  have few : (#T : ℝ) * ρ ≤ 1 / 48 := by
    have injT : Set.InjOn (fun q : ((Axis → Fin (2 * R + 1)) × Face) × ℕ => lineAt i R m q.1.1 q.1.2 q.2) T := by
      rintro ⟨⟨p, f⟩, t⟩ hq ⟨⟨p', f'⟩, t'⟩ hq' h
      obtain ⟨h1, ⟨-, h2⟩, -⟩ := mem_filter.1 hq
      obtain ⟨h1', ⟨-, h2'⟩, -⟩ := mem_filter.1 hq'
      have tt := mem_range.1 (mem_product.1 h1).2
      have tt' := mem_range.1 (mem_product.1 h1').2
      have e1 := (Prod.ext_iff.1 h).1
      have e2 : f = f' := (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
      have e3 : t = t' := by
        have := congrFun (add_left_cancel e1) 0
        refine line_inj (p := p) hP (by simp at tt; omega) (by simp at tt'; omega) ?_
        simpa [vec, lv] using this
      have e4 : p = p' := by
        funext a
        by_cases h : a = 0
        · subst h; exact h2.trans h2'.symm
        · have c := congrFun (add_left_cancel e1) a
          simp only [vec, lv, h, if_false] at c
          push_cast at c
          have c' : ((p a : ℕ) : ZMod P.val) = ((p' a : ℕ) : ZMod P.val) := by simpa using c
          rw [ZMod.natCast_eq_natCast_iff'] at c'
          have hP' : 2 * R + 2 ≤ P.val := hP
          have := (p a).2; have := (p' a).2
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at c'
          exact Fin.ext c'
      rw [e2, e3, e4]
    rw [← card_image_of_injOn injT]
    have hG' := hG i
    rw [meanR_eq] at hG'
    -- choose a line for each bond in the image
    have ch : ∀ b ∈ T.image (fun q => lineAt i R m q.1.1 q.1.2 q.2), ∃ p f t, t ≤ L ∧ bad p f t ∧ b = lineAt i R m p f t := fun b hb => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
      obtain ⟨h1, -, h3⟩ := mem_filter.1 hq
      exact ⟨_, _, _, by have := mem_range.1 (mem_product.1 h1).2; omega, h3, rfl⟩
    choose! pp ff tt ht hbad hbe using ch
    refine card_fails hG' r0 _ (fun b => (range (L + 1)).image (lineAt i R m (pp b) (ff b))) (fun b hb x hx => ?_) (fun b hb => ?_) (fun b hb => ?_) fun b hb => ?_
    · obtain ⟨s, -, rfl⟩ := mem_image.1 hx; rfl
    · exact mem_image.2 ⟨tt b, mem_range.2 (by have := ht b hb; omega), (hbe b hb).symm⟩
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ r0.le) n1
      have : #((range (L + 1)).image (lineAt i R m (pp b) (ff b))) ≤ L + 1 := card_image_le.trans (card_range _).le
      exact_mod_cast this
    · have := hbad b hb
      dsimp only [bad] at this
      rwa [← hbe b hb] at this
  -- one influence
  have infl : ∀ p f, Layer R p f → ∀ t ≤ L, #(across L t (p 0 + 1)) * c - ε - (if bad p f t then 1 else 0) ≤ k i (ycell i R p (f, t)) (z p) := fun p f hf t ht => by
    have p0 := (p 0).2
    have l := line_of_layer (i := i) hP m hf
    by_cases hbad : bad p f t
    · rw [if_pos hbad]
      have a1 : (#(across L t (p 0 + 1)) : ℝ) ≤ L + 1 := by
        have : #(across L t (p 0 + 1)) ≤ L + 1 := (card_filter_le _ _).trans (card_range _).le
        exact_mod_cast this
      have c0 : 0 ≤ c := div_nonneg (by linarith) (by positivity)
      have a2 := mul_le_mul_of_nonneg_right a1 c0
      have a3 : ((L : ℝ) + 1) * c = 1 - ε := by rw [hc]; field_simp
      have := k0 i (ycell i R p (f, t)) (z p)
      linarith
    rw [if_neg hbad, sub_zero]
    have hb' := hbad
    dsimp only [bad, Fails] at hb'
    push Not at hb'
    obtain ⟨U, hU, hV, hv⟩ := hb'
    replace hv : ∀ s ≤ L, viol U (lineAt i R m p f s) = 0 := fun s hs => hv _ (mem_image_of_mem _ (mem_range.2 (by omega)))
    have differ : ∀ e, U e ≠ (U + Pi.single (.inr (lineAt i R m p f t)) 1 : Idx P → ZMod 2) e → e = .inr (lineAt i R m p f t) := fun e he => by
      by_contra h; exact he (by rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero])
    have near : ycell i R p (f, t) ∈ thick (ball i R) := by
      rcases Nat.eq_zero_or_pos t with rfl | h
      · refine mem_thick.2 ⟨_, l.spin 1 le_rfl (by omega), ?_⟩
        rw [l.step 0]
        exact reads_near (b := lineAt i R m p f 0) (e := Sum.inr _) (e' := Sum.inl (next _)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
      · exact mem_thick.2 ⟨_, l.spin t h ht, reads_near (b := lineAt i R m p f t) (e := Sum.inr _) (e' := Sum.inl _) (Or.inr (Or.inr rfl)) (Or.inl rfl)⟩
    obtain ⟨γ, hγ, hb⟩ := hk i U _ hU hV (pw_pos _) (pw_pos _) ⟨.inr (lineAt i R m p f t), near, l.sign t ht, by
      rw [Pi.add_apply, Pi.single_eq_same]
      have : ∀ x : ZMod 2, x ≠ x + 1 := by decide
      exact this _⟩
    have low := steer l (hρ p f) ht hv rfl hγ (j := p 0 + 1) (by omega)
    have up := hb (z p) (by rw [← zl p f]; exact l.spin _ (by omega) (by omega))
    rw [zl] at low
    refine low.trans (up.trans ?_)
    rw [sum_eq_single_of_mem (ycell i R p (f, t)) (mem_univ _) fun y _ hy => by
      rw [dis_eq_zero fun e he => ?_, mul_zero]
      by_contra h
      rw [differ e h] at he
      exact hy he.symm]
    exact mul_le_of_le_one_right (k0 _ _ _) dis_le_one
  -- one spin
  let g : Fin (2 * R + 1) → ℝ := fun x => 2 * (((x : ℕ) : ℝ) + 1) * (L + 1 - ((x : ℕ) + 1)) * c - (L + 1) * ε
  let loss : (Axis → Fin (2 * R + 1)) → ℝ := fun p => ∑ f with Layer R p f, ∑ t ∈ range (L + 1), if bad p f t then 1 else 0
  have spin : ∀ p, ∑ f : Face, (if Layer R p f then g (p 0) else 0) - loss p ≤ ∑ y, k i y (z p) := fun p => by
    let S : Finset (Face × ℕ) := (univ.filter fun f => Layer R p f) ×ˢ range (L + 1)
    have inj : Set.InjOn (ycell i R p) S := fun q hq q' hq' h => ycell_inj hP (by omega) p
      (by have := mem_range.1 (mem_product.1 hq).2; omega) (by have := mem_range.1 (mem_product.1 hq').2; omega) h
    calc _ = ∑ f with Layer R p f, (g (p 0) - ∑ t ∈ range (L + 1), if bad p f t then 1 else 0) := by rw [sum_sub_distrib, sum_filter]
      _ ≤ ∑ f with Layer R p f, ∑ t ∈ range (L + 1), k i (ycell i R p (f, t)) (z p) := sum_le_sum fun f hf => by
        refine le_trans (le_of_eq ?_) (sum_le_sum fun t ht => infl p f (mem_filter.1 hf).2 t (by have := mem_range.1 ht; omega))
        have p0 := (p 0).2
        rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, sum_across (by omega), sum_const, card_range, nsmul_eq_mul]
        push_cast; rfl
      _ = ∑ q ∈ S, k i (ycell i R p q) (z p) := (sum_product _ _ fun q : Face × ℕ => k i (ycell i R p q) (z p)).symm
      _ = ∑ y ∈ S.image (ycell i R p), k i y (z p) := (sum_image (f := fun y => k i y (z p)) inj).symm
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun y => k0 _ _ _
  have lossT : ∑ p, loss p ≤ L * #T := by
    have e1 : ∑ p, loss p = (#{q ∈ (univ : Finset ((Axis → Fin (2 * R + 1)) × Face)) ×ˢ range (L + 1) | Layer R q.1.1 q.1.2 ∧ bad q.1.1 q.1.2 q.2} : ℝ) := by
      rw [card_filter, sum_product]
      push_cast
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun p _ => ?_
      show ∑ f with Layer R p f, _ = _
      rw [sum_filter]
      refine sum_congr rfl fun f _ => ?_
      by_cases h : Layer R p f <;> simp [h]
    rw [e1]
    have : #{q ∈ (univ : Finset ((Axis → Fin (2 * R + 1)) × Face)) ×ˢ range (L + 1) | Layer R q.1.1 q.1.2 ∧ bad q.1.1 q.1.2 q.2} ≤ #((univ : Finset (Fin (2 * R + 1))) ×ˢ T) := by
      refine card_le_card_of_injOn (fun q => (q.1.1 0, ((Function.update q.1.1 0 0, q.1.2), q.2))) (fun q hq => ?_) ?_
      · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
        refine mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, (mem_product.1 h1).2⟩, ⟨(layer0 _ _).2 h2, by simp⟩, ?_⟩⟩
        dsimp only [bad] at h3 ⊢
        rwa [base]
      · rintro ⟨⟨p, f⟩, t⟩ - ⟨⟨p', f'⟩, t'⟩ - h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
        have : p = p' := by
          funext a
          by_cases ha : a = 0
          · rw [ha]; exact h1
          · have := congrFun h2 a
            rwa [Function.update_of_ne ha, Function.update_of_ne ha] at this
        rw [this, h3, h4]
    rw [card_product, card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  -- the whole block
  have tot : 6 * (2 * (R : ℝ) + 1) ^ 2 * ∑ x, g x - L * #T ≤ (2 * R + 1) ^ 4 := by
    rw [← sum_layers]
    refine (sub_le_sub_left lossT _).trans ?_
    rw [← sum_sub_distrib]
    refine (sum_le_sum fun p _ => spin p).trans ?_
    rw [← sum_image (g := z) (f := fun z => ∑ y, k i y z) fun p _ p' _ h => cell_inj hP h]
    refine (sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun p _ => mem_ball_vec fun a => ?_) fun z _ _ => sum_nonneg fun y _ => k0 _ _ _).trans (hi.trans hcard)
    have := (p a).2; omega
  have gs : ∑ x, g x = L * (L + 1) * (L + 2) / 3 * c - L * ((L + 1) * ε) := by
    have := sum_line L
    simp only [g]
    rw [sum_sub_distrib, ← sum_mul, this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e3 : (L : ℝ) * (L + 1) * (L + 2) / 3 * c = L * (L + 2) / 3 * (1 - ε) := by rw [hc]; field_simp
  rw [gs, e3, ← Lr] at tot
  -- at most `(L + 1) / 3` bonds fail
  have fewT : (#T : ℝ) ≤ (L + 1) / 3 := by
    have a := mul_le_mul_of_nonneg_left n2 (Nat.cast_nonneg (α := ℝ) #T)
    have b := mul_le_mul_of_nonneg_left few (by positivity : (0 : ℝ) ≤ 16 * (L + 1))
    linarith
  have L2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ L1
  have lossL : (L : ℝ) * #T ≤ (L : ℝ) ^ 2 * (2 / 3) := by
    have := mul_le_mul_of_nonneg_left fewT (by linarith : (0 : ℝ) ≤ L)
    nlinarith
  have tot' : 6 * (L * (L + 2) / 3 * (1 - ε) - L * ((L + 1) * ε)) - 2 / 3 ≤ (L : ℝ) ^ 2 := by
    by_contra h; push Not at h
    have := mul_lt_mul_of_pos_left h (by linarith : (0 : ℝ) < (L : ℝ) ^ 2)
    nlinarith
  have m1' : ε * (L * (L + 2)) ≤ 1 / 64 * (L * (L + 2)) := mul_le_mul_of_nonneg_right ε1 (by positivity)
  have m2' : ε * (L * (L + 1)) ≤ 1 / 64 * (L * (L + 1)) := mul_le_mul_of_nonneg_right ε1 (by positivity)
  nlinarith

/-! ## With the numbers of the finite criterion -/

theorem badBlock_le (R : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : badBlock R δ ≤ 1 / 10000 := by
  have t := boxTime_ge R h0
  have a := (steps_bounds R h0).1
  have c := (mul_le_mul_of_nonneg_right (boxSize_ge R h0) (by linarith : 0 ≤ boxTime R δ)).trans (cells_bounds R h0).1
  have W : (0 : ℝ) < 2 * R + 1 := by positivity
  have big : 16 * (28 : ℝ) ^ 5 ≤ steps R δ := by
    refine le_trans ?_ a
    rw [le_div_iff₀ (by positivity)]
    have e1 : (2 * ((2 * (R : ℝ) + 1) * 28)) ^ 4 ≤ (2 * (cells R δ : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left t W.le).trans c) zero_le_two) 4
    calc 16 * (28 : ℝ) ^ 5 * (δ * (2 * R + 1) ^ 4) ≤ 16 * (28 : ℝ) ^ 5 * (1 * (2 * R + 1) ^ 4) := by gcongr
      _ = (2 * ((2 * (R : ℝ) + 1) * 28)) ^ 4 * 28 := by ring
      _ ≤ _ := mul_le_mul e1 t (by norm_num) (by positivity)
  unfold badBlock
  refine (div_le_div_of_nonneg_left (by norm_num) (by norm_num) big).trans (by norm_num)

/-- **Exact independence does not imply the finite criterion, for any radius and any margin.** The numbers are those of `FiniteCriterion`: the torus has `2 · cells R δ` cells in each direction and the
exceptional probability is `badBlock R δ`. The weight is positive and has range one. Its two time slabs are exactly independent. Still the condition of `BlocksGood` fails. -/
theorem independent_not_blocksGood (R : ℕ) {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) :
    let P := 2 * Finite.cellsP R δ
    (∀ H : (Idx P → ZMod 2) → (Idx P → ZMod 2) → ℂ, (∀ U U' V, (∀ e, place e ∈ timeSlab P 0 0 → U e = U' e) → H U V = H U' V) →
      (∀ U V V', (∀ e, place e ∈ timeSlab P (Finite.cellsP R δ) 0 → V e = V' e) → H U V = H U V') →
      (planted P).mean (fun U => H U U) = (planted P).mean fun U => (planted P).mean (H U)) ∧
    ¬ ∃ G : Site P → Set (Idx P → ZMod 2), (∀ i, (planted P).meanR ((G i)ᶜ.indicator fun _ => 1) ≤ badBlock R δ) ∧
      ContractsAt coin place (planted P).toFun G (fun i => ball i R) (fun i => thick (ball i R)) δ := by
  intro P
  have big : 28 ≤ cells R δ ∧ 2 * R + 1 ≤ cells R δ := by
    refine ⟨?_, cells_large R d0⟩
    have a := mul_le_mul (boxSize_one R d0) (boxTime_ge R d0) (by norm_num) (zero_le_one.trans (boxSize_one R d0))
    exact_mod_cast (by linarith [a.trans (cells_bounds R d0).1] : (28 : ℝ) ≤ cells R δ)
  have hs := Finite.cellsP_eq R d0
  have hP : (P : ℕ) = 2 * cells R δ := by show ((2 * Finite.cellsP R δ : ℕ+) : ℕ) = _; rw [PNat.mul_coe, hs]; rfl
  refine ⟨fun H hA hB => planted_indep (fun a ha b hb hab => ?_) hA hB, fun ⟨G, hG, c⟩ =>
    not_contractsAt_planted (by omega) (by omega) (fun i => (hG i).trans (badBlock_le R d0 d1)) d0.le c⟩
  have a1 : cdist (a timeAxis) ((0 : ℕ) : ZMod P.val) ≤ 0 := mem_timeSlab.1 ha
  have b1 := mem_timeSlab.1 hb
  have c1 := mem_ball.1 hab timeAxis
  have t1 := cdist_triangle (((Finite.cellsP R δ : ℕ+) : ℕ) : ZMod P.val) (b timeAxis) (a timeAxis)
  have t2 := cdist_triangle (((Finite.cellsP R δ : ℕ+) : ℕ) : ZMod P.val) (a timeAxis) ((0 : ℕ) : ZMod P.val)
  rw [cdist_comm _ (b timeAxis)] at t1
  have e : cdist (((Finite.cellsP R δ : ℕ+) : ℕ) : ZMod P.val) ((0 : ℕ) : ZMod P.val) = cells R δ := by
    unfold cdist
    rw [hs, Nat.cast_zero, sub_zero, ZMod.valMinAbs_natCast_of_le_half (by have : P.val = 2 * cells R δ := hP; omega), Int.natAbs_natCast]
  omega

end YangMills.Converse

#print axioms YangMills.Converse.planted_indep
#print axioms YangMills.Converse.plantedSplit
#print axioms YangMills.Converse.not_contractsAt_planted
#print axioms YangMills.Converse.independent_not_blocksGood
