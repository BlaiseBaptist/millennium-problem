import StepCut
import YM.Work.H02
import YM.Corona.Halo

/-! # The cut by size of the fused large-field labels

In the published step the large-field labels are fused twice into connected sets (`Pipes.fused`,
`YM/Ovens/Coffee.lean`). The published bound (`Work.H02.answer`) needs exponent `κ + 1` for the pieces and returns
exponent `κ` for the result, so it leaves no exponent for a cut by size. The decay is still there: a large
fused set has many pieces, and each piece costs a small factor, or it has a large piece. Both cases follow
from the published bound `Ac.forest` with rescaled weights (`forest_tail`, `fused_tail`). -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Step
open YM YM.Lattice YM.RG YM.Wilson YM.Ovens YM.Ovens.Pipes
open scoped Classical

theorem budget_add {ι : Type*} {f g : ι → ℝ} {a b : ℝ} (h : SumBudget f a) (h' : SumBudget g b) :
    SumBudget (fun i => f i + g i) (a + b) :=
  ⟨fun i => add_nonneg (h.1 i) (h'.1 i), h.2.1.add h'.2.1, by
    rw [h.2.1.tsum_add h'.2.1]; exact add_le_add h.2.2 h'.2.2⟩

theorem budget_comp {ι κ : Type*} {f : ι → ℝ} {a : ℝ} (h : SumBudget f a) {e : κ → ι}
    (he : Function.Injective e) : SumBudget (fun i => f (e i)) a :=
  ⟨fun _ => h.1 _, h.2.1.comp_injective he, (Summable.tsum_le_tsum_of_inj e he (fun s _ => h.1 s)
    (fun _ => le_rfl) (h.2.1.comp_injective he) h.2.1).trans h.2.2⟩

section Forest
variable {ι : Type*} {n : Side} (X : ι → Support n) (M : ℕ)

/-- The weights of the pieces of size at least `k`. -/
def bigOf (k : ℕ) (f : ι → ℝ) (l : ι) : ℝ := if k ≤ coverNumber M (X l) then f l else 0

/-- **Large connected sets of pieces are rare.** `γ` bounds the pieces, `τ` the pieces of size at least `k`.
Sets of size at least `m k` have either `m` pieces, which gives `lam ^ (-m)`, or a large piece, which gives
`τ / γ`. The sum keeps the full weight `exp (a · size)`. -/
theorem forest_tail {f : ι → ℝ} {a γ τ lam : ℝ} {k m : ℕ} (ha : 0 ≤ a) (hf : ∀ i, 0 ≤ f i)
    (hh : Ac.Hit X M f (a + 1) γ) (ht : Ac.Hit X M (bigOf X M k f) (a + 1) τ) (hγ : 0 < γ) (hτ : 0 < τ)
    (hl : 1 ≤ lam) (h1 : ((M + M + 1 : ℕ) : ℝ) ^ 4 * (lam * γ) ≤ 1)
    (h2 : ((M + M + 1 : ℕ) : ℝ) ^ 4 * (2 * γ) ≤ 1) (x : Site n) :
    SumBudget (fun s : Finset ι => if m * k ≤ coverNumber M (s.biUnion X) then Ac.roots X M f a x s else 0)
      ((lam ^ m)⁻¹ * (Real.exp (lam * γ) - 1) + τ / γ * (Real.exp (2 * γ) - 1)) := by
  have hl0 : 0 < lam := by linarith
  let g : ι → ℝ := fun i => lam * f i
  let t : ι → ℝ := fun i => f i + γ / τ * bigOf X M k f i
  have hb0 (i) : 0 ≤ bigOf X M k f i := by unfold bigOf; split; exacts [hf i, le_rfl]
  have hg0 (i) : 0 ≤ g i := mul_nonneg hl0.le (hf i)
  have ht0 (i) : 0 ≤ t i := add_nonneg (hf i) (mul_nonneg (by positivity) (hb0 i))
  have hg : Ac.Hit X M g (a + 1) (lam * γ) := fun y => by
    convert Extra.Iteration.Cost.scale (hh y) lam hl0.le using 2 with i
    by_cases hy : y ∈ X i
    · simp only [if_pos hy, g]; ring
    · simp only [if_neg hy, mul_zero]
  have ht' : Ac.Hit X M t (a + 1) (2 * γ) := fun y => by
    have := budget_add (hh y) (Extra.Iteration.Cost.scale (ht y) (γ / τ) (by positivity))
    rw [show γ + γ / τ * τ = 2 * γ by field_simp; ring] at this
    convert this using 2 with i
    by_cases hy : y ∈ X i
    · simp only [if_pos hy, t]; ring
    · simp only [if_neg hy, mul_zero, add_zero]
  have r1 := Extra.Iteration.Cost.scale (Ac.forest X M ha hg0 hg h1 (by positivity) x) (lam ^ m)⁻¹
    (by positivity)
  have r2 := Extra.Iteration.Cost.scale (Ac.forest X M ha ht0 ht' h2 (by positivity) x) (τ / γ)
    (by positivity)
  have root0 (h : ι → ℝ) (hp : ∀ i, 0 ≤ h i) (s) : 0 ≤ Ac.roots X M h a x s := by
    unfold Ac.roots; split
    · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => hp i)
    · exact le_rfl
  refine Extra.Iteration.Cost.mono (budget_add r1 r2) (fun s => ?_) fun s => ?_
  · split
    · exact root0 f hf s
    · exact le_rfl
  have p1 : 0 ≤ (lam ^ m)⁻¹ * Ac.roots X M g a x s := mul_nonneg (by positivity) (root0 g hg0 s)
  have p2 : 0 ≤ τ / γ * Ac.roots X M t a x s := mul_nonneg (by positivity) (root0 t ht0 s)
  split
  next hs =>
    by_cases hr : Ac.Spark X s ∧ x ∈ s.biUnion X
    · have hf' : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i _ => hf i
      by_cases hc : m ≤ s.card
      · refine le_trans ?_ (le_add_of_nonneg_right p2)
        unfold Ac.roots
        rw [if_pos hr, if_pos hr]
        simp only [g]
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        have h3 : lam ^ m ≤ lam ^ s.card := pow_le_pow_right₀ hl hc
        have h4 : 1 ≤ (lam ^ m)⁻¹ * lam ^ s.card := by
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
        have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg
          (Real.exp_pos (a * coverNumber M (s.biUnion X))).le hf')
        rw [mul_one] at h5
        refine h5.trans (le_of_eq ?_)
        ring
      · obtain ⟨l, hls, hlk⟩ : ∃ l ∈ s, k ≤ coverNumber M (X l) := by
          by_contra! h
          have h3 := Ac.cover X M hr.1
          have h4 : ∑ i ∈ s, coverNumber M (X i) < ∑ _i ∈ s, k := Finset.sum_lt_sum_of_nonempty hr.1.1 h
          rw [Finset.sum_const, smul_eq_mul] at h4
          have h5 : s.card * k ≤ m * k := Nat.mul_le_mul_right k (not_le.1 hc).le
          omega
        refine le_trans ?_ (le_add_of_nonneg_left p1)
        unfold Ac.roots
        rw [if_pos hr, if_pos hr]
        have h3 : γ / τ * ∏ i ∈ s, f i ≤ ∏ i ∈ s, t i := by
          rw [← Finset.mul_prod_erase s f hls, ← Finset.mul_prod_erase s t hls, ← mul_assoc]
          refine mul_le_mul ?_ (Finset.prod_le_prod (fun i _ => hf i) fun i _ => ?_)
            (Finset.prod_nonneg fun i _ => hf i) (ht0 l)
          · simp only [t, bigOf, if_pos hlk]; linarith [hf l]
          · simp only [t]; exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hb0 i))
        have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ τ / γ by positivity)
        rw [← mul_assoc, show τ / γ * (γ / τ) = 1 by field_simp, one_mul] at h4
        calc _ ≤ Real.exp (a * coverNumber M (s.biUnion X)) * (τ / γ * ∏ i ∈ s, t i) :=
              mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
          _ = _ := by ring
    · have h0 : Ac.roots X M f a x s = 0 := if_neg hr
      rw [h0]; exact add_nonneg p1 p2
  next => exact add_nonneg p1 p2

end Forest

section Fused
variable {G : Gauge} {n : Side} {X : Pipes G n} {d : Tap G n} {P : BudgetPoint}

/-- A fused label is bounded by the product of the weights of its pieces, with one factor `exp (-κ)`. -/
theorem solid_le (F : ℕ ≃ X.Pellet) {κ : ℝ} {f : Ovens.Label → ℝ} (hκ : 0 ≤ κ) (hf : ∀ l, 0 ≤ f l)
    (hr : ∀ (l : Ovens.Label) U,
      |reach d l U| ≤ l.elim (fun _ => Real.exp (-κ)) (fun _ => 1) * f l) (i : ℕ) (U : Config G n) :
    ‖solid F P d i U‖ ≤ Real.exp (-κ) * ∏ l ∈ (F i).val, f l := by
  let w : Ovens.Label → ℝ := fun l => l.elim (fun _ => Real.exp (-κ)) (fun _ => 1)
  have hw0 (l) : 0 ≤ w l := by cases l; exacts [(Real.exp_pos _).le, zero_le_one]
  have hw1 (l) : w l ≤ 1 := by cases l; exacts [Real.exp_le_one_iff.2 (by linarith), le_rfl]
  have hp : 0 ≤ ∏ l ∈ (F i).val, f l := Finset.prod_nonneg fun l _ => hf l
  unfold solid
  split
  · obtain ⟨j, hj⟩ := (F i).property.1
    have hm : Sum.inl j ∈ (F i).val := by simpa [lefts] using hj
    have h1 : ∏ l ∈ (F i).val, w l ≤ Real.exp (-κ) := by
      rw [← Finset.mul_prod_erase _ w hm]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (Finset.prod_le_one (fun l _ => hw0 l) fun l _ => hw1 l)
    rw [norm_prod]
    calc _ ≤ ∏ l ∈ (F i).val, (w l * f l) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l _ => by
            rw [Real.norm_eq_abs]; exact hr l U
      _ = (∏ l ∈ (F i).val, w l) * ∏ l ∈ (F i).val, f l := Finset.prod_mul_distrib
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hp
  · rw [norm_zero]; exact mul_nonneg (Real.exp_pos _).le hp

/-- **The cut by size for the fused labels**, in the weighted norm of `K`. The hypotheses are the published
certificate (`Pipes.Buys`) and the same bound `τ` for the large pieces. -/
theorem fused_tail (F : ℕ ≃ X.Pellet) {κ γ τ lam : ℝ} {k m : ℕ} {f : Ovens.Label → ℝ} (hκ : 0 ≤ κ)
    (hf : ∀ l, 0 ≤ f l) (hr : ∀ (l : Ovens.Label) U,
      |reach d l U| ≤ l.elim (fun _ => Real.exp (-κ)) (fun _ => 1) * f l)
    (hh : Ac.Hit X.patch P.B f (P.supportExponent + 1) γ)
    (ht : Ac.Hit X.patch P.B (bigOf X.patch P.B k f) (P.supportExponent + 1) τ) (hγ : 0 < γ) (hτ : 0 < τ)
    (hl : 1 ≤ lam) (h1 : ((P.B + P.B + 1 : ℕ) : ℝ) ^ 4 * (lam * γ) ≤ 1)
    (h2 : ((P.B + P.B + 1 : ℕ) : ℝ) ^ 4 * (2 * γ) ≤ 1) (R : ℕ → Prop) :
    (pick R (fun i => m * k ≤ coverNumber P.B ((fused F P d).forced i).support) (fused F P d)).KBound P
      (Real.exp (-κ) * ((lam ^ m)⁻¹ * (Real.exp (lam * γ) - 1) + τ / γ * (Real.exp (2 * γ) - 1))) := by
  let u : ℕ → ℝ := fun i => Real.exp (-κ) * ∏ l ∈ (F i).val, f l
  have hu (i) : 0 ≤ u i := mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun l _ => hf l)
  let Q : ℕ → Prop := fun i => m * k ≤ coverNumber P.B ((fused F P d).forced i).support
  refine ⟨fun i => if Q i then u i else 0, fun i => ⟨?_, fun U => ?_⟩, fun x => ?_⟩
  · dsimp only; split
    exacts [hu i, le_rfl]
  · by_cases hi : Q i
    · rw [pick_K_pos hi]; dsimp only; rw [if_pos hi]; exact solid_le F hκ hf hr i U
    · rw [pick_K_neg hi]; dsimp only; rw [if_neg hi]; exact norm_zero.le
  · have h3 := Extra.Iteration.Cost.scale (budget_comp (forest_tail X.patch P.B (k := k) (m := m)
      P.exponent_pos.le hf hh ht hγ hτ hl h1 h2 x)
      (Subtype.val_injective.comp F.injective)) (Real.exp (-κ)) (Real.exp_pos _).le
    refine Extra.Iteration.Cost.mono h3 (fun i => ?_) fun i => ?_
    · split
      · refine mul_nonneg (Real.exp_pos _).le ?_
        dsimp only; split
        exacts [hu i, le_rfl]
      · exact le_rfl
    · have e : ((pick R Q (fused F P d)).forced i).support = (F i).val.biUnion X.patch := rfl
      have e' : ((fused F P d).forced i).support = (F i).val.biUnion X.patch := rfl
      refine le_of_eq ?_
      rw [e]
      simp only [Function.comp_apply]
      by_cases hi : Q i
      · have hi' : m * k ≤ coverNumber P.B ((F i).val.biUnion X.patch) := hi
        rw [if_pos hi, if_pos hi']
        unfold Ac.roots BudgetPoint.mass
        by_cases hx : x ∈ (F i).val.biUnion X.patch
        · rw [if_pos hx, if_pos ⟨(F i).property.2.1, hx⟩]; simp only [u]; ring
        · rw [if_neg hx, if_neg fun h => hx h.2, mul_zero]
      · have hi' : ¬ m * k ≤ coverNumber P.B ((F i).val.biUnion X.patch) := hi
        rw [if_neg hi, if_neg hi']
        unfold BudgetPoint.mass
        rw [mul_zero, mul_zero]; exact ite_self _

end Fused

end YangMills.Locality.Step

#print axioms YangMills.Locality.Step.fused_tail
