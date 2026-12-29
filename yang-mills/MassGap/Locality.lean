import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Sums over connected supports on two tori: cutting by the size of the support

A sum over labels `i` (polymers, clusters, closed walks) with finite supports `X i` on a torus `S`,
divided by the number of sites, is a sum over labels that contain a fixed site, each weighted by one over
the size of its support. Labels with a small support at a site `x` of one torus correspond to those at a
site `y` of the other, so they cancel exactly. The others have a large support, and are paid by the decay
in the size of the support (`perSite_local`).

No order of perturbation theory is used, and nothing is assumed about the periods, which need not divide
each other. The decay hypothesis `Decays` is the form in which the published construction states it
(`Ac.Hit`, `YM/Ac/Tree.lean:12`). Only Mathlib is imported, so that the file also compiles there. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality
open scoped Classical
open Finset

variable {S S' ι κ : Type*}

/-- What label `i` contributes at the site `x`. -/
def rooted (X : ι → Finset S) (f : ι → ℝ) (x : S) (i : ι) : ℝ :=
  if x ∈ X i then f i / ((X i).card : ℝ) else 0

/-- **Decay in the size of the support.** The labels through any one site have total weight at most `γ`
when each is charged `exp (a * size)`. -/
def Decays (X : ι → Finset S) (f : ι → ℝ) (size : ι → ℝ) (a γ : ℝ) : Prop :=
  ∀ x : S, Summable (fun i => if x ∈ X i then |f i| * Real.exp (a * size i) else 0) ∧
    ∑' i, (if x ∈ X i then |f i| * Real.exp (a * size i) else 0) ≤ γ

/-- **The small labels at `x` and at `y` are the same.** -/
structure Matched (X : ι → Finset S) (f : ι → ℝ) (Y : κ → Finset S') (g : κ → ℝ)
    (small : S → ι → Prop) (small' : S' → κ → Prop) (x : S) (y : S') where
  equiv : {i // x ∈ X i ∧ small x i} ≃ {j // y ∈ Y j ∧ small' y j}
  value : ∀ i, g (equiv i).1 = f i.1
  card : ∀ i, (Y (equiv i).1).card = (X i.1).card

theorem abs_rooted_le (X : ι → Finset S) (f : ι → ℝ) (x : S) (i : ι) :
    |rooted X f x i| ≤ if x ∈ X i then |f i| else 0 := by
  unfold rooted
  split_ifs with h
  · have h1 : (1 : ℝ) ≤ ((X i).card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨x, h⟩
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < ((X i).card : ℝ))]
    exact div_le_self (abs_nonneg _) h1
  · simp

section One
variable {X : ι → Finset S} {f : ι → ℝ} {size : ι → ℝ} {a γ : ℝ}

theorem Decays.summable_hit (h : Decays X f size a γ) (ha : 0 ≤ a) (hs : ∀ i, 0 ≤ size i) (x : S) :
    Summable fun i => if x ∈ X i then |f i| else 0 := by
  refine (h x).1.of_nonneg_of_le (fun i => by split_ifs <;> positivity) fun i => ?_
  split_ifs
  · exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha (hs i)))
  · exact le_rfl

theorem Decays.summable_rooted (h : Decays X f size a γ) (ha : 0 ≤ a) (hs : ∀ i, 0 ≤ size i) (x : S) :
    Summable (rooted X f x) :=
  Summable.of_norm_bounded (h.summable_hit ha hs x) fun i => abs_rooted_le X f x i

/-- Labels at `x` with a large support. -/
theorem Decays.tail (h : Decays X f size a γ) (ha : 0 ≤ a) {small : S → ι → Prop} {k : ℝ}
    (large : ∀ x i, x ∈ X i → ¬ small x i → k ≤ size i) (x : S) :
    Summable (fun i => if small x i then 0 else rooted X f x i) ∧
      |∑' i, (if small x i then 0 else rooted X f x i)| ≤ γ * Real.exp (-(a * k)) := by
  set u : ι → ℝ := fun i => if x ∈ X i then |f i| * Real.exp (a * size i) else 0 with hu
  have hb : ∀ i, |if small x i then 0 else rooted X f x i| ≤ u i * Real.exp (-(a * k)) := by
    intro i
    have hu0 : 0 ≤ u i := by rw [hu]; dsimp only; split_ifs <;> positivity
    split_ifs with hs
    · rw [abs_zero]; positivity
    · refine (abs_rooted_le X f x i).trans ?_
      by_cases hx : x ∈ X i
      · rw [hu]; dsimp only
        rw [if_pos hx, if_pos hx, mul_assoc, ← Real.exp_add]
        refine le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp ?_)
        have := mul_le_mul_of_nonneg_left (large x i hx hs) ha
        linarith
      · rw [if_neg hx]; positivity
  have hsum := (h x).1.mul_right (Real.exp (-(a * k)))
  have h1 : Summable fun i => ‖if small x i then 0 else rooted X f x i‖ :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨h1.of_norm, (norm_tsum_le_tsum_norm h1).trans ((h1.tsum_le_tsum hb hsum).trans ?_)⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (h x).2 (Real.exp_pos _).le

variable [Fintype S]

theorem Decays.summable (h : Decays X f size a γ) (ha : 0 ≤ a) (hs : ∀ i, 0 ≤ size i)
    (hX : ∀ i, (X i).Nonempty) : Summable f := by
  refine Summable.of_norm_bounded
    (summable_sum fun x (_ : x ∈ (Finset.univ : Finset S)) => h.summable_hit ha hs x) fun i => ?_
  obtain ⟨x, hx⟩ := hX i
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (Finset.single_le_sum (f := fun x => if x ∈ X i then |f i| else 0)
    (fun y _ => by split_ifs <;> positivity) (Finset.mem_univ x))
  simp [hx]

/-- The whole sum is the sum of what the labels contribute at each site. -/
theorem Decays.tsum_eq (h : Decays X f size a γ) (ha : 0 ≤ a) (hs : ∀ i, 0 ≤ size i)
    (hX : ∀ i, (X i).Nonempty) : ∑' i, f i = ∑ x, ∑' i, rooted X f x i := by
  rw [← Summable.tsum_finsetSum fun x _ => h.summable_rooted ha hs x]
  refine tsum_congr fun i => ?_
  unfold rooted
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun x => x ∈ X i) = X i := by ext; simp
  have h2 : ((X i).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 (hX i)).ne'
  rw [h1]; field_simp

end One

theorem tsum_small (X : ι → Finset S) (f : ι → ℝ) (P : ι → Prop) (x : S) :
    ∑' i, (if P i then rooted X f x i else 0) =
      ∑' i : {i // x ∈ X i ∧ P i}, f i.1 / ((X i.1).card : ℝ) := by
  refine Eq.trans (tsum_congr fun i => ?_)
    (tsum_subtype {i | x ∈ X i ∧ P i} fun i => f i / ((X i).card : ℝ)).symm
  unfold rooted
  by_cases h1 : P i <;> by_cases h2 : x ∈ X i <;> simp [Set.indicator, h1, h2]

/-- The small labels at matched sites contribute the same. -/
theorem Matched.tsum_eq {X : ι → Finset S} {f : ι → ℝ} {Y : κ → Finset S'} {g : κ → ℝ}
    {small : S → ι → Prop} {small' : S' → κ → Prop} {x : S} {y : S'}
    (M : Matched X f Y g small small' x y) :
    ∑' i, (if small x i then rooted X f x i else 0) =
      ∑' j, (if small' y j then rooted Y g y j else 0) := by
  rw [tsum_small, tsum_small, ← M.equiv.tsum_eq]
  exact tsum_congr fun i => by rw [M.value, M.card]

/-- One torus against a common value of the small part. -/
theorem Decays.perSite [Fintype S] [Nonempty S] {X : ι → Finset S} {f size : ι → ℝ} {a γ k V : ℝ}
    {small : S → ι → Prop} (ha : 0 ≤ a) (h : Decays X f size a γ) (hs : ∀ i, 0 ≤ size i)
    (hX : ∀ i, (X i).Nonempty) (large : ∀ x i, x ∈ X i → ¬ small x i → k ≤ size i)
    (hV : ∀ x, ∑' i, (if small x i then rooted X f x i else 0) = V) :
    |(∑' i, f i) / (Fintype.card S : ℝ) - V| ≤ γ * Real.exp (-(a * k)) := by
  have hT : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ x, |∑' i, rooted X f x i - V| ≤ γ * Real.exp (-(a * k)) := by
    intro x
    have ht := h.tail ha large x
    have hr := h.summable_rooted ha hs x
    have hsm : Summable fun i => if small x i then rooted X f x i else 0 := by
      refine Summable.of_norm_bounded (g := fun i => |rooted X f x i|) (summable_abs_iff.2 hr)
        fun i => ?_
      rw [Real.norm_eq_abs]
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    have hsplit : ∑' i, rooted X f x i = V + ∑' i, (if small x i then 0 else rooted X f x i) := by
      rw [← hV x, ← hsm.tsum_add ht.1]
      exact tsum_congr fun i => by split_ifs <;> simp
    rw [hsplit, add_sub_cancel_left]; exact ht.2
  rw [h.tsum_eq ha hs hX, div_sub' hT.ne', abs_div, abs_of_pos hT, div_le_iff₀ hT]
  have h2 : ∑ x, ∑' i, rooted X f x i - (Fintype.card S : ℝ) * V =
      ∑ x : S, (∑' i, rooted X f x i - V) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => h1 x).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **Locality of a sum over connected supports.** Two tori `S`, `S'`; labels with nonempty supports; the
same decay in the size of the support. If the labels that are small at `x` and at `y` match for all `x`,
`y`, and every other label has size at least `k`, then the sums per site differ by at most
`2 γ exp (-a k)`. -/
theorem perSite_local [Fintype S] [Fintype S'] [Nonempty S] [Nonempty S']
    {X : ι → Finset S} {f size : ι → ℝ} {Y : κ → Finset S'} {g size' : κ → ℝ} {a γ k : ℝ}
    {small : S → ι → Prop} {small' : S' → κ → Prop} (ha : 0 ≤ a)
    (h : Decays X f size a γ) (hs : ∀ i, 0 ≤ size i) (hX : ∀ i, (X i).Nonempty)
    (h' : Decays Y g size' a γ) (hs' : ∀ j, 0 ≤ size' j) (hY : ∀ j, (Y j).Nonempty)
    (large : ∀ x i, x ∈ X i → ¬ small x i → k ≤ size i)
    (large' : ∀ y j, y ∈ Y j → ¬ small' y j → k ≤ size' j)
    (M : ∀ x y, Nonempty (Matched X f Y g small small' x y)) :
    |(∑' i, f i) / (Fintype.card S : ℝ) - (∑' j, g j) / (Fintype.card S' : ℝ)| ≤
      2 * γ * Real.exp (-(a * k)) := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  obtain ⟨y₀⟩ := ‹Nonempty S'›
  set V : ℝ := ∑' i, (if small x₀ i then rooted X f x₀ i else 0) with hV
  have hc' : ∀ y, ∑' j, (if small' y j then rooted Y g y j else 0) = V := fun y => by
    obtain ⟨m⟩ := M x₀ y; exact m.tsum_eq.symm
  have hc : ∀ x, ∑' i, (if small x i then rooted X f x i else 0) = V := fun x => by
    obtain ⟨m⟩ := M x y₀; rw [m.tsum_eq, hc' y₀]
  have h1 := h.perSite ha hs hX large hc
  have h2 := h'.perSite ha hs' hY large' hc'
  rw [abs_sub_comm] at h2
  calc _ ≤ _ := abs_sub_le _ V _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

end YangMills.Locality
