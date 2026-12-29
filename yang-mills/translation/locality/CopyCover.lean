import GasLocality

/-! # The gas on a cover and on its base

`cover_local`: the logarithm of a polymer gas per site on a cover and on its base differ by the decay at the radius
`r`, if the polymers of nonzero weight in the ball about `x` are a copy of those in the ball about the image of `x`.
Only the pairs `(x, image of x)` are used, so no covariance under translations is needed. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality
open Finset
open scoped Classical
variable {ι S : Type*}

/-- The sum per site is the average of the small parts, up to the decay. -/
theorem Decays.average [Fintype S] [Nonempty S] {X : ι → Finset S} {f size : ι → ℝ} {a γ k : ℝ}
    {small : S → ι → Prop} (ha : 0 ≤ a) (h : Decays X f size a γ)
    (hs : ∀ i, 0 ≤ size i) (hX : ∀ i, (X i).Nonempty) (large : ∀ x i, x ∈ X i → ¬ small x i → k ≤ size i) :
    |(∑' i, f i) / (Fintype.card S : ℝ) -
      (∑ x, ∑' i, (if small x i then rooted X f x i else 0)) / (Fintype.card S : ℝ)| ≤ γ * Real.exp (-(a * k)) := by
  have hT : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ x, |∑' i, rooted X f x i - ∑' i, (if small x i then rooted X f x i else 0)| ≤ γ * Real.exp (-(a * k)) := by
    intro x
    have ht := h.tail ha large x
    have hr := h.summable_rooted ha hs x
    have hsm : Summable fun i => if small x i then rooted X f x i else 0 := by
      refine Summable.of_norm_bounded (g := fun i => |rooted X f x i|) (summable_abs_iff.2 hr) fun i => ?_
      rw [Real.norm_eq_abs]
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    rw [← hr.tsum_sub hsm]
    refine le_of_eq_of_le (congr_arg _ (tsum_congr fun i => ?_)) ht.2
    split_ifs <;> simp
  rw [h.tsum_eq ha hs hX, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hT, div_le_iff₀ hT]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => h1 x).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

namespace Source
open YM YM.Lattice YM.RG YM.Push.AbsoluteSums YM.Push.AbsoluteSums.Ursell
open YM.Push.AbsoluteSums.Trees YM.Push.AbsoluteSums.Gas
open Finset Function YM.Push.AbsoluteSums.Animals
open scoped Classical

/-! ## The gas -/

section gas
variable {ι κ : Type*} {n N : Side}

/-- The polymers of nonzero weight in the ball of radius `r` about `x`. -/
abbrev Near (X : ι → Support n) (w : ι → ℝ) (r : ℕ) (x : Site n) := {i // w i ≠ 0 ∧ X i ⊆ neighbors r x}

/-- The cluster fits in the ball. -/
def Fits (X : ι → Support n) (r : ℕ) (x : Site n) (z : Clusters ι) : Prop := unionOf X z.2 ⊆ neighbors r x

/-- The part of the cluster sum at `x` that fits in the ball only sees the polymers of nonzero weight in the ball. -/
lemma near_sum (X : ι → Support n) (w : ι → ℝ) (r : ℕ) (x : Site n) :
    ∑' z : Clusters ι, (if Fits X r x z then
      rooted (fun z : Clusters ι => unionOf X z.2) (Gas.term (blocked X) w) x z else 0) =
    ∑' z : Clusters (Near X w r x), (if Fits (fun i : Near X w r x => X i.1) r x z then
      rooted (fun z : Clusters (Near X w r x) => unionOf (fun i : Near X w r x => X i.1) z.2)
        (Gas.term (blocked fun i : Near X w r x => X i.1) fun i => w i.1) x z else 0) := by
  let g : Clusters (Near X w r x) → Clusters ι := fun z => ⟨z.1, fun i => (z.2 i).1⟩
  have hg : Injective g := by
    rintro ⟨m, z⟩ ⟨m', z'⟩ h
    obtain rfl : m = m' := congrArg Sigma.fst h
    have h1 : (fun i => (z i).1) = fun i => (z' i).1 := by simpa [g] using h
    obtain rfl : z = z' := funext fun i => Subtype.ext (congrFun h1 i)
    rfl
  have hr : support (fun z : Clusters ι => if Fits X r x z then
      rooted (fun z : Clusters ι => unionOf X z.2) (Gas.term (blocked X) w) x z else 0) ⊆ Set.range g := by
    intro z hz
    rw [mem_support] at hz
    split_ifs at hz with h1
    · have h2 : ∀ i, w (z.2 i) ≠ 0 := fun i h0 => hz (by
        unfold rooted
        split_ifs
        · rw [show Gas.term (blocked X) w z = 0 by
            unfold Gas.term; rw [Finset.prod_eq_zero (mem_univ i) h0]; simp, zero_div]
        · rfl)
      exact ⟨⟨z.1, fun i => ⟨z.2 i, h2 i, member_subset h1 i⟩⟩, rfl⟩
    · exact (hz rfl).elim
  rw [← hg.tsum_eq hr]
  refine tsum_congr fun z => ?_
  have h1 : Gas.term (blocked X) w (g z) = Gas.term (blocked fun i : Near X w r x => X i.1) (fun i => w i.1) z := by
    unfold Gas.term
    have : coefficient (blocked X) (g z).2 = coefficient (blocked fun i : Near X w r x => X i.1) z.2 :=
      coefficient_congr fun i j => by
        unfold blocked
        exact or_congr Subtype.ext_iff.symm Iff.rfl
    rw [this]
  unfold rooted
  rw [h1]
  rfl

/-- What the clusters in the ball contribute at `x`. -/
def part (X : ι → Support n) (w : ι → ℝ) (r : ℕ) (x : Site n) : ℝ :=
  ∑' z : Clusters ι, (if Fits X r x z then
    rooted (fun z : Clusters ι => unionOf X z.2) (Gas.term (blocked X) w) x z else 0)

lemma part_near {X : ι → Support n} {w : ι → ℝ} {Y : κ → Support N} {v : κ → ℝ} {r : ℕ} {x : Site n} {y : Site N}
    (C : Nonempty (Copy (fun i : Near X w r x => X i.1) (fun i => w i.1)
      (fun i : Near Y v r y => Y i.1) (fun i => v i.1) r x y)) : part X w r x = part Y v r y := by
  unfold part
  exact C.elim fun c => c.matched.elim fun m => by
    refine (near_sum X w r x).trans (Eq.trans ?_ (near_sum Y v r y).symm)
    exact m.tsum_eq

lemma part_average {X : ι → Support n} {w : ι → ℝ} {B r : ℕ} {a γ δ q : ℝ} (hX : ∀ i, (X i).Nonempty) (ha : 0 ≤ a)
    (h : Ready X B (fun i => ‖w i‖) a γ δ q) :
    |Real.log (total (blocked X) w) / (Fintype.card (Site n) : ℝ) -
      (∑ x, part X w r x) / (Fintype.card (Site n) : ℝ)| ≤
      γ * (1 - q)⁻¹ * Real.exp (-(a * (((r : ℝ) - 2 * B) / (4 * B + 2)))) := by
  have e := (price_log _ w (hard X) X B (literal_test X hX) ha h).2.2.2.2
  rw [e]
  exact (decays hX ha h).average (small := Fits X r) ha
    (fun _ => Nat.cast_nonneg _) (union_nonempty hX) fun x z hx hz => large hx hz

/-- **The logarithm of the gas per site on a cover and on its base.** The hypothesis `C` only concerns the ball about a
site and the ball about its image, and only the polymers of nonzero weight. -/
theorem cover_local {X : ι → Support n} {w : ι → ℝ} {Y : κ → Support N} {v : κ → ℝ} {B r : ℕ} {a γ δ q : ℝ}
    (hX : ∀ i, (X i).Nonempty) (hY : ∀ j, (Y j).Nonempty) (ha : 0 ≤ a)
    (h : Ready X B (fun i => ‖w i‖) a γ δ q) (h' : Ready Y B (fun j => ‖v j‖) a γ δ q) (π : Site n → Site N)
    (hπ : ∀ g : Site N → ℝ, (∑ x, g (π x)) / (Fintype.card (Site n) : ℝ) = (∑ y, g y) / (Fintype.card (Site N) : ℝ))
    (C : ∀ x, Nonempty (Copy (fun i : Near X w r x => X i.1) (fun i => w i.1)
      (fun i : Near Y v r (π x) => Y i.1) (fun i => v i.1) r x (π x))) :
    |Real.log (total (blocked X) w) / (Fintype.card (Site n) : ℝ) -
      Real.log (total (blocked Y) v) / (Fintype.card (Site N) : ℝ)| ≤
      2 * (γ * (1 - q)⁻¹) * Real.exp (-(a * (((r : ℝ) - 2 * B) / (4 * B + 2)))) := by
  have h1 := part_average (r := r) hX ha h
  have h2 := part_average (r := r) hY ha h'
  rw [Finset.sum_congr rfl fun x _ => part_near (C x), hπ (part Y v r)] at h1
  rw [abs_sub_comm] at h2
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring
end gas

end Source
end YangMills.Locality

#print axioms YangMills.Locality.Source.cover_local
