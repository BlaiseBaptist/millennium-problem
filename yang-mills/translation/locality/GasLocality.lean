import Locality
import YM.Push.ABSOLUTE_SUMS.Log
import YM.Corona.Fit
import YM.Push.ABSOLUTE_SUMS.Animals

/-! # The published logarithm of a polymer gas is local, uniformly in the period

For the literal gas of the published construction (`Gas.total`, `Gas.logSum`, `Ursell.coefficient`,
readiness condition `Trees.Ready`; `YM/Push/ABSOLUTE_SUMS`, Apache-2.0, commit `c1bb5a55`): if the polymers
near `x` on one torus are a copy of the polymers near `y` on the other, for all `x`, `y`, then the
logarithms per site differ by the decay at the radius of the copy (`gas_local`). The clusters are cut by
the size of their union, not by the number of polymers or by any order.

Nothing is assumed about the polymers that do not fit in the ball, or about the two periods. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM YM.Lattice YM.RG YM.Push.AbsoluteSums YM.Push.AbsoluteSums.Ursell
open YM.Push.AbsoluteSums.Trees YM.Push.AbsoluteSums.Gas
open Finset Function YM.Push.AbsoluteSums.Animals
open scoped Classical

variable {ι κ : Type*} {n N : Side}

/-- **The polymers in the ball of radius `r` about `x` are a copy of those in the ball about `y`**: an
injective map of the sites, a bijection of the polymers inside, the same supports and the same values. -/
structure Copy (X : ι → Support n) (w : ι → ℝ) (Y : κ → Support N) (v : κ → ℝ) (r : ℕ)
    (x : Site n) (y : Site N) where
  site : Site n → Site N
  root : site x = y
  maps : ∀ z ∈ neighbors r x, site z ∈ neighbors r y
  inj : ∀ z ∈ neighbors r x, ∀ z' ∈ neighbors r x, site z = site z' → z = z'
  label : ι → κ
  support : ∀ i, X i ⊆ neighbors r x → Y (label i) = (X i).image site
  value : ∀ i, X i ⊆ neighbors r x → v (label i) = w i
  label_inj : ∀ i, X i ⊆ neighbors r x → ∀ j, X j ⊆ neighbors r x → label i = label j → i = j
  onto : ∀ j, Y j ⊆ neighbors r y → ∃ i, X i ⊆ neighbors r x ∧ label i = j

/-- The Ursell coefficient only depends on which pairs are incompatible. -/
theorem coefficient_congr {α : Type*} [Fintype α] [DecidableEq α] {R : ι → ι → Prop}
    {R' : κ → κ → Prop} {z : α → ι} {z' : α → κ} (h : ∀ i j, R (z i) (z j) ↔ R' (z' i) (z' j)) :
    coefficient R z = coefficient R' z' := by
  unfold coefficient
  congr 1
  unfold pot
  ext e
  simp only [mem_filter, mem_univ, true_and, h]

section Clusters
variable {X : ι → Support n} {w : ι → ℝ} {Y : κ → Support N} {v : κ → ℝ} {r : ℕ} {x : Site n}
  {y : Site N} (C : Copy X w Y v r x y)
include C

theorem Copy.blocked_iff {i j : ι} (hi : X i ⊆ neighbors r x) (hj : X j ⊆ neighbors r x) :
    blocked X i j ↔ blocked Y (C.label i) (C.label j) := by
  unfold blocked Ac.meets
  rw [C.support i hi, C.support j hj]
  refine or_congr ⟨fun h => by rw [h], C.label_inj i hi j hj⟩ ⟨?_, ?_⟩
  · rintro ⟨z, h1, h2⟩
    exact ⟨C.site z, mem_image_of_mem _ h1, mem_image_of_mem _ h2⟩
  · rintro ⟨z, h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h1
    obtain ⟨b, hb, hab⟩ := mem_image.1 h2
    exact ⟨a, ha, C.inj b (hj hb) a (hi ha) hab ▸ hb⟩

/-- The cluster on the other torus. -/
def Copy.push (z : Clusters ι) : Clusters κ := ⟨z.1, C.label ∘ z.2⟩

omit C in
theorem member_subset {z : Clusters ι} (hz : unionOf X z.2 ⊆ neighbors r x) (i) :
    X (z.2 i) ⊆ neighbors r x :=
  (Finset.subset_biUnion_of_mem (X ∘ z.2) (mem_univ i)).trans hz

theorem Copy.union_push {z : Clusters ι} (hz : unionOf X z.2 ⊆ neighbors r x) :
    unionOf Y (C.push z).2 = (unionOf X z.2).image C.site := by
  unfold unionOf
  rw [Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun i _ => C.support _ (member_subset hz i)

theorem Copy.term_push {z : Clusters ι} (hz : unionOf X z.2 ⊆ neighbors r x) :
    term (blocked Y) v (C.push z) = term (blocked X) w z := by
  unfold term
  have h1 : coefficient (blocked X) z.2 = coefficient (blocked Y) (C.label ∘ z.2) :=
    coefficient_congr fun i j => C.blocked_iff (member_subset hz i) (member_subset hz j)
  have h2 : ∏ i, v ((C.push z).2 i) = ∏ i, w (z.2 i) :=
    Finset.prod_congr rfl fun i _ => C.value _ (member_subset hz i)
  rw [h2, h1]; rfl

/-- Clusters that contain the root and fit in the ball match. -/
theorem Copy.matched : Nonempty (Matched (fun z : Clusters ι => unionOf X z.2)
    (term (blocked X) w) (fun z : Clusters κ => unionOf Y z.2) (term (blocked Y) v)
    (fun x z => unionOf X z.2 ⊆ neighbors r x) (fun y z => unionOf Y z.2 ⊆ neighbors r y) x y) := by
  let φ : {z : Clusters ι // x ∈ unionOf X z.2 ∧ unionOf X z.2 ⊆ neighbors r x} →
      {z : Clusters κ // y ∈ unionOf Y z.2 ∧ unionOf Y z.2 ⊆ neighbors r y} := fun z =>
    ⟨C.push z.1, by
      rw [C.union_push z.2.2]
      refine ⟨mem_image.2 ⟨x, z.2.1, C.root⟩, fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
      exact C.maps b (z.2.2 hb)⟩
  have hx : x ∈ neighbors r x := by rw [neighbors_mem, separation_self]; exact Nat.zero_le _
  have hφ : Bijective φ := by
    constructor
    · rintro ⟨⟨m, z⟩, hz⟩ ⟨⟨m', z'⟩, hz'⟩ h
      have h0 : C.push ⟨m, z⟩ = C.push ⟨m', z'⟩ := congrArg Subtype.val h
      obtain rfl : m = m' := congrArg Sigma.fst h0
      have h1 : C.label ∘ z = C.label ∘ z' := by
        have := h0; unfold Copy.push at this; simpa using this
      have h2 : z = z' := funext fun i =>
        C.label_inj _ (member_subset (z := ⟨m, z⟩) hz.2 i) _ (member_subset (z := ⟨m, z'⟩) hz'.2 i)
          (congrFun h1 i)
      subst h2; rfl
    · rintro ⟨⟨m, z⟩, hy, hz⟩
      choose f hf using fun i => C.onto (z i)
        ((Finset.subset_biUnion_of_mem (Y ∘ z) (mem_univ i)).trans hz)
      have h1 : unionOf X (m := m) f ⊆ neighbors r x := by
        intro a ha
        obtain ⟨i, -, hi⟩ := mem_biUnion.1 ha
        exact (hf i).1 hi
      have h2 : C.push ⟨m, f⟩ = ⟨m, z⟩ := by
        unfold Copy.push; congr 1; funext i; exact (hf i).2
      have h3 := C.union_push (z := ⟨m, f⟩) h1
      rw [h2] at h3
      refine ⟨⟨⟨m, f⟩, ?_, h1⟩, Subtype.ext h2⟩
      dsimp only at h3 hy
      rw [h3] at hy
      obtain ⟨b, hb, hby⟩ := mem_image.1 hy
      exact C.inj b (h1 hb) x hx (hby.trans C.root.symm) ▸ hb
  refine ⟨⟨Equiv.ofBijective φ hφ, fun z => C.term_push z.2.2, fun z => ?_⟩⟩
  change (unionOf Y (C.push z.1).2).card = _
  rw [C.union_push z.2.2]
  exact Finset.card_image_of_injOn fun a ha b hb h => C.inj a (z.2.2 ha) b (z.2.2 hb) h

end Clusters

/-- The size of a cluster: how many native balls of radius `B` cover it. -/
def size (B : ℕ) (X : ι → Support n) (z : Clusters ι) : ℝ := (coverNumber B (unionOf X z.2) : ℝ)

/-- The published bound on clusters, as decay in the size of the support. -/
theorem decays {X : ι → Support n} {w : ι → ℝ} {B : ℕ} {a γ δ q : ℝ} (hX : ∀ i, (X i).Nonempty)
    (ha : 0 ≤ a) (h : Ready X B (fun i => ‖w i‖) a γ δ q) :
    Decays (fun z : Clusters ι => unionOf X z.2) (term (blocked X) w) (size B X) a
      (γ * (1 - q)⁻¹) := by
  intro x
  have h1 := log_hit_tail (blocked X) X B (literal_test X hX) h ha 0 x
  rw [pow_zero, mul_one] at h1
  have h2 : ∀ z : Clusters ι, (if 0 ≤ z.1 ∧ x ∈ unionOf X z.2 then
      clusters (blocked X) (fun i => ‖w i‖) z.2 * currency B a (unionOf X z.2) else 0) =
      if x ∈ unionOf X z.2 then |term (blocked X) w z| * Real.exp (a * size B X z) else 0 := by
    intro z
    by_cases hz : x ∈ unionOf X z.2
    · rw [if_pos ⟨Nat.zero_le _, hz⟩, if_pos hz, ← Real.norm_eq_abs, term_nonneg]; rfl
    · rw [if_neg fun h => hz h.2, if_neg hz]
  refine ⟨h1.2.1.congr fun z => ?_, le_of_eq_of_le (tsum_congr fun z => ?_) h1.2.2⟩
  · refine (h2 z).trans ?_; congr
  · refine Eq.trans ?_ (h2 z).symm; congr

/-- A cluster that contains `x` and leaves the ball of radius `r` needs many native balls. -/
theorem large {X : ι → Support n} {B r : ℕ} {x : Site n} {z : Clusters ι} (hx : x ∈ unionOf X z.2)
    (h : ¬ unionOf X z.2 ⊆ neighbors r x) :
    ((r : ℝ) - 2 * B) / (4 * B + 2) ≤ size B X z := by
  obtain ⟨y, hy, hr⟩ := Finset.not_subset.1 h
  rw [neighbors_mem, not_le] at hr
  have h1 := Corona.extent (unionOf X z.2) B hx hy
  have h2 : (r : ℝ) ≤ size B X z * (4 * B + 2) + 2 * B := by
    unfold size; exact_mod_cast hr.le.trans h1
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem hard (X : ι → Support n) : Hard (blocked X) := ⟨fun _ => Or.inl rfl, fun _ _ => blocked_back X⟩

theorem union_nonempty {X : ι → Support n} (hX : ∀ i, (X i).Nonempty) (z : Clusters ι) :
    (unionOf X z.2).Nonempty := by
  obtain ⟨s, hs⟩ := hX (z.2 none)
  exact ⟨s, mem_biUnion.2 ⟨none, mem_univ _, hs⟩⟩

/-- **The logarithm of the gas per site is local.** Constants of the readiness condition enter as they
stand; the period and the order of the expansion do not. -/
theorem gas_local {X : ι → Support n} {w : ι → ℝ} {Y : κ → Support N} {v : κ → ℝ} {B r : ℕ}
    {a γ δ q : ℝ} (hX : ∀ i, (X i).Nonempty) (hY : ∀ j, (Y j).Nonempty) (ha : 0 ≤ a)
    (h : Ready X B (fun i => ‖w i‖) a γ δ q) (h' : Ready Y B (fun j => ‖v j‖) a γ δ q)
    (C : ∀ x y, Nonempty (Copy X w Y v r x y)) :
    |Real.log (total (blocked X) w) / (Fintype.card (Site n) : ℝ) -
      Real.log (total (blocked Y) v) / (Fintype.card (Site N) : ℝ)| ≤
      2 * (γ * (1 - q)⁻¹) * Real.exp (-(a * (((r : ℝ) - 2 * B) / (4 * B + 2)))) := by
  rw [(price_log _ w (hard X) X B (literal_test X hX) ha h).2.2.2.2,
    (price_log _ v (hard Y) Y B (literal_test Y hY) ha h').2.2.2.2]
  exact perSite_local (small := fun x z => unionOf X z.2 ⊆ neighbors r x)
    (small' := fun y z => unionOf Y z.2 ⊆ neighbors r y) ha (decays hX ha h)
    (fun _ => Nat.cast_nonneg _) (union_nonempty hX) (decays hY ha h') (fun _ => Nat.cast_nonneg _) (union_nonempty hY)
    (fun x z hx hz => large hx hz) (fun y z hy hz => large hy hz)
    fun x y => (C x y).elim fun c => c.matched

end YangMills.Locality.Source
