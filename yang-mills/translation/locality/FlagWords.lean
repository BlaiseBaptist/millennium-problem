import CostLocal

/-! # Families of polymers and clusters, moved between two tori

The large fields that a step puts out are sums over families `r` of flagged polymers and of clusters of unflagged ones,
with multiplicities (`Cash.smilesPool`, a function on `Chainbook`). Its value depends on a few data: the supports, the
weights, the flags of each polymer, and the flags of the field. `word` is this function for abstract data.

`word_carry`: if the data on one torus are the image of the data on another under a map of sites that is one to one on the
supports, a family and its image have the same value.
`word_live`: if in addition every polymer of nonzero weight in a set comes from the other torus, then the families of
nonzero value in this set correspond one to one. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open Finset
open YM Function YM.Lattice YM.RG
open YM.Push.AbsoluteSums YM.Push.AbsoluteSums.Ursell YM.Push.AbsoluteSums.Trees YM.Push.AbsoluteSums.Gas
open YM.Push.AbsoluteSums.Multiple YM.Push.AbsoluteSums.OmitClusters
open YM.ConnectedActivityE6
open scoped Classical

/-! ## Families with multiplicities under an injection -/

section carry
variable {α β : Type}

/-- The members of a set and of its image. -/
def place (P : α ↪ β) (s : Finset α) : s ≃ s.map P :=
  Equiv.ofBijective (fun i => ⟨P i, mem_map_of_mem P i.2⟩)
    ⟨fun _ _ h => Subtype.ext (P.injective (congr_arg Subtype.val h)), fun ⟨j, hj⟩ => by
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hj; exact ⟨⟨i, hi⟩, rfl⟩⟩

lemma union_map {n : Side} (P : α ↪ β) (s : Finset α) (X : β → Support n) :
    (s.map P).biUnion X = s.biUnion fun i => X (P i) := by
  ext z; simp only [mem_biUnion, mem_map, exists_exists_and_eq_and]

/-- The image of a family. -/
def carry (P : α ↪ β) (r : Reps α) : Reps β := ⟨r.1.map P, fun j => r.2 ((place P r.1).symm j)⟩

lemma carry_count (P : α ↪ β) (r : Reps α) (i : α) (hi : i ∈ r.1) (h : P i ∈ (carry P r).1) :
    (carry P r).2 ⟨P i, h⟩ = r.2 ⟨i, hi⟩ :=
  congr_arg r.2 ((Equiv.symm_apply_eq _).2 rfl)

lemma carry_inj (P : α ↪ β) : Injective (carry P) := by
  rintro ⟨s, m⟩ ⟨s', m'⟩ h
  obtain rfl : s = s' := Finset.map_injective P (congr_arg Sigma.fst h)
  have h1 : (fun j => m ((place P s).symm j)) = fun j => m' ((place P s).symm j) := by
    unfold carry at h; exact eq_of_heq (Sigma.mk.inj h).2
  have h2 : m = m' := funext fun i => by simpa using congr_fun h1 (place P s i)
  rw [h2]

lemma carry_onto (P : α ↪ β) (r : Reps β) (h : ∀ j ∈ r.1, j ∈ Set.range P) : ∃ r₀, carry P r₀ = r := by
  obtain ⟨t, m⟩ := r
  obtain ⟨s, rfl⟩ : ∃ s : Finset α, s.map P = t := ⟨t.preimage P P.injective.injOn, by
    ext j; rw [mem_map]; constructor
    · rintro ⟨i, hi, rfl⟩; exact mem_preimage.1 hi
    · intro hj; obtain ⟨i, rfl⟩ := h j hj; exact ⟨i, mem_preimage.2 hj, rfl⟩⟩
  refine ⟨⟨s, fun i => m (place P s i)⟩, ?_⟩
  unfold carry
  congr 1
  funext j
  exact congr_arg m (Equiv.apply_symm_apply _ _)

lemma manyW_carry (P : α ↪ β) (w : α → ℝ) (v : β → ℝ) (h : ∀ i, v (P i) = w i) (r : Reps α) :
    manyW v (carry P r) = manyW w r := by
  unfold manyW
  refine (Fintype.prod_equiv (place P r.1) _ _ fun i => ?_).symm
  have h1 : (carry P r).2 (place P r.1 i) = r.2 i := congr_arg r.2 (Equiv.symm_apply_apply _ _)
  change _ = v (P i) ^ ((carry P r).2 (place P r.1 i) + 1) / _
  rw [h1, h]

lemma manyW_live {w : α → ℝ} {r : Reps α} (h : manyW w r ≠ 0) : ∀ i ∈ r.1, w i ≠ 0 := fun i hi h0 => h <|
  Finset.prod_eq_zero (mem_univ (⟨i, hi⟩ : r.1)) (by rw [h0]; simp)
end carry

/-! ## The value of a family -/

section word
variable {ι κ : Type} {n : Side}

/-- The data: large polymers `ι` with supports `Y`, flags `I` and weights `d`, small polymers `κ` with supports `X` and
weights `u`, and the flags `Φ` of the field. -/
structure Deck (ι κ : Type) (n : Side) where
  Y : ι → Support n
  I : ι → Support n
  d : ι → ℝ
  X : κ → Support n
  u : κ → ℝ
  Φ : Support n

variable (D : Deck ι κ n)
namespace Deck

/-- The support of a letter: a large polymer or a cluster of small ones. -/
def foot : Atoms ι κ → Support n := test D.X D.Y

/-- The support of a family. -/
def lib (r : Reps (Atoms ι κ)) : Support n := r.1.biUnion D.foot

/-- The flags of a family. -/
def inv (r : Reps (Atoms ι κ)) : Support n := r.1.toLeft.biUnion D.I

/-- The value of a letter. -/
def price : Atoms ι κ → ℝ := Sum.elim D.d fun c => -(term (blocked D.X) D.u c)

/-- Large polymers occur once and are disjoint; each cluster meets one of them; the family is connected; and its flags
are the flags of the field on its support. -/
def Good (r : Reps (Atoms ι κ)) : Prop :=
  (Letter.staysOne r ∧ separated (blocked D.Y) r.1.toLeft ∧
    ∀ i ∈ r.1.toRight, ¬ Disjoint (r.1.toLeft.biUnion D.Y) (D.foot (.inr i))) ∧
  Ac.Spark D.foot r.1 ∧ D.inv r = D.Φ ∩ D.lib r

/-- The value of a family. -/
def word (r : Reps (Atoms ι κ)) : ℝ := if D.Good r then manyW D.price r else 0

lemma word_live {r : Reps (Atoms ι κ)} (h : D.word r ≠ 0) : D.Good r ∧ ∀ i ∈ r.1, D.price i ≠ 0 := by
  unfold word at h
  split_ifs at h with h0
  · exact ⟨h0, manyW_live h⟩
  · exact (h rfl).elim
end Deck
end word

/-! ## Moving the data -/

section move
variable {ι κ ι' κ' : Type} {n N : Side}

/-- The data `D'` are the image of the data `D` under `φ`, which is one to one on `B`. -/
structure Moved (D : Deck ι κ n) (D' : Deck ι' κ' N) (φ : Site n → Site N) (B : Support n) where
  p : ι ↪ ι'
  q : κ ↪ κ'
  inj : Set.InjOn φ (B : Set (Site n))
  Y : ∀ i, D'.Y (p i) = (D.Y i).image φ
  Y_in : ∀ i, D.Y i ⊆ B
  I : ∀ i, D'.I (p i) = (D.I i).image φ
  I_in : ∀ i, D.I i ⊆ D.Y i
  d : ∀ i, D'.d (p i) = D.d i
  X : ∀ i, D'.X (q i) = (D.X i).image φ
  X_in : ∀ i, D.X i ⊆ B
  u : ∀ i, D'.u (q i) = D.u i
  Φ : ∀ z ∈ B, φ z ∈ D'.Φ ↔ z ∈ D.Φ

namespace Moved
variable {D : Deck ι κ n} {D' : Deck ι' κ' N} {φ : Site n → Site N} {B : Support n} (V : Moved D D' φ B)

/-- The image of a cluster. -/
def group (q : κ ↪ κ') : Clusters κ ↪ Clusters κ' :=
  ⟨fun z => ⟨z.1, q ∘ z.2⟩, by
    rintro ⟨m, z⟩ ⟨m', z'⟩ h
    obtain rfl : m = m' := congr_arg Sigma.fst h
    have h1 : q ∘ z = q ∘ z' := by simpa using h
    rw [q.injective.comp_left h1]⟩

/-- The image of a letter. -/
def letter : Atoms ι κ ↪ Atoms ι' κ' := V.p.sumMap (group V.q)

include V in
lemma disjoint_iff {J K : Support n} (hJ : J ⊆ B) (hK : K ⊆ B) : Disjoint (J.image φ) (K.image φ) ↔ Disjoint J K := by
  rw [disjoint_left, disjoint_left]
  constructor
  · exact fun h z h1 h2 => h (mem_image_of_mem φ h1) (mem_image_of_mem φ h2)
  · intro h z h1 h2
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h1
    obtain ⟨b, hb, e⟩ := mem_image.1 h2
    exact h ha (V.inj (hK hb) (hJ ha) e ▸ hb)

include V in
lemma image_iff {J K : Support n} (hJ : J ⊆ B) (hK : K ⊆ B) : J.image φ = K.image φ ↔ J = K := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have key : ∀ {J K : Support n}, J ⊆ B → K ⊆ B → J.image φ = K.image φ → J ⊆ K := fun hJ hK h z hz => by
    obtain ⟨b, hb, e⟩ := mem_image.1 (h ▸ mem_image_of_mem φ hz)
    exact V.inj (hK hb) (hJ hz) e ▸ hb
  exact Finset.Subset.antisymm (key hJ hK h) (key hK hJ h.symm)

include V in
lemma foot_in (j : Atoms ι κ) : D.foot j ⊆ B := by
  rcases j with i | z
  · exact V.Y_in i
  · exact biUnion_subset.2 fun i _ => V.X_in _

lemma foot_image (j : Atoms ι κ) : D'.foot (V.letter j) = (D.foot j).image φ := by
  rcases j with i | z
  · exact V.Y i
  · change unionOf D'.X (V.q ∘ z.2) = (unionOf D.X z.2).image φ
    unfold unionOf
    rw [biUnion_image]
    exact biUnion_congr rfl fun i _ => V.X _

lemma price_image (j : Atoms ι κ) : D'.price (V.letter j) = D.price j := by
  rcases j with i | z
  · exact V.d i
  · change -(term (blocked D'.X) D'.u ⟨z.1, V.q ∘ z.2⟩) = -(term (blocked D.X) D.u z)
    unfold term
    have h1 : coefficient (blocked D'.X) (V.q ∘ z.2) = coefficient (blocked D.X) z.2 :=
      coefficient_congr fun i j => by
        change V.q _ = V.q _ ∨ Ac.meets D'.X (V.q _) (D'.X (V.q _)) ↔ _ = _ ∨ Ac.meets D.X _ (D.X _)
        refine or_congr V.q.injective.eq_iff ?_
        unfold Ac.meets
        rw [V.X, V.X]
        have := V.disjoint_iff (V.X_in (z.2 i)) (V.X_in (z.2 j))
        simpa only [not_disjoint_iff] using not_congr this
    dsimp only
    rw [h1, show (∏ i, D'.u ((V.q ∘ z.2) i)) = ∏ i, D.u (z.2 i) from Finset.prod_congr rfl fun i _ => V.u (z.2 i)]

include V in
lemma lib_in (r : Reps (Atoms ι κ)) : D.lib r ⊆ B := biUnion_subset.2 fun j _ => V.foot_in j

lemma lib_image (r : Reps (Atoms ι κ)) : D'.lib (carry V.letter r) = (D.lib r).image φ := by
  change (r.1.map V.letter).biUnion D'.foot = _
  unfold Deck.lib
  rw [biUnion_image, union_map]
  exact biUnion_congr rfl fun j _ => V.foot_image j

lemma left_image (r : Reps (Atoms ι κ)) : (carry V.letter r).1.toLeft = r.1.toLeft.map V.p := by
  ext j
  change j ∈ (r.1.map V.letter).toLeft ↔ _
  rw [mem_toLeft, mem_map, mem_map]
  constructor
  · rintro ⟨i | i, hi, h⟩
    · exact ⟨i, mem_toLeft.2 hi, Sum.inl_injective h⟩
    · cases h
  · rintro ⟨i, hi, rfl⟩; exact ⟨.inl i, mem_toLeft.1 hi, rfl⟩

lemma right_image (r : Reps (Atoms ι κ)) : (carry V.letter r).1.toRight = r.1.toRight.map (group V.q) := by
  ext j
  change j ∈ (r.1.map V.letter).toRight ↔ _
  rw [mem_toRight, mem_map, mem_map]
  constructor
  · rintro ⟨i | i, hi, h⟩
    · cases h
    · exact ⟨i, mem_toRight.2 hi, Sum.inr_injective h⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨.inr i, mem_toRight.1 hi, rfl⟩

lemma inv_image (r : Reps (Atoms ι κ)) : D'.inv (carry V.letter r) = (D.inv r).image φ := by
  unfold Deck.inv
  rw [V.left_image, biUnion_image, union_map]
  exact biUnion_congr rfl fun j _ => V.I j

lemma spark_image (r : Reps (Atoms ι κ)) : Ac.Spark D'.foot (carry V.letter r).1 ↔ Ac.Spark D.foot r.1 := by
  change Ac.Spark D'.foot (r.1.map V.letter) ↔ _
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨Finset.map_nonempty.1 h0, fun i hi j hj => ?_⟩
    have key : ∀ b, Ac.chain D'.foot (r.1.map V.letter) (V.letter i) b →
        ∃ s ∈ r.1, V.letter s = b ∧ Ac.chain D.foot r.1 i s := by
      intro b h
      induction h with
      | refl => exact ⟨i, hi, rfl, .refl⟩
      | tail _ hb ih =>
        obtain ⟨s, hs, rfl, hR⟩ := ih
        obtain ⟨-, h2, k, h3, h4⟩ := hb
        obtain ⟨t, ht, rfl⟩ := mem_map.1 h2
        rw [V.foot_image] at h3 h4
        obtain ⟨a, ha, rfl⟩ := mem_image.1 h3
        obtain ⟨b, hb, e⟩ := mem_image.1 h4
        have := V.inj (V.foot_in _ hb) (V.foot_in _ ha) e
        subst this
        exact ⟨t, ht, rfl, hR.tail ⟨hs, ht, _, ha, hb⟩⟩
    obtain ⟨s, -, h1, h2⟩ := key _ (h _ (mem_map_of_mem _ hi) _ (mem_map_of_mem _ hj))
    exact V.letter.injective h1 ▸ h2
  · rintro ⟨h0, h⟩
    refine ⟨h0.map, fun a ha b hb => ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_map.1 ha
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hb
    refine Relation.ReflTransGen.lift V.letter ?_ i j (h i hi j hj)
    rintro u w ⟨hu, hw, k, h1, h2⟩
    refine ⟨mem_map_of_mem _ hu, mem_map_of_mem _ hw, φ k, ?_, ?_⟩
    · rw [V.foot_image]; exact mem_image_of_mem φ h1
    · rw [V.foot_image]; exact mem_image_of_mem φ h2

lemma good_image (r : Reps (Atoms ι κ)) : D'.Good (carry V.letter r) ↔ D.Good r := by
  have hY : ∀ i j, blocked D'.Y (V.p i) (V.p j) ↔ blocked D.Y i j := fun i j => by
    refine or_congr V.p.injective.eq_iff ?_
    unfold Ac.meets
    rw [V.Y, V.Y]
    have := V.disjoint_iff (V.Y_in i) (V.Y_in j)
    simpa only [not_disjoint_iff] using not_congr this
  have hS : r.1.toLeft.biUnion D.Y ⊆ B := biUnion_subset.2 fun i _ => V.Y_in i
  have hT : (carry V.letter r).1.toLeft.biUnion D'.Y = (r.1.toLeft.biUnion D.Y).image φ := by
    rw [V.left_image, biUnion_image, union_map]; exact biUnion_congr rfl fun j _ => V.Y j
  refine and_congr (and_congr ?_ (and_congr ?_ ?_)) (and_congr (V.spark_image r) ?_)
  · constructor
    · intro h i hi
      have hi' : Sum.inl (V.p i) ∈ (carry V.letter r).1 := mem_map_of_mem V.letter hi
      exact (carry_count V.letter r (.inl i) hi hi').symm.trans (h (V.p i) hi')
    · intro h i hi
      obtain ⟨j | j, hj, e⟩ := mem_map.1 hi
      · obtain rfl : V.p j = i := Sum.inl_injective e
        exact (carry_count V.letter r (.inl j) hj hi).trans (h j hj)
      · cases e
  · rw [V.left_image]
    unfold separated
    simp only [mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hY, ne_eq,
      EmbeddingLike.apply_eq_iff_eq]
  · rw [V.right_image, hT]
    simp only [mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun i hi => not_congr ?_
    rw [show D'.foot (.inr (group V.q i)) = (D.foot (.inr i)).image φ from V.foot_image (.inr i)]
    exact V.disjoint_iff hS (V.foot_in _)
  · rw [V.inv_image, V.lib_image]
    have h1 : D'.Φ ∩ (D.lib r).image φ = (D.Φ ∩ D.lib r).image φ := by
      ext z
      rw [mem_inter, mem_image, mem_image]
      constructor
      · rintro ⟨h1, a, ha, rfl⟩
        exact ⟨a, mem_inter.2 ⟨(V.Φ a (V.lib_in r ha)).1 h1, ha⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        rw [mem_inter] at ha
        exact ⟨(V.Φ a (V.lib_in r ha.2)).2 ha.1, a, ha.2, rfl⟩
    rw [h1]
    exact V.image_iff (biUnion_subset.2 fun i _ => (V.I_in i).trans (V.Y_in i))
      (inter_subset_right.trans (V.lib_in r))

/-- **A family and its image have the same value.** -/
theorem word_carry (r : Reps (Atoms ι κ)) : D'.word (carry V.letter r) = D.word r := by
  unfold Deck.word
  rw [manyW_carry V.letter D.price D'.price V.price_image r]
  exact if_congr (V.good_image r) rfl rfl

/-- **The families of nonzero value in `B'` are the images**, if the polymers of nonzero weight in `B'` are images. -/
theorem word_live {B' : Support N} (hB : B.image φ ⊆ B') (hY : ∀ j, D'.d j ≠ 0 → D'.Y j ⊆ B' → j ∈ Set.range V.p)
    (hX : ∀ j, D'.u j ≠ 0 → D'.X j ⊆ B' → j ∈ Set.range V.q) :
    Bijective (fun r : {r // D.word r ≠ 0} => (⟨carry V.letter r.1, by rw [V.word_carry]; exact r.2, by
      rw [V.lib_image]; exact (image_subset_image (V.lib_in _)).trans hB⟩ : {r // D'.word r ≠ 0 ∧ D'.lib r ⊆ B'})) := by
  refine ⟨fun r s h => Subtype.ext (carry_inj V.letter (congr_arg Subtype.val h)), ?_⟩
  rintro ⟨r, hr, hs⟩
  obtain ⟨-, h1⟩ := Deck.word_live D' hr
  obtain ⟨r₀, h2⟩ := carry_onto V.letter r fun j hj => by
    have h3 : D'.foot j ⊆ B' := (subset_biUnion_of_mem D'.foot hj).trans hs
    have h4 := h1 j hj
    rcases j with i | ⟨m, z⟩
    · obtain ⟨a, rfl⟩ := hY i h4 h3
      exact ⟨.inl a, rfl⟩
    · have h5 : ∀ i, D'.u (z i) ≠ 0 := fun i h0 => h4 (by
        change -(term (blocked D'.X) D'.u ⟨m, z⟩) = 0
        unfold term
        rw [Finset.prod_eq_zero (mem_univ i) h0]; simp)
      choose g hg using fun i => hX (z i) (h5 i) ((subset_biUnion_of_mem (D'.X ∘ z) (mem_univ i)).trans h3)
      refine ⟨.inr ⟨m, g⟩, ?_⟩
      change Sum.inr (⟨m, V.q ∘ g⟩ : Clusters κ') = _
      rw [show V.q ∘ g = z from funext hg]
  subst h2
  exact ⟨⟨r₀, by rwa [V.word_carry] at hr⟩, rfl⟩
end Moved
end move

end YangMills.Locality.Source
#print axioms YangMills.Locality.Source.Moved.word_carry
#print axioms YangMills.Locality.Source.Moved.word_live
