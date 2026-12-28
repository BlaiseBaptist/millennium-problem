import FlagWords

/-! # The large fields of the output on a torus and on a cover

`smiles_match`: for one published step on a torus and on a cover, at every coarse field and its pull-back, the families in a
ball that contribute to the new large fields correspond one to one, with the same values, supports and flags. The only
hypothesis is `InputCopy` for the incoming activities.
`smiles_sum`: hence, for every support in the ball and every set of flags, the total value of the families with this
support and these flags is the same on both tori. There is no error term.
`smiles_tail`: the families at a site that leave the ball have a total value exponentially small in the radius.
`canopy_match`: the same correspondence for the sets of disjoint families that form the gas of the output. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open Finset
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Matrix YM.Wilson
open YM.Push YM.Push.AbsoluteSums YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.Push.AbsoluteSums.Ursell YM.Push.AbsoluteSums.Trees YM.Push.AbsoluteSums.Gas
open YM.Push.AbsoluteSums.Animals YM.ConnectedActivityE6.Matter YM.ConnectedActivityE6.Shell
open YM.Push.AbsoluteSums.Multiple YM.Push.AbsoluteSums.OmitClusters
open YM.Push.SectorMeasure YM.ConnectedActivityE6.Pond YM.Next.Fluctuations.Sector YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Greenbelt YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open scoped Classical

/-! ## The data of one step -/

section data
variable {G : Gauge} {c f L₀ : Side} {K : Teller G} {S : StepData c f} {T : Tube G S} {R : RG.Rep G f}
variable {p a W K₀ : ℝ} {J : ConnectedActivityE6.Target G K} {o : ConnectedActivityE6.Target.Order G W}
variable (H : Cash W p a L₀ J o K₀ T R) (χ : Chi) (V : Config G c)

/-- The flagged polymers, the polymers without flags, and the flags of the coarse field. -/
def deckOf : Source.Deck H.ThickP H.ThinP c where
  Y := H.largeAt
  I i := (roster i.val).flags
  d := H.depositsPool χ V
  X := H.smallAt
  u := H.entriesPool χ V
  Φ := RG.flags (Pressure.temp p) V

/-- **The published value of a family is a `word`.** -/
theorem smiles_word (r : H.Chainbook) : H.smilesPool χ V r = (deckOf H χ V).word r := by
  unfold Cash.smilesPool Deck.word
  refine if_congr ?_ ?_ rfl
  · exact Iff.rfl
  · rfl

lemma library_lib (r : H.Chainbook) : H.library r = (deckOf H χ V).lib r := rfl

lemma inventory_inv (r : H.Chainbook) : H.inventory r.1.toLeft = (deckOf H χ V).inv r := rfl

/-- The same data for the polymers of nonzero weight in a ball. -/
def deckIn (n : ℕ) (x : Site c) :
    Source.Deck (Near H.largeAt (H.depositsPool χ V) n x) (Near H.smallAt (H.entriesPool χ V) n x) c where
  Y i := H.largeAt i.1
  I i := (roster i.1.val).flags
  d i := H.depositsPool χ V i.1
  X i := H.smallAt i.1
  u i := H.entriesPool χ V i.1
  Φ := RG.flags (Pressure.temp p) V

lemma flags_in (i : H.ThickP) : (roster i.val).flags ⊆ H.largeAt i := fun _ h => Matter.range_flags _ h

/-- The inclusion of the ball. -/
def inBall (n : ℕ) (x : Site c) : Moved (deckIn H χ V n x) (deckOf H χ V) id (neighbors n x) where
  p := Embedding.subtype _
  q := Embedding.subtype _
  inj := injective_id.injOn
  Y _ := image_id.symm
  Y_in i := i.2.2
  I _ := image_id.symm
  I_in i := flags_in H i.1
  d _ := rfl
  X _ := image_id.symm
  X_in i := i.2.2
  u _ := rfl
  Φ _ _ := Iff.rfl
end data

/-! ## The correspondence -/

variable {G : Gauge} {c f C F L₀ : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
variable {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {R : RG.Rep G f} {R' : RG.Rep G F}
variable {p a W K₀ K₁ : ℝ} {J : ConnectedActivityE6.Target G K} {o : ConnectedActivityE6.Target.Order G W}
variable {n : ℕ} {x : Site C} {ke kd : ℕ → ℕ}

lemma ball_cut (z : Site C) (hz : z ∈ neighbors n x) : (L).low.cut z ∈ neighbors n ((L).low.cut x) := by
  have h1 := mem_image_of_mem (L).low.cut hz
  rwa [show (neighbors n x).image (L).low.cut = neighbors n ((L).low.cut x) from (inclined hC n x).symm] at h1

/-- `kind_copy` with the map of polymers written out. -/
theorem kind_down (C' : Cash W p a L₀ J o K₀ T' R') (c' : Cash W p a L₀ J o K₁ T R) (I : SameInput R R')
    (hT : T' = re T) (hc : 10 * radiusB p + 10 < c.val) (hn : 2 * (2 * n) < c.val)
    (hbig : 2 * (n + J.halo * radiusB p + radiusB p + 5) < c.val) (N : InputCopy (L) R R' n x ke kd) (χ : Chi)
    (V : Config G c) {Φ' : Molecule (Y) → Prop} {Φ : Molecule (S) → Prop}
    (hΦ : ∀ q, Φ (q.image (heads Q (L) kd (labels (L) ke))) ↔ Φ' q) :
    ∃ g : Near (fun i : Kind C' Φ' => C'.unionP i.1) (fun i => C'.spawn χ ((L).low.links V) i.1) n x ↪ Kind c' Φ,
      (∀ i, (roster (g i).1).flags = (roster i.1.1).flags.image (L).low.cut) ∧
      (∀ i, c'.unionP (g i).1 = (C'.unionP i.1.1).image (L).low.cut) ∧
      (∀ i, c'.spawn χ V (g i).1 = C'.spawn χ ((L).low.links V) i.1.1) ∧
      ∀ j, c'.spawn χ V j.1 ≠ 0 → c'.unionP j.1 ⊆ neighbors n ((L).low.cut x) → j ∈ Set.range g := by
  have hf4 : 4 < f.val := by
    have hm := P.L.property
    have hh : c.val ≤ f.val := h ▸ Nat.le_mul_of_pos_right _ hm
    omega
  have hB : 0 < radiusB p := lt_of_lt_of_le (by norm_num) c'.laws.data.room.sight.1
  let φ := heads Q (L) kd (labels (L) ke)
  have down := fun (q : Molecule (Y)) (hq : C'.unionP q ⊆ neighbors n x) (hal : ∀ i ∈ q, Alive R' i) =>
    polymer_down C' c' I hT hc hn N hq hal χ V
  have live : ∀ i : Near (fun i : Kind C' Φ' => C'.unionP i.1) (fun i => C'.spawn χ ((L).low.links V) i.1) n x,
      ∀ k ∈ i.1.1, Alive R' k := fun i => spawn_alive C' χ _ i.2.1
  have near : ∀ (i : Near (fun i : Kind C' Φ' => C'.unionP i.1) (fun i => C'.spawn χ ((L).low.links V) i.1) n x) (k),
      k ∈ i.1.1 → areas R' T' J.halo (radiusB p) k ⊆ neighbors n x := fun i k hk =>
    (subset_biUnion_of_mem C'.supportP hk).trans i.2.2
  have sub : ∀ (i j : Near (fun i : Kind C' Φ' => C'.unionP i.1) (fun i => C'.spawn χ ((L).low.links V) i.1) n x),
      i.1.1.image φ = j.1.1.image φ → i.1.1 ⊆ j.1.1 := fun i j h1 k hk => by
    obtain ⟨k', hk', h2⟩ := mem_image.mp (h1 ▸ mem_image_of_mem φ hk)
    exact labels_inj N (by omega) J.halo (radiusB p) (near j k' hk') (near i k hk) (live j k' hk') (live i k hk) h2 ▸ hk'
  refine ⟨⟨fun i => ⟨i.1.1.image φ, by rw [(down i.1.1 i.2.2 (live i)).2]; exact i.1.2.1.image _, (hΦ _).2 i.1.2.2⟩,
    fun i j hij => ?_⟩, fun i => flags_down _, fun i => (down i.1.1 i.2.2 (live i)).2,
    fun i => (down i.1.1 i.2.2 (live i)).1.symm, fun j h0 hj => ?_⟩
  · have h1 : i.1.1.image φ = j.1.1.image φ := congr_arg Subtype.val hij
    exact Subtype.ext (Subtype.ext (Finset.Subset.antisymm (sub i j h1) (sub j i h1.symm)))
  · have al := spawn_alive c' χ V h0
    choose g hg h1 h2 using fun k : {k // k ∈ j.1} => labels_onto N I hT hf4 (l := J.halo) hB hbig k.1
      ((subset_biUnion_of_mem c'.supportP k.2).trans hj) (al k.1 k.2)
    let q : Molecule (Y) := univ.image g
    have e : q.image φ = j.1 := by
      rw [image_image, show φ ∘ g = Subtype.val from funext hg]
      ext k; simp
    have hq : C'.unionP q ⊆ neighbors n x := by
      refine biUnion_subset.mpr fun k hk => ?_
      obtain ⟨k', -, rfl⟩ := mem_image.mp hk
      exact h1 k'
    have hal : ∀ k ∈ q, Alive R' k := fun k hk => by
      obtain ⟨k', -, rfl⟩ := mem_image.mp hk; exact h2 k'
    obtain ⟨d1, d2⟩ := down q hq hal
    change _ = c'.spawn χ V (q.image φ) at d1
    change c'.unionP (q.image φ) = _ at d2
    rw [e] at d1 d2
    refine ⟨⟨⟨q, ?_, ?_⟩, ?_, hq⟩, Subtype.ext e⟩
    · have := j.2.1; rw [d2] at this; exact image_nonempty.1 this
    · refine (hΦ q).1 ?_
      rw [show q.image (heads Q (L) kd (labels (L) ke)) = j.1 from e]; exact j.2.2
    · change C'.spawn χ ((L).low.links V) q ≠ 0
      rw [d1]; exact h0

/-- **The families that give the new large fields correspond in a ball.** -/
theorem smiles_match (C' : Cash W p a L₀ J o K₀ T' R') (c' : Cash W p a L₀ J o K₁ T R) (I : SameInput R R')
    (hT : T' = re T) (hc : 10 * radiusB p + 10 < c.val) (hn : 2 * (2 * n) < c.val)
    (hbig : 2 * (n + J.halo * radiusB p + radiusB p + 5) < c.val) (N : InputCopy (L) R R' n x ke kd) (χ : Chi)
    (V : Config G c) :
    ∃ e : Near C'.library (C'.smilesPool χ ((L).low.links V)) n x ≃ Near c'.library (c'.smilesPool χ V) n ((L).low.cut x),
      ∀ r, c'.library (e r).1 = (C'.library r.1).image (L).low.cut ∧
        c'.inventory (e r).1.1.toLeft = (C'.inventory r.1.1.toLeft).image (L).low.cut ∧
        c'.smilesPool χ V (e r).1 = C'.smilesPool χ ((L).low.links V) r.1 := by
  obtain ⟨g, g1, g2, g3, g4⟩ := kind_down C' c' I hT hc hn hbig N χ V (Φ' := fun q => (roster q).flags.Nonempty)
    (Φ := fun q => (roster q).flags.Nonempty) fun q => by rw [flags_down, image_nonempty]
  obtain ⟨k, -, k2, k3, k4⟩ := kind_down C' c' I hT hc hn hbig N χ V (Φ' := fun q => (roster q).flags = ∅)
    (Φ := fun q => (roster q).flags = ∅) fun q => by rw [flags_down, image_eq_empty]
  let U : Moved (deckIn C' χ ((L).low.links V) n x) (deckOf c' χ V) (L).low.cut (neighbors n x) :=
    ⟨g, k, fun z hz z' hz' h0 => ball_inj (hC := hC) (he := he) (h := h) (H := H) (by omega) hz hz' h0, g2,
      fun i => i.2.2, g1, fun i => flags_in C' i.1, g3, k2, fun i => i.2.2, k3,
      fun z _ => (YM.PhysicalNext.Repeat.Deck.flagged hC V z (by omega) _).symm⟩
  let U' := inBall C' χ ((L).low.links V) n x
  have b := U.word_live (B' := neighbors n ((L).low.cut x))
    (image_subset_iff.2 fun z hz => ball_cut z hz) (fun j h1 h2 => g4 j h1 h2) fun j h1 h2 => k4 j h1 h2
  have b' := U'.word_live (B' := neighbors n x) (by rw [image_id]) (fun j h1 h2 => ⟨⟨j, h1, h2⟩, rfl⟩)
    fun j h1 h2 => ⟨⟨j, h1, h2⟩, rfl⟩
  let e' := Equiv.ofBijective _ b'
  let e := Equiv.ofBijective _ b
  let t' : Near C'.library (C'.smilesPool χ ((L).low.links V)) n x ≃ {r // (deckOf C' χ ((L).low.links V)).word r ≠ 0 ∧
      (deckOf C' χ ((L).low.links V)).lib r ⊆ neighbors n x} :=
    Equiv.subtypeEquivRight fun r => by rw [smiles_word]; exact Iff.rfl
  let t : Near c'.library (c'.smilesPool χ V) n ((L).low.cut x) ≃ {r // (deckOf c' χ V).word r ≠ 0 ∧
      (deckOf c' χ V).lib r ⊆ neighbors n ((L).low.cut x)} :=
    Equiv.subtypeEquivRight fun r => by rw [smiles_word]; exact Iff.rfl
  refine ⟨(t'.trans e'.symm).trans (e.trans t.symm), fun r => ?_⟩
  obtain ⟨s, hs⟩ := e'.surjective (t' r)
  have h1 : ((t'.trans e'.symm).trans (e.trans t.symm)) r = t.symm (e s) := by
    change t.symm (e (e'.symm (t' r))) = _
    rw [← hs, Equiv.symm_apply_apply]
  have h2 : carry U'.letter s.1 = r.1 := congr_arg Subtype.val hs
  rw [h1, smiles_word, smiles_word, ← h2]
  refine ⟨?_, ?_, ?_⟩
  · exact (U.lib_image s.1).trans (congr_arg _ ((U'.lib_image s.1).trans image_id).symm)
  · exact (U.inv_image s.1).trans (congr_arg _ ((U'.inv_image s.1).trans image_id).symm)
  · exact (U.word_carry s.1).trans (U'.word_carry s.1).symm

/-- **The total value of the families with a given support and given flags is the same on both tori**, for every support
in the ball. -/
theorem smiles_sum (C' : Cash W p a L₀ J o K₀ T' R') (c' : Cash W p a L₀ J o K₁ T R) (I : SameInput R R')
    (hT : T' = re T) (hc : 10 * radiusB p + 10 < c.val) (hn : 2 * (2 * n) < c.val)
    (hbig : 2 * (n + J.halo * radiusB p + radiusB p + 5) < c.val) (N : InputCopy (L) R R' n x ke kd) (χ : Chi)
    (V : Config G c) {Z A : Support C} (hZ : Z ⊆ neighbors n x) (hA : A ⊆ neighbors n x) :
    ∑' r : C'.Chainbook, (if C'.library r = Z ∧ C'.inventory r.1.toLeft = A then
        C'.smilesPool χ ((L).low.links V) r else 0) =
      ∑' r : c'.Chainbook, (if c'.library r = Z.image (L).low.cut ∧ c'.inventory r.1.toLeft = A.image (L).low.cut then
        c'.smilesPool χ V r else 0) := by
  obtain ⟨e, he'⟩ := smiles_match C' c' I hT hc hn hbig N χ V
  have hmap : Z.image (L).low.cut ⊆ neighbors n ((L).low.cut x) :=
    image_subset_iff.2 fun z hz => ball_cut z (hZ hz)
  have hinj : ∀ {A B : Support C}, A ⊆ neighbors n x → B ⊆ neighbors n x →
      (A.image (L).low.cut = B.image (L).low.cut ↔ A = B) := fun hA hB => by
    refine ⟨fun h0 => ?_, fun h0 => by rw [h0]⟩
    have key : ∀ {A B : Support C}, A ⊆ neighbors n x → B ⊆ neighbors n x →
        A.image (L).low.cut = B.image (L).low.cut → A ⊆ B := fun hA hB h0 z hz => by
      obtain ⟨b, hb, e⟩ := mem_image.1 (h0 ▸ mem_image_of_mem (L).low.cut hz)
      exact ball_inj (hC := hC) (he := he) (h := h) (H := H) (by omega) (hB hb) (hA hz) e ▸ hb
    exact Finset.Subset.antisymm (key hA hB h0) (key hB hA h0.symm)
  rw [← (Subtype.val_injective (p := fun r => C'.smilesPool χ ((L).low.links V) r ≠ 0 ∧ C'.library r ⊆ neighbors n x)).tsum_eq,
    ← (Subtype.val_injective (p := fun r => c'.smilesPool χ V r ≠ 0 ∧
      c'.library r ⊆ neighbors n ((L).low.cut x))).tsum_eq, ← e.tsum_eq]
  · refine tsum_congr fun r => ?_
    obtain ⟨h1, h2, h3⟩ := he' r
    rw [h1, h2, h3]
    exact if_congr (and_congr (hinj r.2.2 hZ).symm (hinj ((C'.shelf r.1).trans r.2.2) hA).symm) rfl rfl
  · intro r hr
    rw [mem_support] at hr
    split_ifs at hr with h0
    · exact ⟨⟨r, hr, h0.1 ▸ hmap⟩, rfl⟩
    · exact (hr rfl).elim
  · intro r hr
    rw [mem_support] at hr
    split_ifs at hr with h0
    · exact ⟨⟨r, hr, h0.1 ▸ hZ⟩, rfl⟩
    · exact (hr rfl).elim

/-- **The sets of families that form the gas of the output correspond in a ball**: a set is admitted above exactly when its
image is admitted below, the flags in the ball are covered above exactly when they are covered below, and the products of
the values agree. On a cover, the flags of a pulled-back field fill every sheet, so `canopyPool` itself, which asks for all flags, is
not a local quantity; this is its local part. -/
theorem canopy_match (C' : Cash W p a L₀ J o K₀ T' R') (c' : Cash W p a L₀ J o K₁ T R) (I : SameInput R R')
    (hT : T' = re T) (hc : 10 * radiusB p + 10 < c.val) (hn : 2 * (2 * n) < c.val)
    (hbig : 2 * (n + J.halo * radiusB p + radiusB p + 5) < c.val) (N : InputCopy (L) R R' n x ke kd) (χ : Chi)
    (V : Config G c) :
    ∃ e : Near C'.library (C'.smilesPool χ ((L).low.links V)) n x ≃ Near c'.library (c'.smilesPool χ V) n ((L).low.cut x),
      ∀ U : Finset (Near C'.library (C'.smilesPool χ ((L).low.links V)) n x),
        (Letter.Valid C'.bookFoot (U.map (Embedding.subtype _)) ↔
          Letter.Valid c'.bookFoot ((U.map e.toEmbedding).map (Embedding.subtype _))) ∧
        (U.biUnion (fun r => C'.inventory r.1.1.toLeft) = RG.flags (Pressure.temp p) ((L).low.links V) ∩ neighbors n x ↔
          (U.map e.toEmbedding).biUnion (fun r => c'.inventory r.1.1.toLeft) =
            RG.flags (Pressure.temp p) V ∩ neighbors n ((L).low.cut x)) ∧
        ∏ r ∈ U, C'.smilesPool χ ((L).low.links V) r.1 = ∏ r ∈ U.map e.toEmbedding, c'.smilesPool χ V r.1 := by
  obtain ⟨e, he'⟩ := smiles_match C' c' I hT hc hn hbig N χ V
  have inj : Set.InjOn (L).low.cut (neighbors n x : Set (Site C)) := fun z hz z' hz' h0 =>
    ball_inj (hC := hC) (he := he) (h := h) (H := H) (by omega) hz hz' h0
  have valid : ∀ {c₁ f₁ : Side} {S₁ : StepData c₁ f₁} {T₁ : Tube G S₁} {R₁ : RG.Rep G f₁} {K₂ : ℝ}
      (H₁ : Cash W p a L₀ J o K₂ T₁ R₁) (V₁ : Config G c₁) (y : Site c₁)
      (U : Finset (Near H₁.library (H₁.smilesPool χ V₁) n y)),
      Letter.Valid H₁.bookFoot (U.map (Embedding.subtype _)) ↔
        ∀ r ∈ U, ∀ s ∈ U, r ≠ s → Disjoint (H₁.library r.1) (H₁.library s.1) := by
    intro c₁ f₁ S₁ T₁ R₁ K₂ H₁ V₁ y U
    constructor
    · intro v r hr s hs hrs
      exact v.disjoint (mem_coe.2 (mem_map_of_mem (Embedding.subtype _) hr))
        (mem_coe.2 (mem_map_of_mem (Embedding.subtype _) hs)) fun h0 => hrs (Subtype.ext h0)
    · intro v
      have d : ((U.map (Embedding.subtype _) : Finset H₁.Chainbook) : Set H₁.Chainbook).PairwiseDisjoint H₁.library := by
        intro r hr s hs hrs
        obtain ⟨r, h1, rfl⟩ := Finset.mem_map.1 (mem_coe.1 hr)
        obtain ⟨s, h2, rfl⟩ := Finset.mem_map.1 (mem_coe.1 hs)
        exact v r h1 s h2 fun h0 => hrs (congr_arg _ h0)
      refine ⟨Refrain.parted H₁ d, fun r hr => ?_, d⟩
      obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hr
      exact (Deck.word_live (deckOf H₁ χ V₁) (r := r.1) (by rw [← smiles_word]; exact r.2.1)).1.2.1
  refine ⟨e, fun U => ⟨?_, ?_, ?_⟩⟩
  · rw [valid C' _ x, valid c' _ _]
    simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Equiv.coe_toEmbedding, ne_eq,
      EmbeddingLike.apply_eq_iff_eq]
    refine forall₂_congr fun r _ => forall₂_congr fun s _ => imp_congr_right fun _ => ?_
    rw [(he' r).1, (he' s).1]
    constructor
    · intro h0
      rw [disjoint_left] at h0 ⊢
      intro z h1 h2
      obtain ⟨u, hu, rfl⟩ := mem_image.1 h1
      obtain ⟨w, hw, e0⟩ := mem_image.1 h2
      exact h0 hu (inj (s.2.2 hw) (r.2.2 hu) e0 ▸ hw)
    · exact fun h0 => disjoint_left.2 fun z h1 h2 =>
        disjoint_left.1 h0 (mem_image_of_mem _ h1) (mem_image_of_mem _ h2)
  · have h1 : (U.map e.toEmbedding).biUnion (fun r => c'.inventory r.1.1.toLeft) =
        (U.biUnion fun r => C'.inventory r.1.1.toLeft).image (L).low.cut := by
      rw [biUnion_image]
      ext z
      simp only [mem_biUnion, Finset.mem_map, exists_exists_and_eq_and, Equiv.coe_toEmbedding, (he' _).2.1]
    have h2 : RG.flags (Pressure.temp p) V ∩ neighbors n ((L).low.cut x) =
        (RG.flags (Pressure.temp p) ((L).low.links V) ∩ neighbors n x).image (L).low.cut := by
      ext z
      rw [mem_inter, mem_image]
      constructor
      · rintro ⟨h3, h4⟩
        rw [show neighbors n ((L).low.cut x) = (neighbors n x).image (L).low.cut from inclined hC n x] at h4
        obtain ⟨w, hw, rfl⟩ := mem_image.1 h4
        exact ⟨w, mem_inter.2 ⟨(YM.PhysicalNext.Repeat.Deck.flagged hC V w (by omega) _).2 h3, hw⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        rw [mem_inter] at hw
        exact ⟨(YM.PhysicalNext.Repeat.Deck.flagged hC V w (by omega) _).1 hw.1, ball_cut w hw.2⟩
    rw [h1, h2]
    have h3 : U.biUnion (fun r => C'.inventory r.1.1.toLeft) ⊆ neighbors n x :=
      biUnion_subset.2 fun r _ => (C'.shelf r.1).trans r.2.2
    constructor
    · intro h0; rw [h0]
    · intro h0
      have key : ∀ {A B : Support C}, A ⊆ neighbors n x → B ⊆ neighbors n x →
          A.image (L).low.cut = B.image (L).low.cut → A ⊆ B := fun hA hB h0 z hz => by
        obtain ⟨b, hb, e⟩ := mem_image.1 (h0 ▸ mem_image_of_mem (L).low.cut hz)
        exact inj (hB hb) (hA hz) e ▸ hb
      exact Finset.Subset.antisymm (key h3 inter_subset_right h0) (key inter_subset_right h3 h0.symm)
  · rw [prod_map]
    exact Finset.prod_congr rfl fun r _ => (he' r).2.2.symm
/-! ## The families that leave the ball -/

section tail
variable {S₀ : StepData c f} {T₀ : Tube G S₀} (H₀ : Cash W p a L₀ J o K₀ T₀ R) {j₀ : ℕ} {δ e a₀ : ℝ}

/-- **The families at a site that leave the ball of radius `n` have a total value exponentially small in `n`.** -/
theorem smiles_tail (q : Cash.Renewed j₀ a₀ δ e H₀) (χ : Chi) (V : Config G c) (y : Site c) (n : ℕ) :
    SumBudget (fun r : H₀.Chainbook => if y ∈ H₀.library r ∧ ¬ H₀.library r ⊆ neighbors n y then
        |H₀.smilesPool χ V r| else 0)
      (Cash.armK J L₀ a p 0 j₀ * Real.exp (-(a₀ * (((n : ℝ) - 2 * radiusB p) / (4 * radiusB p + 2))))) := by
  have b := H₀.bulkhead q 0 y
  set t := Real.exp (-(a₀ * (((n : ℝ) - 2 * radiusB p) / (4 * radiusB p + 2)))) with ht
  have key : ∀ r : H₀.Chainbook, (if y ∈ H₀.library r ∧ ¬ H₀.library r ⊆ neighbors n y then
      |H₀.smilesPool χ V r| else 0) ≤ (if y ∈ H₀.library r then
        (if 0 ≤ Multiple.card r then H₀.excels j₀ r else 0) * currency (radiusB p) a₀ (H₀.library r) else 0) * t := by
    intro r
    by_cases h1 : y ∈ H₀.library r
    · rw [if_pos h1, if_pos (Nat.zero_le _)]
      split_ifs with h2
      · obtain ⟨z, hz, hr⟩ := Finset.not_subset.1 h2.2
        rw [neighbors_mem, not_le] at hr
        have h3 := Corona.extent (H₀.library r) (radiusB p) h1 hz
        have h4 : ((n : ℝ) - 2 * radiusB p) / (4 * radiusB p + 2) ≤ coverNumber (radiusB p) (H₀.library r) := by
          rw [div_le_iff₀ (by positivity)]
          have : (n : ℝ) ≤ coverNumber (radiusB p) (H₀.library r) * (4 * radiusB p + 2) + 2 * radiusB p := by
            exact_mod_cast hr.le.trans h3
          linarith
        have h5 : 1 ≤ currency (radiusB p) a₀ (H₀.library r) * t := by
          unfold currency
          rw [ht, ← Real.exp_add]
          exact Real.one_le_exp (by have := mul_le_mul_of_nonneg_left h4 q.full; linarith)
        rw [mul_assoc]
        exact (H₀.excel_boundsPool χ V j₀ r).trans (le_mul_of_one_le_right (H₀.excels_nn ..) h5)
      · exact mul_nonneg (mul_nonneg (H₀.excels_nn ..) (Real.exp_pos _).le) (Real.exp_pos _).le
    · rw [if_neg h1, if_neg fun h0 => h1 h0.1, zero_mul]
  have nn : ∀ r : H₀.Chainbook, 0 ≤ (if y ∈ H₀.library r ∧ ¬ H₀.library r ⊆ neighbors n y then
      |H₀.smilesPool χ V r| else 0) := fun r => by split_ifs <;> positivity
  have s := b.2.1.mul_right t
  have s' := s.of_nonneg_of_le nn key
  refine ⟨nn, s', (s'.tsum_le_tsum key s).trans ?_⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right b.2.2 (Real.exp_pos _).le
end tail

end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.smiles_match
#print axioms YangMills.Locality.Source.smiles_sum
#print axioms YangMills.Locality.Source.canopy_match
#print axioms YangMills.Locality.Source.smiles_tail
