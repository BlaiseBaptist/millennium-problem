import CostMoves
import CopyGas

/-! # The transplanted input matches

`copy_first`: the transplant of `R` to a cover of its own torus matches `R`. `copy_second`: the transplants of `R` to a
torus and to a cover of that torus match. Both hold near every coarse site. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open Finset
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Matrix YM.Wilson
open YM.Push YM.Push.AbsoluteSums YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.Push.AbsoluteSums.Animals YM.ConnectedActivityE6.Matter YM.ConnectedActivityE6.Shell
open YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Greenbelt YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open scoped Classical

variable {G : Gauge} {r : ℕ}

/-! ## Distances of fine and coarse sites -/

lemma pdist_embed {c f : Side} (q : Ratio c f) (z : Site c) : pdist (q.embed z) = q.count.val * pdist z := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
  · rw [q.lift_embed]
    simp only [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (component_le z i)
  · obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup (univ : Finset Axis) univ_nonempty fun i => (Lattice.lift z i).natAbs
    have h1 : pdist z = (Lattice.lift z i).natAbs := h
    have h2 := component_le (q.embed z) i
    rw [q.lift_embed] at h2
    simp only [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at h2
    rwa [h1]

lemma embed_sub {c f : Side} (q : Ratio c f) (a b : Site c) : q.embed a - q.embed b = q.embed (a - b) := by
  conv_rhs => rw [← wrap_lift a, ← wrap_lift b, ← map_sub, q.embed_wrap]
  unfold Ratio.embed
  rw [← map_sub, ← smul_sub]

/-- Fine sites are near if their blocks are. -/
lemma fine_near {c f : Side} (q : Ratio c f) {u v : Site f} {z : Site c} {n : ℕ} (hu : q.parent u ∈ neighbors n z)
    (hv : q.parent v ∈ neighbors n z) : separation u v ≤ q.count.val * (2 * n + 1) := by
  have h1 := Corona.near (q := q) u
  have h2 := Corona.near (q := q) v
  have h3 : separation (q.embed (q.parent u)) (q.embed (q.parent v)) = q.count.val * separation (q.parent u) (q.parent v) := by
    unfold separation; rw [embed_sub, pdist_embed]
  have h4 := (neighbors_mem ..).1 hu
  have h5 := (neighbors_mem ..).1 hv
  have h6 := separation_triangle (q.parent u) z (q.parent v)
  rw [separation_comm (q.parent u) z] at h6
  have h7 := separation_triangle u (q.embed (q.parent u)) v
  have h8 := separation_triangle (q.embed (q.parent u)) (q.embed (q.parent v)) v
  rw [separation_comm (q.embed (q.parent v)) v] at h8
  have h9 : q.count.val * separation (q.parent u) (q.parent v) ≤ q.count.val * (2 * n) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, mul_one]; omega

/-! ## The two transplants -/

section copies
variable {c f C F : Side} {P : Patch} {M : ℕ}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he

variable {n : ℕ} {x : Site C}

/-- Moving to the cover and going down again is moving below. -/
lemma cut_slide {m : Side} (y : Site F) (v : Site m) : (L).high.cut (slide y v) = slide ((L).high.cut y) v := by
  unfold slide
  exact (map_add (splitter (divides (fineP h H hC))) _ _).trans (congr_arg _ (branch ..))

lemma cut_image {m : Side} (y : Site F) (J : Support m) :
    (J.image (slide y)).image (L).high.cut = J.image (slide ((L).high.cut y)) := by
  rw [image_image]; exact image_congr fun v _ => cut_slide y v

lemma fold_links {m : Side} (y : Site F) (U : Config G f) :
    fold m y ((L).high.links U) = fold m ((L).high.cut y) U := by
  funext e
  change U ((L).high.cut (slide y e.1), e.2) = U (slide ((L).high.cut y) e.1, e.2)
  rw [cut_slide]

/-- A fine site on the cover above a given one, near `x`. -/
lemma fine_up (x : Site C) (o : Site f) (ho : (decreed h).parent o ∈ neighbors n ((L).low.cut x)) :
    ∃ y, (L).high.cut y = o ∧ (decreed H).parent y ∈ neighbors n x := by
  obtain ⟨y, h1, h2⟩ := (Deck.footing (h := h) (H := H) hC he).esc x o
  exact ⟨y, h1, (neighbors_mem ..).2 (h2.trans_le ((neighbors_mem ..).1 ho))⟩

lemma fine_stay (hn : 2 * (3 * n + 2) < c.val) {y w : Site F} (hy : (decreed H).parent y ∈ neighbors n x)
    (hw : (decreed h).parent ((L).high.cut w) ∈ neighbors n ((L).low.cut x))
    (hd : separation y w ≤ separation ((L).high.cut y) ((L).high.cut w)) : (decreed H).parent w ∈ neighbors n x := by
  have e : ∀ v, (L).low.cut ((decreed H).parent v) = (decreed h).parent ((L).high.cut v) := fun v =>
    ((L).position v).symm
  have h0 : (decreed h).parent ((L).high.cut y) ∈ neighbors n ((L).low.cut x) := by
    rw [← e]; exact (neighbors_mem ..).2 ((less (divides hC) _ _).trans ((neighbors_mem ..).1 hy))
  have h1 := fine_near (decreed h) h0 hw
  have h2 := Corona.foreshorten (decreed H) y w
  have h3 : (decreed H).count.val * separation ((decreed H).parent y) ((decreed H).parent w) ≤
      (decreed H).count.val * (2 * n + 2) := by
    have : (decreed h).count.val = (decreed H).count.val := rfl
    rw [this] at h1
    calc _ ≤ _ := h2
      _ ≤ (decreed H).count.val * (2 * n + 1) + (decreed H).count.val := Nat.add_le_add_right (hd.trans h1) _
      _ = _ := by ring
  have h4 := Nat.le_of_mul_le_mul_left h3 (decreed H).count.property
  have h5 := separation_triangle x ((decreed H).parent y) ((decreed H).parent w)
  have h6 := (neighbors_mem ..).1 hy
  refine stay hC (m := 3 * n + 2) (by omega) hn ?_
  rw [show splitter (divides hC) ((decreed H).parent w) = _ from e w]; exact hw

variable {m : Side}

/-- A support near `x` that comes from the window is near `x` when its image is. -/
lemma window_up (hn : 2 * (3 * n + 2) < c.val) {J : Support m} (A' : Fit m f r)
    (B' : Fit m F r) {y : Site F} (hy : (decreed H).parent y ∈ neighbors n x)
    (h1 : ∀ v ∈ J.image (slide ((L).high.cut y)), (decreed h).parent v ∈ neighbors n ((L).low.cut x)) :
    ∀ w ∈ J.image (slide y), (decreed H).parent w ∈ neighbors n x := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
  refine fine_stay hn hy (by rw [cut_slide]; exact h1 _ (mem_image_of_mem _ hv)) ?_
  rw [cut_slide, separation_comm y, separation_comm _ (slide _ v), slide_centre A'.le, slide_centre B'.le]

/-! ### The transplants to a torus and to its cover -/

/-- Labels go to the label with the same activity at the image of the site. -/
def forcedDown (A : Activities G m) (r : ℕ) (V : Site F → Site f) (j : ℕ) : ℕ :=
  (forcedName f r A).symm ((forcedName F r A j).map (fun q => ⟨(q.1.1, V q.1.2), q.2⟩) fun k => (k.1, V k.2))

def regularDown (A : Activities G m) (r : ℕ) (V : Site F → Site f) (j : ℕ) : ℕ :=
  (regularName f r A).symm ((regularName F r A j).map (fun q => ⟨(q.1.1, V q.1.2), q.2⟩) fun k => (k.1, V k.2))

variable (R : RG.Rep G m)

theorem copy_second (hn : 2 * (3 * n + 2) < c.val) (A' : Fit m f r) (B' : Fit m F r) :
    InputCopy (L) (transplant r R f) (transplant r R F) n x (regularDown R.activities r (L).high.cut)
      (forcedDown R.activities r (L).high.cut) := by
  set A := R.activities with hA
  have root : ∀ {J : Support m} {y : Site F}, (0 : Site m) ∈ J → y ∈ J.image (slide y) := fun h0 =>
    mem_image.2 ⟨0, h0, slide_zero _⟩
  constructor
  · intro j h0 h1
    change forcedValue A (forcedName F r A j) ≠ 0 at h0
    have e : forcedName f r A (forcedDown A r (L).high.cut j) = _ := Equiv.apply_symm_apply _ _
    refine ⟨?_, ?_, fun U => ?_⟩
    · change (forcedAt A (forcedName f r A _)).support = (forcedAt A (forcedName F r A j)).support.image _
      rw [e]
      rcases hz : forcedName F r A j with q | k
      · exact (cut_image _ _).symm
      · rw [hz] at h0; exact (h0 rfl).elim
    · change (forcedAt A (forcedName f r A _)).inventory = (forcedAt A (forcedName F r A j)).inventory.image _
      rw [e]
      rcases hz : forcedName F r A j with q | k
      · exact (cut_image _ _).symm
      · rw [hz] at h0; exact (h0 rfl).elim
    · change forcedValue A (forcedName F r A j) _ = forcedValue A (forcedName f r A _) U
      rw [e]
      rcases hz : forcedName F r A j with q | k
      · exact congr_arg (A.K q.1.1) (fold_links _ _)
      · rfl
  · intro i j hi hj h1 h2 h3
    change forcedValue A (forcedName F r A i) ≠ 0 at hi
    change forcedValue A (forcedName F r A j) ≠ 0 at hj
    change ∀ v ∈ (forcedAt A (forcedName F r A i)).support, _ at h1
    change ∀ v ∈ (forcedAt A (forcedName F r A j)).support, _ at h2
    have h4 := (forcedName f r A).symm.injective h3
    refine (forcedName F r A).injective ?_
    generalize forcedName F r A i = z at *
    generalize forcedName F r A j = w at *
    rcases z with ⟨⟨i, y⟩, q⟩ | k
    swap; · exact (hi rfl).elim
    rcases w with ⟨⟨j, y'⟩, q'⟩ | k
    swap; · exact (hj rfl).elim
    have h5 := Sum.inl_injective h4
    have h6 : i = j := congr_arg (fun q : ForcedLabel A f r => q.1.1) h5
    have h7 : (L).high.cut y = (L).high.cut y' := congr_arg (fun q : ForcedLabel A f r => q.1.2) h5
    subst h6
    have h8 : y = y' := fine_inj (hC := hC) (he := he) (h := h) (H := H) (by omega) (h1 y (root q.1.1))
      (h2 y' (root q'.1.1)) h7
    subst h8; rfl
  · intro i h0 h1
    change forcedValue A (forcedName f r A i) ≠ 0 at h0
    change ∀ v ∈ (forcedAt A (forcedName f r A i)).support, _ at h1
    rcases hz : forcedName f r A i with ⟨⟨k, y₀⟩, q⟩ | k
    swap; · rw [hz] at h0; exact (h0 rfl).elim
    rw [hz] at h0 h1
    obtain ⟨y, hy, h2⟩ := fine_up (hC := hC) (he := he) (H := H) x y₀ (h1 y₀ (mem_image.2 ⟨0, q.1.1, slide_zero _⟩))
    subst hy
    refine ⟨(forcedName F r A).symm (.inl ⟨(k, y), q⟩), ?_, ?_, ?_⟩
    · unfold forcedDown; rw [Equiv.apply_symm_apply]
      exact (Equiv.symm_apply_eq _).2 hz.symm
    · change forcedValue A (forcedName F r A _) ≠ 0
      rw [Equiv.apply_symm_apply]
      intro h3; apply h0; funext U
      have := congr_fun h3 ((L).high.links U)
      change A.K k _ = 0 at this
      rw [fold_links] at this; exact this
    · change ∀ v ∈ (forcedAt A (forcedName F r A _)).support, _
      rw [Equiv.apply_symm_apply]
      exact window_up hn A' B' h2 h1
  · intro j h0 h1
    change regularValue A (regularName F r A j) ≠ 0 at h0
    have e : regularName f r A (regularDown A r (L).high.cut j) = _ := Equiv.apply_symm_apply _ _
    refine ⟨?_, fun U => ?_⟩
    · change (regularAt A (regularName f r A _)).support = (regularAt A (regularName F r A j)).support.image _
      rw [e]
      rcases hz : regularName F r A j with q | k
      · exact (cut_image _ _).symm
      · rw [hz] at h0; exact (h0 rfl).elim
    · change regularValue A (regularName F r A j) _ = regularValue A (regularName f r A _) U
      rw [e]
      rcases hz : regularName F r A j with q | k
      · exact congr_arg (A.E q.1.1) (fold_links _ _)
      · rfl
  · intro i j hi hj h1 h2 h3
    change regularValue A (regularName F r A i) ≠ 0 at hi
    change regularValue A (regularName F r A j) ≠ 0 at hj
    change ∀ v ∈ (regularAt A (regularName F r A i)).support, _ at h1
    change ∀ v ∈ (regularAt A (regularName F r A j)).support, _ at h2
    have h4 := (regularName f r A).symm.injective h3
    refine (regularName F r A).injective ?_
    generalize regularName F r A i = z at *
    generalize regularName F r A j = w at *
    rcases z with ⟨⟨i, y⟩, q⟩ | k
    swap; · exact (hi rfl).elim
    rcases w with ⟨⟨j, y'⟩, q'⟩ | k
    swap; · exact (hj rfl).elim
    have h5 := Sum.inl_injective h4
    have h6 : i = j := congr_arg (fun q : RegularLabel A f r => q.1.1) h5
    have h7 : (L).high.cut y = (L).high.cut y' := congr_arg (fun q : RegularLabel A f r => q.1.2) h5
    subst h6
    have h8 : y = y' := fine_inj (hC := hC) (he := he) (h := h) (H := H) (by omega)
      (h1 y (regularAt A (.inl ⟨(i, y), q⟩)).anchor) (h2 y' (regularAt A (.inl ⟨(i, y'), q'⟩)).anchor) h7
    subst h8; rfl
  · intro i h0 h1
    change regularValue A (regularName f r A i) ≠ 0 at h0
    change ∀ v ∈ (regularAt A (regularName f r A i)).support, _ at h1
    rcases hz : regularName f r A i with ⟨⟨k, y₀⟩, q⟩ | k
    swap; · rw [hz] at h0; exact (h0 rfl).elim
    rw [hz] at h0 h1
    obtain ⟨y, hy, h2⟩ := fine_up (hC := hC) (he := he) (H := H) x y₀ (h1 y₀ (regularAt A (.inl ⟨(k, y₀), q⟩)).anchor)
    subst hy
    refine ⟨(regularName F r A).symm (.inl ⟨(k, y), q⟩), ?_, ?_, ?_⟩
    · unfold regularDown; rw [Equiv.apply_symm_apply]
      exact (Equiv.symm_apply_eq _).2 hz.symm
    · change regularValue A (regularName F r A _) ≠ 0
      rw [Equiv.apply_symm_apply]
      intro h3; apply h0; funext U
      have := congr_fun h3 ((L).high.links U)
      change A.E k _ = 0 at this
      rw [fold_links] at this; exact this
    · change ∀ v ∈ (regularAt A (regularName F r A _)).support, _
      rw [Equiv.apply_symm_apply]
      exact window_up hn A' B' h2 h1
/-! ### The transplant to a cover of the own torus -/

lemma turn_one {m : Side} (J : Support m) : turn 1 J = J := by
  unfold turn; conv_rhs => rw [← image_id (s := J)]
  exact image_congr fun v _ => Signed.act_one v

lemma slide_own {m : Side} (y : Site m) (J : Support m) : J.image (slide y) = J.image (affine 1 y) := by
  rw [turn_affine, turn_one]; exact image_congr fun v _ => slide_same y v

def forcedHome {A : Activities G f} (D : ∀ s b, A.Moves s b) (r : ℕ) (V : Site F → Site f) (j : ℕ) : ℕ :=
  (forcedName F r A j).elim (fun q => (D 1 (V q.1.2)).kp q.1.1) fun _ => 0

def regularHome {A : Activities G f} (D : ∀ s b, A.Moves s b) (r : ℕ) (V : Site F → Site f) (j : ℕ) : ℕ :=
  (regularName F r A j).elim (fun q => (D 1 (V q.1.2)).ep q.1.1) fun _ => 0

theorem copy_first (R₀ : RG.Rep G f) (D : ∀ s b, R₀.activities.Moves s b) (hn : 2 * (3 * n + 2) < c.val)
    (hr : P.L.val * (2 * n + 1) ≤ r) (B' : Fit f F r) :
    InputCopy (L) R₀ (transplant r R₀ F) n x (regularHome D r (L).high.cut) (forcedHome D r (L).high.cut) := by
  let A := R₀.activities
  have A' : Fit f f r := ⟨B'.small, B'.wide, le_rfl⟩
  have close : ∀ {u v : Site f}, (decreed h).parent u ∈ neighbors n ((L).low.cut x) →
      (decreed h).parent v ∈ neighbors n ((L).low.cut x) → pdist (v - u) ≤ r := fun hu hv =>
    (fine_near (decreed h) hv hu).trans hr
  constructor
  · intro j h0 h1
    change forcedValue A (forcedName F r A j) ≠ 0 at h0
    rcases hz : forcedName F r A j with q | k
    swap; · rw [hz] at h0; exact (h0 rfl).elim
    have e : forcedHome D r (L).high.cut j = (D 1 ((L).high.cut q.1.2)).kp q.1.1 := by unfold forcedHome; rw [hz]; rfl
    rw [e]
    refine ⟨?_, ?_, fun U => ?_⟩
    · change _ = (forcedAt A (forcedName F r A j)).support.image _
      rw [hz, (D _ _).forced_support, ← slide_own]; exact (cut_image _ _).symm
    · change _ = (forcedAt A (forcedName F r A j)).inventory.image _
      rw [hz, (D _ _).forced_inventory, ← slide_own]; exact (cut_image _ _).symm
    · change forcedValue A (forcedName F r A j) _ = _
      rw [hz, (D _ _).valuesK, ← fold_same]
      exact congr_arg (A.K q.1.1) (fold_links _ _)
  · intro i j hi hj h1 h2 h3
    change forcedValue A (forcedName F r A i) ≠ 0 at hi
    change forcedValue A (forcedName F r A j) ≠ 0 at hj
    change ∀ v ∈ (forcedAt A (forcedName F r A i)).support, _ at h1
    change ∀ v ∈ (forcedAt A (forcedName F r A j)).support, _ at h2
    refine (forcedName F r A).injective ?_
    unfold forcedHome at h3
    generalize forcedName F r A i = z at *
    generalize forcedName F r A j = w at *
    rcases z with ⟨⟨i, y⟩, q⟩ | k
    swap; · exact (hi rfl).elim
    rcases w with ⟨⟨j, y'⟩, q'⟩ | k
    swap; · exact (hj rfl).elim
    have h3 : (D 1 ((L).high.cut y)).kp i = (D 1 ((L).high.cut y')).kp j := h3
    have h4 := congr_arg (fun k => (A.forced k).support) h3
    change (A.forced ((D 1 _).kp i)).support = (A.forced ((D 1 _).kp j)).support at h4
    rw [(D _ _).forced_support, (D _ _).forced_support] at h4
    have h5 := shift_unique (r := r) q q' B'.small 1 h4
    have h6 : y = y' := fine_inj (hC := hC) (he := he) (h := h) (H := H) (by omega)
      (h1 y (mem_image.2 ⟨0, q.1.1, slide_zero _⟩)) (h2 y' (mem_image.2 ⟨0, q'.1.1, slide_zero _⟩)) h5
    subst h6
    obtain rfl := (D _ _).kp.injective h3
    rfl
  · intro i h0 h1
    obtain ⟨o₁, ho₁⟩ := (A.forced i).inventory_ne
    have h2 : Small r (A.forced i).support := ⟨o₁, (A.forced i).inventory_sup ho₁, fun v hv =>
      close (h1 _ ((A.forced i).inventory_sup ho₁)) (h1 v hv)⟩
    set o := home r (A.forced i).support with ho
    obtain ⟨y, hy, h3⟩ := fine_up (hC := hC) (he := he) (H := H) x o (h1 o (home_spec h2).1)
    let k := (D 1 o).kp.symm i
    have e1 : (D 1 o).kp k = i := Equiv.apply_symm_apply _ _
    have e2 : (A.forced k).support = shift (-o) (A.forced i).support := by
      rw [← e1, (D _ _).forced_support, turn_affine, turn_one, shift_shift, add_neg_cancel, shift_zero]
    have q : Centred r (A.forced k).support := by rw [e2]; exact centred_shift h2 B'.small
    have hz : forcedName F r A ((forcedName F r A).symm (.inl ⟨(k, y), q⟩)) = .inl ⟨(k, y), q⟩ :=
      Equiv.apply_symm_apply _ _
    refine ⟨(forcedName F r A).symm (.inl ⟨(k, y), q⟩), ?_, ?_, ?_⟩
    · unfold forcedHome; rw [hz]
      change (D 1 ((L).high.cut y)).kp k = i
      rw [hy]; exact e1
    · change forcedValue A (forcedName F r A _) ≠ 0
      rw [hz]
      intro h4; apply h0; funext U
      have := congr_fun h4 ((L).high.links U)
      change A.K k _ = 0 at this
      rw [fold_links, hy, fold_same, ← (D _ _).valuesK, e1] at this; exact this
    · change ∀ v ∈ (forcedAt A (forcedName F r A _)).support, _
      rw [hz]
      refine window_up (h := h) (hC := hC) (he := he) hn A' B' h3 ?_
      rw [slide_own, hy, ← (D _ _).forced_support, e1]; exact h1
  · intro j h0 h1
    change regularValue A (regularName F r A j) ≠ 0 at h0
    rcases hz : regularName F r A j with q | k
    swap; · rw [hz] at h0; exact (h0 rfl).elim
    have e : regularHome D r (L).high.cut j = (D 1 ((L).high.cut q.1.2)).ep q.1.1 := by unfold regularHome; rw [hz]; rfl
    rw [e]
    refine ⟨?_, fun U => ?_⟩
    · change _ = (regularAt A (regularName F r A j)).support.image _
      rw [hz, (D _ _).reg_support, ← slide_own]; exact (cut_image _ _).symm
    · change regularValue A (regularName F r A j) _ = _
      rw [hz, (D _ _).valuesE, ← fold_same]
      exact congr_arg (A.E q.1.1) (fold_links _ _)
  · intro i j hi hj h1 h2 h3
    change regularValue A (regularName F r A i) ≠ 0 at hi
    change regularValue A (regularName F r A j) ≠ 0 at hj
    change ∀ v ∈ (regularAt A (regularName F r A i)).support, _ at h1
    change ∀ v ∈ (regularAt A (regularName F r A j)).support, _ at h2
    refine (regularName F r A).injective ?_
    unfold regularHome at h3
    generalize regularName F r A i = z at *
    generalize regularName F r A j = w at *
    rcases z with ⟨⟨i, y⟩, q⟩ | k
    swap; · exact (hi rfl).elim
    rcases w with ⟨⟨j, y'⟩, q'⟩ | k
    swap; · exact (hj rfl).elim
    have h3 : (D 1 ((L).high.cut y)).ep i = (D 1 ((L).high.cut y')).ep j := h3
    have h4 := congr_arg (fun k => (A.reg k).site) h3
    change (A.reg ((D 1 _).ep i)).site = (A.reg ((D 1 _).ep j)).site at h4
    rw [(D _ _).reg_site, (D _ _).reg_site] at h4
    have q1 : (A.reg i).site = 0 := q.1
    have q2 : (A.reg j).site = 0 := q'.1
    rw [q1, q2] at h4
    have h5 : (L).high.cut y = (L).high.cut y' := by simpa [affine] using h4
    have h6 : y = y' := fine_inj (hC := hC) (he := he) (h := h) (H := H) (by omega)
      (h1 y (regularAt A (.inl ⟨(i, y), q⟩)).anchor) (h2 y' (regularAt A (.inl ⟨(j, y'), q'⟩)).anchor) h5
    subst h6
    obtain rfl := (D _ _).ep.injective h3
    rfl
  · intro i h0 h1
    set o := (A.reg i).site with ho
    obtain ⟨y, hy, h3⟩ := fine_up (hC := hC) (he := he) (H := H) x o (h1 o (A.reg i).anchor)
    let k := (D 1 o).ep.symm i
    have e1 : (D 1 o).ep k = i := Equiv.apply_symm_apply _ _
    have e2 : (A.reg i).support = (A.reg k).support.image (affine 1 o) := by rw [← (D _ _).reg_support, e1]
    have e3 : (A.reg i).site = affine 1 o (A.reg k).site := by rw [← (D _ _).reg_site, e1]
    have q : (A.reg k).site = 0 ∧ ∀ v ∈ (A.reg k).support, pdist v ≤ r := by
      constructor
      · have : o = (A.reg k).site + o := by
          have e4 := e3; unfold affine at e4; rwa [Signed.act_one] at e4
        exact right_eq_add.1 this
      · intro v hv
        have := close (h1 o (A.reg i).anchor) (h1 (affine 1 o v) (by rw [e2]; exact mem_image_of_mem _ hv))
        simpa [affine] using this
    have hz : regularName F r A ((regularName F r A).symm (.inl ⟨(k, y), q⟩)) = .inl ⟨(k, y), q⟩ :=
      Equiv.apply_symm_apply _ _
    refine ⟨(regularName F r A).symm (.inl ⟨(k, y), q⟩), ?_, ?_, ?_⟩
    · unfold regularHome; rw [hz]
      change (D 1 ((L).high.cut y)).ep k = i
      rw [hy]; exact e1
    · change regularValue A (regularName F r A _) ≠ 0
      rw [hz]
      intro h4; apply h0; funext U
      have := congr_fun h4 ((L).high.links U)
      change A.E k _ = 0 at this
      rw [fold_links, hy, fold_same, ← (D _ _).valuesE, e1] at this; exact this
    · change ∀ v ∈ (regularAt A (regularName F r A _)).support, _
      rw [hz]
      refine window_up (h := h) (hC := hC) (he := he) hn A' B' h3 ?_
      rw [slide_own, hy, ← (D _ _).reg_support, e1]; exact h1
end copies

end YangMills.Locality.Source
#print axioms YangMills.Locality.Source.copy_second
#print axioms YangMills.Locality.Source.copy_first
