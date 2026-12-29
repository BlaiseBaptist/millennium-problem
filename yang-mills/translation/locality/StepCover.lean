import StepLift
import YM.Progress.DIRECTED_RECIPE.Pellets
import YM.Further.PHYSICAL_PERIOD_LIMIT_F933.Macrame

/-! # The pairing of the published labels, when one period divides the other

The published numbering of labels (`layout`) contains every address with infinitely many slots. If `n` divides
`N`, a small label of the large torus is paired with its image below, in the same slot. This gives the
`Match` and the counting conditions of `StepLift.lean` for the published labels, so the transplant of a state is
defined without hypotheses, and it keeps the distance of the parts with small labels (`exists_lift`). -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Step
open YM YM.Lattice YM.RG YM.Wilson YM.FullVolume.Urns YM.AnalyticBridge.VerifiedReset
open YM.AnalyticBridge.VerifiedReset.Collection YM.Progress.DirectedRecipe YM.Ovens
open YM.Further.PhysicalPeriodLimitF933.Macrame
open scoped Classical

variable {n N : Side} {G : Gauge} {p : BudgetPoint}

/-! ## The covering map -/

theorem mv_split (hd : n.val ∣ N.val) (x z : Site N) : mv x (splitter hd x) z = splitter hd z := by
  unfold mv; rw [← branch hd, wrap_lift, map_sub]; abel

theorem split_mv (hd : n.val ∣ N.val) (x : Site N) (y : Site n) :
    splitter hd (mv (splitter hd x) x y) = y := by
  unfold mv; rw [map_add, branch hd, wrap_lift]; abel

/-- The covering map is one to one on a small set. -/
theorem split_inj (hd : n.val ∣ N.val) {x z w : Site N} {r : ℕ} (hr : 2 * r < n.val)
    (hz : separation z x ≤ r) (hw : separation w x ≤ r) (e : splitter hd z = splitter hd w) : z = w := by
  rw [← mv_mv (splitter hd x) (fits_of_near hz hr), ← mv_mv (splitter hd x) (fits_of_near hw hr),
    mv_split, mv_split, e]

theorem lift_split (hd : n.val ∣ N.val) {x z : Site N} {r : ℕ} (hr : 2 * r < n.val)
    (hz : separation z x ≤ r) : mv (splitter hd x) x (splitter hd z) = z := by
  rw [← mv_split hd x z]; exact mv_mv _ (fits_of_near hz hr)

theorem up_down (hd : n.val ∣ N.val) {x : Site N} {r : ℕ} {X : Support N} (hr : 2 * r < n.val)
    (hX : ∀ z ∈ X, separation z x ≤ r) : (X.image (splitter hd)).image (mv (splitter hd x) x) = X := by
  rw [Finset.image_image]
  exact (Finset.image_congr fun z hz => lift_split hd hr (hX z hz)).trans Finset.image_id

theorem down_up (hd : n.val ∣ N.val) (x : Site N) (X : Support n) :
    (X.image (mv (splitter hd x) x)).image (splitter hd) = X := by
  rw [Finset.image_image]
  exact (Finset.image_congr fun z _ => split_mv hd x z).trans Finset.image_id

/-- Sizes below a small set. -/
theorem cover_down (hd : n.val ∣ N.val) (h : n.val ≤ N.val) {s : ℕ} (hr : Room p s n) {x : Site N}
    {X : Support N} (hx : x ∈ X) (hs : coverNumber p.B X ≤ s) :
    coverNumber p.B (X.image (splitter hd)) = coverNumber p.B X := by
  have := cover_mv (splitter hd x) hx hs (by unfold Room at hr; omega) (by unfold Room at hr; omega)
  rwa [show mv x (splitter hd x) = splitter hd from funext (mv_split hd x)] at this

/-! ## From a covering to the counting conditions -/

/-- A pairing along the covering map. -/
structure Covering {s : ℕ} {L : Listing G n} {L' : Listing G N} (hd : n.val ∣ N.val) (M : Match p s L L') :
    Prop where
  e_site : ∀ {i j}, M.e i = some j → (L.reg j).site = splitter hd (L'.reg i).site
  e_inj : ∀ {i i' j}, M.e i = some j → M.e i' = some j → (L'.reg i).site = (L'.reg i').site → i = i'
  e_all : ∀ j, coverNumber p.B (L.reg j).support < s → ∀ x, splitter hd x = (L.reg j).site →
    ∃ i, M.e i = some j ∧ (L'.reg i).site = x
  k_site : ∀ {i j}, M.k i = some j → M.o i = splitter hd (M.x i)
  k_inj : ∀ {i i' j x}, M.k i = some j → M.k i' = some j → x ∈ (L'.hard i).support →
    x ∈ (L'.hard i').support → i = i'
  k_all : ∀ j, coverNumber p.B (L.hard j).support < s → ∀ x, splitter hd x ∈ (L.hard j).support →
    ∃ i, M.k i = some j ∧ x ∈ (L'.hard i).support

theorem Covering.counts {s : ℕ} {L : Listing G n} {L' : Listing G N} {hd : n.val ∣ N.val}
    {M : Match p s L L'} (C : Covering hd M) (v : MatrixP G n) : Counts M v where
  e_down x := by
    refine ⟨splitter hd x, fun i => (M.e i).getD 0, fun i j i' j' h1 h2 h3 h4 e => ?_, fun i j h1 h2 => ?_⟩
    · simp only [h1, h3, Option.getD_some] at e
      exact C.e_inj h1 (e ▸ h3) (h2.trans h4.symm)
    · simp only [h1, Option.getD_some]
      exact ⟨by rw [C.e_site h1, h2], rfl, fun _ h => h⟩
  e_up y := by
    obtain ⟨x, hx⟩ := seeds hd y
    choose φ h1 h2 using fun j (h : coverNumber p.B (L.reg j).support < s ∧ (L.reg j).site = y) =>
      C.e_all j h.1 x (hx.trans h.2.symm)
    refine ⟨x, fun j => if h : _ then φ j h else 0, fun j j' a b a' b' e => ?_, fun j a b => ?_⟩
    · dsimp only at e
      rw [dif_pos ⟨a, b⟩, dif_pos ⟨a', b'⟩] at e
      have e1 := h1 j ⟨a, b⟩
      rw [e, h1 j' ⟨a', b'⟩] at e1
      exact (Option.some_injective _ e1).symm
    · dsimp only
      rw [dif_pos ⟨a, b⟩]
      exact ⟨j, h1 j ⟨a, b⟩, h2 j ⟨a, b⟩, rfl, fun _ h => h⟩
  k_down x := by
    refine ⟨splitter hd x, fun i => (M.k i).getD 0, fun i j i' j' h1 h2 h3 h4 e => ?_, fun i j h1 h2 => ?_⟩
    · simp only [h1, h3, Option.getD_some] at e
      exact C.k_inj h1 (e ▸ h3) h2 h4
    · simp only [h1, Option.getD_some]
      refine ⟨?_, rfl, fun _ h => h⟩
      rw [M.k_support h1] at h2
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h2
      rwa [C.k_site h1, split_mv]
  k_up y := by
    obtain ⟨x, hx⟩ := seeds hd y
    choose φ h1 h2 using fun j (h : coverNumber p.B (L.hard j).support < s ∧ y ∈ (L.hard j).support) =>
      C.k_all j h.1 x (hx.symm ▸ h.2)
    refine ⟨x, fun j => if h : _ then φ j h else 0, fun j j' a b a' b' e => ?_, fun j a b => ?_⟩
    · dsimp only at e
      rw [dif_pos ⟨a, b⟩, dif_pos ⟨a', b'⟩] at e
      have e1 := h1 j ⟨a, b⟩
      rw [e, h1 j' ⟨a', b'⟩] at e1
      exact (Option.some_injective _ e1).symm
    · dsimp only
      rw [dif_pos ⟨a, b⟩]
      exact ⟨j, h1 j ⟨a, b⟩, h2 j ⟨a, b⟩, rfl, fun _ h => h⟩

/-! ## The published labels -/

section Labels
variable (hd : n.val ∣ N.val)

/-- An address below or above, along a map of the sites. -/
def footMap {n N : Side} (f : Site n → Site N) (A : Foot n) : Foot N :=
  ⟨A.support.image f, A.inventory.image f, A.ne.image _, Finset.image_mono _ A.sub⟩
def zoneMap {n N : Side} (f : Site n → Site N) (A : Zone n) : Zone N := ⟨A.val.image f, A.property.image _⟩

/-- A label of the pieces, along a map of the sites, in the same slot. -/
def labMap {n N : Side} (f : Site n → Site N) : Ovens.Label → Ovens.Label
  | .inl i => .inl ((hardKeys N).symm (footMap f (hardKeys n i).1, (hardKeys n i).2))
  | .inr i => .inr ((softKeys N).symm (zoneMap f (softKeys n i).1, (softKeys n i).2))

theorem patch_map {n N : Side} (f : Site n → Site N) (l : Ovens.Label) :
    (drawer G N).patch (labMap f l) = ((drawer G n).patch l).image f := by
  cases l <;> simp [labMap, Pipes.patch, drawer, bareFoot, footMap, zoneMap]

/-- Two maps of the sites that are inverse on the patch are inverse on the label. -/
theorem lab_back {n N : Side} (f : Site n → Site N) (g : Site N → Site n) (l : Ovens.Label)
    (h : ∀ y ∈ (drawer G n).patch l, g (f y) = y) : labMap g (labMap f l) = l := by
  have key (X : Support n) (hX : ∀ y ∈ X, g (f y) = y) : (X.image f).image g = X := by
    rw [Finset.image_image]; exact (Finset.image_congr fun y hy => hX y hy).trans Finset.image_id
  cases l with
  | inl i =>
    have h1 : footMap g (footMap f (hardKeys n i).1) = (hardKeys n i).1 :=
      foot_ext (key _ h) (key _ fun y hy => h y ((hardKeys n i).1.sub hy))
    simp only [labMap, Equiv.apply_symm_apply, h1, Prod.mk.eta, Equiv.symm_apply_apply]
  | inr i =>
    have h1 : zoneMap g (zoneMap f (softKeys n i).1) = (softKeys n i).1 := Subtype.ext (key _ h)
    simp only [labMap, Equiv.apply_symm_apply, h1, Prod.mk.eta, Equiv.symm_apply_apply]

theorem lefts_map {n N : Side} (f : Site n → Site N) (P : Finset Ovens.Label) (j : ℕ) :
    j ∈ lefts (P.image (labMap f)) ↔ ∃ i ∈ lefts P, labMap f (.inl i) = .inl j := by
  simp only [lefts, Finset.mem_toLeft, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, e⟩
    cases l with
    | inl i => exact ⟨i, hl, e⟩
    | inr i => cases e
  · rintro ⟨i, hi, e⟩; exact ⟨_, hi, e⟩

theorem skin_map {n N : Side} (f : Site n → Site N) (P : Finset Ovens.Label) :
    (drawer G N).skin (P.image (labMap f)) = ((drawer G n).skin P).image f := by
  unfold Pipes.skin
  rw [Finset.image_biUnion, Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun l _ => patch_map f l

theorem plot_map {n N : Side} (f : Site n → Site N) (P : Finset Ovens.Label) :
    (drawer G N).plot (P.image (labMap f)) = ((drawer G n).plot P).image f := by
  ext z
  simp only [Pipes.plot, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, hz⟩
    obtain ⟨i, hi, e⟩ := (lefts_map f P j).1 hj
    obtain rfl := Sum.inl_injective e
    simp only [drawer, bareFoot, footMap, Equiv.apply_symm_apply, Finset.mem_image] at hz
    obtain ⟨y, hy, e⟩ := hz
    exact ⟨y, ⟨i, hi, hy⟩, e⟩
  · rintro ⟨y, ⟨i, hi, hy⟩, rfl⟩
    refine ⟨_, (lefts_map f P _).2 ⟨i, hi, rfl⟩, ?_⟩
    simp only [drawer, bareFoot, footMap, Equiv.apply_symm_apply]
    exact Finset.mem_image_of_mem f hy

/-- A connected family of pieces stays one along a map that is one to one on it. -/
theorem contains_map {n N : Side} (f : Site n → Site N) {P : Finset Ovens.Label}
    (h : (drawer G n).contains P)
    (hf : ∀ y ∈ (drawer G n).skin P, ∀ z ∈ (drawer G n).skin P, f y = f z → y = z) :
    (drawer G N).contains (P.image (labMap f)) := by
  obtain ⟨⟨i, hi⟩, ⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨_, (lefts_map f P _).2 ⟨i, hi, rfl⟩⟩, ⟨h1.image _, fun a ha b hb => ?_⟩, fun a ha b hb hab => ?_⟩
  · obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
    refine (h2 a ha' b hb').lift (labMap f) fun u v ⟨hu, hv, z, hz, hz'⟩ => ?_
    refine ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hv, f z, ?_, ?_⟩
    · rw [patch_map]; exact Finset.mem_image_of_mem f hz
    · rw [patch_map]; exact Finset.mem_image_of_mem f hz'
  · obtain ⟨a, ha', e⟩ := (lefts_map f P a).1 ha
    obtain rfl := Sum.inl_injective e
    obtain ⟨b, hb', e⟩ := (lefts_map f P b).1 hb
    obtain rfl := Sum.inl_injective e
    have hab' : a ≠ b := fun e => hab (by rw [e])
    have h4 := h3 ha' hb' hab'
    have sub {c} (hc : c ∈ lefts P) : ((drawer G n).kernel c).support ⊆ (drawer G n).skin P :=
      Finset.subset_biUnion_of_mem (drawer G n).patch (Finset.mem_toLeft.1 hc)
    simp only [drawer, bareFoot, footMap, Equiv.apply_symm_apply]
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨y', hy', e⟩ := Finset.mem_image.1 hz'
    obtain rfl := hf y' (sub hb' hy') y (sub ha' hy) e
    exact Finset.disjoint_left.1 h4 hy hy'


/-- A family of pieces, moved forth and back. -/
theorem family_back {n N : Side} (f : Site n → Site N) (g : Site N → Site n) (P : Finset Ovens.Label)
    (h : ∀ y ∈ (drawer G n).skin P, g (f y) = y) : (P.image (labMap f)).image (labMap g) = P := by
  rw [Finset.image_image]
  refine (Finset.image_congr fun l hl => ?_).trans Finset.image_id
  exact lab_back (G := G) f g l fun y hy => h y (Finset.subset_biUnion_of_mem (drawer G n).patch hl hy)

def regMove {n N : Side} (f : Site n → Site N) (A : RegularAddress n) : RegularAddress N :=
  ⟨f A.site, A.support.image f, Finset.mem_image_of_mem f A.anchor⟩

variable (G p) (s : ℕ)

/-- The skin of the large-field label `i`, which is its support. -/
abbrev skinOf (G : Gauge) (n : Side) (i : ℕ) : Support n := (drawer G n).skin (folio G n i).val

theorem skin_ne (n : Side) (i : ℕ) : (skinOf G n i).Nonempty := by
  obtain ⟨z, hz⟩ := (drawer G n).plot_ne (folio G n i)
  exact ⟨z, (drawer G n).plot_sub _ hz⟩

/-- A site in the large-field label `i`. -/
def rootOf (n : Side) (i : ℕ) : Site n := (skin_ne G n i).choose
theorem root_mem (n : Side) (i : ℕ) : rootOf G n i ∈ skinOf G n i := (skin_ne G n i).choose_spec

variable {p s} (h : n.val ≤ N.val) (hr : Room p s n)
include h hr

omit h hr in
theorem skin_near {i : ℕ} (hi : coverNumber p.B (skinOf G N i) < s) {x : Site N} (hx : x ∈ skinOf G N i) :
    ∀ z ∈ skinOf G N i, separation z x ≤ reach p.B s := near_of_cover hx hi.le

/-- The image below of a small large-field label. -/
def pelletDown (i : ℕ) (hi : coverNumber p.B (skinOf G N i) < s) : (drawer G n).Pellet :=
  ⟨(folio G N i).val.image (labMap (splitter hd)), contains_map _ (folio G N i).property fun y hy z hz e =>
    split_inj hd (r := reach p.B s) (by unfold Room at hr; omega) (skin_near G hi (root_mem G N i) y hy)
      (skin_near G hi (root_mem G N i) z hz) e⟩

/-- The pairing of regular labels. -/
def downE (p : BudgetPoint) (s i : ℕ) : Option ℕ :=
  if coverNumber p.B (regularKeys N i).1.support < s then
    some ((regularKeys n).symm (regMove (splitter hd) (regularKeys N i).1, (regularKeys N i).2)) else none

/-- The pairing of large-field labels. -/
def downK (i : ℕ) : Option ℕ :=
  if hi : coverNumber p.B (skinOf G N i) < s then some ((folio G n).symm (pelletDown G hd hr i hi)) else none

omit h hr in
theorem downE_spec {i j : ℕ} (hi : downE hd p s i = some j) :
    coverNumber p.B (regularKeys N i).1.support < s ∧
      regularKeys n j = (regMove (splitter hd) (regularKeys N i).1, (regularKeys N i).2) := by
  unfold downE at hi
  split at hi
  next hs => obtain rfl := Option.some_injective _ hi; exact ⟨hs, Equiv.apply_symm_apply _ _⟩
  next => cases hi

omit h in
theorem downK_spec {i j : ℕ} (hi : downK G hd hr i = some j) :
    ∃ hs : coverNumber p.B (skinOf G N i) < s, folio G n j = pelletDown G hd hr i hs := by
  unfold downK at hi
  split at hi
  next hs => obtain rfl := Option.some_injective _ hi; exact ⟨hs, Equiv.apply_symm_apply _ _⟩
  next => cases hi

omit h in
theorem downK_val {i j : ℕ} (hi : downK G hd hr i = some j) :
    (folio G n j).val = (folio G N i).val.image (labMap (splitter hd)) := by
  obtain ⟨hs, e⟩ := downK_spec G hd hr hi; rw [e]; rfl

omit h in
theorem downK_skin {i j : ℕ} (hi : downK G hd hr i = some j) :
    skinOf G n j = (skinOf G N i).image (splitter hd) := by
  unfold skinOf; rw [downK_val G hd hr hi, skin_map]

omit h hr in
/-- The flags of one piece, below and above. -/
theorem piece_flags (hn : 2 * (reach p.B s + 9) < n.val) (hN : 2 * (reach p.B s + 9) < N.val) {x : Site N}
    (A : Foot N) (near : ∀ z ∈ A.support, separation z x ≤ reach p.B s) (U : Config G N) :
    A.support ∩ flags p.threshold U = A.inventory ↔
      A.support.image (splitter hd) ∩ flags p.threshold (look (splitter hd x) x U) =
        A.inventory.image (splitter hd) := by
  have flag (z) (hz : z ∈ A.support) : splitter hd z ∈ flags p.threshold (look (splitter hd x) x U) ↔
      z ∈ flags p.threshold U := by
    have h1 : separation (splitter hd z) (splitter hd x) ≤ reach p.B s := by
      have := sep_mv (splitter hd x) (fits_of_near (N := n) (near z hz) (by omega))
      rw [mv_split] at this
      rw [this]; exact near z hz
    rw [flag_iff (same_look _ _ _ U) hn hN h1, lift_split hd (by omega) (near z hz)]
  constructor
  · intro e
    ext z
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hf⟩
      exact ⟨w, e ▸ Finset.mem_inter.2 ⟨hw, (flag w hw).1 hf⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' := hw
      rw [← e, Finset.mem_inter] at hw'
      exact ⟨⟨w, hw'.1, rfl⟩, (flag w hw'.1).2 hw'.2⟩
  · intro e
    ext z
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨hz, hf⟩
      have h1 : splitter hd z ∈ A.inventory.image (splitter hd) := by
        rw [← e]; exact Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ hz, (flag z hz).2 hf⟩
      obtain ⟨w, hw, e'⟩ := Finset.mem_image.1 h1
      rwa [← split_inj hd (r := reach p.B s) (by omega) (near w (A.sub hw)) (near z hz) e']
    · intro hz
      have h1 : splitter hd z ∈ A.inventory.image (splitter hd) := Finset.mem_image_of_mem _ hz
      rw [← e, Finset.mem_inter] at h1
      exact ⟨A.sub hz, (flag z (A.sub hz)).1 h1.2⟩

theorem downK_test {i j : ℕ} (hi : downK G hd hr i = some j) (U : Config G N) :
    ((layout G N p).hard i).extraTest U ↔
      ((layout G n p).hard j).extraTest (look (splitter hd (rootOf G N i)) (rootOf G N i) U) := by
  obtain ⟨hs, -⟩ := downK_spec G hd hr hi
  have hN : 2 * (reach p.B s + 9) < N.val := by unfold Room at hr; omega
  have hn : 2 * (reach p.B s + 9) < n.val := by unfold Room at hr; omega
  have key : ∀ l ∈ lefts (folio G N i).val, ((drawer G N).kernel l).eligible p.threshold U ↔
      ((drawer G n).kernel ((hardKeys n).symm (footMap (splitter hd) (hardKeys N l).1,
        (hardKeys N l).2))).eligible p.threshold (look (splitter hd (rootOf G N i)) (rootOf G N i) U) := by
    intro l hl
    have hsub : (hardKeys N l).1.support ⊆ skinOf G N i :=
      Finset.subset_biUnion_of_mem (drawer G N).patch (Finset.mem_toLeft.1 hl)
    have := piece_flags (G := G) (p := p) (s := s) hd hn hN (hardKeys N l).1
      (fun z hz => skin_near G hs (root_mem G N i) z (hsub hz)) U
    unfold ForcedAddress.eligible
    simp only [drawer, bareFoot, Equiv.apply_symm_apply, footMap, and_true]
    exact this
  change (∀ l ∈ lefts (folio G N i).val, ((drawer G N).kernel l).eligible p.threshold U) ↔
    ∀ l ∈ lefts (folio G n j).val, ((drawer G n).kernel l).eligible p.threshold _
  rw [downK_val G hd hr hi]
  constructor
  · intro H l hl
    obtain ⟨i', hi', e⟩ := (lefts_map _ _ l).1 hl
    obtain rfl := Sum.inl_injective e
    exact (key i' hi').1 (H i' hi')
  · intro H l hl
    exact (key l hl).2 (H _ ((lefts_map _ _ _).2 ⟨l, hl, rfl⟩))

/-- **The pairing of the published labels along the covering map.** -/
def coverMatch : Match p s (layout G n p) (layout G N p) where
  e := downE hd p s
  k := downK G hd hr
  o i := splitter hd (rootOf G N i)
  x i := rootOf G N i
  e_small {i j} hi := by
    obtain ⟨hs, e⟩ := downE_spec hd hi
    change coverNumber p.B (regularKeys n j).1.support < s
    rw [e]
    exact (cover_down hd h hr (regularKeys N i).1.anchor hs.le).trans_lt hs
  e_support {i j} hi := by
    obtain ⟨hs, e⟩ := downE_spec hd hi
    change (regularKeys N i).1.support =
      (regularKeys n j).1.support.image (mv (regularKeys n j).1.site (regularKeys N i).1.site)
    rw [e]
    exact (up_down hd (r := reach p.B s) (by unfold Room at hr; omega)
      (near_of_cover (regularKeys N i).1.anchor hs.le)).symm
  k_small {i j} hi := by
    obtain ⟨hs, -⟩ := downK_spec G hd hr hi
    change coverNumber p.B (skinOf G n j) < s
    rw [downK_skin G hd hr hi]
    exact (cover_down hd h hr (root_mem G N i) hs.le).trans_lt hs
  k_root {i j} hi := by
    change _ ∈ skinOf G n j
    rw [downK_skin G hd hr hi]
    exact Finset.mem_image_of_mem _ (root_mem G N i)
  k_support {i j} hi := by
    obtain ⟨hs, -⟩ := downK_spec G hd hr hi
    change skinOf G N i = (skinOf G n j).image _
    rw [downK_skin G hd hr hi]
    exact (up_down hd (r := reach p.B s) (by unfold Room at hr; omega)
      (skin_near G hs (root_mem G N i))).symm
  k_inventory {i j} hi := by
    obtain ⟨hs, -⟩ := downK_spec G hd hr hi
    change (drawer G N).plot (folio G N i).val = ((drawer G n).plot (folio G n j).val).image _
    rw [downK_val G hd hr hi, plot_map]
    exact (up_down hd (r := reach p.B s) (by unfold Room at hr; omega) fun z hz =>
      skin_near G hs (root_mem G N i) z ((drawer G N).plot_sub (folio G N i) hz)).symm
  k_test hi U := downK_test G hd h hr hi U

/-- **The published labels satisfy the counting conditions.** -/
theorem coverMatch_covering : Covering hd (coverMatch G hd h hr) where
  e_site {i j} hi := by
    change (regularKeys n j).1.site = _
    rw [(downE_spec hd hi).2]; rfl
  e_inj {i i' j} hi hi' e := by
    obtain ⟨h1, h2⟩ := downE_spec hd hi
    obtain ⟨h1', h2'⟩ := downE_spec hd hi'
    rw [h2] at h2'
    have hR : 2 * reach p.B s < n.val := by unfold Room at hr; omega
    have e1 : (regularKeys N i).1.support.image (splitter hd) = (regularKeys N i').1.support.image (splitter hd) :=
      congrArg (fun A => A.1.support) h2'
    have e2 := congrArg (fun A => A.2) h2'
    have e3 := up_down hd hR (near_of_cover (regularKeys N i).1.anchor h1.le)
    have e4 := up_down hd hR (near_of_cover (regularKeys N i').1.anchor h1'.le)
    change (regularKeys N i).1.site = (regularKeys N i').1.site at e
    rw [e1, e, e4] at e3
    exact (regularKeys N).injective (Prod.ext (reg_ext e e3.symm) e2)
  e_all j hj x hx := by
    change coverNumber p.B (regularKeys n j).1.support < s at hj
    change splitter hd x = (regularKeys n j).1.site at hx
    let A : RegularAddress N := ⟨x, (regularKeys n j).1.support.image (mv (splitter hd x) x), by
      have := Finset.mem_image_of_mem (mv (splitter hd x) x) (regularKeys n j).1.anchor
      rwa [← hx, mv_self] at this⟩
    have hA : coverNumber p.B A.support < s := by
      refine (cover_mv_le x (s := s) ?_ hj.le ?_ ?_).trans_lt hj
      · rw [hx]; exact (regularKeys n j).1.anchor
      · unfold Room at hr; omega
      · unfold Room at hr; omega
    refine ⟨(regularKeys N).symm (A, (regularKeys n j).2), ?_, ?_⟩
    · change downE hd p s _ = _
      unfold downE
      rw [Equiv.apply_symm_apply, if_pos hA]
      have e2 : regMove (splitter hd) A = (regularKeys n j).1 := reg_ext hx (down_up hd x _)
      dsimp only
      rw [e2, Prod.mk.eta, Equiv.symm_apply_apply]
    · change ((regularKeys N) _).1.site = x; rw [Equiv.apply_symm_apply]
  k_site _ := rfl
  k_inj {i i' j x} hi hi' hx hx' := by
    obtain ⟨h1, h2⟩ := downK_spec G hd hr hi
    obtain ⟨h1', h2'⟩ := downK_spec G hd hr hi'
    have hR : 2 * reach p.B s < n.val := by unfold Room at hr; omega
    have back {i : ℕ} (hs : coverNumber p.B (skinOf G N i) < s) (hx : x ∈ skinOf G N i) :
        ((pelletDown G hd hr i hs).val).image (labMap (mv (splitter hd x) x)) = (folio G N i).val :=
      family_back (G := G) _ _ _ fun y hy => lift_split hd hR (skin_near G hs hx y hy)
    have e : (folio G N i).val = (folio G N i').val := by
      rw [← back h1 hx, ← back h1' hx', ← h2, ← h2']
    exact (folio G N).injective (Subtype.ext e)
  k_all j hj x hx := by
    change coverNumber p.B (skinOf G n j) < s at hj
    change splitter hd x ∈ skinOf G n j at hx
    let f := mv (splitter hd x) x
    have hf (y) : splitter hd (f y) = y := split_mv hd x y
    let P : (drawer G N).Pellet := ⟨(folio G n j).val.image (labMap f),
      contains_map (G := G) f (folio G n j).property fun y _ z _ e => by rw [← hf y, e, hf]⟩
    have hskin : (drawer G N).skin P.val = (skinOf G n j).image f := skin_map (G := G) f _
    have hP : coverNumber p.B (skinOf G N ((folio G N).symm P)) < s := by
      unfold skinOf
      rw [Equiv.apply_symm_apply, hskin]
      exact (cover_mv_le x (s := s) hx hj.le (by unfold Room at hr; omega)
        (by unfold Room at hr; omega)).trans_lt hj
    refine ⟨(folio G N).symm P, ?_, ?_⟩
    · change downK G hd hr _ = _
      unfold downK
      rw [dif_pos hP]
      congr 1
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      unfold pelletDown
      dsimp only
      rw [Equiv.apply_symm_apply]
      exact family_back (G := G) _ _ _ fun y _ => hf y
    · change x ∈ skinOf G N _
      unfold skinOf
      rw [Equiv.apply_symm_apply, hskin]
      have := Finset.mem_image_of_mem f hx
      rwa [show f (splitter hd x) = x from mv_self _ x] at this

end Labels

/-! ## The transplant of the published states -/

section State
variable {b k : ℝ} {b0 : 0 < b} {k0 : 0 < k} {s : ℕ} (hd : n.val ∣ N.val) (h : n.val ≤ N.val) (hr : Room p s n)

/-- **The transplant of a state to a period that is a multiple of the given one.** -/
def raise (f : Show (priceAt G n p b0 k0)) : Show (priceAt G N p b0 k0) :=
  liftS (coverMatch G hd h hr) hr h f ((coverMatch_covering G hd h hr).counts _)

/-- It keeps the distance of the parts with small labels. -/
theorem dist_raise (f g : Show (priceAt G n p b0 k0)) :
    dist (raise hd h hr f) (raise hd h hr g) = dist (cutS s f) (cutS s g) :=
  dist_lift _ hr h f g _ _ ((coverMatch_covering G hd h hr).counts _)

theorem norm_raise (f : Show (priceAt G n p b0 k0)) : ‖raise hd h hr f‖ = ‖cutS s f‖ := norm_lift _ hr h f _

theorem cut_raise (r : ℕ) (f : Show (priceAt G n p b0 k0)) :
    cutS r (raise hd h hr f) = raise hd h hr (cutS r f) := cut_lift _ hr h r f _ _

theorem cut_raise_big {r : ℕ} (hsr : s ≤ r) (f : Show (priceAt G n p b0 k0)) :
    cutS r (raise hd h hr f) = raise hd h hr f := cut_lift_big _ hr h hsr f _

end State

end YangMills.Locality.Step

#print axioms YangMills.Locality.Step.dist_raise
#print axioms YangMills.Locality.Step.cut_raise
