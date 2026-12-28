import CostValid
import YM.Push.LOCAL_SPLITTING.Orientation

/-! # Symmetries and norms of the transplanted input, and `transplant_lawful` -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM YM.Lattice YM.RG YM.Wilson Finset Function YM.AnalyticBridge
open scoped Classical

variable {G : Gauge} {m N : Side} {r : ℕ} {A : Activities G m} {p : BudgetPoint}

/-! ## Symmetries -/

lemma affine_bij {n : Side} (s : Signed) (b : Site n) : Bijective (affine s b) :=
  ⟨fun _ _ h => s.act_injective (add_right_cancel h), fun y => ⟨s⁻¹.act (y - b), by unfold affine; simp⟩⟩

def affineEquiv {n : Side} (s : Signed) (b : Site n) : Equiv.Perm (Site n) := Equiv.ofBijective _ (affine_bij s b)

lemma slide_injY (v : Site m) : Injective fun y : Site N => slide y v := fun _ _ h => add_right_cancel h

/-- The empty labels move with their site. -/
def spare (s : Signed) (b : Site N) : Equiv.Perm (ℕ × Site N) := Equiv.prodCongr (Equiv.refl _) (affineEquiv s b)

/-- The image of a support in the window, turned. -/
lemma image_turn (F : Fit m N r) {P : Support m} (hP : ∀ v ∈ P, pdist v ≤ r) (s : Signed) (b y : Site N) {t : Site m}
    (ht : pdist t ≤ r) : (P.image (affine s t)).image (slide (slide (affine s b y) (-t))) =
      (P.image (slide y)).image (affine s b) := by
  rw [image_image, image_image]
  exact image_congr fun v hv => turn_point F y s b ht (hP v hv)

/-- Symmetries of the regular labels. -/
def regularTurn (D : ∀ s b, A.Moves s b) (s : Signed) (b : Site N) : Equiv.Perm (RegularLabel A N r) :=
  (Equiv.prodCongr (D s 0).ep (affineEquiv s b)).subtypeEquiv fun q => by
    change _ ↔ (A.reg ((D s 0).ep q.1)).site = 0 ∧ ∀ v ∈ (A.reg ((D s 0).ep q.1)).support, pdist v ≤ r
    rw [(D s 0).reg_site, (D s 0).reg_support]
    refine and_congr ?_ ?_
    · unfold affine; rw [add_zero]
      exact ⟨fun h => by rw [h, s.act_zero], fun h => s.act_injective (by rw [h, s.act_zero])⟩
    · simp [affine]

/-- The shift that brings the turned support back to `0`. -/
def back (r : ℕ) (s : Signed) (P : Support m) : Site m := -home r (turn s P)

lemma Centred.small {P : Support m} (h : Centred r P) : Small r P :=
  ⟨0, h.1.1, fun v hv => by rw [sub_zero]; exact h.2 v hv⟩

lemma centred_shift {Q : Support m} (h : Small r Q) (hr : 10 * r < m.val) : Centred r (shift (-home r Q) Q) := by
  obtain ⟨h1, h2⟩ := home_spec h
  refine ⟨⟨mem_image.2 ⟨_, h1, add_neg_cancel _⟩, by rw [home_shift h hr, add_neg_cancel]⟩, fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
  simpa [sub_eq_add_neg] using h2 u hu

lemma back_near {P : Support m} (h : Centred r P) (s : Signed) : pdist (back r s P) ≤ r := by
  obtain ⟨u, hu, h1⟩ := mem_image.1 (home_spec (h.small.turn s)).1
  unfold back
  rw [pdist_neg, ← h1, pdist_invariant]; exact h.2 u hu

/-- Two centred supports with the same turned and shifted image had the same shift. -/
lemma shift_unique {P P' : Support m} (h : Centred r P) (h' : Centred r P') (hr : 10 * r < m.val) (s : Signed)
    {t t' : Site m} (h0 : P.image (affine s t) = P'.image (affine s t')) : t = t' := by
  rw [turn_affine, turn_affine] at h0
  have h1 : turn s P' = shift (t - t') (turn s P) := by
    have := congr_arg (shift (-t')) h0
    rw [shift_shift, shift_shift, add_neg_cancel, shift_zero] at this
    rw [← this, sub_eq_add_neg]
  have h2 := congr_arg (turn s⁻¹) h1
  rw [turn_inv, turn_shift, turn_inv] at h2
  have h3 := h'.1.2
  rw [h2, home_shift h.small hr, h.1.2, zero_add] at h3
  have h4 : t - t' = 0 := s⁻¹.act_injective (by rw [h3, s⁻¹.act_zero])
  exact sub_eq_zero.1 h4

/-- Symmetries of the forced labels. -/
def forcedMap (F : Fit m N r) (D : ∀ s b, A.Moves s b) (s : Signed) (b : Site N) (q : ForcedLabel A N r) :
    ForcedLabel A N r :=
  ⟨((D s (back r s (A.forced q.1.1).support)).kp q.1.1,
      slide (affine s b q.1.2) (-back r s (A.forced q.1.1).support)), by
    change Centred r (A.forced ((D s (back r s (A.forced q.1.1).support)).kp q.1.1)).support
    rw [(D _ _).forced_support, turn_affine]
    exact centred_shift (q.2.small.turn s) F.small⟩

lemma forcedMap_bij (F : Fit m N r) (D : ∀ s b, A.Moves s b) (s : Signed) (b : Site N) :
    Bijective (forcedMap (r := r) F D s b) := by
  constructor
  · rintro ⟨⟨i, y⟩, h⟩ ⟨⟨i', y'⟩, h'⟩ h0
    have a1 := congr_arg (fun q : ForcedLabel A N r => q.1.1) h0
    have a2 := congr_arg (fun q : ForcedLabel A N r => q.1.2) h0
    change (D s (back r s (A.forced i).support)).kp i = (D s (back r s (A.forced i').support)).kp i' at a1
    change slide (affine s b y) (-back r s (A.forced i).support) =
      slide (affine s b y') (-back r s (A.forced i').support) at a2
    have a3 := congr_arg (fun k => (A.forced k).support) a1
    simp only [(D _ _).forced_support] at a3
    have a4 := shift_unique h h' F.small s a3
    rw [a4] at a1 a2
    obtain rfl := (D _ _).kp.injective a1
    obtain rfl := (affine_bij s b).1 (slide_injY _ a2)
    rfl
  · rintro ⟨⟨j, y'⟩, h⟩
    have h : Centred r (A.forced j).support := h
    set Q' := (A.forced j).support with hQ
    let o := home r (turn s⁻¹ Q')
    let t := s.act o
    let i := (D s t).kp.symm j
    have e1 : (A.forced i).support.image (affine s t) = Q' := by
      rw [← (D s t).forced_support, Equiv.apply_symm_apply]
    rw [turn_affine] at e1
    have e2 : turn s (A.forced i).support = shift (-t) Q' := by
      rw [← e1, shift_shift, add_neg_cancel, shift_zero]
    have e3 : (A.forced i).support = shift (-o) (turn s⁻¹ Q') := by
      have := congr_arg (turn s⁻¹) e2
      rw [turn_inv, turn_shift, Signed.act_neg, show s⁻¹.act t = o from s.inv_act o] at this
      exact this
    have h1 : Centred r (A.forced i).support := by
      rw [e3]; exact centred_shift (h.small.turn s⁻¹) F.small
    have e4 : back r s (A.forced i).support = t := by
      unfold back; rw [e2, home_shift h.small F.small, h.1.2, zero_add, neg_neg]
    obtain ⟨y, hy⟩ := (affine_bij s b).2 (y' - wrap N (lift (-t)))
    refine ⟨⟨(i, y), h1⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change (D s (back r s (A.forced i).support)).kp i = j
      rw [e4]; exact Equiv.apply_symm_apply _ _
    · change slide (affine s b y) (-back r s (A.forced i).support) = y'
      rw [e4, hy]; unfold slide; exact sub_add_cancel _ _

lemma moved_moves (F : Fit m N r) (h : A.ForcedFamily p) (h1 : A.RegularFamily p) (D : ∀ s b, A.Moves s b) (s : Signed)
    (b : Site N) : Nonempty ((moved N r A).Moves s b) := by
  let e := (regularName N r A).trans (((regularTurn D s b).sumCongr (spare s b)).trans (regularName N r A).symm)
  let k := (forcedName N r A).trans
    (((Equiv.ofBijective _ (forcedMap_bij (r := r) F D s b)).sumCongr (spare s b)).trans (forcedName N r A).symm)
  have he : ∀ i, regularName N r A (e i) = (regularTurn D s b).sumCongr (spare s b) (regularName N r A i) :=
    fun i => (regularName N r A).apply_symm_apply _
  have hk : ∀ i, forcedName N r A (k i) =
      (Equiv.ofBijective _ (forcedMap_bij (r := r) F D s b)).sumCongr (spare s b) (forcedName N r A i) :=
    fun i => (forcedName N r A).apply_symm_apply _
  have z : pdist (0 : Site m) ≤ r := by simp [pdist, lift]
  have R1 : ∀ x : RegularLabel A N r ⊕ (ℕ × Site N),
      (regularAt A ((regularTurn D s b).sumCongr (spare s b) x)).site = affine s b (regularAt A x).site ∧
      (regularAt A ((regularTurn D s b).sumCongr (spare s b) x)).support = (regularAt A x).support.image (affine s b) ∧
      ∀ U, regularValue A ((regularTurn D s b).sumCongr (spare s b) x) U = regularValue A x (pull s b U) := by
    rintro (⟨⟨i, y⟩, h0, hP⟩ | j)
    · refine ⟨rfl, ?_, fun U => ?_⟩
      · change (A.reg ((D s 0).ep i)).support.image (slide (affine s b y)) = _
        rw [(D s 0).reg_support]
        have := image_turn F hP s b y z
        rwa [neg_zero, slide_zero] at this
      · change A.E ((D s 0).ep i) (fold m (affine s b y) U) = A.E i (fold m y (pull s b U))
        rw [(D s 0).valuesE]
        have := (h1.smooth i).sites _ _ (fold_pull hP F y s b z U)
        rw [neg_zero, slide_zero] at this
        exact this.symm
    · exact ⟨rfl, by simp [regularAt, spare, affineEquiv], fun U => rfl⟩
  have K1 : ∀ x : ForcedLabel A N r ⊕ (ℕ × Site N),
      let x' := (Equiv.ofBijective _ (forcedMap_bij (r := r) F D s b)).sumCongr (spare s b) x
      (forcedAt A x').support = (forcedAt A x).support.image (affine s b) ∧
      (forcedAt A x').inventory = (forcedAt A x).inventory.image (affine s b) ∧
      (∀ U, (forcedAt A x').extraTest U ↔ (forcedAt A x).extraTest (pull s b U)) ∧
      ∀ U, forcedValue A x' U = forcedValue A x (pull s b U) := by
    rintro (⟨⟨i, y⟩, h0⟩ | j)
    · have h0 : Centred r (A.forced i).support := h0
      have hP := h0.2
      have ht := back_near h0 s
      set t := back r s (A.forced i).support with ht'
      refine ⟨?_, ?_, fun U => ?_, fun U => ?_⟩
      · change (A.forced ((D s t).kp i)).support.image (slide (slide (affine s b y) (-t))) = _
        rw [(D s t).forced_support]
        exact image_turn F hP s b y ht
      · change (A.forced ((D s t).kp i)).inventory.image (slide (slide (affine s b y) (-t))) = _
        rw [(D s t).forced_inventory]
        exact image_turn F (fun v hv => hP v ((A.forced i).inventory_sup hv)) s b y ht
      · change (A.forced ((D s t).kp i)).extraTest (fold m (slide (affine s b y) (-t)) U) ↔
          (A.forced i).extraTest (fold m y (pull s b U))
        rw [(D s t).forced_tests]
        exact (iff_of_eq (h.reads_test i _ _ (fold_pull hP F y s b ht U) (flags_pull hP F y s b ht _ U))).symm
      · change A.K ((D s t).kp i) (fold m (slide (affine s b y) (-t)) U) = A.K i (fold m y (pull s b U))
        rw [(D s t).valuesK]
        exact (h.reads i _ _ (fold_pull hP F y s b ht U) (flags_pull hP F y s b ht _ U)).symm
    · exact ⟨by simp [forcedAt, spare, affineEquiv], by simp [forcedAt, spare, affineEquiv], fun U => Iff.rfl, fun U => rfl⟩
  refine ⟨⟨e, k, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i U => ?_, fun i U => ?_, fun i U => ?_⟩⟩
  · change (regularAt A (regularName N r A (e i))).site = _; rw [he]; exact (R1 _).1
  · change (regularAt A (regularName N r A (e i))).support = _; rw [he]; exact (R1 _).2.1
  · change (forcedAt A (forcedName N r A (k i))).support = _; rw [hk]; exact (K1 _).1
  · change (forcedAt A (forcedName N r A (k i))).inventory = _; rw [hk]; exact (K1 _).2.1
  · change (forcedAt A (forcedName N r A (k i))).extraTest U ↔ _; rw [hk]; exact (K1 _).2.2.1 U
  · change regularValue A (regularName N r A (e i)) U = _; rw [he]; exact (R1 _).2.2 U
  · change forcedValue A (forcedName N r A (k i)) U = _; rw [hk]; exact (K1 _).2.2.2 U

/-! ## Norms -/

lemma budget_via {κ ι : Type*} {f : κ → ℝ} {g : ι → ℝ} {c : ℝ} (hg : SumBudget g c) (φ : κ → ι) (h0 : ∀ k, 0 ≤ f k)
    (h1 : ∀ k, f k ≠ 0 → f k ≤ g (φ k)) (h2 : ∀ k l, f k ≠ 0 → f l ≠ 0 → φ k = φ l → k = l) : SumBudget f c := by
  obtain ⟨g0, g1, g2⟩ := hg
  let s := support f
  have i : Injective fun k : s => φ k.1 := fun k l h => Subtype.ext (h2 _ _ k.2 l.2 h)
  have a1 : Summable fun k : s => g (φ k.1) := g1.comp_injective i
  have a2 : Summable fun k : s => f k.1 := a1.of_nonneg_of_le (fun k => h0 _) fun k => h1 _ k.2
  have e : s.indicator f = f := Set.indicator_support
  refine ⟨h0, by rw [← e]; exact summable_subtype_iff_indicator.1 a2, ?_⟩
  rw [← e, ← tsum_subtype s f]
  refine (a2.tsum_le_tsum (fun k => h1 _ k.2) a1).trans (le_trans ?_ g2)
  exact tsum_comp_le_tsum_of_inj g1 g0 i

lemma mass_mono {n n' : Side} {P : Support n} {P' : Support n'} {c c' : ℝ} (h : coverNumber p.B P ≤ coverNumber p.B P')
    (hc : 0 ≤ c) (h' : c ≤ c') : p.mass P c ≤ p.mass P' c' := by
  unfold BudgetPoint.mass
  have := p.exponent_pos
  gcongr

lemma moved_boundE (F : Fit m N r) {δ : ℝ} (h : A.EBound p δ) : (moved N r A).EBound p δ := by
  obtain ⟨b, hb, hs⟩ := h
  let c : RegularLabel A N r ⊕ (ℕ × Site N) → ℝ := Sum.elim (fun q => b q.1.1) fun _ => 0
  have hc : ∀ x, p.supBounds (regularAt A x).site (regularAt A x).support (regularValue A x) (c x) := by
    rintro (⟨⟨i, y⟩, hq, hP⟩ | j)
    · refine ⟨(hb i).1, fun U hU l hl hA => ?_⟩
      have h0 : (A.reg i).site = 0 := hq
      have h1 := (hb i).2 (fold m y U) (healthy_fold hP F y hU) (l.map (fold m y)) (by simpa using hl) (fun a ha => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
        intro e
        have := hA u hu (slide y e.1, e.2)
        rw [show separation (slide y e.1, e.2).1 (regularAt A (.inl ⟨(i, y), hq, hP⟩)).site = pdist e.1 from
          slide_centre F.le y e.1] at this
        rw [h0, pdist_site]; exact this)
      rwa [← derivs_fold] at h1
    · have := CouplingShape.sup_const (G := G) (p := p) (o := j.2) (X := {j.2}) 0
      rwa [abs_zero] at this
  refine ⟨fun i => c (regularName N r A i), fun i => hc _, fun x => ?_⟩
  let φ : RegularLabel A N r ⊕ (ℕ × Site N) → ℕ := Sum.elim (fun q => q.1.1) fun _ => 0
  let f : RegularLabel A N r ⊕ (ℕ × Site N) → ℝ := fun z =>
    if (regularAt A z).site = x then p.mass (regularAt A z).support (c z) else 0
  have hf : ∀ j, f (.inr j) = 0 := fun j => by
    change (if _ then p.mass _ (0 : ℝ) else 0) = 0; unfold BudgetPoint.mass; simp
  refine budget_via (hs 0) (fun i => φ (regularName N r A i)) (fun i => ?_) (fun i hi => ?_) fun i j hi hj hij => ?_
  · split_ifs
    · exact (hc _).1.trans (p.loMass _ _ (hc _).1)
    · exact le_rfl
  · change f (regularName N r A i) ≤ _
    change f (regularName N r A i) ≠ 0 at hi
    generalize regularName N r A i = z at *
    rcases z with ⟨⟨i, y⟩, h0, hP⟩ | j
    · change (if y = x then p.mass ((A.reg i).support.image (slide y)) (b i) else 0) ≤
        if (A.reg i).site = 0 then p.mass (A.reg i).support (b i) else 0
      rw [if_pos h0]
      split_ifs
      · exact mass_mono (coverNumber_slide F.le (by have := F.small; omega) _ y hP) (hb i).1 le_rfl
      · exact (hb i).1.trans (p.loMass _ _ (hb i).1)
    · exact (hi (hf j)).elim
  · change f (regularName N r A i) ≠ 0 at hi
    change f (regularName N r A j) ≠ 0 at hj
    refine (regularName N r A).injective ?_
    change φ (regularName N r A i) = φ (regularName N r A j) at hij
    generalize regularName N r A i = z at *
    generalize regularName N r A j = w at *
    rcases z with ⟨⟨i, y⟩, h0⟩ | k
    swap; · exact (hi (hf k)).elim
    rcases w with ⟨⟨j, y'⟩, h0'⟩ | k
    swap; · exact (hj (hf k)).elim
    obtain rfl : i = j := hij
    have e1 : y = x := by by_contra h; exact hi (if_neg h)
    have e2 : y' = x := by by_contra h; exact hj (if_neg h)
    subst e1; subst e2; rfl

/-- The best bound on a forced activity. -/
def top (A : Activities G m) (i : ℕ) : ℝ := ⨆ U, ‖A.K i U‖

lemma le_top {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i ∧ ∀ U, ‖A.K i U‖ ≤ b i) (i : ℕ) (U : Config G m) : ‖A.K i U‖ ≤ top A i :=
  le_ciSup (f := fun U => ‖A.K i U‖) ⟨b i, by rintro _ ⟨V, rfl⟩; exact (hb i).2 V⟩ U

/-- It is also below every bound on a translate. -/
lemma top_le {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i ∧ ∀ U, ‖A.K i U‖ ≤ b i) {t : Site m} (D : A.Moves 1 t) (i : ℕ) :
    top A i ≤ b (D.kp i) := by
  haveI : Nonempty (Config G m) := ⟨1⟩
  refine ciSup_le fun U => ?_
  have h1 := (hb (D.kp i)).2 (pull 1 (-t) U)
  rw [D.valuesK, pull_pull, show affine 1 (-t) t = 0 by simp [affine], one_mul, pull_id] at h1
  exact h1

lemma moved_boundK (F : Fit m N r) {w : ℝ} (D : ∀ s b, A.Moves s b) (h : A.KBound p w) : (moved N r A).KBound p w := by
  obtain ⟨b, hb, hs⟩ := h
  have ht0 : ∀ i, 0 ≤ top A i := fun i => (norm_nonneg _).trans (le_top hb i 1)
  let c : ForcedLabel A N r ⊕ (ℕ × Site N) → ℝ := Sum.elim (fun q => top A q.1.1) fun _ => 0
  have hc : ∀ x, 0 ≤ c x ∧ ∀ U, ‖forcedValue A x U‖ ≤ c x := by
    rintro (⟨⟨i, y⟩, h0⟩ | j)
    · exact ⟨ht0 i, fun U => le_top hb i _⟩
    · exact ⟨le_rfl, fun U => by change ‖(0 : ℝ)‖ ≤ 0; rw [norm_zero]⟩
  refine ⟨fun i => c (forcedName N r A i), fun i => hc _, fun x => ?_⟩
  -- the place in the window that goes to `x`
  let u : ForcedLabel A N r → Site m := fun q => Classical.epsilon fun v => v ∈ (A.forced q.1.1).support ∧ slide q.1.2 v = x
  have hu : ∀ q : ForcedLabel A N r, x ∈ (A.forced q.1.1).support.image (slide q.1.2) →
      u q ∈ (A.forced q.1.1).support ∧ slide q.1.2 (u q) = x := fun q hq => by
    obtain ⟨v, hv, h1⟩ := mem_image.1 hq
    exact Classical.epsilon_spec (p := fun v => v ∈ (A.forced q.1.1).support ∧ slide q.1.2 v = x) ⟨v, hv, h1⟩
  let φ : ForcedLabel A N r ⊕ (ℕ × Site N) → ℕ := Sum.elim (fun q => (D 1 (-u q)).kp q.1.1) fun _ => 0
  let f : ForcedLabel A N r ⊕ (ℕ × Site N) → ℝ := fun z =>
    if x ∈ (forcedAt A z).support then p.mass (forcedAt A z).support (c z) else 0
  have hf : ∀ j, f (.inr j) = 0 := fun j => by
    change (if _ then p.mass _ (0 : ℝ) else 0) = 0; unfold BudgetPoint.mass; simp
  have hin : ∀ q, f (.inl q) ≠ 0 → x ∈ (A.forced q.1.1).support.image (slide q.1.2) := fun q hq => by
    by_contra h; exact hq (if_neg h)
  have hsup : ∀ q : ForcedLabel A N r, (A.forced ((D 1 (-u q)).kp q.1.1)).support = shift (-u q) (A.forced q.1.1).support :=
    fun q => by
      rw [(D _ _).forced_support, turn_affine]; congr 1; unfold turn
      conv_rhs => rw [← image_id (s := (A.forced q.1.1).support)]
      exact image_congr fun v _ => Signed.act_one v
  refine budget_via (hs 0) (fun i => φ (forcedName N r A i)) (fun i => ?_) (fun i hi => ?_) fun i j hi hj hij => ?_
  · split_ifs
    · exact (hc _).1.trans (p.loMass _ _ (hc _).1)
    · exact le_rfl
  · change f (forcedName N r A i) ≤ _
    change f (forcedName N r A i) ≠ 0 at hi
    generalize forcedName N r A i = z at *
    rcases z with q | j
    · obtain ⟨h1, h2⟩ := hu q (hin q hi)
      change (if x ∈ (A.forced q.1.1).support.image (slide q.1.2) then
          p.mass ((A.forced q.1.1).support.image (slide q.1.2)) (top A q.1.1) else 0) ≤
        if (0 : Site m) ∈ (A.forced ((D 1 (-u q)).kp q.1.1)).support then
          p.mass (A.forced ((D 1 (-u q)).kp q.1.1)).support (b ((D 1 (-u q)).kp q.1.1)) else 0
      rw [if_pos (hin q hi), hsup, if_pos (show (0 : Site m) ∈ shift (-u q) (A.forced q.1.1).support from
        mem_image.2 ⟨_, h1, add_neg_cancel _⟩)]
      refine mass_mono ?_ (ht0 _) (top_le hb _ _)
      refine (coverNumber_slide F.le (by have := F.small; omega) _ q.1.2 q.2.2).trans (le_of_eq ?_)
      exact (Push.Local.cover_map (Equiv.addRight (-u q)) (fun i j => by simp) _ _).symm
    · exact (hi (hf j)).elim
  · change f (forcedName N r A i) ≠ 0 at hi
    change f (forcedName N r A j) ≠ 0 at hj
    refine (forcedName N r A).injective ?_
    change φ (forcedName N r A i) = φ (forcedName N r A j) at hij
    generalize forcedName N r A i = z at *
    generalize forcedName N r A j = w at *
    rcases z with q | k
    swap; · exact (hi (hf k)).elim
    rcases w with q' | k
    swap; · exact (hj (hf k)).elim
    obtain ⟨h1, h2⟩ := hu q (hin q hi)
    obtain ⟨h3, h4⟩ := hu q' (hin q' hj)
    change (D 1 (-u q)).kp q.1.1 = (D 1 (-u q')).kp q'.1.1 at hij
    have e1 := congr_arg (fun k => home r (A.forced k).support) hij
    simp only [hsup] at e1
    rw [home_shift q.2.small F.small, home_shift q'.2.small F.small, q.2.1.2, q'.2.1.2, zero_add, zero_add, neg_inj] at e1
    rw [e1] at hij h2
    have e2 := (D _ _).kp.injective hij
    have e3 : q.1.2 = q'.1.2 := slide_injY _ (h2.trans h4.symm)
    exact congr_arg _ (Subtype.ext (Prod.ext e2 e3))

/-- **The transplanted input is lawful, with the same constants.** -/
theorem transplant_lawful (F : Fit m N r) {R : Rep G m} {σ C Λ δ w : ℝ} (h : R.Lawful σ C Λ δ w) :
    (transplant r R N).Lawful σ C Λ δ w := by
  have D : ∀ s b, R.activities.Moves s b := fun s b => Classical.choice (h.labels.moves s b)
  exact ⟨h.paths, regular_family F h.labels.regular, forced_family F h.labels.forced,
    fun s b => moved_moves F h.labels.forced h.labels.regular D s b, moved_boundE F h.labels.boundE,
    moved_boundK F D h.labels.boundK⟩

end YangMills.Locality.Source
#print axioms YangMills.Locality.Source.transplant_lawful
