import MassGap.FluxCoverGroup

/-! # The flux of a configuration, for any finite central cover

As `FluxReachFlux.lean`, with values in `Z = π₁(g)` and signed cochains. The central elements next to the plaquettes of a lift form a
2-cochain (`sgn`), closed on clean cubes (`sgn_clean`). It is made closed by filling each connected part of the set of bad cubes in
its own box (`d_Fl`), and a change inside a box does not change its periods (`period_Fl_eq`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxCover
open Function Finset
open YangMills.LocalBox YangMills.FluxCover.Cochain
open YangMills.FluxReach.Cochain (Pt sh Inside)
open YangMills.FluxReach (sh_eq pair_inj co3 mem_faces_of exists_dir Cube Conn Conn.symm Conn.mem part' mem_part' parts mem_parts part_eq
  diam le_diam touch_cell ctr val_of_cdist cdist_of_val)

attribute [local instance] imageMetric

variable {l : ℕ+} {Z : Type} [AddCommGroup Z]
instance neZero : NeZero l.val := ⟨l.ne_zero⟩

abbrev Cl (l : ℕ+) (Z : Type) := Co Axis l.val Z

/-! ## Central elements -/

section Lift
variable {g : GaugeGroup} (κ : YangMills.FluxCover g)

/-- Change of a lift by a 1-cochain. -/
def tw (τ : Cl l κ.Z) (u : Site l × Axis → κ.H.image) : Site l × Axis → κ.H.image := fun e => κ.ι (τ e.1 {e.2}) * u e

theorem d_pair (τ : Cl l Z) (x : Site l) {a b : Axis} (hab : a < b) :
    d τ x {a, b} = τ x {a} + τ (x + Pi.single a 1) {b} - τ (x + Pi.single b 1) {a} - τ x {b} := by
  have h1 : ({a, b} : Finset Axis).erase a = {b} := by ext c; simp; aesop
  have h2 : ({a, b} : Finset Axis).erase b = {a} := by ext c; simp; aesop
  have s1 : sn a ({a, b} : Finset Axis) = 1 := sn_min (by simpa using hab)
  have s2 : sn b ({a, b} : Finset Axis) = -1 := by
    rw [sn_insert (by simpa using hab.ne) hab]; simp [sn, filter_singleton]
  rw [d, sum_pair hab.ne, h1, h2, sh_eq, sh_eq, s1, s2, one_smul, neg_one_smul]; abel

theorem plaq_tw (τ : Cl l κ.Z) (u : Site l × Axis → κ.H.image) (p : Site l × Directions) :
    coverPlaq (tw κ τ u) p = κ.ι (d τ p.1 {p.2.val.1, p.2.val.2}) * coverPlaq u p := by
  have lc : ∀ (z : κ.Z) (a b : κ.H.image), a * (κ.ι z * b) = κ.ι z * (a * b) := fun z a b => by
    rw [← mul_assoc, ← κ.central, mul_assoc]
  have li : ∀ (z : κ.Z) (a : κ.H.image), (κ.ι z * a)⁻¹ = κ.ι (-z) * a⁻¹ := fun z a => by
    rw [mul_inv_rev, ι_neg, ← ι_neg, κ.central]
  rw [d_pair τ p.1 p.2.2]
  simp only [coverPlaq, tw, li]
  generalize u (p.1, p.2.val.1) = A
  generalize u (p.1 + Pi.single p.2.val.1 1, p.2.val.2) = B
  generalize (u (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ = C
  generalize (u (p.1, p.2.val.2))⁻¹ = E
  simp only [sub_eq_add_neg, κ.ι_add, mul_assoc, fun z b => lc z A b, fun z b => lc z B b, fun z b => lc z C b]

/-- The central elements next to the plaquettes. -/
def sgn (u : Site l × Axis → κ.H.image) : Cl l κ.Z := fun x A => by
  classical exact if h : ∃ p : Directions, A = {p.val.1, p.val.2} then cls κ (coverPlaq u (x, h.choose)) else 0

theorem sgn_pair (u : Site l × Axis → κ.H.image) (x : Site l) (p : Directions) :
    sgn κ u x {p.val.1, p.val.2} = cls κ (coverPlaq u (x, p)) := by
  have h : ∃ q : Directions, ({p.val.1, p.val.2} : Finset Axis) = {q.val.1, q.val.2} := ⟨p, rfl⟩
  unfold sgn; rw [dif_pos h, ← pair_inj h.choose_spec]

theorem sgn_deg (u : Site l × Axis → κ.H.image) : Deg 2 (sgn κ u) := fun x A h => by
  unfold sgn at h
  split_ifs at h with h1
  · obtain ⟨p, rfl⟩ := h1
    rw [card_pair p.2.ne]; rfl
  · exact absurd rfl h

theorem deg_two {ω : Cl l Z} (h : Deg 2 ω) {x : Site l} {A : Finset Axis} (hA : ω x A ≠ 0) :
    ∃ p : Directions, A = {p.val.1, p.val.2} := by
  have h2 : #A = 2 := by exact_mod_cast h x A hA
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨⟨(a, b), h⟩, rfl⟩
  · exact ⟨⟨(b, a), h⟩, pair_comm _ _⟩

/-- Two lifts differ by a 1-cochain. -/
theorem exists_tw {u u' : Site l × Axis → κ.H.image} (h : ∀ e, κ.π (u e) = κ.π (u' e)) : ∃ τ : Cl l κ.Z, u' = tw κ τ u := by
  classical
  have h1 : ∀ e, ∃ z, κ.ι z = u' e * (u e)⁻¹ := fun e => (κ.kernel _).1 (by rw [map_mul, map_inv, h, mul_inv_cancel])
  choose z hz using h1
  refine ⟨fun x A => if h : ∃ a, A = {a} then z (x, h.choose) else 0, funext fun e => ?_⟩
  obtain ⟨x, a⟩ := e
  have h2 : ∃ b, ({a} : Finset Axis) = {b} := ⟨a, rfl⟩
  simp only [tw]
  rw [dif_pos h2, ← singleton_injective h2.choose_spec, hz, inv_mul_cancel_right]

/-- A fixed lift of each element. -/
def lft (U : Configuration g l) : Site l × Axis → κ.H.image := fun e => (κ.surj (U e)).choose
theorem lft_spec (U : Configuration g l) (e : Site l × Axis) : κ.π (lft κ U e) = U e := (κ.surj (U e)).choose_spec

theorem d_congr_cube {ω η : Cl l Z} {x : Site l} {k : Axis}
    (h : ∀ p : Site l × Directions, p ∈ faces (x, k) → ω p.1 {p.2.val.1, p.2.val.2} = η p.1 {p.2.val.1, p.2.val.2}) :
    d ω x (co3 k) = d η x (co3 k) := by
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨p, hp⟩ := exists_dir ha
  obtain ⟨h1, h2⟩ := mem_faces_of (x := x) ha hp
  rw [← hp, sh_eq, h _ h1, h _ h2]

/-- **A clean cube**: the plaquettes are near central elements, and these are closed. -/
theorem sgn_clean {δ : ℝ} (hδ : δ ≤ sep κ) {U : Configuration g l} {x : Site l} {k : Axis} (h : U ∈ clean (coverAt κ δ) (x, k))
    {u : Site l × Axis → κ.H.image} (hu : ∀ e, κ.π (u e) = U e) :
    (∀ p ∈ faces (x, k), dist (coverPlaq u p) (κ.ι (sgn κ u p.1 {p.2.val.1, p.2.val.2})) < δ) ∧ d (sgn κ u) x (co3 k) = 0 := by
  obtain ⟨u', hu', hn⟩ := h
  have hu'' : ∀ e, κ.π (u' e) = U e := hu'
  obtain ⟨τ, hτ⟩ := exists_tw κ (u := u') (u' := u) fun e => (hu'' e).trans (hu e).symm
  subst hτ
  have hp : ∀ p ∈ faces (x, k), dist (coverPlaq (tw κ τ u') p) (κ.ι (d τ p.1 {p.2.val.1, p.2.val.2})) < δ := fun p hp => by
    have h1 : dist (coverPlaq u' p : κ.H.image) 1 < δ := hn p hp
    have h2 := dist_ι_mul κ (d τ p.1 {p.2.val.1, p.2.val.2}) (coverPlaq u' p) 1
    rw [mul_one] at h2
    rw [plaq_tw, h2]; exact h1
  have hs : ∀ p ∈ faces (x, k), sgn κ (tw κ τ u') p.1 {p.2.val.1, p.2.val.2} = d τ p.1 {p.2.val.1, p.2.val.2} := fun p hp' => by
    rw [sgn_pair]; exact cls_eq κ ((hp p hp').trans_le hδ)
  refine ⟨fun p hp' => by rw [hs p hp']; exact hp p hp', ?_⟩
  rw [d_congr_cube hs, d_d]; rfl

end Lift

/-! ## Connected parts -/

/-- The part of a 3-cochain on the cubes of `K`. -/
def onK (K : Finset (Cube l)) (ω : Cl l Z) : Cl l Z := by
  classical exact fun x A => if ∃ k, A = co3 k ∧ (x, k) ∈ K then ω x A else 0

theorem onK_co3 (K : Finset (Cube l)) (ω : Cl l Z) (x : Site l) (k : Axis) [Decidable ((x, k) ∈ K)] :
    onK K ω x (co3 k) = if (x, k) ∈ K then ω x (co3 k) else 0 := by
  classical
  have : (∃ k', co3 k = co3 k' ∧ (x, k') ∈ K) ↔ (x, k) ∈ K :=
    ⟨fun ⟨k', h, h'⟩ => by rwa [singleton_injective (compl_injective h)], fun h => ⟨k, rfl, h⟩⟩
  simp only [onK, this]

theorem deg_three {ω : Cl l Z} (h : Deg 3 ω) {x : Site l} {A : Finset Axis} (hA : ω x A ≠ 0) : ∃ k, A = co3 k := by
  have h3 : #A = 3 := by exact_mod_cast h x A hA
  have : #Aᶜ = 1 := by rw [card_compl, h3]; rfl
  obtain ⟨k, hk⟩ := card_eq_one.1 this
  exact ⟨k, by rw [co3, ← hk, compl_compl]⟩

theorem d_deg {ω : Cl l Z} {k : ℤ} (h : Deg k ω) : Deg (k + 1) (d ω) := fun x A hA => by
  obtain ⟨a, ha, h1⟩ := exists_ne_zero_of_sum_ne_zero hA
  have h2 := card_erase_add_one ha
  by_cases h3 : ω x (A.erase a) = 0
  · have := h _ _ (fun h4 => h1 (by rw [h3, h4, sub_zero, smul_zero]) : ω (sh x a) (A.erase a) ≠ 0)
    omega
  · have := h _ _ h3; omega

theorem onK_deg (K : Finset (Cube l)) {ω : Cl l Z} (h : Deg 3 ω) : Deg 3 (onK K ω) := fun x A hA => by
  classical
  unfold onK at hA; split_ifs at hA
  · exact h x A hA
  · exact absurd rfl hA

/-- The part of `d ω` on one connected part is closed. -/
theorem d_onK {B : Set (Cube l)} {ω : Cl l Z} (hω : Deg 2 ω) (hB : ∀ x k, (x, k) ∉ B → d ω x (co3 k) = 0)
    {K : Finset (Cube l)} (hK : K ∈ parts B) : d (onK K (d ω)) = 0 := by
  classical
  have h3 : Deg 3 (d ω) := d_deg hω
  funext x A
  by_contra hn
  have h4 := d_deg (onK_deg K h3) x A hn
  have hA : A = univ := eq_univ_of_card A (by simp only [Fintype.card_fin]; exact_mod_cast h4)
  subst hA
  have hco : ∀ a : Axis, univ.erase a = co3 a := fun a => by ext; simp
  refine hn ?_
  by_cases hex : ∃ (a : Axis) (y : Site l), (y = x ∨ y = x + Pi.single a 1) ∧ (y, a) ∈ K
  · obtain ⟨a, y, hy, hya⟩ := hex
    have key : ∀ (b : Axis) (y' : Site l), (y' = x ∨ y' = x + Pi.single b 1) → onK K (d ω) y' (co3 b) = d ω y' (co3 b) := by
      intro b y' hy'
      rw [onK_co3]
      split_ifs with h
      · rfl
      · by_contra h1
        have h2 : (y', b) ∈ B := by by_contra h2; exact h1 (hB _ _ h2).symm
        obtain ⟨h5, h6⟩ := part_eq hK hya
        exact h (h6 ▸ mem_part'.2 (Relation.ReflTransGen.single ⟨h5, h2, touch_cell x a b hy hy'⟩))
    have : d (onK K (d ω)) x univ = d (d ω) x univ := sum_congr rfl fun b _ => by
      rw [hco, sh_eq, key b x (Or.inl rfl), key b _ (Or.inr rfl)]
    rw [this, d_d]
  · push Not at hex
    refine sum_eq_zero fun b _ => ?_
    rw [hco, sh_eq, onK_co3, onK_co3, if_neg (hex b x (Or.inl rfl)), if_neg (hex b _ (Or.inr rfl)), sub_zero, smul_zero]

/-! ## Filling in boxes -/

/-- Supported around `K`. -/
def Around (K : Finset (Cube l)) (η : Cl l Z) : Prop := ∀ x A, η x A ≠ 0 → ∀ a, cdist (x a) (ctr K a) ≤ diam K + 1

theorem exists_fill {B : Set (Cube l)} {ω : Cl l Z} (hω : Deg 2 ω) (hB : ∀ x k, (x, k) ∉ B → d ω x (co3 k) = 0)
    {K : Finset (Cube l)} (hK : K ∈ parts B) (hd : 2 * diam K + 2 < l.val) :
    ∃ q : Cl l Z, Deg 2 q ∧ Around K q ∧ d q = onK K (d ω) := by
  classical
  have hne : K.Nonempty := by obtain ⟨c, hc, rfl⟩ := mem_parts.1 hK; exact ⟨c, mem_part'.2 .refl⟩
  have hctr : ctr K = hne.choose.1 := dif_pos hne
  obtain ⟨q, h1, h2, h3⟩ := box_exact (z := fun a => ctr K a - ((diam K + 1 : ℕ) : ZMod l.val)) (ℓ := 2 * diam K + 2) hd
    (by simp : (3 : ℤ) < Fintype.card Axis) (onK_deg K (d_deg hω)) (d_onK hω hB hK) (fun x A hA a => by
      unfold onK at hA; split_ifs at hA with h
      · obtain ⟨k, -, hk⟩ := h
        have := val_of_cdist (le_diam hk hne.choose_spec a) (by omega)
        rw [← hctr] at this
        exact ⟨this.1, fun _ => this.2⟩
      · exact absurd rfl hA)
  exact ⟨q, h1, fun x A hA a => cdist_of_val (h2 x A hA a).1, h3⟩

/-- A fixed filling. -/
def Q (K : Finset (Cube l)) (m : Cl l Z) : Cl l Z := by
  classical exact if h : ∃ q : Cl l Z, Deg 2 q ∧ Around K q ∧ d q = m then h.choose else 0

theorem Q_deg (K : Finset (Cube l)) (m : Cl l Z) : Deg 2 (Q K m) := by
  unfold Q; split_ifs with h
  · exact h.choose_spec.1
  · exact fun x A h => absurd rfl h

theorem Q_around (K : Finset (Cube l)) (m : Cl l Z) : Around K (Q K m) := by
  unfold Q; split_ifs with h
  · exact h.choose_spec.2.1
  · exact fun x A h => absurd rfl h

/-- The cochain, made closed. -/
def Fl (B : Set (Cube l)) (ω : Cl l Z) : Cl l Z := ω - ∑ K ∈ parts B, Q K (onK K (d ω))

theorem _root_.YangMills.FluxCover.Cochain.Deg.sub {k : ℤ} {ω η : Cl l Z} (h : Deg k ω) (h' : Deg k η) : Deg k (ω - η) := fun x A hA => by
  by_cases h1 : ω x A = 0
  · exact h' x A fun h2 => hA (by simp [h1, h2])
  · exact h x A h1

theorem deg_sum {J : Type*} (s : Finset J) {k : ℤ} {f : J → Cl l Z} (h : ∀ j ∈ s, Deg k (f j)) : Deg k (∑ j ∈ s, f j) := by
  intro x A hA
  rw [Finset.sum_apply, Finset.sum_apply] at hA
  obtain ⟨j, hj, h1⟩ := exists_ne_zero_of_sum_ne_zero hA
  exact h j hj x A h1

theorem Fl_deg (B : Set (Cube l)) {ω : Cl l Z} (h : Deg 2 ω) : Deg 2 (Fl B ω) := h.sub (deg_sum _ fun _ _ => Q_deg _ _)

theorem d_Fl {B : Set (Cube l)} {ω : Cl l Z} (hω : Deg 2 ω) (hB : ∀ x k, (x, k) ∉ B → d ω x (co3 k) = 0)
    (hd : ∀ K ∈ parts B, 2 * diam K + 2 < l.val) : d (Fl B ω) = 0 := by
  classical
  have h1 : ∀ K ∈ parts B, d (Q K (onK K (d ω))) = onK K (d ω) := fun K hK => by
    have h := exists_fill hω hB hK (hd K hK)
    unfold Q; rw [dif_pos h]; exact h.choose_spec.2.2
  rw [Fl, d_sub, d_sum, sum_congr rfl h1]
  funext x A
  rw [Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply, Pi.zero_apply, Pi.zero_apply]
  by_cases h0 : d ω x A = 0
  · rw [h0, zero_sub, neg_eq_zero]
    refine sum_eq_zero fun K _ => ?_
    unfold onK; rw [h0]; split_ifs <;> rfl
  · obtain ⟨k, rfl⟩ := deg_three (d_deg hω) h0
    have hb : (x, k) ∈ B := by by_contra h; exact h0 (hB x k h)
    rw [sum_eq_single (part' B (x, k)) (fun K hK hne => ?_) (fun h => absurd (mem_parts.2 ⟨_, hb, rfl⟩) h), onK_co3,
      if_pos (mem_part'.2 .refl), sub_self]
    rw [onK_co3, if_neg fun h => hne (part_eq hK h).2.symm]

/-! ## Invariance -/

/-- **A change inside a box does not change the flux.** `near` is the set of cubes that may feel the change. -/
theorem period_Fl_eq {B B' : Set (Cube l)} {ω ω' : Cl l Z} (hω : Deg 2 ω) (hω' : Deg 2 ω')
    (hB : ∀ x k, (x, k) ∉ B → d ω x (co3 k) = 0) (hB' : ∀ x k, (x, k) ∉ B' → d ω' x (co3 k) = 0) {n : ℕ}
    (hd : ∀ K ∈ parts B, diam K < n) (hd' : ∀ K ∈ parts B', diam K < n) (hn : 2 * n + 2 < l.val)
    {z : Site l} {ℓ : ℕ} (hℓ : ℓ < l.val) (near : Set (Cube l))
    (h1 : ∀ x A, ω x A ≠ ω' x A → Inside (n := l.val) z ℓ x A)
    (h2 : ∀ c, c ∉ near → (c ∈ B ↔ c ∈ B')) (h2' : ∀ x k, (x, k) ∉ near → d ω x (co3 k) = d ω' x (co3 k))
    (h3 : ∀ c ∈ near, ∀ c', Touch c c' ∨ c' = c → ∀ y : Site l, (∀ a, cdist (y a) (c'.1 a) ≤ 2 * n) →
      ∀ A, Inside (n := l.val) z ℓ y A) (S : Finset Axis) : period (Fl B ω) S = period (Fl B' ω') S := by
  classical
  have half : ∀ {B B' : Set (Cube l)} {ω ω' : Cl l Z}, (∀ c, c ∉ near → (c ∈ B ↔ c ∈ B')) →
      (∀ x k, (x, k) ∉ near → d ω x (co3 k) = d ω' x (co3 k)) → Deg 2 ω → Deg 2 ω' → (∀ K ∈ parts B, diam K < n) →
      ∀ K ∈ parts B, (K ∈ parts B' ∧ onK K (d ω) = onK K (d ω')) ∨
        ∀ (m : Cl l Z) x A, Q K m x A ≠ 0 → Inside (n := l.val) z ℓ x A := by
    intro B B' ω ω' h2 h2' hω hω' hd K hK
    by_cases hcl : ∃ c ∈ near, ∃ c' ∈ K, Touch c c' ∨ c' = c
    · right
      obtain ⟨c, hc, c', hc', ht⟩ := hcl
      intro m x A hA
      refine h3 c hc c' ht x (fun a => ?_) A
      have hne : K.Nonempty := ⟨c', hc'⟩
      have e1 := Q_around K m x A hA a
      have hctr : ctr K = hne.choose.1 := dif_pos hne
      have e2 := le_diam hne.choose_spec hc' a
      rw [← hctr] at e2
      have := cdist_triangle (x a) (ctr K a) (c'.1 a)
      have := hd K hK; omega
    · left
      push Not at hcl
      have hK' : ∀ c' ∈ K, c' ∉ near := fun c' hc' h => (hcl c' h c' hc').2 rfl
      constructor
      · obtain ⟨c, hc, rfl⟩ := mem_parts.1 hK
        have hcK : c ∈ part' B c := mem_part'.2 .refl
        refine mem_parts.2 ⟨c, (h2 c (hK' c hcK)).1 hc, ?_⟩
        ext c'
        rw [mem_part', mem_part']
        constructor
        · intro h
          induction h with
          | refl => exact .refl
          | @tail b e _ h' ih =>
            refine Relation.ReflTransGen.tail ih ⟨ih.mem hc, (h2 e fun he => ?_).2 h'.2.1, h'.2.2⟩
            obtain ⟨w, w1, w2⟩ := h'.2.2
            exact (hcl e he b (mem_part'.2 ih)).1 ⟨w, w2, w1⟩
        · intro h
          have key : ∀ e, Conn B c e → Conn B' c e := fun e he => by
            induction he with
            | refl => exact .refl
            | @tail b e hb h' ih =>
              have hbK := mem_part'.2 hb
              have heK := mem_part'.2 (Relation.ReflTransGen.tail hb h')
              exact Relation.ReflTransGen.tail ih ⟨(h2 b (hK' b hbK)).1 h'.1, (h2 e (hK' e heK)).1 h'.2.1, h'.2.2⟩
          exact key c' h
      · funext x A
        by_cases hA : ∃ k, A = co3 k ∧ (x, k) ∈ K
        · obtain ⟨k, rfl, hk⟩ := hA
          rw [onK_co3, onK_co3, if_pos hk, if_pos hk, h2' x k (hK' _ hk)]
        · simp only [onK, if_neg hA]
  have a1 := half h2 h2' hω hω' hd
  have a2 := half (fun c hc => (h2 c hc).symm) (fun x k h => (h2' x k h).symm) hω' hω hd'
  have hc : d (Fl B ω - Fl B' ω') = 0 := by
    rw [d_sub, d_Fl hω hB fun K hK => by have := hd K hK; omega, d_Fl hω' hB' fun K hK => by have := hd' K hK; omega, sub_zero]
  have hs : ∀ x A, (Fl B ω - Fl B' ω') x A ≠ 0 → Inside (n := l.val) z ℓ x A := by
    intro x A hA
    by_contra hins
    refine hA ?_
    have e0 : ω x A = ω' x A := by by_contra h; exact hins (h1 x A h)
    have e1 : ∑ K ∈ parts B, Q K (onK K (d ω)) x A = ∑ K ∈ parts B', Q K (onK K (d ω')) x A := by
      refine sum_bij_ne_zero (fun K _ _ => K) (fun K hK h => ?_) (fun _ _ _ _ _ _ h => h) (fun K hK h => ?_) fun K hK h => ?_
      · exact ((a1 K hK).resolve_right fun h' => hins (h' _ x A h)).1
      · have := (a2 K hK).resolve_right fun h' => hins (h' _ x A h)
        exact ⟨K, this.1, by rwa [← this.2], rfl⟩
      · rw [((a1 K hK).resolve_right fun h' => hins (h' _ x A h)).2]
    rw [Pi.sub_apply, Pi.sub_apply, Fl, Fl, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_apply, Finset.sum_apply, e0, e1, sub_self]
  have h := box_period hℓ (by simp : (2 : ℤ) < Fintype.card Axis) ((Fl_deg B hω).sub (Fl_deg B' hω')) hc hs S
  rw [period_sub] at h
  exact sub_eq_zero.1 h

end YangMills.FluxCover

#print axioms YangMills.FluxCover.sgn_clean
#print axioms YangMills.FluxCover.d_Fl
#print axioms YangMills.FluxCover.period_Fl_eq
