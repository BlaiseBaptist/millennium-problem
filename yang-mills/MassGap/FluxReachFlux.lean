import MassGap.FluxReach
import MassGap.FluxReachCochain
import MassGap.FluxReachWall

/-! # The flux of a configuration

`sgn u` is the 2-cochain of the signs of the traces of the lifted plaquettes. It is closed on clean cubes. For each connected
part of the set `B` of the other cubes, `Fl` adds a cochain in a box around this part, so that the sum is closed. The
periods of `Fl` are the magnetic flux.

* `sgn_clean`: `sgn` is closed on clean cubes;
* `d_Fl`: `Fl` is closed;
* `period_Fl_eq`: a change inside a box does not change the periods. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxReach
open Function Finset Cochain
open YangMills.LocalBox
open scoped Quaternion

variable {l : ℕ+}

instance : NeZero l.val := ⟨l.ne_zero⟩

abbrev Cl (l : ℕ+) := Co Axis l.val

theorem sh_eq (x : Site l) (a : Axis) : sh (n := l.val) x a = x + Pi.single a 1 := by
  funext b; by_cases h : b = a
  · subst h; simp [sh]
  · simp [sh, h]

/-! ## Signs -/

theorem exists_neg : ∃ m : SU, quat m = -1 := exists_quat (by simp)

/-- `1` or `-1`. -/
def sg (z : ZMod 2) : SU := if z = 0 then 1 else exists_neg.choose

theorem quat_sg (z : ZMod 2) : quat (sg z) = if z = 0 then 1 else -1 := by
  unfold sg; split_ifs
  · exact quat_one
  · exact exists_neg.choose_spec

theorem sg_add (z w : ZMod 2) : sg (z + w) = sg z * sg w := quat_inj (by
  rw [quat_mul, quat_sg, quat_sg, quat_sg]
  revert z w
  have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  intro z w
  rcases this z with rfl | rfl <;> rcases this w with rfl | rfl <;> simp [show (1 : ZMod 2) + 1 = 0 from rfl])

theorem sg_comm (z : ZMod 2) (u : SU) : sg z * u = u * sg z := quat_inj (by
  rw [quat_mul, quat_mul, quat_sg]; split_ifs <;> simp)

theorem sg_inv (z : ZMod 2) : (sg z)⁻¹ = sg z := by
  rw [inv_eq_iff_mul_eq_one, ← sg_add, two]; simp [sg]

/-- Change of signs by a 1-cochain. -/
def tw (τ : Cl l) (u : Site l × Axis → SU) : Site l × Axis → SU := fun e => sg (τ e.1 {e.2}) * u e

theorem d_pair (τ : Cl l) (x : Site l) {a b : Axis} (hab : a ≠ b) :
    d τ x {a, b} = τ x {a} + τ (x + Pi.single a 1) {b} + τ (x + Pi.single b 1) {a} + τ x {b} := by
  have h1 : ({a, b} : Finset Axis).erase a = {b} := by ext c; simp; aesop
  have h2 : ({a, b} : Finset Axis).erase b = {a} := by ext c; simp; aesop
  rw [d, sum_pair hab, h1, h2, sh_eq, sh_eq]; ring

theorem plaq_tw (τ : Cl l) (u : Site l × Axis → SU) (p : Site l × Directions) :
    coverPlaq (tw τ u) p = sg (d τ p.1 {p.2.val.1, p.2.val.2}) * coverPlaq u p := by
  rw [d_pair τ p.1 p.2.2.ne]
  simp only [coverPlaq, tw, mul_inv_rev, sg_inv, sg_add]
  generalize u (p.1, p.2.val.1) = A
  generalize u (p.1 + Pi.single p.2.val.1 1, p.2.val.2) = B
  generalize u (p.1 + Pi.single p.2.val.2 1, p.2.val.1) = C
  generalize u (p.1, p.2.val.2) = E
  have c := sg_comm
  generalize τ p.1 {p.2.val.1} = z1
  generalize τ (p.1 + Pi.single p.2.val.1 1) {p.2.val.2} = z2
  generalize τ (p.1 + Pi.single p.2.val.2 1) {p.2.val.1} = z3
  generalize τ p.1 {p.2.val.2} = z4
  calc sg z1 * A * (sg z2 * B * (C⁻¹ * sg z3 * (E⁻¹ * sg z4))) =
      sg z1 * (A * sg z2) * B * (C⁻¹ * sg z3) * (E⁻¹ * sg z4) := by group
    _ = sg z1 * (sg z2 * A) * B * (sg z3 * C⁻¹) * (sg z4 * E⁻¹) := by rw [c z2, c z3, c z4]
    _ = sg z1 * sg z2 * (A * B * sg z3) * (C⁻¹ * sg z4) * E⁻¹ := by group
    _ = sg z1 * sg z2 * (sg z3 * (A * B)) * (sg z4 * C⁻¹) * E⁻¹ := by rw [c z3, c z4]
    _ = sg z1 * sg z2 * sg z3 * (A * B * sg z4) * C⁻¹ * E⁻¹ := by group
    _ = sg z1 * sg z2 * sg z3 * (sg z4 * (A * B)) * C⁻¹ * E⁻¹ := by rw [c z4]
    _ = _ := by group

/-- The signs of the traces. -/
def sgn (u : Site l × Axis → SU) : Cl l := fun x A =>
  if ∃ p : Directions, A = {p.val.1, p.val.2} ∧ (quat (coverPlaq u (x, p))).re < 0 then 1 else 0

theorem pair_inj {p q : Directions} (h : ({p.val.1, p.val.2} : Finset Axis) = {q.val.1, q.val.2}) : p = q := by
  revert p q; decide

theorem sgn_pair (u : Site l × Axis → SU) (x : Site l) (p : Directions) :
    sgn u x {p.val.1, p.val.2} = if (quat (coverPlaq u (x, p))).re < 0 then 1 else 0 := by
  unfold sgn
  congr 1
  exact propext ⟨fun ⟨q, h, h'⟩ => pair_inj h ▸ h', fun h => ⟨p, rfl, h⟩⟩

theorem sgn_deg (u : Site l × Axis → SU) : Deg 2 (sgn u) := fun x A h => by
  unfold sgn at h
  split_ifs at h with h1
  · obtain ⟨p, rfl, -⟩ := h1
    rw [card_pair p.2.ne]; rfl
  · exact absurd rfl h

theorem deg_two {ω : Cl l} (h : Deg 2 ω) {x : Site l} {A : Finset Axis} (hA : ω x A ≠ 0) :
    ∃ p : Directions, A = {p.val.1, p.val.2} := by
  have h2 : #A = 2 := by exact_mod_cast h x A hA
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨⟨(a, b), h⟩, rfl⟩
  · exact ⟨⟨(b, a), h⟩, pair_comm _ _⟩

theorem sgn_tw (τ : Cl l) (u : Site l × Axis → SU) (x : Site l) (p : Directions)
    (h : (quat (coverPlaq u (x, p))).re ≠ 0) :
    sgn (tw τ u) x {p.val.1, p.val.2} = sgn u x {p.val.1, p.val.2} + d τ x {p.val.1, p.val.2} := by
  rw [sgn_pair, sgn_pair, plaq_tw, quat_mul, quat_sg]
  have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases this (d τ x {p.val.1, p.val.2}) with h1 | h1 <;> simp only [h1]
  · simp
  · rcases lt_or_gt_of_ne h with h2 | h2
    · simp [h2, not_lt.2 h2.le, show (1 : ZMod 2) + 1 = 0 from rfl]
    · simp [h2, not_lt.2 h2.le]

/-! ## Lifts -/

variable {g : GaugeGroup}

/-- Two lifts differ by signs. -/
theorem exists_tw (κ : DoubleCover g) {u u' : Site l × Axis → SU} (h : ∀ e, κ.π (u e) = κ.π (u' e)) :
    ∃ τ : Cl l, u' = tw τ u := by
  classical
  have h1 : ∀ e, quat (u' e * (u e)⁻¹) = 1 ∨ quat (u' e * (u e)⁻¹) = -1 := fun e => by
    have h2 : κ.π (u' e * (u e)⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    generalize u' e * (u e)⁻¹ = w at h2 ⊢
    rcases (κ.kernel _).1 h2 with h3 | h3
    · have h4 : SO3.mat w = (1 : Matrix (Fin 2) (Fin 2) ℂ) := h3
      left; ext <;> simp [quat, h4]
    · have h4 : SO3.mat w = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := h3
      right; ext <;> simp [quat, h4]
  refine ⟨fun x A => if ∃ a, A = {a} ∧ quat (u' (x, a) * (u (x, a))⁻¹) ≠ 1 then 1 else 0, funext fun e => ?_⟩
  obtain ⟨x, a⟩ := e
  have h2 : (∃ b, ({a} : Finset Axis) = {b} ∧ quat (u' (x, b) * (u (x, b))⁻¹) ≠ 1) ↔
      quat (u' (x, a) * (u (x, a))⁻¹) ≠ 1 :=
    ⟨fun ⟨b, hb, h⟩ => singleton_injective hb ▸ h, fun h => ⟨a, rfl, h⟩⟩
  simp only [tw, h2]
  have h3 : u' (x, a) * (u (x, a))⁻¹ = sg (if quat (u' (x, a) * (u (x, a))⁻¹) ≠ 1 then 1 else 0) := quat_inj (by
    rw [quat_sg]
    rcases h1 (x, a) with h4 | h4
    · simp [h4]
    · have h5 : (-1 : ℍ) ≠ 1 := fun h => by have := congrArg QuaternionAlgebra.re h; norm_num at this
      simp [h4, h5])
  rw [← h3, inv_mul_cancel_right]

/-- A fixed lift of each element. -/
def lft (κ : DoubleCover g) (U : Configuration g l) : Site l × Axis → SU := fun e => (κ.surj (U e)).choose
theorem lft_spec (κ : DoubleCover g) (U : Configuration g l) (e : Site l × Axis) : κ.π (lft κ U e) = U e :=
  (κ.surj (U e)).choose_spec

/-- The other three axes. -/
abbrev co3 (k : Axis) : Finset Axis := {k}ᶜ

theorem mem_faces_of {x : Site l} {k a : Axis} {p : Directions} (ha : a ∈ co3 k)
    (hp : ({p.val.1, p.val.2} : Finset Axis) = (co3 k).erase a) :
    (x, p) ∈ faces (x, k) ∧ (x + Pi.single a 1, p) ∈ faces (x, k) := by
  have h : ∀ (k a : Axis) (p : Directions), a ∈ co3 k → ({p.val.1, p.val.2} : Finset Axis) = (co3 k).erase a →
      p.val.1 ≠ k ∧ p.val.2 ≠ k ∧ a ≠ k ∧ a ≠ p.val.1 ∧ a ≠ p.val.2 := by decide
  obtain ⟨h1, h2, h3, h4, h5⟩ := h k a p ha hp
  exact ⟨⟨h1, h2, Or.inl rfl⟩, ⟨h1, h2, Or.inr ⟨a, h3, h4, h5, rfl⟩⟩⟩

theorem exists_dir {k a : Axis} (ha : a ∈ co3 k) : ∃ p : Directions, ({p.val.1, p.val.2} : Finset Axis) = (co3 k).erase a := by
  revert k a; decide

theorem d_congr_cube {ω η : Cl l} {x : Site l} {k : Axis}
    (h : ∀ p : Site l × Directions, p ∈ faces (x, k) → ω p.1 {p.2.val.1, p.2.val.2} = η p.1 {p.2.val.1, p.2.val.2}) :
    d ω x (co3 k) = d η x (co3 k) := by
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨p, hp⟩ := exists_dir ha
  obtain ⟨h1, h2⟩ := mem_faces_of (x := x) ha hp
  rw [← hp, sh_eq, h _ h1, h _ h2]

/-- **A clean cube**: large traces, and the signs are closed. -/
theorem sgn_clean (κ : DoubleCover g) {δ : ℝ} (hδ : δ ≤ 2) {U : Configuration g l} {x : Site l} {k : Axis}
    (h : U ∈ clean (κ.coverAt δ) (x, k)) {u : Site l × Axis → SU} (hu : ∀ e, κ.π (u e) = U e) :
    (∀ p ∈ faces (x, k), 1 - δ / 2 < |(quat (coverPlaq u p)).re|) ∧ d (sgn u) x (co3 k) = 0 := by
  obtain ⟨u', hu', hn⟩ := h
  have hu'' : ∀ e, κ.π (u' e) = U e := hu'
  obtain ⟨τ, rfl⟩ := exists_tw κ (u := u') (u' := u) fun e => (hu'' e).trans (hu e).symm
  have hp : ∀ p ∈ faces (x, k), 1 - δ / 2 < (quat (coverPlaq u' p)).re := fun p hp => by
    have h1 : 2 - δ < ((coverPlaq u' p : SU).val.val.trace).re := hn p hp
    rw [trace_eq] at h1; linarith
  constructor
  · intro p hp'
    have h1 := hp p hp'
    rw [plaq_tw, quat_mul, quat_sg]
    split_ifs
    · rw [one_mul]; exact h1.trans_le (le_abs_self _)
    · rw [neg_one_mul, Quaternion.re_neg, abs_neg]; exact h1.trans_le (le_abs_self _)
  · have : d (sgn (tw τ u')) x (co3 k) = d (d τ) x (co3 k) := d_congr_cube fun p hp' => by
      have h1 := hp p hp'
      rw [sgn_tw τ u' p.1 p.2 (by linarith), sgn_pair, if_neg (by linarith), zero_add]
    rw [this, d_d]; rfl

/-! ## Connected parts -/

abbrev Cube (l : ℕ+) := Site l × Axis

theorem Conn.symm {A : Set (Cube l)} {c c' : Cube l} (h : Conn A c c') : Conn A c' c := by
  induction h with
  | refl => exact .refl
  | tail _ h' ih =>
    refine Relation.ReflTransGen.head ⟨h'.2.1, h'.1, ?_⟩ ih
    obtain ⟨z, h1, h2⟩ := h'.2.2; exact ⟨z, h2, h1⟩

/-- The connected part of a cube. -/
def part' (B : Set (Cube l)) (c : Cube l) : Finset (Cube l) := by classical exact univ.filter (Conn B c)

theorem mem_part' {B : Set (Cube l)} {c c' : Cube l} : c' ∈ part' B c ↔ Conn B c c' := by simp [part']

theorem Conn.mem {B : Set (Cube l)} {c c' : Cube l} (hc : c ∈ B) (h : Conn B c c') : c' ∈ B := by
  cases h with
  | refl => exact hc
  | tail _ h' => exact h'.2.1

/-- The connected parts of `B`. -/
def parts (B : Set (Cube l)) : Finset (Finset (Cube l)) := by classical exact (univ.filter (· ∈ B)).image (part' B)

theorem mem_parts {B : Set (Cube l)} {K : Finset (Cube l)} : K ∈ parts B ↔ ∃ c ∈ B, part' B c = K := by
  simp [parts]

theorem part_eq {B : Set (Cube l)} {K : Finset (Cube l)} (hK : K ∈ parts B) {c : Cube l} (hc : c ∈ K) :
    c ∈ B ∧ part' B c = K := by
  obtain ⟨c0, h0, rfl⟩ := mem_parts.1 hK
  have h1 := mem_part'.1 hc
  refine ⟨h1.mem h0, ?_⟩
  ext c'
  rw [mem_part', mem_part']
  exact ⟨fun h => h1.trans h, fun h => h1.symm.trans h⟩

/-- The extent of a set of cubes. -/
def diam (K : Finset (Cube l)) : ℕ := (K ×ˢ K ×ˢ univ).sup fun q => cdist (q.1.1 q.2.2) (q.2.1.1 q.2.2)

theorem le_diam {K : Finset (Cube l)} {c c' : Cube l} (hc : c ∈ K) (hc' : c' ∈ K) (a : Axis) :
    cdist (c.1 a) (c'.1 a) ≤ diam K :=
  le_sup (f := fun q : Cube l × Cube l × Axis => cdist (q.1.1 q.2.2) (q.2.1.1 q.2.2))
    (mem_product.2 ⟨hc, mem_product.2 ⟨hc', mem_univ a⟩⟩ : (c, c', a) ∈ K ×ˢ K ×ˢ univ)

theorem diam_lt {K : Finset (Cube l)} {n : ℕ} (hn : 0 < n) (h : ∀ c ∈ K, ∀ c' ∈ K, ∀ a, cdist (c.1 a) (c'.1 a) < n) :
    diam K < n := (Finset.sup_lt_iff hn).2 fun q hq => by
  obtain ⟨h1, h2⟩ := mem_product.1 hq
  exact h _ h1 _ (mem_product.1 h2).1 _

/-- The part of a 3-cochain on the cubes of `K`. -/
def onK (K : Finset (Cube l)) (ω : Cl l) : Cl l := by
  classical exact fun x A => if ∃ k, A = co3 k ∧ (x, k) ∈ K then ω x A else 0

theorem onK_co3 (K : Finset (Cube l)) (ω : Cl l) (x : Site l) (k : Axis) [Decidable ((x, k) ∈ K)] :
    onK K ω x (co3 k) = if (x, k) ∈ K then ω x (co3 k) else 0 := by
  classical
  have : (∃ k', co3 k = co3 k' ∧ (x, k') ∈ K) ↔ (x, k) ∈ K :=
    ⟨fun ⟨k', h, h'⟩ => by rwa [singleton_injective (compl_injective h)], fun h => ⟨k, rfl, h⟩⟩
  simp only [onK, this]

theorem deg_three {ω : Cl l} (h : Deg 3 ω) {x : Site l} {A : Finset Axis} (hA : ω x A ≠ 0) : ∃ k, A = co3 k := by
  have h3 : #A = 3 := by exact_mod_cast h x A hA
  have : #Aᶜ = 1 := by rw [card_compl, h3]; rfl
  obtain ⟨k, hk⟩ := card_eq_one.1 this
  exact ⟨k, by rw [co3, ← hk, compl_compl]⟩

theorem d_deg {ω : Cl l} {k : ℤ} (h : Deg k ω) : Deg (k + 1) (d ω) := fun x A hA => by
  obtain ⟨a, ha, h1⟩ := exists_ne_zero_of_sum_ne_zero hA
  have h2 := card_erase_add_one ha
  by_cases h3 : ω x (A.erase a) = 0
  · have := h _ _ (fun h4 => h1 (by rw [h3, h4, add_zero]) : ω (sh x a) (A.erase a) ≠ 0)
    omega
  · have := h _ _ h3; omega

theorem onK_deg (K : Finset (Cube l)) {ω : Cl l} (h : Deg 3 ω) : Deg 3 (onK K ω) := fun x A hA => by
  classical
  unfold onK at hA; split_ifs at hA
  · exact h x A hA
  · exact absurd rfl hA

/-- Cubes of one 4-cell touch. -/
theorem touch_cell (x : Site l) (a b : Axis) {y y' : Site l} (hy : y = x ∨ y = x + Pi.single a 1)
    (hy' : y' = x ∨ y' = x + Pi.single b 1) : Touch (y, a) (y', b) := ⟨x, hy, hy'⟩

/-- The part of `d ω` on one connected part is closed. -/
theorem d_onK {B : Set (Cube l)} {ω : Cl l} (hω : Deg 2 ω) (hB : ∀ x k, (x, k) ∉ B → d ω x (co3 k) = 0)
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
    rw [hco, sh_eq, onK_co3, onK_co3, if_neg (hex b x (Or.inl rfl)), if_neg (hex b _ (Or.inr rfl)), add_zero]

/-! ## Filling in boxes -/

/-- The box around a set of cubes: centre one of them. -/
def ctr (K : Finset (Cube l)) : Site l := if h : K.Nonempty then h.choose.1 else 0

/-- Supported around `K`. -/
def Around (K : Finset (Cube l)) (η : Cl l) : Prop := ∀ x A, η x A ≠ 0 → ∀ a, cdist (x a) (ctr K a) ≤ diam K + 1

theorem val_of_cdist {x c : ZMod l.val} {r : ℕ} (h : cdist x c ≤ r) (hr : 2 * r + 1 < l.val) :
    (x - (c - (r + 1 : ℕ))).val < 2 * r + 2 ∧ 0 < (x - (c - (r + 1 : ℕ))).val := by
  obtain ⟨m, hm⟩ : ∃ m, m = (x - c).valMinAbs := ⟨_, rfl⟩
  have h1 : m.natAbs ≤ r := hm ▸ h
  have h2 : x - (c - (r + 1 : ℕ)) = ((m + (r + 1 : ℕ)).toNat : ℕ) := by
    have h3 : ((m + (r + 1 : ℕ)).toNat : ℤ) = m + (r + 1 : ℕ) := Int.toNat_of_nonneg (by omega)
    have h4 := congrArg (Int.cast (R := ZMod l.val)) h3
    rw [Int.cast_natCast] at h4
    rw [h4]; push_cast; rw [hm, ZMod.coe_valMinAbs]; ring
  rw [h2, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem cdist_of_val {x c : ZMod l.val} {r : ℕ} (h : (x - (c - (r + 1 : ℕ))).val < 2 * r + 2) : cdist x c ≤ r + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, m = (x - (c - (r + 1 : ℕ))).val := ⟨_, rfl⟩
  refine (cdist_le_of_eq (m := (m : ℤ) - (r + 1 : ℕ)) ?_).trans (by omega)
  have : ((m : ℕ) : ZMod l.val) = x - (c - (r + 1 : ℕ)) := by rw [hm, ZMod.natCast_zmod_val]
  push_cast at this ⊢; rw [this]; ring

theorem exists_fill {B : Set (Cube l)} {ω : Cl l} (hω : Deg 2 ω) (hB : ∀ x k, (x, k) ∉ B → d ω x (co3 k) = 0)
    {K : Finset (Cube l)} (hK : K ∈ parts B) (hd : 2 * diam K + 2 < l.val) :
    ∃ q : Cl l, Deg 2 q ∧ Around K q ∧ d q = onK K (d ω) := by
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
def Q (K : Finset (Cube l)) (m : Cl l) : Cl l := by
  classical exact if h : ∃ q : Cl l, Deg 2 q ∧ Around K q ∧ d q = m then h.choose else 0

theorem Q_deg (K : Finset (Cube l)) (m : Cl l) : Deg 2 (Q K m) := by
  unfold Q; split_ifs with h
  · exact h.choose_spec.1
  · exact fun x A h => absurd rfl h

theorem Q_around (K : Finset (Cube l)) (m : Cl l) : Around K (Q K m) := by
  unfold Q; split_ifs with h
  · exact h.choose_spec.2.1
  · exact fun x A h => absurd rfl h

/-- The signs, made closed. -/
def Fl (B : Set (Cube l)) (ω : Cl l) : Cl l := ω + ∑ K ∈ parts B, Q K (onK K (d ω))

theorem deg_sum {J : Type*} (s : Finset J) {k : ℤ} {f : J → Cl l} (h : ∀ j ∈ s, Deg k (f j)) : Deg k (∑ j ∈ s, f j) := by
  intro x A hA
  rw [Finset.sum_apply, Finset.sum_apply] at hA
  obtain ⟨j, hj, h1⟩ := exists_ne_zero_of_sum_ne_zero hA
  exact h j hj x A h1

theorem Fl_deg (B : Set (Cube l)) {ω : Cl l} (h : Deg 2 ω) : Deg 2 (Fl B ω) := h.add (deg_sum _ fun _ _ => Q_deg _ _)

theorem d_Fl {B : Set (Cube l)} {ω : Cl l} (hω : Deg 2 ω) (hB : ∀ x k, (x, k) ∉ B → d ω x (co3 k) = 0)
    (hd : ∀ K ∈ parts B, 2 * diam K + 2 < l.val) : d (Fl B ω) = 0 := by
  classical
  have h1 : ∀ K ∈ parts B, d (Q K (onK K (d ω))) = onK K (d ω) := fun K hK => by
    have h := exists_fill hω hB hK (hd K hK)
    unfold Q; rw [dif_pos h]; exact h.choose_spec.2.2
  rw [Fl, d_add, d_sum, sum_congr rfl h1]
  funext x A
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, Pi.zero_apply, Pi.zero_apply]
  by_cases h0 : d ω x A = 0
  · rw [h0, zero_add]
    refine sum_eq_zero fun K _ => ?_
    unfold onK; rw [h0]; split_ifs <;> rfl
  · obtain ⟨k, rfl⟩ := deg_three (d_deg hω) h0
    have hb : (x, k) ∈ B := by by_contra h; exact h0 (hB x k h)
    rw [sum_eq_single (part' B (x, k)) (fun K hK hne => ?_) (fun h => absurd (mem_parts.2 ⟨_, hb, rfl⟩) h), onK_co3,
      if_pos (mem_part'.2 .refl), two]
    rw [onK_co3, if_neg fun h => hne (part_eq hK h).2.symm]

/-! ## Invariance -/

/-- **A change inside a box does not change the flux.** `near` is the set of cubes that may feel the change. -/
theorem period_Fl_eq {B B' : Set (Cube l)} {ω ω' : Cl l} (hω : Deg 2 ω) (hω' : Deg 2 ω')
    (hB : ∀ x k, (x, k) ∉ B → d ω x (co3 k) = 0) (hB' : ∀ x k, (x, k) ∉ B' → d ω' x (co3 k) = 0) {n : ℕ}
    (hd : ∀ K ∈ parts B, diam K < n) (hd' : ∀ K ∈ parts B', diam K < n) (hn : 2 * n + 2 < l.val)
    {z : Site l} {ℓ : ℕ} (hℓ : ℓ < l.val) (near : Set (Cube l))
    (h1 : ∀ x A, ω x A ≠ ω' x A → Inside (n := l.val) z ℓ x A)
    (h2 : ∀ c, c ∉ near → (c ∈ B ↔ c ∈ B')) (h2' : ∀ x k, (x, k) ∉ near → d ω x (co3 k) = d ω' x (co3 k))
    (h3 : ∀ c ∈ near, ∀ c', Touch c c' ∨ c' = c → ∀ y : Site l, (∀ a, cdist (y a) (c'.1 a) ≤ 2 * n) →
      ∀ A, Inside (n := l.val) z ℓ y A) (S : Finset Axis) : period (Fl B ω) S = period (Fl B' ω') S := by
  classical
  have half : ∀ {B B' : Set (Cube l)} {ω ω' : Cl l}, (∀ c, c ∉ near → (c ∈ B ↔ c ∈ B')) →
      (∀ x k, (x, k) ∉ near → d ω x (co3 k) = d ω' x (co3 k)) → Deg 2 ω → Deg 2 ω' → (∀ K ∈ parts B, diam K < n) →
      ∀ K ∈ parts B, (K ∈ parts B' ∧ onK K (d ω) = onK K (d ω')) ∨
        ∀ m x A, Q K m x A ≠ 0 → Inside (n := l.val) z ℓ x A := by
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
  have hc : d (Fl B ω + Fl B' ω') = 0 := by
    rw [d_add, d_Fl hω hB fun K hK => by have := hd K hK; omega, d_Fl hω' hB' fun K hK => by have := hd' K hK; omega, add_zero]
  have hs : ∀ x A, (Fl B ω + Fl B' ω') x A ≠ 0 → Inside (n := l.val) z ℓ x A := by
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
    rw [Pi.add_apply, Pi.add_apply, Fl, Fl, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_apply, Finset.sum_apply, e0, e1, two]
  have h := box_period hℓ (by simp : (2 : ℤ) < Fintype.card Axis) ((Fl_deg B hω).add (Fl_deg B' hω')) hc hs S
  rw [period_add] at h
  exact CharTwo.add_eq_zero.1 h

end YangMills.FluxReach

#print axioms YangMills.FluxReach.d_Fl
#print axioms YangMills.FluxReach.period_Fl_eq
