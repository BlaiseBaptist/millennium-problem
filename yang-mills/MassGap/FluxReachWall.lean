import MassGap.FluxReachSphere

/-! # A gauge with small links on the walls of a grid

A connection `w` with values in `SU(2) × SU(2)` acts on `SU(2)` by `x ↦ a x b⁻¹`. The torus is cut by hyperplanes at
distances between `M` and `2 M` (`Grid`). `exists_section`: if all plaquettes of `w` on a 3-dimensional face are within `η` of `±1`,
then `h x` is close to `w (x, a) • h (x + a)` on all links of this face. One `h` serves all good faces. Nothing is
claimed inside the 4-dimensional blocks: there an instanton can be an obstruction. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxReach
open Function Finset
open YangMills.LocalBox
open scoped Quaternion

/-! ## Pairs up to a common sign -/

abbrev W := SU × SU

/-- The distance of a pair to `±(1, 1)`. -/
def nu (w : W) : ℝ := min (‖quat w.1 - 1‖ + ‖quat w.2 - 1‖) (‖quat w.1 + 1‖ + ‖quat w.2 + 1‖)

/-- The action on `SU(2)`. -/
def act (w : W) (x : SU) : SU := w.1 * x * w.2⁻¹

theorem act_mul (w w' : W) (x : SU) : act (w * w') x = act w (act w' x) := by
  simp only [act, Prod.fst_mul, Prod.snd_mul, mul_inv_rev]; group

theorem act_one (x : SU) : act 1 x = x := by simp [act]

theorem act_inv (w : W) (x : SU) : act w (act w⁻¹ x) = x := by rw [← act_mul, mul_inv_cancel, act_one]

theorem dist_act (w : W) (x y : SU) : dist (quat (act w x)) (quat (act w y)) = dist (quat x) (quat y) := by
  rw [act, act, dist_mul_right', dist_mul_left']

theorem quat_inv_sub (u : SU) : ‖quat u⁻¹ - 1‖ = ‖quat u - 1‖ ∧ ‖quat u⁻¹ + 1‖ = ‖quat u + 1‖ := by
  have h := quat_inv_mul u
  constructor
  · have : quat u⁻¹ - 1 = - (quat u⁻¹ * (quat u - 1)) := by rw [mul_sub, h, mul_one]; abel
    rw [this, norm_neg, norm_mul, norm_quat, one_mul]
  · have : quat u⁻¹ + 1 = quat u⁻¹ * (quat u + 1) := by rw [mul_add, h, mul_one]; abel
    rw [this, norm_mul, norm_quat, one_mul]

theorem nu_nonneg (w : W) : 0 ≤ nu w := le_min (by positivity) (by positivity)

theorem nu_one : nu 1 = 0 := le_antisymm ((min_le_left _ _).trans (by simp [quat_one])) (nu_nonneg _)

theorem nu_inv (w : W) : nu w⁻¹ = nu w := by
  simp only [nu, Prod.fst_inv, Prod.snd_inv, (quat_inv_sub _).1, (quat_inv_sub _).2]

theorem nu_mul (w w' : W) : nu (w * w') ≤ nu w + nu w' := by
  have k1 : ∀ a b : SU, ‖quat (a * b) - 1‖ ≤ ‖quat a - 1‖ + ‖quat b - 1‖ := fun a b => by
    have : quat (a * b) - 1 = quat a * (quat b - 1) + (quat a - 1) := by rw [quat_mul]; noncomm_ring
    rw [this]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_quat, one_mul, add_comm]
  have k2 : ∀ a b : SU, ‖quat (a * b) + 1‖ ≤ ‖quat a - 1‖ + ‖quat b + 1‖ := fun a b => by
    have : quat (a * b) + 1 = quat a * (quat b + 1) - (quat a - 1) := by rw [quat_mul]; noncomm_ring
    rw [this]; refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_quat, one_mul, add_comm]
  have k3 : ∀ a b : SU, ‖quat (a * b) + 1‖ ≤ ‖quat a + 1‖ + ‖quat b - 1‖ := fun a b => by
    have : quat (a * b) + 1 = quat a * (quat b - 1) + (quat a + 1) := by rw [quat_mul]; noncomm_ring
    rw [this]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_quat, one_mul, add_comm]
  have k4 : ∀ a b : SU, ‖quat (a * b) - 1‖ ≤ ‖quat a + 1‖ + ‖quat b + 1‖ := fun a b => by
    have : quat (a * b) - 1 = quat a * (quat b + 1) - (quat a + 1) := by rw [quat_mul]; noncomm_ring
    rw [this]; refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_quat, one_mul, add_comm]
  obtain ⟨a, b⟩ := w
  obtain ⟨c, e⟩ := w'
  simp only [nu, Prod.mk_mul_mk]
  have a1 := k1 a c; have a2 := k1 b e; have b1 := k2 a c; have b2 := k2 b e
  have c1 := k3 a c; have c2 := k3 b e; have d1 := k4 a c; have d2 := k4 b e
  rcases min_choice (‖quat a - 1‖ + ‖quat b - 1‖) (‖quat a + 1‖ + ‖quat b + 1‖) with h | h <;>
    rcases min_choice (‖quat c - 1‖ + ‖quat e - 1‖) (‖quat c + 1‖ + ‖quat e + 1‖) with h' | h' <;> rw [h, h']
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

theorem nu_conj (w w' : W) : nu (w * w' * w⁻¹) = nu w' := by
  have k : ∀ a b : SU, ‖quat (a * b * a⁻¹) - 1‖ = ‖quat b - 1‖ ∧ ‖quat (a * b * a⁻¹) + 1‖ = ‖quat b + 1‖ := by
    intro a b
    have h := quat_mul_inv a
    constructor
    · have : quat (a * b * a⁻¹) - 1 = quat a * (quat b - 1) * quat a⁻¹ := by
        rw [quat_mul, quat_mul, mul_sub, sub_mul, mul_one, h]
      rw [this, norm_mul, norm_mul, norm_quat, norm_quat, one_mul, mul_one]
    · have : quat (a * b * a⁻¹) + 1 = quat a * (quat b + 1) * quat a⁻¹ := by
        rw [quat_mul, quat_mul, mul_add, add_mul, mul_one, h]
      rw [this, norm_mul, norm_mul, norm_quat, norm_quat, one_mul, mul_one]
  simp only [nu, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, (k _ _).1, (k _ _).2]

theorem dist_act_le (w : W) (x : SU) : dist (quat (act w x)) (quat x) ≤ nu w := by
  rw [dist_eq_norm]
  have h2 := quat_inv_sub w.2
  refine le_min ?_ ?_
  · have : quat (act w x) - quat x = (quat w.1 - 1) * quat x * quat w.2⁻¹ + quat x * (quat w.2⁻¹ - 1) := by
      rw [act, quat_mul, quat_mul]; noncomm_ring
    rw [this]; refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_quat, one_mul, mul_one, h2.1]; exact le_rfl
  · have : quat (act w x) - quat x = (quat w.1 + 1) * quat x * quat w.2⁻¹ - quat x * (quat w.2⁻¹ + 1) := by
      rw [act, quat_mul, quat_mul]; noncomm_ring
    rw [this]; refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_quat, one_mul, mul_one, h2.2]; exact le_rfl

theorem dist_act_act (w w' : W) (x : SU) : dist (quat (act w x)) (quat (act w' x)) ≤ nu (w * w'⁻¹) := by
  have : act w x = act (w * w'⁻¹) (act w' x) := by rw [← act_mul, inv_mul_cancel_right]
  rw [this]; exact dist_act_le _ _

/-! ## Transport from the corner of a box -/

abbrev Ix := Axis → ℕ

/-- One step in a box. -/
def up (i : Ix) (a : Axis) : Ix := update i a (i a + 1)
def down (i : Ix) (a : Axis) : Ix := update i a (i a - 1)

theorem up_down {i : Ix} {a : Axis} (h : i a ≠ 0) : up (down i a) a = i := by
  simp [up, down, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]

theorem down_up (i : Ix) (a : Axis) : down (up i a) a = i := by simp [up, down]

theorem up_comm (i : Ix) (a b : Axis) : up (up i a) b = up (up i b) a := by
  by_cases h : a = b
  · rw [h]
  · funext c; simp only [up, update_apply]
    by_cases h1 : c = a <;> by_cases h2 : c = b <;> simp_all

theorem sum_up (i : Ix) (a : Axis) : ∑ b, up i a b = ∑ b, i b + 1 := by
  rw [up, sum_update_of_mem (mem_univ a), ← add_sum_erase univ i (mem_univ a), sdiff_singleton_eq_erase]; omega

/-- The last axis with a nonzero coordinate. -/
theorem exists_last {i : Ix} (h : i ≠ 0) : ∃ a, i a ≠ 0 ∧ ∀ b, a < b → i b = 0 := by
  have hne : (univ.filter fun a => i a ≠ 0).Nonempty := by
    obtain ⟨a, ha⟩ := ne_iff.1 h; exact ⟨a, by simpa using ha⟩
  refine ⟨_, (mem_filter.1 (max'_mem _ hne)).2, fun b hb => ?_⟩
  by_contra hn
  exact absurd (le_max' _ b (by simpa using hn)) (not_le.2 hb)

def last (i : Ix) : Axis := if h : i ≠ 0 then (exists_last h).choose else 0

theorem last_eq {i : Ix} {a : Axis} (h0 : i a ≠ 0) (h : ∀ b, a < b → i b = 0) : last i = a := by
  have hi : i ≠ 0 := fun h => h0 (by rw [h]; rfl)
  rw [last, dif_pos hi]
  obtain ⟨h1, h2⟩ := (exists_last hi).choose_spec
  rcases lt_trichotomy (exists_last hi).choose a with h3 | h3 | h3
  · exact absurd (h2 a h3) h0
  · exact h3
  · exact absurd (h _ h3) h1

section Transport
variable {l : ℕ+}

/-- The site with coordinates `i` in the box with corner `z`. -/
def pt (z : Site l) (i : Ix) : Site l := fun a => z a + (i a : ZMod l.val)

theorem pt_up (z : Site l) (i : Ix) (a : Axis) : pt z (up i a) = pt z i + Pi.single a 1 := by
  funext b
  by_cases h : b = a
  · subst h; simp [pt, up, add_assoc]
  · simp [pt, up, h]

theorem pt_add (z : Site l) (i j : Ix) : pt (pt z i) j = pt z (i + j) := by
  funext b; simp [pt, add_assoc]

def trN (w : Site l × Axis → W) (z : Site l) : ℕ → Ix → W
  | 0, _ => 1
  | n + 1, i => trN w z n (down i (last i)) * w (pt z (down i (last i)), last i)

/-- Transport from the corner `z`: along the axis `0` first, then `1`, `2`, `3`. -/
def tr (w : Site l × Axis → W) (z : Site l) (i : Ix) : W := trN w z (∑ b, i b) i

variable (w : Site l × Axis → W) (z : Site l)

theorem tr_zero : tr w z 0 = 1 := by simp [tr, trN]

theorem tr_up {i : Ix} {a : Axis} (h : ∀ b, a < b → i b = 0) : tr w z (up i a) = tr w z i * w (pt z i, a) := by
  have hl : last (up i a) = a := last_eq (by simp [up]) fun b hb => by simp [up, hb.ne', h b hb]
  rw [tr, sum_up, trN, hl, down_up]; rfl

/-- The plaquettes of a box are small. -/
def GoodBox (η : ℝ) (I : Finset Axis) (s : Ix) : Prop :=
  ∀ i ∈ Box I s, ∀ a b, ∀ hab : a < b, a ∈ I → b ∈ I → i a < s a → i b < s b →
    nu (coverPlaq w (pt z i, ⟨(a, b), hab⟩)) ≤ η

theorem box_up {I : Finset Axis} {s i : Ix} (hi : i ∈ Box I s) {a : Axis} (ha : a ∈ I) (h : i a < s a) :
    up i a ∈ Box I s := fun b => by
  by_cases hb : b = a
  · subst hb; simp [up]; exact ⟨h, ha⟩
  · simpa [up, hb] using hi b

theorem box_down {I : Finset Axis} {s i : Ix} (hi : i ∈ Box I s) (a : Axis) : down i a ∈ Box I s := fun b => by
  by_cases hb : b = a
  · subst hb; simp only [down, update_self]
    exact ⟨(Nat.sub_le _ _).trans (hi b).1, fun h => by rw [(hi b).2 h]⟩
  · simpa [down, hb] using hi b

variable {w z}

/-- The transport is a gauge in which the links are small. -/
theorem tr_flat {η : ℝ} (hη : 0 ≤ η) {I : Finset Axis} {s : Ix} (hg : GoodBox w z η I s) : ∀ (n : ℕ) (i : Ix) (a : Axis),
    (∑ b ∈ univ.filter (a < ·), i b) ≤ n → i ∈ Box I s → a ∈ I → i a < s a →
      nu (tr w z i * w (pt z i, a) * (tr w z (up i a))⁻¹) ≤ n * η := by
  intro n
  induction n with
  | zero =>
    intro i a hn hi ha h
    rw [tr_up w z fun b hb => by simpa using sum_eq_zero_iff.1 (Nat.le_zero.1 hn) b (by simpa using hb),
      mul_inv_cancel, nu_one]; simp
  | succ n ih =>
    intro i a hn hi ha h
    by_cases h0 : ∀ b, a < b → i b = 0
    · rw [tr_up w z h0, mul_inv_cancel, nu_one]; positivity
    push Not at h0
    obtain ⟨c, hac, hc⟩ := h0
    have hi0 : i ≠ 0 := fun h => hc (by rw [h]; rfl)
    obtain ⟨b, hb, hbl⟩ := exists_last hi0
    have hab : a < b := hac.trans_le (not_lt.1 fun h => hc (hbl c h))
    obtain ⟨j, rfl⟩ : ∃ j, i = up j b := ⟨down i b, (up_down hb).symm⟩
    have hbI : b ∈ I := by by_contra h; exact hb ((hi b).2 h)
    have hj : j ∈ Box I s := by simpa [down_up] using box_down hi b
    have hjb : j b < s b := by have := (hi b).1; simp [up] at this; omega
    have hja : j a < s a := by simpa [up, hab.ne] using h
    have hbl' : ∀ c, b < c → j c = 0 := fun c hc => by simpa [up, hc.ne'] using hbl c hc
    have hsum : ∑ c ∈ univ.filter (a < ·), j c ≤ n := by
      have : ∑ c ∈ univ.filter (a < ·), up j b c = ∑ c ∈ univ.filter (a < ·), j c + 1 := by
        rw [up, sum_update_of_mem (by simpa using hab), ← add_sum_erase _ j (by simpa using hab : b ∈ univ.filter (a < ·)),
          sdiff_singleton_eq_erase]; omega
      omega
    have ih' := ih j a hsum hj ha hja
    have e1 : tr w z (up j b) = tr w z j * w (pt z j, b) := tr_up w z hbl'
    have e2 : tr w z (up (up j b) a) = tr w z (up j a) * w (pt z j + Pi.single a 1, b) := by
      rw [up_comm, tr_up w z fun c hc => by simpa [up, (hab.trans hc).ne'] using hbl' c hc, pt_up]
    have hp := hg j hj a b hab ha hbI hja hjb
    have e3 : tr w z (up j b) * w (pt z (up j b), a) * (tr w z (up (up j b) a))⁻¹ =
        (tr w z j * (coverPlaq w (pt z j, ⟨(a, b), hab⟩))⁻¹ * (tr w z j)⁻¹) *
          (tr w z j * w (pt z j, a) * (tr w z (up j a))⁻¹) := by
      rw [e1, e2, pt_up]; simp only [coverPlaq]; group
    rw [e3]
    refine (nu_mul _ _).trans ?_
    rw [nu_conj, nu_inv]; push_cast; linarith

theorem sum_box {I : Finset Axis} {s i : Ix} {M : ℕ} (hs : ∀ a, s a ≤ 2 * M) (hi : i ∈ Box I s) (S : Finset Axis) :
    ∑ b ∈ S, i b ≤ 8 * M := by
  refine (sum_le_sum_of_subset (subset_univ S)).trans ?_
  have h : ∀ b, i b ≤ 2 * M := fun b => (hi b).1.trans (hs b)
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  rw [Fin.sum_univ_four]; omega

/-- Transport through a corner `j₀` of a face. -/
theorem tr_corner {ε : ℝ} {I : Finset Axis} {s : Ix} (hε : ∀ i ∈ Box I s, ∀ a ∈ I, i a < s a →
      nu (tr w z i * w (pt z i, a) * (tr w z (up i a))⁻¹) ≤ ε) (j : Ix) :
    ∀ (n : ℕ) (i : Ix), ∑ b, i b = n → j + i ∈ Box I s →
      nu (tr w z (j + i) * (tr w z j * tr w (pt z j) i)⁻¹) ≤ n * ε := by
  intro n
  induction n with
  | zero =>
    intro i hn _
    have : i = 0 := by funext b; simpa using sum_eq_zero_iff.1 hn b (mem_univ b)
    rw [this, add_zero, tr_zero, mul_one, mul_inv_cancel, nu_one]; simp
  | succ n ih =>
    intro i hn hi
    have hi0 : i ≠ 0 := fun h => by rw [h] at hn; simp at hn
    obtain ⟨b, hb, hbl⟩ := exists_last hi0
    obtain ⟨k, rfl⟩ : ∃ k, i = up k b := ⟨down i b, (up_down hb).symm⟩
    have hjk : j + up k b = up (j + k) b := by
      funext c; by_cases h : c = b
      · subst h; simp [up, add_assoc]
      · simp [up, h]
    rw [hjk] at hi ⊢
    have hk : j + k ∈ Box I s := by simpa [down_up] using box_down hi b
    have hbI : b ∈ I := by by_contra h; have := (hi b).2 h; simp [up] at this
    have hkb : (j + k) b < s b := by have := (hi b).1; simp only [up, update_self] at this; omega
    have ih' := ih k (by rw [sum_up] at hn; omega) hk
    have h1 := hε _ hk b hbI hkb
    rw [tr_up w (pt z j) fun c hc => by simpa [up, hc.ne'] using hbl c hc, pt_add]
    have e : tr w z (up (j + k) b) * (tr w z j * (tr w (pt z j) k * w (pt z (j + k), b)))⁻¹ =
        (tr w z (j + k) * w (pt z (j + k), b) * (tr w z (up (j + k) b))⁻¹)⁻¹ *
          (tr w z (j + k) * (tr w z j * tr w (pt z j) k)⁻¹) := by group
    rw [e]
    refine (nu_mul _ _).trans ?_
    rw [nu_inv]; push_cast; linarith

end Transport

/-! ## The grid -/

/-- Cuts of a circle into intervals of length between `M` and `2 M`. -/
structure Grid (l : ℕ+) (M : ℕ) where
  cut : ZMod l.val → Prop
  len : ZMod l.val → ℕ
  le_len : ∀ z, cut z → M ≤ len z
  len_le : ∀ z, len z ≤ 2 * M
  next : ∀ z, cut z → cut (z + (len z : ZMod l.val))
  inner : ∀ z, cut z → ∀ i, 0 < i → i < len z → ¬ cut (z + (i : ZMod l.val))
  loc : ∀ x, ∃ z i, cut z ∧ i < len z ∧ x = z + (i : ZMod l.val)

namespace Grid
variable {l : ℕ+} {M : ℕ} (g : Grid l M)

theorem unique {z z' : ZMod l.val} {i i' : ℕ} (hz : g.cut z) (hz' : g.cut z') (hi : i < g.len z) (hi' : i' < g.len z')
    (h : z + (i : ZMod l.val) = z' + (i' : ZMod l.val)) : z = z' ∧ i = i' := by
  have key : ∀ {z z' : ZMod l.val} {i i' : ℕ}, g.cut z → g.cut z' → i < g.len z → i' < g.len z' →
      z + (i : ZMod l.val) = z' + (i' : ZMod l.val) → ¬ i < i' := fun {z z' i i'} hz hz' hi hi' h hlt => by
    refine g.inner z' hz' (i' - i) (by omega) (by omega) ?_
    have : z' + ((i' - i : ℕ) : ZMod l.val) = z := by
      rw [Nat.cast_sub hlt.le, ← add_sub_assoc, ← h]; ring
    rwa [this]
  have e : i = i' := le_antisymm (not_lt.1 (key hz' hz hi' hi h.symm)) (not_lt.1 (key hz hz' hi hi' h))
  subst e
  exact ⟨add_right_cancel h, rfl⟩

/-- The corner of the block of a site and the coordinates in it. -/
def cor (x : Site l) : Site l := fun a => (g.loc (x a)).choose
def co (x : Site l) : Ix := fun a => (g.loc (x a)).choose_spec.choose
theorem cut_cor (x : Site l) (a : Axis) : g.cut (g.cor x a) := (g.loc (x a)).choose_spec.choose_spec.1
theorem co_lt (x : Site l) (a : Axis) : g.co x a < g.len (g.cor x a) := (g.loc (x a)).choose_spec.choose_spec.2.1
theorem pt_co (x : Site l) : pt (g.cor x) (g.co x) = x := by
  funext a; exact (g.loc (x a)).choose_spec.choose_spec.2.2.symm

/-- The axes along which the site is not on a cut. -/
def free (x : Site l) : Finset Axis := univ.filter fun a => g.co x a ≠ 0

theorem co_eq {z x : Site l} {a : Axis} {i : ℕ} (hz : g.cut (z a)) (hi : i < g.len (z a))
    (h : x a = z a + (i : ZMod l.val)) : g.cor x a = z a ∧ g.co x a = i := by
  refine g.unique (g.cut_cor x a) hz (g.co_lt x a) hi ?_
  rw [← h]; exact congrFun (g.pt_co x) a

theorem free_of_cut (hM : 0 < M) {x : Site l} {a : Axis} (h : g.cut (x a)) : a ∉ g.free x := by
  have := (g.co_eq (x := x) (z := x) (i := 0) h (hM.trans_le (g.le_len _ h)) (by simp)).2
  simp [free, this]

/-- The sides of the block with corner `z`. -/
def sides (z : Site l) : Ix := fun a => g.len (z a)

/-- A connection in the gauge of a face. -/
def sec (w : Site l × Axis → W) (h : Site l → SU) (z : Site l) (i : Ix) : SU := act (tr w z i) (h (pt z i))

/-- The slopes on good faces of dimension at most `k` are at most `L / M`. -/
def Flat (w : Site l × Axis → W) (η : ℝ) (k L : ℕ) (h : Site l → SU) : Prop :=
  ∀ (z : Site l) (I : Finset Axis), (∀ a, g.cut (z a)) → #I ≤ k → GoodBox w z η I (g.sides z) →
    ∀ i ∈ Box I (g.sides z), ∀ j ∈ Box I (g.sides z), dist (quat (sec w h z i)) (quat (sec w h z j)) ≤ L / M * dist i j

theorem one_le_dist {i j : Ix} (h : i ≠ j) : 1 ≤ dist i j := by
  obtain ⟨a, ha⟩ := ne_iff.1 h
  refine le_trans ?_ (dist_le_pi_dist i j a)
  rw [Nat.dist_eq]
  have : (1 : ℤ) ≤ |((i a : ℕ) : ℤ) - (j a : ℕ)| := Int.one_le_abs (by omega)
  have := Int.cast_le (R := ℝ) |>.2 this
  rwa [Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_one] at this

theorem dist_two (u v : SU) : dist (quat u) (quat v) ≤ 2 := by
  rw [dist_eq_norm]; have := norm_sub_le (quat u) (quat v)
  rw [norm_quat, norm_quat] at this; linarith

/-- On one side of the boundary of a good face. -/
theorem side (hM : 0 < M) {w : Site l × Axis → W} {η : ℝ} (hη : 0 ≤ η) (hη' : 128 * M ^ 3 * η ≤ 1) {k L : ℕ} {h : Site l → SU}
    (hf : g.Flat w η k L h) {z : Site l} {I : Finset Axis} (hz : ∀ a, g.cut (z a)) (hI : #I ≤ k + 1)
    (hg : GoodBox w z η I (g.sides z)) {a : Axis} (ha : a ∈ I) {i j : Ix} (hi : i ∈ Box I (g.sides z))
    (hj : j ∈ Box I (g.sides z)) (hia : i a = 0 ∨ i a = g.sides z a) (hij : i a = j a) :
    dist (quat (sec w h z i)) (quat (sec w h z j)) ≤ (L + 1) / M * dist i j := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  by_cases hne : i = j
  · rw [hne, dist_self, dist_self, mul_zero]
  let j₀ : Ix := Pi.single a (i a)
  have hcut : ∀ b, g.cut (pt z j₀ b) := fun b => by
    by_cases hb : b = a
    · subst hb
      simp only [pt, j₀, Pi.single_eq_same]
      rcases hia with h | h
      · rw [h]; simpa using hz b
      · rw [h]; exact g.next _ (hz b)
    · simpa [pt, j₀, hb] using hz b
  have hsd : ∀ b, b ≠ a → g.sides (pt z j₀) b = g.sides z b := fun b hb => by simp [sides, pt, j₀, hb]
  have hsplit : ∀ t ∈ Box I (g.sides z), t a = i a → ∃ t', t = j₀ + t' ∧ t' ∈ Box (I.erase a) (g.sides (pt z j₀)) := by
    intro t ht hta
    refine ⟨update t a 0, ?_, fun b => ?_⟩
    · funext b; by_cases hb : b = a
      · subst hb; simp [j₀, hta]
      · simp [j₀, hb]
    · by_cases hb : b = a
      · subst hb; simp
      · rw [update_of_ne hb, hsd b hb]
        exact ⟨(ht b).1, fun h' => (ht b).2 fun h'' => h' (mem_erase.2 ⟨hb, h''⟩)⟩
  have hbox : ∀ t' ∈ Box (I.erase a) (g.sides (pt z j₀)), j₀ + t' ∈ Box I (g.sides z) := fun t' ht' b => by
    by_cases hb : b = a
    · subst hb
      have h0 : t' b = 0 := (ht' b).2 (notMem_erase _ _)
      simp only [Pi.add_apply, j₀, Pi.single_eq_same, h0, add_zero]
      exact hi b
    · simp only [Pi.add_apply, j₀, Pi.single_eq_of_ne hb, zero_add]
      have := ht' b; rw [hsd b hb] at this
      exact ⟨this.1, fun h' => this.2 fun h'' => h' (mem_of_mem_erase h'')⟩
  have hgood : GoodBox w (pt z j₀) η (I.erase a) (g.sides (pt z j₀)) := fun t' ht' b c hbc hb hc h1 h2 => by
    have eb := mem_erase.1 hb; have ec := mem_erase.1 hc
    rw [pt_add]
    refine hg _ (hbox t' ht') b c hbc eb.2 ec.2 ?_ ?_
    · rw [hsd b eb.1] at h1; simpa [j₀, eb.1] using h1
    · rw [hsd c ec.1] at h2; simpa [j₀, ec.1] using h2
  have hflat := hf (pt z j₀) (I.erase a) hcut (by rw [card_erase_of_mem ha]; omega) hgood
  have hs : ∀ b, g.sides z b ≤ 2 * M := fun b => g.len_le _
  have hε : ∀ i ∈ Box I (g.sides z), ∀ b ∈ I, i b < g.sides z b →
      nu (tr w z i * w (pt z i, b) * (tr w z (up i b))⁻¹) ≤ (8 * M : ℕ) * η := fun i hi b hb h =>
    tr_flat hη hg _ i b (sum_box hs hi _) hi hb h
  have near : ∀ t' ∈ Box (I.erase a) (g.sides (pt z j₀)),
      dist (quat (sec w h z (j₀ + t'))) (quat (act (tr w z j₀) (sec w h (pt z j₀) t'))) ≤ 64 * M ^ 2 * η := by
    intro t' ht'
    have h1 := tr_corner hε j₀ _ t' rfl (hbox t' ht')
    have h2 : ∑ b, t' b ≤ 8 * M := sum_box (fun b => g.len_le _) ht' univ
    rw [sec, sec, ← act_mul, pt_add]
    refine (dist_act_act _ _ _).trans (h1.trans ?_)
    have h3 : ((∑ b, t' b : ℕ) : ℝ) ≤ ((8 * M : ℕ) : ℝ) := by exact_mod_cast h2
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
    push_cast; ring
  obtain ⟨i', hi', hi''⟩ := hsplit i hi rfl
  obtain ⟨j', hj', hj''⟩ := hsplit j hj hij.symm
  have hd : dist i' j' = dist i j := by
    rw [hi', hj']
    refine le_antisymm ?_ ?_ <;> refine (dist_pi_le_iff dist_nonneg).2 fun b => ?_
    · refine le_trans (le_of_eq ?_) (dist_le_pi_dist _ _ b)
      simp [Nat.dist_eq]
    · refine le_trans (le_of_eq ?_) (dist_le_pi_dist _ _ b)
      simp [Nat.dist_eq]
  have h1 := near i' hi''
  have h2 := near j' hj''
  have h3 := hflat i' hi'' j' hj''
  rw [← hi'] at h1; rw [← hj'] at h2
  rw [hd] at h3
  have h4 := one_le_dist hne
  have h5 := dist_triangle4 (quat (sec w h z i)) (quat (act (tr w z j₀) (sec w h (pt z j₀) i')))
    (quat (act (tr w z j₀) (sec w h (pt z j₀) j'))) (quat (sec w h z j))
  rw [dist_act] at h5
  rw [dist_comm] at h2
  have h6 : 128 * M ^ 2 * η ≤ 1 / M * dist i j := by
    have : 128 * M ^ 2 * η ≤ 1 / M := by
      rw [le_div_iff₀ hM']; calc _ = 128 * (M : ℝ) ^ 3 * η := by ring
        _ ≤ 1 := hη'
    exact this.trans (le_mul_of_one_le_right (by positivity) h4)
  rw [add_div, add_mul]; linarith

/-- On the whole boundary of a good face. -/
theorem boundary (hM : 0 < M) {w : Site l × Axis → W} {η : ℝ} (hη : 0 ≤ η) (hη' : 128 * M ^ 3 * η ≤ 1) {k L : ℕ} {h : Site l → SU}
    (hf : g.Flat w η k L h) {z : Site l} {I : Finset Axis} (hz : ∀ a, g.cut (z a)) (hI : #I ≤ k + 1)
    (hg : GoodBox w z η I (g.sides z)) {i j : Ix} (hi : i ∈ Bdry I (g.sides z)) (hj : j ∈ Bdry I (g.sides z)) :
    dist (quat (sec w h z i)) (quat (sec w h z j)) ≤ ((2 * L + 2 : ℕ) : ℝ) / M * dist i j := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨hi, a, ha, hia⟩ := hi
  obtain ⟨hj, b, hb, hjb⟩ := hj
  have hcast : ((2 * L + 2 : ℕ) : ℝ) / M = (L + 1) / M + (L + 1) / M := by push_cast; ring
  have hpos : 0 ≤ ((L : ℝ) + 1) / M * dist i j := by positivity
  rw [hcast, add_mul]
  by_cases hij : i a = j a
  · linarith [g.side hM hη hη' hf hz hI hg ha hi hj hia hij]
  by_cases hab : a = b
  · subst hab
    -- opposite sides
    have h1 : (M : ℝ) ≤ dist i j := by
      refine le_trans ?_ (dist_le_pi_dist i j a)
      have hl := g.le_len _ (hz a)
      have hl' : M ≤ g.sides z a := hl
      rw [Nat.dist_eq]
      rcases hia with h1 | h1 <;> rcases hjb with h2 | h2 <;> rw [h1, h2] at hij ⊢
      · exact absurd rfl hij
      · rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hl'
      · rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hl'
      · exact absurd rfl hij
    have h2 := dist_two (sec w h z i) (sec w h z j)
    have h3 : 1 ≤ ((L : ℝ) + 1) / M * dist i j := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM', one_mul]
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
    linarith
  · -- through a common edge
    let m : Ix := update i b (j b)
    have hm : m ∈ Box I (g.sides z) := fun c => by
      by_cases hc : c = b
      · subst hc; simpa [m] using hj c
      · simpa [m, hc] using hi c
    have h1 := g.side hM hη hη' hf hz hI hg ha hi hm hia (by simp [m, hab])
    have h2 := g.side hM hη hη' hf hz hI hg hb hj hm hjb (by simp [m])
    have d1 : dist i m ≤ dist i j := (dist_pi_le_iff dist_nonneg).2 fun c => by
      by_cases hc : c = b
      · subst hc; simpa [m] using dist_le_pi_dist i j c
      · simp [m, hc]
    have d2 : dist j m ≤ dist i j := (dist_pi_le_iff dist_nonneg).2 fun c => by
      by_cases hc : c = b
      · subst hc; simp [m]
      · simpa [m, hc, dist_comm] using dist_le_pi_dist i j c
    have hc0 : 0 ≤ ((L : ℝ) + 1) / M := by positivity
    rw [dist_comm (quat (sec w h z j))] at h2
    linarith [dist_triangle (quat (sec w h z i)) (quat (sec w h z m)) (quat (sec w h z j)),
      mul_le_mul_of_nonneg_left d1 hc0, mul_le_mul_of_nonneg_left d2 hc0]

/-- **One more dimension.** -/
theorem step {k L L' : ℕ} (hk : k + 1 ≤ 3) (hLL : L ≤ L')
    (hfill : ∀ (M : ℕ), 0 < M → ∀ (I : Finset Axis), #I ≤ 3 → ∀ s : Axis → ℕ,
      (∀ a, s a ≤ 2 * M) → ∀ f : (Axis → ℕ) → ℍ, (∀ i ∈ Bdry I s, ‖f i‖ = 1) →
      (∀ i ∈ Bdry I s, ∀ j ∈ Bdry I s, dist (f i) (f j) ≤ ((2 * L + 2 : ℕ) : ℝ) / M * dist i j) →
      ∃ F : (Axis → ℕ) → ℍ, (∀ i, ‖F i‖ = 1) ∧ (∀ i ∈ Bdry I s, F i = f i) ∧
        ∀ i j, dist (F i) (F j) ≤ L' / M * dist i j)
    (hM : 0 < M) {w : Site l × Axis → W} {η : ℝ} (hη : 0 ≤ η) (hη' : 128 * M ^ 3 * η ≤ 1) {h : Site l → SU}
    (hf : g.Flat w η k L h) : ∃ h', g.Flat w η (k + 1) L' h' := by
  classical
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have ex : ∀ (z : Site l) (I : Finset Axis), (∀ a, g.cut (z a)) ∧ #I = k + 1 ∧ GoodBox w z η I (g.sides z) →
      ∃ F : Ix → SU, (∀ i ∈ Bdry I (g.sides z), F i = sec w h z i) ∧
        ∀ i j, dist (quat (F i)) (quat (F j)) ≤ L' / M * dist i j := by
    rintro z I ⟨hz, hI, hg⟩
    obtain ⟨F, F1, F2, F3⟩ := hfill M hM I (by omega) (g.sides z) (fun a => g.len_le _)
      (fun i => quat (sec w h z i)) (fun i _ => norm_quat _)
      fun i hi j hj => g.boundary hM hη hη' hf hz hI.le hg hi hj
    choose F' hF' using fun i => exists_quat (F1 i)
    exact ⟨F', fun i hi => quat_inj (by rw [hF', F2 i hi]), fun i j => by rw [hF', hF']; exact F3 i j⟩
  choose! F hF1 hF2 using ex
  let h' : Site l → SU := fun x => if #(g.free x) = k + 1 ∧ GoodBox w (g.cor x) η (g.free x) (g.sides (g.cor x)) then
    act (tr w (g.cor x) (g.co x))⁻¹ (F (g.cor x) (g.free x) (g.co x)) else h x
  refine ⟨h', fun z I hz hI hg => ?_⟩
  have fsub : ∀ i ∈ Box I (g.sides z), g.free (pt z i) ⊆ I := fun i hi a ha => by
    by_contra hn
    refine g.free_of_cut hM (a := a) ?_ ha
    rw [pt, (hi a).2 hn]; simpa using hz a
  rcases Nat.lt_or_ge (#I) (k + 1) with hlt | hge
  · have e : ∀ i ∈ Box I (g.sides z), sec w h' z i = sec w h z i := fun i hi => by
      have : ¬ (#(g.free (pt z i)) = k + 1) := by have := card_le_card (fsub i hi); omega
      simp only [sec, h', this, false_and, if_false]
    intro i hi j hj
    rw [e i hi, e j hj]
    refine (hf z I hz (by omega) hg i hi j hj).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hLL) hM'.le
  · have hIk : #I = k + 1 := le_antisymm hI hge
    have hdat := And.intro hz (And.intro hIk hg)
    have e : ∀ i ∈ Box I (g.sides z), sec w h' z i = F z I i := fun i hi => by
      by_cases hb : i ∈ Bdry I (g.sides z)
      · obtain ⟨-, a, ha, hia⟩ := hb
        have hcut : g.cut (pt z i a) := by
          rcases hia with h1 | h1 <;> rw [pt, h1]
          · simpa using hz a
          · exact g.next _ (hz a)
        have : ¬ (#(g.free (pt z i)) = k + 1) := by
          have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fsub i hi, fun h => g.free_of_cut hM hcut (h ▸ ha)⟩)
          omega
        rw [hF1 z I hdat i ⟨hi, a, ha, hia⟩]
        simp only [sec, h', this, false_and, if_false]
      · have hin : ∀ a ∈ I, 0 < i a ∧ i a < g.sides z a := fun a ha => by
          have h1 : ¬ (i a = 0 ∨ i a = g.sides z a) := fun h => hb ⟨hi, a, ha, h⟩
          push Not at h1
          exact ⟨Nat.pos_of_ne_zero h1.1, lt_of_le_of_ne (hi a).1 h1.2⟩
        have hlt : ∀ a, i a < g.sides z a := fun a => by
          by_cases ha : a ∈ I
          · exact (hin a ha).2
          · rw [(hi a).2 ha]; exact hM.trans_le (g.le_len _ (hz a))
        have hc : ∀ a, g.cor (pt z i) a = z a ∧ g.co (pt z i) a = i a := fun a =>
          g.co_eq (hz a) (hlt a) rfl
        have c1 : g.cor (pt z i) = z := funext fun a => (hc a).1
        have c2 : g.co (pt z i) = i := funext fun a => (hc a).2
        have c3 : g.free (pt z i) = I := by
          ext a; simp only [free, mem_filter, mem_univ, true_and, c2]
          exact ⟨fun h => by by_contra hn; exact h ((hi a).2 hn), fun ha => (hin a ha).1.ne'⟩
        have : h' (pt z i) = act (tr w z i)⁻¹ (F z I i) := by
          simp only [h', c1, c2, c3]; rw [if_pos ⟨hIk, hg⟩]
        rw [sec, this, act_inv]
    intro i hi j hj
    rw [e i hi, e j hj]
    exact hF2 z I hdat i j

end Grid

/-- **A gauge with small links on all good walls.** -/
theorem exists_section {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, 0 < M ∧ ∃ η : ℝ, 0 < η ∧ ∀ (l : ℕ+) (g : Grid l M)
    (w : Site l × Axis → W), ∃ h : Site l → SU, ∀ (z : Site l) (I : Finset Axis), (∀ a, g.cut (z a)) → #I ≤ 3 →
      GoodBox w z η I (g.sides z) → ∀ i ∈ Box I (g.sides z), ∀ a ∈ I, i a < g.sides z a →
        dist (quat (h (pt z i))) (quat (act (w (pt z i, a)) (h (pt z (up i a))))) ≤ ε := by
  obtain ⟨L₁, h₁⟩ := fill (2 * 0 + 2)
  obtain ⟨L₂, h₂⟩ := fill (2 * L₁ + 2)
  obtain ⟨L₃', h₃⟩ := fill (2 * (L₁ + L₂) + 2)
  obtain ⟨L₃, hL₃⟩ : ∃ L, L = L₁ + L₂ + L₃' := ⟨_, rfl⟩
  have mono : ∀ {L L' M : ℕ} {x y : ℝ}, L ≤ L' → 0 ≤ y → x ≤ (L : ℝ) / M * y → x ≤ (L' : ℝ) / M * y :=
    fun h hy hx => hx.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)) hy)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * L₃ / ε)
  have hM0 : 0 < M := by
    have : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
    exact_mod_cast this
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / (128 * (M : ℝ) ^ 3)) (ε / (16 * M)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by positivity) (by positivity)
  have hη1 : 128 * M ^ 3 * η ≤ 1 := by
    have : η ≤ 1 / (128 * M ^ 3) := by rw [hη]; exact min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hη2 : 8 * M * η ≤ ε / 2 := by
    have : η ≤ ε / (16 * M) := by rw [hη]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨M, hM0, η, hη0, fun l g w => ?_⟩
  have f0 : g.Flat w η 0 0 (fun _ => 1) := fun z I _ hI _ i hi j hj => by
    have hI' : I = ∅ := card_eq_zero.1 (Nat.le_zero.1 hI)
    have : i = j := funext fun a => by rw [(hi a).2 (by simp [hI']), (hj a).2 (by simp [hI'])]
    rw [this, dist_self, dist_self, mul_zero]
  obtain ⟨k1, f1⟩ := g.step (L' := L₁) (by norm_num) (Nat.zero_le _) h₁ hM0 hη0.le hη1 f0
  obtain ⟨k2, f2⟩ := g.step (L' := L₁ + L₂) (by norm_num) (Nat.le_add_right _ _)
    (fun M hM I hI s hs f hf hf' => by
      obtain ⟨F, F1, F2, F3⟩ := h₂ M hM I hI s hs f hf hf'
      exact ⟨F, F1, F2, fun i j => mono (Nat.le_add_left _ _) dist_nonneg (F3 i j)⟩) hM0 hη0.le hη1 f1
  obtain ⟨h, f3⟩ := g.step (L' := L₃) (by norm_num) (by omega)
    (fun M hM I hI s hs f hf hf' => by
      obtain ⟨F, F1, F2, F3⟩ := h₃ M hM I hI s hs f hf hf'
      exact ⟨F, F1, F2, fun i j => mono (by omega) dist_nonneg (F3 i j)⟩) hM0 hη0.le hη1 f2
  refine ⟨h, fun z I hz hI hg i hi a ha hia => ?_⟩
  have hu := box_up hi ha hia
  have h1 := f3 z I hz hI hg i hi _ hu
  have hd : dist i (up i a) ≤ 1 := (dist_pi_le_iff zero_le_one).2 fun b => by
    by_cases hb : b = a
    · subst hb; simp [up, Nat.dist_eq]
    · simp [up, hb]
  have h2 := tr_flat hη0.le hg (8 * M) i a (sum_box (fun b => g.len_le _) hi _) hi ha hia
  have h3 : (L₃ : ℝ) / M ≤ ε / 2 := by
    rw [div_lt_iff₀ hε] at hM; rw [div_le_iff₀ hM']; linarith
  have h4 := dist_act_act (tr w z i * w (pt z i, a)) (tr w z (up i a)) (h (pt z (up i a)))
  rw [← dist_act (tr w z i), ← act_mul]
  have h5 := dist_triangle (quat (act (tr w z i) (h (pt z i)))) (quat (act (tr w z (up i a)) (h (pt z (up i a)))))
    (quat (act (tr w z i * w (pt z i, a)) (h (pt z (up i a)))))
  rw [dist_comm (quat (act (tr w z (up i a)) _))] at h5
  have h6 : (L₃ : ℝ) / M * dist i (up i a) ≤ ε / 2 :=
    (mul_le_of_le_one_right (by positivity) hd).trans h3
  have h7 : ((8 * M : ℕ) : ℝ) * η ≤ ε / 2 := by push_cast; exact hη2
  unfold Grid.sec at h1
  linarith

/-- Grids exist. -/
def stdGrid (l : ℕ+) (M : ℕ) (hM : 0 < M) (hl : M ≤ l.val) : Grid l M where
  cut z := M ∣ z.val ∧ z.val + M ≤ l.val
  len z := if z.val + 2 * M ≤ l.val then M else min (l.val - z.val) (2 * M)
  le_len z h := by have := h.2; split_ifs <;> omega
  len_le z := by split_ifs <;> omega
  next z h := by
    have hz := ZMod.val_lt z
    split_ifs with h1
    · have : (z + (M : ZMod l.val)).val = z.val + M := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
      rw [this]; exact ⟨(Nat.dvd_add_right h.1).2 dvd_rfl, by omega⟩
    · have : z + ((min (l.val - z.val) (2 * M) : ℕ) : ZMod l.val) = 0 := by
        rw [show min (l.val - z.val) (2 * M) = l.val - z.val by omega, Nat.cast_sub hz.le]; simp
      rw [this, ZMod.val_zero]; exact ⟨dvd_zero _, by omega⟩
  inner z h i h0 hi hc := by
    have hz := ZMod.val_lt z
    have hv : (z + (i : ZMod l.val)).val = z.val + i := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, Nat.mod_eq_of_lt (by split_ifs at hi <;> omega)]
    rw [hv] at hc
    have h2 : M ∣ i := (Nat.dvd_add_right h.1).1 hc.1
    have h3 := Nat.le_of_dvd h0 h2
    split_ifs at hi <;> omega
  loc x := by
    have hx := ZMod.val_lt x
    have hd := Nat.div_add_mod x.val M
    have hm := Nat.mod_lt x.val hM
    by_cases h : M * (x.val / M) + M ≤ l.val
    · have hv : ((M * (x.val / M) : ℕ) : ZMod l.val).val = M * (x.val / M) := ZMod.val_natCast_of_lt (by omega)
      refine ⟨((M * (x.val / M) : ℕ) : ZMod l.val), x.val % M, ⟨by rw [hv]; exact dvd_mul_right _ _, by rw [hv]; exact h⟩, ?_, ?_⟩
      · rw [hv]; split_ifs <;> omega
      · rw [← Nat.cast_add, hd, ZMod.natCast_zmod_val]
    · have hq : 0 < x.val / M := by
        by_contra hn
        rw [Nat.eq_zero_of_not_pos hn] at h; omega
      obtain ⟨q, hq'⟩ : ∃ q, x.val / M = q + 1 := ⟨x.val / M - 1, by omega⟩
      rw [hq', Nat.mul_succ] at h hd
      have hv : ((M * q : ℕ) : ZMod l.val).val = M * q := ZMod.val_natCast_of_lt (by omega)
      refine ⟨((M * q : ℕ) : ZMod l.val), M + x.val % M, ⟨by rw [hv]; exact dvd_mul_right _ _, by rw [hv]; omega⟩, ?_, ?_⟩
      · rw [hv]; split_ifs <;> omega
      · rw [← Nat.cast_add, ← add_assoc, hd, ZMod.natCast_zmod_val]

end YangMills.FluxReach

#print axioms YangMills.FluxReach.exists_section
#print axioms YangMills.FluxReach.stdGrid
