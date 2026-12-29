import CostSlide

/-! # A base point for small supports that moves with them

`home P`: a point of the small support `P` with `home (P + t) = home P + t`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM YM.Lattice YM.RG YM.Wilson Finset Function
open scoped Classical

variable {m : Side} {r : ℕ}

/-- The support moved by `t`. -/
def shift (t : Site m) (P : Support m) : Support m := P.image (· + t)

/-- The support lies in the ball of radius `r` about one of its points. -/
def Small (r : ℕ) (P : Support m) : Prop := ∃ o ∈ P, ∀ v ∈ P, pdist (v - o) ≤ r

lemma shift_shift (s t : Site m) (P : Support m) : shift s (shift t P) = shift (t + s) P := by
  unfold shift; rw [image_image]; exact image_congr fun v _ => add_assoc v t s

lemma shift_zero (P : Support m) : shift 0 P = P := by unfold shift; simp

lemma Small.shift {P : Support m} (h : Small r P) (t : Site m) : Small r (shift t P) := by
  obtain ⟨o, ho, h1⟩ := h
  refine ⟨o + t, mem_image_of_mem _ ho, fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
  simpa using h1 u hu

/-- A small support is not invariant under a translation. -/
lemma shift_eq {P : Support m} (h : Small r P) (hr : 10 * r < m.val) {a b : Site m} (h0 : shift a P = shift b P) :
    a = b := by
  obtain ⟨o, ho, h1⟩ := h
  let t := a - b
  have h2 : ∀ v ∈ P, v + t ∈ P := fun v hv => by
    have : v + a ∈ shift b P := h0 ▸ mem_image_of_mem _ hv
    obtain ⟨u, hu, h3⟩ := mem_image.1 this
    have h3 : u + b = v + a := h3
    rwa [show v + t = u by change v + (a - b) = u; rw [← add_sub_assoc, ← h3, add_sub_cancel_right]]
  have h3 : ∀ k : ℕ, o + k • t ∈ P := fun k => by
    induction k with
    | zero => simpa using ho
    | succ k ih => rw [succ_nsmul, ← add_assoc]; exact h2 _ ih
  have h4 : ∀ k : ℕ, pdist (k • t) ≤ r := fun k => by have := h1 _ (h3 k); rwa [add_sub_cancel_left] at this
  have h5 : ∀ k : ℕ, lift (k • t) = k • lift t := fun k => by
    induction k with
    | zero => funext i; simp [lift]
    | succ k ih =>
      have a1 := h4 k
      have a2 := h4 1
      rw [one_nsmul] at a2
      rw [succ_nsmul, lift_plus (by omega), ih, succ_nsmul]
  have h6 : lift t = 0 := funext fun i => by
    have a1 := (component_le _ i).trans (h4 (r + 1))
    rw [h5] at a1
    simp only [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at a1
    by_contra h0
    have : 1 ≤ (lift t i).natAbs := Nat.one_le_iff_ne_zero.2 fun h => h0 (Int.natAbs_eq_zero.1 h)
    nlinarith
  have h7 := wrap_lift t
  rw [h6, map_zero] at h7
  exact sub_eq_zero.1 h7.symm

/-- One support of each translation class. -/
def model (P : Support m) : Support m := Classical.epsilon fun Q => ∃ t, Q = shift t P

lemma model_spec (P : Support m) : ∃ t, model P = shift t P :=
  Classical.epsilon_spec (p := fun Q => ∃ t, Q = shift t P) ⟨_, 0, rfl⟩

lemma model_shift (t : Site m) (P : Support m) : model (shift t P) = model P := by
  unfold model
  congr 1
  funext Q
  refine propext ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩; exact ⟨_, shift_shift _ _ _⟩
  · rintro ⟨s, rfl⟩; exact ⟨s - t, by rw [shift_shift]; congr 1; abel⟩

/-- A centre of a small support. -/
def centre (r : ℕ) (P : Support m) : Site m := Classical.epsilon fun o => o ∈ P ∧ ∀ v ∈ P, pdist (v - o) ≤ r

/-- The base point. -/
def home (r : ℕ) (P : Support m) : Site m := centre r (model P) - (model_spec P).choose

lemma home_spec {P : Support m} (h : Small r P) : home r P ∈ P ∧ ∀ v ∈ P, pdist (v - home r P) ≤ r := by
  have h1 := (model_spec P).choose_spec
  set t := (model_spec P).choose with ht
  obtain ⟨o, h2, h3⟩ : Small r (model P) := h1 ▸ h.shift t
  have h4 : centre r (model P) ∈ model P ∧ ∀ v ∈ model P, pdist (v - centre r (model P)) ≤ r :=
    Classical.epsilon_spec (p := fun o => o ∈ model P ∧ ∀ v ∈ model P, pdist (v - o) ≤ r) ⟨o, h2, h3⟩
  constructor
  · have := h4.1
    rw [h1] at this
    obtain ⟨u, hu, h5⟩ := mem_image.1 this
    have h5 : u + t = centre r (model P) := by rw [h1]; exact h5
    unfold home; rw [← ht, ← h5, add_sub_cancel_right]; exact hu
  · intro v hv
    have := h4.2 (v + t) (by rw [h1]; exact mem_image_of_mem _ hv)
    unfold home; rw [← ht]; rwa [show v - (centre r (model P) - t) = v + t - centre r (model P) by abel]

lemma home_shift {P : Support m} (h : Small r P) (hr : 10 * r < m.val) (s : Site m) :
    home r (shift s P) = home r P + s := by
  have h1 := (model_spec P).choose_spec
  have h2 := (model_spec (shift s P)).choose_spec
  unfold home
  generalize (model_spec P).choose = t at *
  generalize (model_spec (shift s P)).choose = t' at *
  rw [model_shift, h1, shift_shift] at h2
  rw [model_shift, shift_eq h hr h2]; abel

/-- The support turned about `0`. -/
def turn (s : Signed) (P : Support m) : Support m := P.image s.act

lemma turn_shift (s : Signed) (t : Site m) (P : Support m) : turn s (shift t P) = shift (s.act t) (turn s P) := by
  unfold turn shift; rw [image_image, image_image]; exact image_congr fun v _ => s.act_add v t

lemma turn_affine (s : Signed) (t : Site m) (P : Support m) : P.image (affine s t) = shift t (turn s P) := by
  unfold turn shift; rw [image_image]; rfl

lemma turn_inv (s : Signed) (P : Support m) : turn s⁻¹ (turn s P) = P := by
  unfold turn; rw [image_image]
  conv_rhs => rw [← image_id (s := P)]
  exact image_congr fun v _ => s.inv_act v

lemma turn_back (s : Signed) (P : Support m) : turn s (turn s⁻¹ P) = P := by
  unfold turn; rw [image_image]
  conv_rhs => rw [← image_id (s := P)]
  exact image_congr fun v _ => s.act_inv v

lemma Small.turn {P : Support m} (h : Small r P) (s : Signed) : Small r (turn s P) := by
  obtain ⟨o, ho, h1⟩ := h
  refine ⟨s.act o, mem_image_of_mem _ ho, fun v hv => ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
  rw [← s.act_sub, pdist_invariant]; exact h1 u hu

/-- A support is centred if it lies in the window and its base point is `0`. -/
def Centred (r : ℕ) (P : Support m) : Prop := (0 ∈ P ∧ home r P = 0) ∧ ∀ v ∈ P, pdist v ≤ r

end YangMills.Locality.Source
#print axioms YangMills.Locality.Source.home_shift
