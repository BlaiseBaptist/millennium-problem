import MassGap.FluxSectorsSO3

/-! # Maps to the unit quaternions

`SU(2)` is the group of unit quaternions (`quat`).

* `extend_sphere`: a Lipschitz map from a subset of a metric space to the unit sphere of the quaternions that misses a ball
  extends to the whole space, with a Lipschitz constant that depends only on the radius. Proof: inversion about the
  centre of the ball turns the sphere into a hyperplane, where Lipschitz maps extend;
* `exists_far`: a map whose domain is covered by fewer than `n ^ 3` pieces with small images misses a ball;
* `fill`: hence a map on the boundary of a box of dimension at most 3 extends to the box. This is the vanishing of
  `π₀`, `π₁`, `π₂` of the 3-sphere with constants;
* `exists_root`: small roots, so that every element is joined to `1` by a bounded number of small steps. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxReach
open Function Finset
open YangMills.LocalBox YangMills.LocalBox.SO3
open scoped Quaternion NNReal RealInnerProductSpace

abbrev SU := Sanity.SU2.image

/-! ## Quaternions -/

/-- The unit quaternion of an element of `SU(2)`. -/
def quat (u : SU) : ℍ := ⟨(mat u 0 0).re, (mat u 0 0).im, (mat u 0 1).re, (mat u 0 1).im⟩

theorem quat_mul (u v : SU) : quat (u * v) = quat u * quat v := by
  have hv : mat v 1 1 = star (mat v 0 0) ∧ mat v 1 0 = -star (mat v 0 1) := v.2
  have h : ∀ i j, mat (u * v) i j = (mat u * mat v) i j := fun _ _ => rfl
  ext <;> simp only [quat, h, Matrix.mul_apply, Fin.sum_univ_two, hv.1, hv.2, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> simp <;> ring

theorem quat_one : quat 1 = 1 := by
  have h : ∀ i j, mat (1 : SU) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := fun _ _ => rfl
  ext <;> simp [quat, h]

theorem norm_quat (u : SU) : ‖quat u‖ = 1 := by
  have h := norm_one u
  have h2 : ‖quat u‖ * ‖quat u‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    exact h
  nlinarith [norm_nonneg (quat u)]

theorem quat_inj : Injective quat := fun u v h => by
  have hu : mat u 1 1 = star (mat u 0 0) ∧ mat u 1 0 = -star (mat u 0 1) := u.2
  have hv : mat v 1 1 = star (mat v 0 0) ∧ mat v 1 0 = -star (mat v 0 1) := v.2
  have h0 : mat u 0 0 = mat v 0 0 := Complex.ext (congrArg QuaternionAlgebra.re h) (congrArg QuaternionAlgebra.imI h)
  have h1 : mat u 0 1 = mat v 0 1 := Complex.ext (congrArg QuaternionAlgebra.imJ h) (congrArg QuaternionAlgebra.imK h)
  apply Subtype.ext; apply Subtype.ext
  change mat u = mat v
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact h1
  · exact hu.2.trans ((by rw [h1] : _ = _).trans hv.2.symm)
  · exact hu.1.trans ((by rw [h0] : _ = _).trans hv.1.symm)

theorem exists_quat {q : ℍ} (h : ‖q‖ = 1) : ∃ u : SU, quat u = q := by
  have h1 : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, h, one_mul]
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; -star ⟨q.imJ, q.imK⟩, star ⟨q.re, q.imI⟩]
  have hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> nlinarith [h1]
  refine ⟨⟨⟨A, hA⟩, ⟨rfl, rfl⟩⟩, ?_⟩
  ext <;> rfl

theorem trace_eq (u : SU) : u.val.val.trace.re = 2 * (quat u).re := by
  have hu : mat u 1 1 = star (mat u 0 0) ∧ mat u 1 0 = -star (mat u 0 1) := u.2
  change (mat u).trace.re = _
  rw [Matrix.trace_fin_two, hu.1]
  simp [quat]; ring

theorem quat_inv_mul (u : SU) : quat u⁻¹ * quat u = 1 := by rw [← quat_mul, inv_mul_cancel, quat_one]
theorem quat_mul_inv (u : SU) : quat u * quat u⁻¹ = 1 := by rw [← quat_mul, mul_inv_cancel, quat_one]

theorem dist_mul_left' (u v w : SU) : dist (quat (u * v)) (quat (u * w)) = dist (quat v) (quat w) := by
  rw [dist_eq_norm, dist_eq_norm, quat_mul, quat_mul, ← mul_sub, norm_mul, norm_quat, one_mul]

theorem dist_mul_right' (u v w : SU) : dist (quat (v * u)) (quat (w * u)) = dist (quat v) (quat w) := by
  rw [dist_eq_norm, dist_eq_norm, quat_mul, quat_mul, ← sub_mul, norm_mul, norm_quat, mul_one]

/-- Distance and trace. -/
theorem dist_one_sq (u : SU) : dist (quat u) 1 ^ 2 = 2 - 2 * (quat u).re := by
  have h := norm_quat u
  have h2 : (quat u).re ^ 2 + (quat u).imI ^ 2 + (quat u).imJ ^ 2 + (quat u).imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, h, one_mul]
  rw [dist_eq_norm, sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp; linarith

/-! ## Extension -/

theorem inner_self_one {p : ℍ} (hp : ‖p‖ = 1) : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]

theorem inversion_eq (p y : ℍ) : EuclideanGeometry.inversion p (√2) y = (2 / ‖y - p‖ ^ 2) • (y - p) + p := by
  rw [EuclideanGeometry.inversion, div_pow, Real.sq_sqrt zero_le_two, dist_eq_norm]; rfl

/-- The Lipschitz constant of extensions to the quaternions. -/
def extC : ℝ≥0 := lipschitzExtensionConstant ℍ

theorem extend_sphere {X : Type} [PseudoMetricSpace X] {A : Set X} {f : X → ℍ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f A) (h1 : ∀ x ∈ A, ‖f x‖ = 1) {p : ℍ} (hp : ‖p‖ = 1) {ρ : ℝ≥0} (hρ : 0 < ρ)
    (far : ∀ x ∈ A, (ρ : ℝ) ≤ dist (f x) p) :
    ∃ F : X → ℍ, (∀ x, ‖F x‖ = 1) ∧ (∀ x ∈ A, F x = f x) ∧ LipschitzWith (2 * (extC * (2 / (ρ * ρ) * K))) F := by
  have hR : √2 ≠ (0 : ℝ) := by positivity
  let g : X → ℍ := fun x => EuclideanGeometry.inversion p (√2) (f x)
  have hne : ∀ x ∈ A, f x ≠ p := fun x hx h => by
    have := far x hx; rw [h, dist_self] at this
    exact absurd this (not_le.2 (by exact_mod_cast hρ))
  have hg : LipschitzOnWith (2 / (ρ * ρ) * K) g A := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have := EuclideanGeometry.dist_inversion_inversion (hne x hx) (hne y hy) (√2)
    show dist (EuclideanGeometry.inversion p (√2) (f x)) (EuclideanGeometry.inversion p (√2) (f y)) ≤ _
    rw [this, Real.sq_sqrt zero_le_two]
    push_cast
    rw [mul_assoc]
    have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
    refine mul_le_mul ?_ (hf.dist_le_mul x hx y hy) dist_nonneg (by positivity)
    exact div_le_div_of_nonneg_left zero_le_two (by positivity)
      (mul_le_mul (far x hx) (far y hy) hρ'.le dist_nonneg)
  obtain ⟨G, hG, hGe⟩ := hg.extend_finite_dimension
  let G' : X → ℍ := fun x => G x - ⟪p, G x⟫ • p
  have hG' : ∀ x, ⟪G' x - p, p⟫ = -1 := fun x => by
    simp only [G', inner_sub_left, inner_smul_left, inner_self_one hp, real_inner_comm p (G x)]; simp
  have hlow : ∀ x, 1 ≤ dist (G' x) p := fun x => by
    have h2 := abs_real_inner_le_norm (G' x - p) p
    rw [hG', hp, mul_one, abs_neg, abs_one] at h2
    rwa [dist_eq_norm]
  have hG'l : LipschitzWith (extC * (2 / (ρ * ρ) * K)) G' := by
    refine LipschitzWith.of_dist_le_mul fun x y => le_trans ?_ (hG.dist_le_mul x y)
    have e : G' x - G' y = (G x - G y) - ⟪p, G x - G y⟫ • p := by
      simp only [G', inner_sub_right, sub_smul]; abel
    rw [dist_eq_norm, dist_eq_norm, e]
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_comm (G x - G y) p]
    nlinarith [sq_nonneg (⟪p, G x - G y⟫)]
  refine ⟨fun x => EuclideanGeometry.inversion p (√2) (G' x), fun x => ?_, fun x hx => ?_, ?_⟩
  · show ‖EuclideanGeometry.inversion p (√2) (G' x)‖ = 1
    rw [inversion_eq]
    have hn : 0 < ‖G' x - p‖ := lt_of_lt_of_le one_pos (by simpa [dist_eq_norm] using hlow x)
    have h2 : ‖(2 / ‖G' x - p‖ ^ 2) • (G' x - p) + p‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, inner_smul_left, hG', norm_smul, hp, mul_pow, Real.norm_eq_abs, sq_abs]
      simp; field_simp; ring
    nlinarith [norm_nonneg ((2 / ‖G' x - p‖ ^ 2) • (G' x - p) + p)]
  · have h2 : G x = g x := (hGe hx).symm
    have h3 : ⟪p, g x⟫ = 0 := by
      show ⟪p, EuclideanGeometry.inversion p (√2) (f x)⟫ = 0
      rw [inversion_eq, inner_add_right, inner_smul_right, inner_self_one hp]
      have hn : 0 < ‖f x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne x hx))
      have h4 : ‖f x - p‖ ^ 2 = 2 - 2 * ⟪p, f x⟫ := by
        rw [norm_sub_sq_real, h1 x hx, hp, real_inner_comm]; ring
      have h5 : ⟪p, f x - p⟫ = - (‖f x - p‖ ^ 2 / 2) := by
        rw [h4, inner_sub_right, inner_self_one hp]; ring
      rw [h5]; field_simp; ring
    have h4 : G' x = g x := by simp only [G', h2, h3, zero_smul, sub_zero]
    show EuclideanGeometry.inversion p (√2) (G' x) = f x
    rw [h4]; exact EuclideanGeometry.inversion_inversion p hR (f x)
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hn : ∀ z, G' z ≠ p := fun z h => by have := hlow z; rw [h, dist_self] at this; linarith
    show dist (EuclideanGeometry.inversion p (√2) (G' x)) (EuclideanGeometry.inversion p (√2) (G' y)) ≤ _
    rw [EuclideanGeometry.dist_inversion_inversion (hn x) (hn y), Real.sq_sqrt zero_le_two]
    rw [NNReal.coe_mul, mul_assoc]
    refine mul_le_mul ?_ (hG'l.dist_le_mul x y) dist_nonneg zero_le_two
    rw [NNReal.coe_ofNat]
    exact div_le_self zero_le_two (one_le_mul_of_one_le_of_one_le (hlow x) (hlow y))

/-! ## A missed ball -/

/-- Points of the sphere that are far from each other. -/
theorem exists_points (n : ℕ) (hn : 0 < n) : ∃ p : (Fin 3 → Fin n) → ℍ, (∀ v, ‖p v‖ = 1) ∧
    ∀ v w, dist (p v) (p w) < 3 * (1 / (12 * n)) → v = w := by
  let y : (Fin 3 → Fin n) → ℍ := fun v => ⟨1, (v 0 : ℝ) / n, (v 1 : ℝ) / n, (v 2 : ℝ) / n⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : ∀ (v : Fin 3 → Fin n) i, 0 ≤ ((v i : ℕ) : ℝ) / n ∧ ((v i : ℕ) : ℝ) / n ≤ 1 := fun v i =>
    ⟨by positivity, by rw [div_le_one hn']; exact_mod_cast (v i).isLt.le⟩
  have hy : ∀ v, 1 ≤ ‖y v‖ ∧ ‖y v‖ ≤ 2 := fun v => by
    have h : ‖y v‖ * ‖y v‖ = 1 ^ 2 + ((v 0 : ℝ) / n) ^ 2 + ((v 1 : ℝ) / n) ^ 2 + ((v 2 : ℝ) / n) ^ 2 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    have h0 := hc v 0; have h1 := hc v 1; have h2 := hc v 2
    constructor <;> nlinarith [norm_nonneg (y v)]
  refine ⟨fun v => ‖y v‖⁻¹ • y v, fun v => ?_, fun v w h => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith [(hy v).1])]
  · obtain ⟨r, hr⟩ : ∃ r, r = ‖y v‖⁻¹ := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = ‖y w‖⁻¹ := ⟨_, rfl⟩
    have r1 : 1 / 2 ≤ r := by
      rw [hr, ← one_div]; exact one_div_le_one_div_of_le (by linarith [(hy v).1]) (hy v).2
    have comp : ∀ q : ℍ, |q.re| ≤ ‖q‖ ∧ |q.imI| ≤ ‖q‖ ∧ |q.imJ| ≤ ‖q‖ ∧ |q.imK| ≤ ‖q‖ := fun q => by
      have h : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
        rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      refine ⟨?_, ?_, ?_, ?_⟩ <;> refine abs_le_of_sq_le_sq ?_ (norm_nonneg _) <;> rw [h] <;>
        nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 3 * (1 / (12 * n)) := ⟨_, rfl⟩
    have h' : ‖r • y v - s • y w‖ < ε := by rw [hε, hr, hs, ← dist_eq_norm]; exact h
    obtain ⟨c0, c1, c2, c3⟩ := comp (r • y v - s • y w)
    simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_smul,
      Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul, y, mul_one] at c0 c1 c2 c3
    have key : ∀ i, |r * ((v i : ℝ) / n) - s * ((w i : ℝ) / n)| < ε → v i = w i := fun i hi => by
      have h0 : |r - s| < ε := c0.trans_lt h'
      have hw := hc w i
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (v i : ℝ) / n := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (w i : ℝ) / n := ⟨_, rfl⟩
      rw [← ha, ← hb] at hi; rw [← hb] at hw
      have h3 : |r * (a - b)| < 2 * ε := by
        have e : r * (a - b) = (r * a - s * b) - (r - s) * b := by ring
        rw [e]
        refine (abs_sub _ _).trans_lt ?_
        have : |(r - s) * b| ≤ |r - s| := by
          rw [abs_mul, abs_of_nonneg hw.1]; exact mul_le_of_le_one_right (abs_nonneg _) hw.2
        linarith
      have h4 : |a - b| < 4 * ε := by
        rw [abs_mul, abs_of_nonneg (by linarith)] at h3
        nlinarith [abs_nonneg (a - b)]
      have h5 : 4 * ε = 1 / n := by rw [hε]; field_simp; norm_num
      rw [h5, ha, hb, ← sub_div, abs_div, abs_of_pos hn', div_lt_div_iff_of_pos_right hn'] at h4
      have h6 : |((v i : ℕ) : ℤ) - ((w i : ℕ) : ℤ)| < 1 := by exact_mod_cast h4
      rw [Int.abs_lt_one_iff] at h6
      exact Fin.ext (by omega)
    funext i
    fin_cases i
    · exact key 0 (c1.trans_lt h')
    · exact key 1 (c2.trans_lt h')
    · exact key 2 (c3.trans_lt h')

theorem exists_far {X J : Type} [DecidableEq J] {A : Set X} {f : X → ℍ} {n : ℕ} (hn : 0 < n) (piece : X → J) (s : Finset J)
    (hs : #s < n ^ 3) (hp : ∀ x ∈ A, piece x ∈ s)
    (hd : ∀ x ∈ A, ∀ y ∈ A, piece x = piece y → dist (f x) (f y) ≤ 1 / (12 * n)) :
    ∃ p : ℍ, ‖p‖ = 1 ∧ ∀ x ∈ A, 1 / (12 * n) ≤ dist (f x) p := by
  obtain ⟨p, hp1, hp2⟩ := exists_points n hn
  by_contra hcon
  push Not at hcon
  choose x hxA hx using fun v => hcon (p v) (hp1 v)
  have hinj : Injective fun v => piece (x v) := fun v w h => hp2 v w (by
    have h1 := hd _ (hxA v) _ (hxA w) h
    have h2 := hx v; have h3 := hx w
    rw [dist_comm] at h2
    have := dist_triangle4 (p v) (f (x v)) (f (x w)) (p w)
    linarith)
  have := card_le_card_of_injOn (s := univ) (t := s) (fun v => piece (x v)) (fun v _ => hp _ (hxA v)) hinj.injOn
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
  omega

/-! ## Boxes of dimension at most 3 -/

/-- The points of a box with axes `I` and sides `s`. -/
def Box (I : Finset Axis) (s : Axis → ℕ) : Set (Axis → ℕ) := {i | ∀ a, i a ≤ s a ∧ (a ∉ I → i a = 0)}

/-- Its boundary. -/
def Bdry (I : Finset Axis) (s : Axis → ℕ) : Set (Axis → ℕ) := {i ∈ Box I s | ∃ a ∈ I, i a = 0 ∨ i a = s a}

/-- **Filling a box.** The new slope depends only on the old one. -/
theorem fill (L : ℕ) : ∃ L' : ℕ, ∀ (M : ℕ), 0 < M → ∀ (I : Finset Axis), #I ≤ 3 → ∀ s : Axis → ℕ,
    (∀ a, s a ≤ 2 * M) → ∀ f : (Axis → ℕ) → ℍ, (∀ i ∈ Bdry I s, ‖f i‖ = 1) →
      (∀ i ∈ Bdry I s, ∀ j ∈ Bdry I s, dist (f i) (f j) ≤ L / M * dist i j) →
      ∃ F : (Axis → ℕ) → ℍ, (∀ i, ‖F i‖ = 1) ∧ (∀ i ∈ Bdry I s, F i = f i) ∧
        ∀ i j, dist (F i) (F j) ≤ L' / M * dist i j := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * (24 * L + 1) ^ 2 + 1 := ⟨_, rfl⟩
  have hn0 : 0 < n := by omega
  let ρ : ℝ≥0 := 1 / (12 * n)
  have hρ : 0 < ρ := by positivity
  let L' : ℕ := ⌈(2 * (extC * (2 / (ρ * ρ) * L)) : ℝ≥0)⌉₊
  refine ⟨L', fun M hM I hI s hs f h1 hf => ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  -- pieces of the boundary
  let q : ℕ := M / (12 * n * L + 1) + 1
  have hq : ∀ i ∈ Bdry I s, ∃ a ∈ I, ∃ e : Bool, i a = if e then s a else 0 := fun i hi => by
    obtain ⟨-, a, ha, h | h⟩ := hi
    · exact ⟨a, ha, false, by simp [h]⟩
    · exact ⟨a, ha, true, by simp [h]⟩
  choose! ax hax en hen using hq
  let N := 2 * (12 * n * L + 1)
  let piece : (Axis → ℕ) → (Axis × Bool) × (Axis → ℕ) := fun i =>
    ((ax i, en i), fun b => if b ∈ I.erase (ax i) then i b / q else 0)
  let S : Finset ((Axis × Bool) × (Axis → ℕ)) := (univ.filter fun p : Axis × Bool => p.1 ∈ I).biUnion fun p =>
    (Fintype.piFinset fun b => if b ∈ I.erase p.1 then range N else {0}).image fun v => (p, v)
  have hqp : ∀ m, m ≤ 2 * M → m / q < N := fun m hm => by
    have hq0 : 0 < q := Nat.succ_pos _
    rw [Nat.div_lt_iff_lt_mul hq0]
    have h2 : M < (12 * n * L + 1) * q := Nat.lt_mul_div_succ M (Nat.succ_pos (12 * n * L))
    have : N * q = 2 * ((12 * n * L + 1) * q) := by simp only [N]; ring
    omega
  have hS : #S < n ^ 3 := by
    have c1 : ∀ p : Axis × Bool, p.1 ∈ I →
        #((Fintype.piFinset fun b => if b ∈ I.erase p.1 then range N else {0}).image fun v => (p, v)) ≤ N ^ 2 := by
      intro p hp
      refine card_image_le.trans ?_
      rw [Fintype.card_piFinset]
      have : ∀ b, #(if b ∈ I.erase p.1 then range N else {0}) = if b ∈ I.erase p.1 then N else 1 := fun b => by
        split_ifs <;> simp
      rw [prod_congr rfl fun b _ => this b, prod_ite, prod_const, prod_const_one, mul_one]
      refine Nat.pow_le_pow_right (by simp only [N]; omega) ?_
      have : (univ.filter fun b => b ∈ I.erase p.1) = I.erase p.1 := by ext; simp
      rw [this, card_erase_of_mem hp]; omega
    have c2 : #S ≤ #(univ.filter fun p : Axis × Bool => p.1 ∈ I) * N ^ 2 :=
      card_biUnion_le_card_mul _ _ _ fun p hp => c1 p (mem_filter.1 hp).2
    have c3 : #(univ.filter fun p : Axis × Bool => p.1 ∈ I) ≤ 8 := (card_filter_le _ _).trans (by decide)
    have c4 : N ≤ n * (24 * L + 1) := by
      have : 1 ≤ (24 * L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have : 2 ≤ n := by omega
      simp only [N]; nlinarith
    calc #S ≤ 8 * (n * (24 * L + 1)) ^ 2 := c2.trans (Nat.mul_le_mul c3 (Nat.pow_le_pow_left c4 2))
      _ = n ^ 2 * (8 * (24 * L + 1) ^ 2) := by ring
      _ < n ^ 2 * n := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = n ^ 3 := by ring
  have hpS : ∀ i ∈ Bdry I s, piece i ∈ S := fun i hi => by
    refine mem_biUnion.2 ⟨(ax i, en i), mem_filter.2 ⟨mem_univ _, hax i hi⟩, mem_image.2 ⟨_, ?_, rfl⟩⟩
    refine Fintype.mem_piFinset.2 fun b => ?_
    dsimp only
    split_ifs with hb
    · exact mem_range.2 (hqp _ ((hi.1 b).1.trans (hs b)))
    · simp
  have hpd : ∀ i ∈ Bdry I s, ∀ j ∈ Bdry I s, piece i = piece j → dist (f i) (f j) ≤ 1 / (12 * n) := by
    intro i hi j hj hij
    have ha : ax i = ax j := congrArg (fun p => p.1.1) hij
    have he : en i = en j := congrArg (fun p => p.1.2) hij
    have hv := congrArg Prod.snd hij
    have hd : dist i j ≤ (M / (12 * n * L + 1) : ℕ) := by
      refine (dist_pi_le_iff (by positivity)).2 fun b => ?_
      by_cases hb : b ∈ I
      · by_cases hba : b = ax i
        · have : i b = j b := by rw [hba, hen i hi]; rw [ha, he, ← hen j hj]
          rw [this, dist_self]; positivity
        · have h2 := congrFun hv b
          simp only [piece] at h2
          rw [if_pos (mem_erase.2 ⟨hba, hb⟩), if_pos (mem_erase.2 ⟨ha ▸ hba, hb⟩)] at h2
          have hq0 : 0 < q := Nat.succ_pos _
          have m1 := Nat.div_add_mod (i b) q; have m2 := Nat.div_add_mod (j b) q
          have m3 := Nat.mod_lt (i b) hq0; have m4 := Nat.mod_lt (j b) hq0
          rw [h2] at m1
          have : |((i b : ℕ) : ℤ) - (j b : ℕ)| ≤ ((M / (12 * n * L + 1) : ℕ) : ℤ) := by
            have hq1 : q = M / (12 * n * L + 1) + 1 := rfl
            rw [abs_le]; omega
          have h5 : |((i b : ℕ) : ℝ) - (j b : ℕ)| ≤ ((M / (12 * n * L + 1) : ℕ) : ℝ) := by
            have := Int.cast_le (R := ℝ) |>.2 this
            rwa [Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
          rw [Nat.dist_eq]; exact h5
      · rw [(hi.1 b).2 hb, (hj.1 b).2 hb, dist_self]; positivity
    refine (hf i hi j hj).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_)
    have h3 : ((M / (12 * n * L + 1) : ℕ) : ℝ) ≤ (M : ℝ) / ((12 * n * L + 1 : ℕ) : ℝ) := Nat.cast_div_le
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    push_cast
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hM'.le]
  obtain ⟨p, hp1, hp2⟩ := exists_far hn0 piece S hS hpS hpd
  have hK : LipschitzOnWith (L / M : ℝ≥0) f (Bdry I s) := LipschitzOnWith.of_dist_le_mul fun i hi j hj => by
    push_cast; exact hf i hi j hj
  obtain ⟨F, F1, F2, F3⟩ := extend_sphere hK h1 hp1 hρ (fun x hx => by
    have := hp2 x hx; simpa [ρ] using this)
  refine ⟨F, F1, F2, fun i j => (F3.dist_le_mul i j).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)⟩
  have e : 2 * (extC * (2 / (ρ * ρ) * (L / M))) = 2 * (extC * (2 / (ρ * ρ) * L)) / (M : ℝ≥0) := by
    simp only [div_eq_mul_inv]; ring
  rw [e, NNReal.coe_div]
  refine div_le_div_of_nonneg_right ?_ hM'.le
  have := Nat.le_ceil (2 * (extC * (2 / (ρ * ρ) * L)) : ℝ≥0)
  exact_mod_cast this

/-! ## Roots -/

theorem norm_of_sq (q : ℍ) (h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) : ‖q‖ = 1 := by
  have : ‖q‖ * ‖q‖ = 1 := by rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', h]
  nlinarith [norm_nonneg q]

theorem exists_sqrt (u : SU) : ∃ r : SU, r * r = u ∧ dist (quat r) 1 ^ 2 ≤ dist (quat u) 1 ^ 2 / 2 := by
  obtain ⟨c, hc⟩ : ∃ c, c = (quat u).re := ⟨_, rfl⟩
  have hn : (quat u).re ^ 2 + (quat u).imI ^ 2 + (quat u).imJ ^ 2 + (quat u).imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, norm_quat, one_mul]
  by_cases h : c = -1
  · have h0 : ∀ x : ℝ, x ^ 2 = 0 → x = 0 := fun x hx => pow_eq_zero_iff two_ne_zero |>.1 hx
    rw [← hc, h] at hn
    have i1 := h0 (quat u).imI (by nlinarith [sq_nonneg (quat u).imI, sq_nonneg (quat u).imJ, sq_nonneg (quat u).imK])
    have i2 := h0 (quat u).imJ (by nlinarith [sq_nonneg (quat u).imI, sq_nonneg (quat u).imJ, sq_nonneg (quat u).imK])
    have i3 := h0 (quat u).imK (by nlinarith [sq_nonneg (quat u).imI, sq_nonneg (quat u).imJ, sq_nonneg (quat u).imK])
    obtain ⟨r, hr⟩ := exists_quat (q := (⟨0, 1, 0, 0⟩ : ℍ)) (norm_of_sq _ (by norm_num))
    refine ⟨r, quat_inj ?_, ?_⟩
    · rw [quat_mul, hr]
      ext <;> simp [i1, i2, i3, ← hc, h]
    · rw [dist_one_sq, dist_one_sq, hr, ← hc, h]; norm_num
  · have hc0 : -1 ≤ c := by
      rw [hc]; nlinarith [sq_nonneg (quat u).imI, sq_nonneg (quat u).imJ, sq_nonneg (quat u).imK]
    have hc1 : -1 < c := lt_of_le_of_ne hc0 (Ne.symm h)
    have hc2 : c ≤ 1 := by rw [hc]; nlinarith [sq_nonneg (quat u).imI, sq_nonneg (quat u).imJ, sq_nonneg (quat u).imK]
    obtain ⟨t, ht⟩ : ∃ t, t = √((1 + c) / 2) := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; exact Real.sqrt_pos.2 (by linarith)
    have ht2 : t ^ 2 = (1 + c) / 2 := by rw [ht]; exact Real.sq_sqrt (by linarith)
    have hq : (2 * t) ^ 2 = 2 + 2 * c := by nlinarith
    obtain ⟨r, hr⟩ := exists_quat
      (q := (⟨t, (quat u).imI / (2 * t), (quat u).imJ / (2 * t), (quat u).imK / (2 * t)⟩ : ℍ)) (by
      have h3 : t ^ 2 + ((quat u).imI / (2 * t)) ^ 2 + ((quat u).imJ / (2 * t)) ^ 2 + ((quat u).imK / (2 * t)) ^ 2 = 1 := by
        rw [div_pow, div_pow, div_pow, hq]
        have : 2 + 2 * c ≠ 0 := by linarith
        have h5 : 1 + c ≠ 0 := by linarith
        rw [← hc] at hn
        rw [ht2]; field_simp; nlinarith
      exact norm_of_sq _ h3)
    have hrn := norm_quat r
    have hrs : (quat r).re ^ 2 + (quat r).imI ^ 2 + (quat r).imJ ^ 2 + (quat r).imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hrn, one_mul]
    rw [hr] at hrs
    simp only at hrs
    refine ⟨r, quat_inj ?_, ?_⟩
    · rw [quat_mul, hr]
      ext
      · simp only [Quaternion.re_mul]; rw [← hc]; nlinarith
      · simp only [Quaternion.imI_mul]; field_simp; ring
      · simp only [Quaternion.imJ_mul]; field_simp; ring
      · simp only [Quaternion.imK_mul]; field_simp; ring
    · rw [dist_one_sq, dist_one_sq, hr, ← hc]
      simp only
      have : t ≤ 1 := by nlinarith
      nlinarith

/-- **Small roots.** -/
theorem exists_root {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, ∀ u : SU, ∃ r : SU, r ^ m = u ∧ dist (quat r) 1 ≤ ε := by
  have h : ∀ k : ℕ, ∀ u : SU, ∃ r : SU, r ^ (2 ^ k) = u ∧ dist (quat r) 1 ^ 2 ≤ 4 * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero =>
      refine fun u => ⟨u, by simp, ?_⟩
      have : dist (quat u) 1 ≤ 2 := by
        have := norm_sub_le (quat u) 1
        rw [norm_quat, NormOneClass.norm_one] at this; rw [dist_eq_norm]; linarith
      nlinarith [dist_nonneg (x := quat u) (y := 1)]
    | succ k ih =>
      intro u
      obtain ⟨r, hr, h1⟩ := ih u
      obtain ⟨s, hs, h2⟩ := exists_sqrt r
      refine ⟨s, by rw [pow_succ', pow_mul, pow_two, hs, hr], h2.trans ?_⟩
      rw [pow_succ (1 / 2 : ℝ)]; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε ^ 2 / 4 by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨2 ^ k, fun u => ?_⟩
  obtain ⟨r, hr, h1⟩ := h k u
  exact ⟨r, hr, abs_le_of_sq_le_sq' (by linarith) hε.le |>.2⟩

end YangMills.FluxReach

#print axioms YangMills.FluxReach.fill
#print axioms YangMills.FluxReach.exists_root
