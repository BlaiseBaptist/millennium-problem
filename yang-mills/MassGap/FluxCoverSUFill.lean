import MassGap.FluxCoverSmooth
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # `π₀ = π₁ = π₂ = 0` for `SU(N)`

`G J` is the group of special unitary matrices that fix the unit vectors outside `J`. `fill_G`: a Lipschitz map from the boundary of a cube of
dimension at most 3 to `G J` extends continuously. The proof is by induction on `J`. The image of a unit vector traces a Lipschitz map to
the unit sphere, which misses a point `p` for reasons of dimension. Away from `p` the explicit matrix `T p q v` (a product of two
unitary reflections) moves `p` to `v`, and what remains lies in the smaller group. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FluxCover.SUn
open Function Set Matrix
open scoped Topology NNReal ComplexOrder Matrix.Norms.Frobenius

variable {N : ℕ}

/-! ## Unitary reflections -/

/-- `1 + c a a*`. -/
def refl (a : Fin N → ℂ) (c : ℂ) : Matrix (Fin N) (Fin N) ℂ := 1 + c • vecMulVec a (star a)

theorem refl_mulVec (a x : Fin N → ℂ) (c : ℂ) : refl a c *ᵥ x = x + (c * (star a ⬝ᵥ x)) • a := by
  rw [refl, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  ext i; simp; ring

theorem star_refl (a : Fin N → ℂ) (c : ℂ) : star (refl a c) = refl a (star c) := by
  rw [refl, refl, star_add, star_one, star_smul]
  congr 2
  ext i j; simp [vecMulVec_apply, star_apply, mul_comm]

theorem refl_mul (a : Fin N → ℂ) (c d : ℂ) : refl a c * refl a d = refl a (c + d + c * d * (star a ⬝ᵥ a)) := by
  simp only [refl, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec]
  ext i j; simp [vecMulVec_apply]; ring

theorem refl_zero (a : Fin N → ℂ) : refl a 0 = 1 := by simp [refl]

theorem det_refl (a : Fin N → ℂ) (c : ℂ) : (refl a c).det = 1 + c * (star a ⬝ᵥ a) := by
  have : refl a c = 1 + replicateCol Unit (c • a) * replicateRow Unit (star a) := by
    ext i j; simp [refl, vecMulVec_apply, mul_apply]
  rw [this, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]

/-- The special unitary matrices that fix the unit vectors outside `J`. -/
def G (J : Finset (Fin N)) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {u | star u * u = 1 ∧ u.det = 1 ∧ ∀ j ∉ J, u *ᵥ Pi.single j 1 = Pi.single j 1}

theorem G_mul_star {J : Finset (Fin N)} {u : Matrix (Fin N) (Fin N) ℂ} (h : u ∈ G J) : u * star u = 1 := mul_eq_one_comm.1 h.1

theorem G_star_fix {J : Finset (Fin N)} {u : Matrix (Fin N) (Fin N) ℂ} (h : u ∈ G J) {j : Fin N} (hj : j ∉ J) :
    star u *ᵥ Pi.single j 1 = Pi.single j 1 := by
  conv_lhs => rw [← h.2.2 j hj]
  rw [mulVec_mulVec, h.1, one_mulVec]

theorem G_star {J : Finset (Fin N)} {u : Matrix (Fin N) (Fin N) ℂ} (h : u ∈ G J) : star u ∈ G J :=
  ⟨by rw [star_star]; exact G_mul_star h, by rw [star_eq_conjTranspose, det_conjTranspose, h.2.1, star_one], fun _ hj => G_star_fix h hj⟩

theorem G_mul {J : Finset (Fin N)} {u v : Matrix (Fin N) (Fin N) ℂ} (hu : u ∈ G J) (hv : v ∈ G J) : u * v ∈ G J :=
  ⟨by rw [star_mul, mul_assoc, ← mul_assoc (star u), hu.1, one_mul, hv.1], by rw [det_mul, hu.2.1, hv.2.1, one_mul],
    fun j hj => by rw [← mulVec_mulVec, hv.2.2 j hj, hu.2.2 j hj]⟩

theorem G_mono {J J' : Finset (Fin N)} (h : J ⊆ J') : G J ⊆ G J' := fun _ hu => ⟨hu.1, hu.2.1, fun j hj => hu.2.2 j fun h' => hj (h h')⟩

/-- Unit vectors supported in `J`. -/
def Sph (J : Finset (Fin N)) : Set (Fin N → ℂ) := {v | star v ⬝ᵥ v = 1 ∧ ∀ j ∉ J, v j = 0}

theorem G_apply {J : Finset (Fin N)} {u : Matrix (Fin N) (Fin N) ℂ} (h : u ∈ G J) {v : Fin N → ℂ} (hv : v ∈ Sph J) : u *ᵥ v ∈ Sph J := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, h.1, one_mulVec, hv.1]
  · have h1 : (u *ᵥ v) j = star (Pi.single j 1 : Fin N → ℂ) ⬝ᵥ (u *ᵥ v) := by simp
    have h2 : star (star u *ᵥ (Pi.single j 1 : Fin N → ℂ)) = star (Pi.single j 1 : Fin N → ℂ) ᵥ* u := by
      rw [star_mulVec, ← star_eq_conjTranspose, star_star]
    rw [h1, dotProduct_mulVec, ← h2, G_star_fix h hj, ← Pi.single_star, star_one, single_one_dotProduct, hv.2 j hj]

theorem single_mem {J : Finset (Fin N)} {e : Fin N} (he : e ∈ J) : (Pi.single e 1 : Fin N → ℂ) ∈ Sph J :=
  ⟨by simp, fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hj he) _⟩

/-- The special unitary matrix that moves `p` to `v`; `q` is a unit vector orthogonal to `p`. -/
def T (p q v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  refl (p - v) (-(1 - star v ⬝ᵥ p)⁻¹) * refl q (-((1 - star v ⬝ᵥ p) * (1 - star p ⬝ᵥ v)⁻¹) - 1)

theorem star_dot (p v : Fin N → ℂ) : star (star v ⬝ᵥ p) = star p ⬝ᵥ v := by rw [star_dotProduct, star_star, dotProduct_comm, dotProduct_comm]

theorem dot_ne {J : Finset (Fin N)} {p v : Fin N → ℂ} (hp : p ∈ Sph J) (hv : v ∈ Sph J) (h : v ≠ p) : 1 - star v ⬝ᵥ p ≠ 0 := by
  intro h0
  have h1 : star v ⬝ᵥ p = 1 := (sub_eq_zero.1 h0).symm
  have h2 : star p ⬝ᵥ v = 1 := by rw [← star_dot, h1, star_one]
  have h3 : star (v - p) ⬝ᵥ (v - p) = 0 := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hp.1, hv.1, h1, h2]; ring
  exact h (sub_eq_zero.1 (dotProduct_star_self_eq_zero.1 h3))

theorem T_spec {J : Finset (Fin N)} {p q v : Fin N → ℂ} (hp : p ∈ Sph J) (hq : q ∈ Sph J) (hv : v ∈ Sph J) (h : v ≠ p) (hpq : star q ⬝ᵥ p = 0) :
    T p q v ∈ G J ∧ T p q v *ᵥ p = v := by
  have hs := dot_ne hp hv h
  have hs' : 1 - star p ⬝ᵥ v ≠ 0 := by
    intro h0; apply hs; have := congrArg star h0
    rwa [star_sub, star_one, star_dot, star_zero] at this
  have hd : star (p - v) ⬝ᵥ (p - v) = 2 - star v ⬝ᵥ p - star p ⬝ᵥ v := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hp.1, hv.1]; ring
  obtain ⟨s, hs0⟩ : ∃ s, s = star v ⬝ᵥ p := ⟨_, rfl⟩
  obtain ⟨t, ht0⟩ : ∃ t, t = star p ⬝ᵥ v := ⟨_, rfl⟩
  have hst : star s = t := by rw [hs0, ht0, star_dot]
  have hts : star t = s := by rw [← hst, star_star]
  rw [← hs0] at hs hd; rw [← ht0] at hs' hd
  have fix : ∀ a ∈ ({a | ∀ j ∉ J, a j = 0} : Set (Fin N → ℂ)), ∀ c, ∀ j ∉ J, refl a c *ᵥ Pi.single j 1 = Pi.single j 1 := by
    intro a ha c j hj
    rw [refl_mulVec, dotProduct_single_one, Pi.star_apply, ha j hj, star_zero, mul_zero, zero_smul, add_zero]
  have h1 : refl (p - v) (-(1 - s)⁻¹) *ᵥ p = v := by
    rw [refl_mulVec, star_sub, sub_dotProduct, hp.1, ← hs0, neg_mul, inv_mul_cancel₀ hs]; simp
  have u1 : star (refl (p - v) (-(1 - s)⁻¹)) * refl (p - v) (-(1 - s)⁻¹) = 1 := by
    rw [star_refl, refl_mul, hd, star_neg, star_inv₀, star_sub, star_one, hst, ← refl_zero (p - v)]
    congr 1; field_simp; ring
  have u2 : star (refl q (-((1 - s) * (1 - t)⁻¹) - 1)) * refl q (-((1 - s) * (1 - t)⁻¹) - 1) = 1 := by
    rw [star_refl, refl_mul, hq.1, star_sub, star_neg, star_mul, star_inv₀, star_sub, star_sub, star_one, hst, hts, ← refl_zero q]
    congr 1; field_simp; ring
  rw [T, ← hs0, ← ht0]
  refine ⟨⟨?_, ?_, fun j hj => ?_⟩, ?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (star (refl (p - v) _)), u1, one_mul, u2]
  · rw [det_mul, det_refl, det_refl, hq.1, hd]; field_simp; ring
  · rw [← mulVec_mulVec, fix q hq.2 _ j hj, fix (p - v) (fun j hj => by simp [hp.2 j hj, hv.2 j hj]) _ j hj]
  · rw [← mulVec_mulVec, refl_mulVec q, hpq, mul_zero, zero_smul, add_zero, h1]

/-! ## Smoothness of `T` -/

theorem contDiff_star : ContDiff ℝ 1 (star : (Fin N → ℂ) → _) :=
  contDiff_pi.2 fun i => Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i)

theorem contDiff_dot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → Fin N → ℂ} {x : E} (hf : ContDiffAt ℝ 1 f x)
    (hg : ContDiffAt ℝ 1 g x) : ContDiffAt ℝ 1 (fun x => f x ⬝ᵥ g x) x := by
  unfold dotProduct
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 hf i).mul (contDiffAt_pi.1 hg i)

theorem contDiff_refl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Fin N → ℂ} {c : E → ℂ} {x : E} (hf : ContDiffAt ℝ 1 f x)
    (hc : ContDiffAt ℝ 1 c x) : ContDiffAt ℝ 1 (fun x => refl (f x) (c x)) x := by
  have e : (fun x => refl (f x) (c x)) = fun x => 1 + ∑ i, ∑ j, (c x * (f x i * star (f x) j)) • (Matrix.single i j 1 : Matrix (Fin N) (Fin N) ℂ) := by
    funext x; rw [refl]; congr 1
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, vecMulVec_apply, smul_eq_mul]
    simp [ite_and]
  rw [e]
  have hs : ContDiffAt ℝ 1 (fun x => star (f x)) x := contDiff_star.contDiffAt.comp x hf
  exact contDiffAt_const.add (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (hc.mul ((contDiffAt_pi.1 hf i).mul (contDiffAt_pi.1 hs j))).smul contDiffAt_const)

theorem contDiff_T {p q v : Fin N → ℂ} (h : 1 - star v ⬝ᵥ p ≠ 0) : ContDiffAt ℝ 1 (T p q) v := by
  have h' : 1 - star p ⬝ᵥ v ≠ 0 := by
    intro h0; apply h; have := congrArg star h0
    rwa [star_sub, star_one, star_dot, star_zero] at this
  have a1 : ContDiffAt ℝ 1 (fun v : Fin N → ℂ => 1 - star v ⬝ᵥ p) v := contDiffAt_const.sub (contDiff_dot contDiff_star.contDiffAt contDiffAt_const)
  have a2 : ContDiffAt ℝ 1 (fun v : Fin N → ℂ => 1 - star p ⬝ᵥ v) v := contDiffAt_const.sub (contDiff_dot contDiffAt_const contDiffAt_id)
  exact (contDiff_refl (contDiffAt_const.sub contDiffAt_id) (a1.inv h).neg).mul
    (contDiff_refl contDiffAt_const ((a1.mul (a2.inv h')).neg.sub contDiffAt_const))

/-! ## A unit vector that is missed -/

/-- The Euclidean length. -/
def nm (v : Fin N → ℂ) : ℝ := √(∑ i, ‖v i‖ ^ 2)

theorem continuous_nm : Continuous (nm : (Fin N → ℂ) → ℝ) := by unfold nm; fun_prop

theorem nm_nonneg (v : Fin N → ℂ) : 0 ≤ nm v := Real.sqrt_nonneg _

theorem star_dot_self (v : Fin N → ℂ) : star v ⬝ᵥ v = ((nm v ^ 2 : ℝ) : ℂ) := by
  rw [nm, Real.sq_sqrt (by positivity), dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl

theorem nm_smul {c : ℝ} (hc : 0 ≤ c) (v : Fin N → ℂ) : nm (c • v) = c * nm v := by
  have : ∑ i, ‖(c • v) i‖ ^ 2 = c ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [nm, this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc, nm]

theorem nm_eq_one {v : Fin N → ℂ} (h : star v ⬝ᵥ v = 1) : nm v = 1 := by
  rw [star_dot_self] at h
  have h1 : nm v ^ 2 = 1 := by exact_mod_cast h
  exact (pow_eq_one_iff_of_nonneg (nm_nonneg v) two_ne_zero).1 h1

theorem nm_ne {v : Fin N → ℂ} (h : v ≠ 0) : nm v ≠ 0 := fun h0 => h <| dotProduct_star_self_eq_zero.1 <| by
  rw [star_dot_self, h0]; simp

theorem normalize_mem {J : Finset (Fin N)} {v : Fin N → ℂ} (h : v ≠ 0) (hv : ∀ j ∉ J, v j = 0) : (nm v)⁻¹ • v ∈ Sph J := by
  refine ⟨?_, fun j hj => by rw [Pi.smul_apply, hv j hj, smul_zero]⟩
  rw [star_dot_self, nm_smul (inv_nonneg.2 (nm_nonneg v)), inv_mul_cancel₀ (nm_ne h)]; simp

/-- Zero outside `J`. -/
def ext0 (J : Finset (Fin N)) (w : J → ℂ) : Fin N → ℂ := fun i => if h : i ∈ J then w ⟨i, h⟩ else 0

theorem continuous_ext0 (J : Finset (Fin N)) : Continuous (ext0 J) := continuous_pi fun i => by
  unfold ext0; split_ifs <;> fun_prop

/-- **A Lipschitz family of unit vectors on the boundary of a cube of dimension at most 3 misses a unit vector.** -/
theorem exists_missed {J : Finset (Fin N)} (hJ : 2 ≤ J.card) {j₀ : Fin N} (hj₀ : j₀ ∈ J) {k : ℕ} (hk : k ≤ 3) {v : (Fin k → ℝ) → Fin N → ℂ}
    {K : ℝ≥0} (hv : LipschitzOnWith K v (cubeBdry k)) (hS : ∀ x ∈ cubeBdry k, v x ∈ Sph J) :
    ∃ p ∈ Sph J, p j₀ ≠ 0 ∧ ∀ x ∈ cubeBdry k, v x ≠ p := by
  classical
  let en : Bool → ℝ := fun e => if e then 1 else 0
  let Φ : Fin k × Bool → (Fin k → ℝ) → J → ℂ := fun a y => y a.1 • fun i : J => v (update y a.1 (en a.2)) i.1
  let C : Set (Fin k → ℝ) := {y | ∀ i, 0 ≤ y i ∧ y i ≤ 1}
  have hup : ∀ (a : Fin k × Bool), ∀ y ∈ C, update y a.1 (en a.2) ∈ cubeBdry k := fun a y hy => by
    refine ⟨fun i => ?_, a.1, ?_⟩
    · rcases eq_or_ne i a.1 with rfl | hi
      · rw [update_self]; simp only [en]; split_ifs <;> norm_num
      · rw [update_of_ne hi]; exact hy i
    · rw [update_self]; simp only [en]; split_ifs <;> simp
  have hbd : ∀ x ∈ cubeBdry k, ∀ i, ‖v x i‖ ≤ 1 := fun x hx i => by
    have h1 := nm_eq_one (hS x hx).1
    have h2 : ‖v x i‖ ^ 2 ≤ ∑ i, ‖v x i‖ ^ 2 := Finset.single_le_sum (f := fun i => ‖v x i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
    rw [nm, Real.sqrt_eq_one] at h1
    rw [h1] at h2; exact (sq_le_one_iff₀ (norm_nonneg _)).1 h2
  have hΦ : ∀ a, LipschitzOnWith (1 + K) (Φ a) C := fun a => LipschitzOnWith.of_dist_le_mul fun y hy z hz => by
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    have h1 : ‖v (update y a.1 (en a.2)) i - v (update z a.1 (en a.2)) i‖ ≤ K * dist y z := by
      rw [← dist_eq_norm]
      refine (dist_le_pi_dist _ _ _).trans ((hv.dist_le_mul _ (hup a y hy) _ (hup a z hz)).trans (mul_le_mul_of_nonneg_left ?_ K.2))
      refine (dist_pi_le_iff dist_nonneg).2 fun b => ?_
      rcases eq_or_ne b a.1 with rfl | hb
      · rw [update_self, update_self, dist_self]; exact dist_nonneg
      · rw [update_of_ne hb, update_of_ne hb]; exact dist_le_pi_dist _ _ _
    have h2 := hbd _ (hup a y hy) i
    have h3 : |y a.1 - z a.1| ≤ dist y z := by rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ _
    have e : Φ a y i - Φ a z i = (y a.1 - z a.1) • v (update y a.1 (en a.2)) i + z a.1 • (v (update y a.1 (en a.2)) i - v (update z a.1 (en a.2)) i) := by
      simp only [Φ, Pi.smul_apply, smul_sub, sub_smul]; abel
    rw [dist_eq_norm, e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hz a.1).1]
    push_cast; rw [add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) h2).trans h3) ((mul_le_of_le_one_left (norm_nonneg _) (hz a.1).2).trans h1)
  have hd : dimH (⋃ a, Φ a '' C) < Module.finrank ℝ (J → ℂ) := by
    have h1 : dimH (⋃ a, Φ a '' C) ≤ k := by
      rw [dimH_iUnion]
      exact iSup_le fun a => (hΦ a).dimH_image_le.trans ((dimH_mono (subset_univ _)).trans (Real.dimH_univ_pi_fin k).le)
    refine h1.trans_lt ?_
    have h2 : Module.finrank ℝ (J → ℂ) = J.card * 2 := by
      rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex]
    rw [h2]; exact_mod_cast (by omega : k < J.card * 2)
  obtain ⟨w, hw, hw'⟩ := (dense_compl_of_dimH_lt_finrank hd).inter_open_nonempty
    {w | nm (ext0 J w) < 1 ∧ w ⟨j₀, hj₀⟩ ≠ 0}
    ((isOpen_lt (continuous_nm.comp (continuous_ext0 J)) continuous_const).inter (isOpen_ne_fun (continuous_apply _) continuous_const))
    ⟨Pi.single ⟨j₀, hj₀⟩ (1 / 2), by
      have e : ext0 J (Pi.single ⟨j₀, hj₀⟩ (1 / 2)) = (1 / 2 : ℝ) • (Pi.single j₀ 1 : Fin N → ℂ) := by
        ext i
        unfold ext0
        rcases eq_or_ne i j₀ with rfl | hi
        · rw [dif_pos hj₀]; simp
        · split_ifs with h
          · rw [Pi.single_eq_of_ne (fun h' => hi (congrArg Subtype.val h'))]; simp [hi]
          · simp [hi]
      refine ⟨?_, by simp⟩
      rw [e, nm_smul (by norm_num), nm_eq_one (single_mem hj₀).1]; norm_num⟩
  obtain ⟨hw1, hw2⟩ := hw
  have hne : ext0 J w ≠ 0 := fun h => hw2 (by have := congrFun h j₀; simpa [ext0, hj₀] using this)
  refine ⟨_, normalize_mem hne fun j hj => by simp [ext0, hj], ?_, fun x hx h => hw' ?_⟩
  · rw [Pi.smul_apply]
    exact smul_ne_zero (inv_ne_zero (nm_ne hne)) (by simpa [ext0, hj₀] using hw2)
  · obtain ⟨hx1, a, ha⟩ := hx
    obtain ⟨e, he⟩ : ∃ e, en e = x a := by
      rcases ha with h | h
      · exact ⟨false, by simp [en, h]⟩
      · exact ⟨true, by simp [en, h]⟩
    refine mem_iUnion.2 ⟨(a, e), update x a (nm (ext0 J w)), fun i => ?_, ?_⟩
    · rcases eq_or_ne i a with rfl | hi
      · rw [update_self]; exact ⟨nm_nonneg _, hw1.le⟩
      · rw [update_of_ne hi]; exact hx1 i
    · funext i
      simp only [Φ, Pi.smul_apply, update_self, update_idem, he, update_eq_self, h]
      rw [smul_smul, mul_inv_cancel₀ (nm_ne hne), one_smul]
      simp [ext0]

/-! ## Extension of the unit vectors -/

theorem mem_Icc_of_bdry {k : ℕ} {x : Fin k → ℝ} (hx : x ∈ cubeBdry k) : x ∈ Icc (0 : Fin k → ℝ) 1 := ⟨fun i => (hx.1 i).1, fun i => (hx.1 i).2⟩

theorem isCompact_bdry (k : ℕ) : IsCompact (cubeBdry k) := by
  refine isCompact_Icc.of_isClosed_subset ?_ fun x hx => mem_Icc_of_bdry hx
  have : cubeBdry k = {x | ∀ a, 0 ≤ x a ∧ x a ≤ 1} ∩ ⋃ a, {x | x a = 0 ∨ x a = 1} := by ext x; simp [cubeBdry]
  rw [this]
  refine IsClosed.inter ?_ (isClosed_iUnion_of_finite fun a => ?_)
  · simp only [setOf_forall]
    exact isClosed_iInter fun a => (isClosed_le continuous_const (continuous_apply a)).inter (isClosed_le (continuous_apply a) continuous_const)
  · exact (isClosed_eq (continuous_apply a) continuous_const).union (isClosed_eq (continuous_apply a) continuous_const)

/-- Unit vectors on the boundary that miss `p` extend continuously and still miss `p`. -/
theorem extend_unit {J : Finset (Fin N)} {k : ℕ} (hk : 0 < k) {v : (Fin k → ℝ) → Fin N → ℂ} {K : ℝ≥0} (hv : LipschitzOnWith K v (cubeBdry k))
    (hS : ∀ x ∈ cubeBdry k, v x ∈ Sph J) {p : Fin N → ℂ} (hp : p ∈ Sph J) (hm : ∀ x ∈ cubeBdry k, v x ≠ p) :
    ∃ V : (Fin k → ℝ) → Fin N → ℂ, ContinuousOn V (Icc 0 1) ∧ (∀ x ∈ Icc 0 1, V x ∈ Sph J ∧ V x ≠ p) ∧ ∀ x ∈ cubeBdry k, V x = v x := by
  classical
  obtain ⟨u₀, h1, h2⟩ := hv.extend_finite_dimension
  let u : (Fin k → ℝ) → Fin N → ℂ := fun x i => if i ∈ J then u₀ x i else 0
  have hu : Continuous u := continuous_pi fun i => by
    simp only [u]; split_ifs
    · exact (continuous_apply i).comp h1.continuous
    · exact continuous_const
  have hub : ∀ x ∈ cubeBdry k, u x = v x := fun x hx => by
    funext i; simp only [u]; split_ifs with h
    · rw [h2 hx]
    · rw [(hS x hx).2 i h]
  have hpn := nm_eq_one hp.1
  have hcl : IsClosed (cubeBdry k) := (isCompact_bdry k).isClosed
  have hne : (cubeBdry k).Nonempty := ⟨fun _ => 0, fun _ => by norm_num, ⟨0, hk⟩, Or.inl rfl⟩
  let d : (Fin k → ℝ) → ℝ := fun x => Metric.infDist x (cubeBdry k)
  have hd : Continuous d := Metric.continuous_infDist_pt _
  have hd0 : ∀ x ∈ cubeBdry k, d x = 0 := fun x hx => Metric.infDist_zero_of_mem hx
  have hC : IsCompact (Icc (0 : Fin k → ℝ) 1) := isCompact_Icc
  -- the points where `u` is on the ray through `p` are away from the boundary
  let Z : Set (Fin k → ℝ) := Icc 0 1 ∩ {x | u x = nm (u x) • p}
  have hZ : IsCompact Z := hC.inter_right (isClosed_eq hu ((continuous_nm.comp hu).smul continuous_const))
  obtain ⟨ε, hε, hεZ⟩ : ∃ ε > 0, ∀ x ∈ Z, ε ≤ d x := by
    rcases Z.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
    · obtain ⟨x, hx, hmin⟩ := hZ.exists_isMinOn h hd.continuousOn
      refine ⟨d x, ?_, fun y hy => hmin hy⟩
      refine (hcl.notMem_iff_infDist_pos hne).1 fun hb => hm x hb ?_
      have := hx.2
      rw [mem_setOf_eq, hub x hb, nm_eq_one (hS x hb).1, one_smul] at this; exact this
  obtain ⟨M, hM⟩ := hC.bddAbove_image (continuous_nm.comp hu).continuousOn
  have hM' : ∀ x ∈ Icc (0 : Fin k → ℝ) 1, nm (u x) ≤ M := fun x hx => hM ⟨x, hx, rfl⟩
  have hM0 : 0 ≤ M := (nm_nonneg _).trans (hM' 0 ⟨le_rfl, fun _ => zero_le_one⟩)
  let W : (Fin k → ℝ) → Fin N → ℂ := fun x => u x - ((M + 1) / ε * d x) • p
  have hW : Continuous W := hu.sub ((continuous_const.mul hd).smul continuous_const)
  have hray : ∀ x ∈ Icc (0 : Fin k → ℝ) 1, ∀ l : ℝ, 0 ≤ l → W x ≠ l • p := by
    intro x hx l hl h
    have hd' : 0 ≤ d x := Metric.infDist_nonneg
    have h3 : u x = (l + (M + 1) / ε * d x) • p := by rw [add_smul, ← h]; simp [W]
    have h4 : nm (u x) = l + (M + 1) / ε * d x := by rw [h3, nm_smul (by positivity), hpn, mul_one]
    have h5 := hεZ x ⟨hx, by rw [mem_setOf_eq, h4]; exact h3⟩
    have h6 := hM' x hx
    have h7 : M + 1 ≤ (M + 1) / ε * d x := by rw [div_mul_eq_mul_div, le_div_iff₀ hε]; exact mul_le_mul_of_nonneg_left h5 (by linarith)
    linarith
  have hW0 : ∀ x ∈ Icc (0 : Fin k → ℝ) 1, W x ≠ 0 := fun x hx h => hray x hx 0 le_rfl (by rw [h, zero_smul])
  refine ⟨fun x => (nm (W x))⁻¹ • W x, ?_, fun x hx => ⟨normalize_mem (hW0 x hx) fun j hj => ?_, fun h => ?_⟩, fun x hx => ?_⟩
  · exact ((continuous_nm.comp hW).continuousOn.inv₀ fun x hx => nm_ne (hW0 x hx)).smul hW.continuousOn
  · simp [W, u, hj, hp.2 j hj]
  · refine hray x hx (nm (W x)) (nm_nonneg _) ?_
    rw [← h, smul_smul, mul_inv_cancel₀ (nm_ne (hW0 x hx)), one_smul]
  · have : W x = v x := by simp only [W]; rw [hd0 x hx, mul_zero, zero_smul, sub_zero, hub x hx]
    simp only [this]; rw [nm_eq_one (hS x hx).1, inv_one, one_smul]

/-! ## The induction -/

/-- A smooth map after a Lipschitz map on the boundary is Lipschitz. -/
theorem lipschitz_comp {k : ℕ} {f : (Fin k → ℝ) → Matrix (Fin N) (Fin N) ℂ} {K : ℝ≥0} (hf : LipschitzOnWith K f (cubeBdry k))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : Matrix (Fin N) (Fin N) ℂ → E} (h : ∀ x ∈ cubeBdry k, ContDiffAt ℝ 1 Ψ (f x)) :
    ∃ K', LipschitzOnWith K' (fun x => Ψ (f x)) (cubeBdry k) := by
  obtain ⟨K₁, h1⟩ : ∃ K₁, LipschitzOnWith K₁ Ψ (f '' cubeBdry k) := by
    refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact ((isCompact_bdry k).image_of_continuousOn hf.continuousOn) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨K₁, t, ht, h3⟩ := (h x hx).exists_lipschitzOnWith
    exact ⟨K₁, t, mem_nhdsWithin_of_mem_nhds ht, h3⟩
  exact ⟨K₁ * K, h1.comp hf (mapsTo_image _ _)⟩

theorem G_single (e : Fin N) {u : Matrix (Fin N) (Fin N) ℂ} (h : u ∈ G {e}) : u = 1 := by
  have h1 : ∀ i j, j ≠ e → u i j = (1 : Matrix (Fin N) (Fin N) ℂ) i j := fun i j hj => by
    have := congrFun (h.2.2 j (by simpa using hj)) i
    simpa [one_apply, Pi.single_apply] using this
  have h2 : ∀ i, i ≠ e → u i e = 0 := fun i hi => by
    have := (G_apply h (single_mem (Finset.mem_singleton_self e))).2 i (by simpa using hi)
    simpa using this
  have hD : u = diagonal fun i => if i = e then u e e else 1 := by
    ext i j
    rcases eq_or_ne j e with rfl | hj
    · rcases eq_or_ne i j with rfl | hi
      · simp
      · rw [h2 i hi, diagonal_apply_ne _ hi]
    · rw [h1 i j hj]
      rcases eq_or_ne i j with rfl | hi
      · simp [hj]
      · rw [one_apply_ne hi, diagonal_apply_ne _ hi]
  have h3 := h.2.1
  rw [hD, det_diagonal, Finset.prod_ite_eq' , if_pos (Finset.mem_univ _)] at h3
  rw [hD]; simp [h3]

/-- **Filling in `G J`.** -/
theorem fill_G {k : ℕ} (hk : 0 < k) (hk3 : k ≤ 3) {J : Finset (Fin N)} (hJ : J.Nonempty) : ∀ f : (Fin k → ℝ) → Matrix (Fin N) (Fin N) ℂ,
    (∃ K, LipschitzOnWith K f (cubeBdry k)) → (∀ x ∈ cubeBdry k, f x ∈ G J) →
      ∃ F : (Fin k → ℝ) → Matrix (Fin N) (Fin N) ℂ, ContinuousOn F (Icc 0 1) ∧ (∀ x ∈ Icc 0 1, F x ∈ G J) ∧ ∀ x ∈ cubeBdry k, F x = f x := by
  classical
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton e =>
    exact fun f _ hf => ⟨fun _ => 1, continuousOn_const, fun _ _ => ⟨by simp, by simp, fun j _ => one_mulVec _⟩, fun x hx => (G_single e (hf x hx)).symm⟩
  | cons e J heJ hJ ih =>
    rintro f ⟨K, hK⟩ hf
    obtain ⟨j₀, hj₀⟩ := hJ
    obtain ⟨J', hJ'⟩ : ∃ J', J' = Finset.cons e J heJ := ⟨_, rfl⟩
    rw [← hJ'] at hf ⊢
    have heJ' : e ∈ J' := by simp [hJ']
    have hjJ' : j₀ ∈ J' := by simp [hJ', hj₀]
    have hsub : J ⊆ J' := by rw [hJ']; exact Finset.subset_cons heJ
    have hej : j₀ ≠ e := by rintro rfl; exact heJ hj₀
    let col : Matrix (Fin N) (Fin N) ℂ →L[ℝ] (Fin N → ℂ) := LinearMap.toContinuousLinearMap
      { toFun := fun u => u *ᵥ Pi.single e 1, map_add' := fun a b => add_mulVec _ _ _, map_smul' := fun c a => smul_mulVec _ _ _ }
    have hcol : ∀ u, col u = u *ᵥ Pi.single e 1 := fun _ => rfl
    obtain ⟨K₀, hv⟩ : ∃ K₀, LipschitzOnWith K₀ (fun x => col (f x)) (cubeBdry k) := lipschitz_comp hK fun x _ => col.contDiff.contDiffAt
    have hvS : ∀ x ∈ cubeBdry k, col (f x) ∈ Sph J' := fun x hx => G_apply (hf x hx) (single_mem heJ')
    obtain ⟨p, hp, hp0, hpm⟩ := exists_missed (by rw [hJ', Finset.card_cons]; have := Finset.card_pos.2 ⟨j₀, hj₀⟩; omega) hjJ' hk3 hv hvS
    obtain ⟨V, hV1, hV2, hV3⟩ := extend_unit hk hv hvS hp hpm
    -- a unit vector orthogonal to `p`
    let q₀ : Fin N → ℂ := star (p j₀) • Pi.single e 1 - star (p e) • Pi.single j₀ 1
    have hq₀ : q₀ ≠ 0 := fun h => hp0 (by have := congrFun h e; simpa [q₀, hej.symm] using this)
    obtain ⟨q, hq⟩ : ∃ q, q = (nm q₀)⁻¹ • q₀ := ⟨_, rfl⟩
    have hqS : q ∈ Sph J' := by
      rw [hq]
      refine normalize_mem hq₀ fun j hj => ?_
      have h1 : j ≠ e := by rintro rfl; exact hj heJ'
      have h2 : j ≠ j₀ := by rintro rfl; exact hj hjJ'
      simp [q₀, h1, h2]
    have hqp : star q ⬝ᵥ p = 0 := by
      rw [hq, star_smul, smul_dotProduct]
      have : star q₀ ⬝ᵥ p = 0 := by simp [q₀, star_sub, star_smul, sub_dotProduct, smul_dotProduct, mul_comm]
      rw [this, smul_zero]
    -- a fixed matrix that moves `e` to `p`
    have hpe : p ≠ Pi.single e 1 := fun h => hp0 (by rw [h]; simp [hej])
    obtain ⟨hw, hwe⟩ := T_spec (single_mem heJ') (single_mem hjJ') hp hpe (by simp [hej])
    set w := T (Pi.single e 1) (Pi.single j₀ 1) p
    -- what remains fixes `e`
    let Ψ : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ := fun u => star w * star (T p q (col u)) * u
    have hΨ : ∀ x ∈ cubeBdry k, Ψ (f x) ∈ G J := fun x hx => by
      obtain ⟨t1, t2⟩ := T_spec hp hqS (hvS x hx) (hpm x hx) hqp
      have h1 : Ψ (f x) ∈ G J' := G_mul (G_mul (G_star hw) (G_star t1)) (hf x hx)
      refine ⟨h1.1, h1.2.1, fun j hj => ?_⟩
      by_cases hj' : j ∈ J'
      · have : j = e := by rw [hJ', Finset.mem_cons] at hj'; exact hj'.resolve_right hj
        subst this
        simp only [Ψ]
        rw [← mulVec_mulVec, ← hcol, ← mulVec_mulVec]
        have e1 : star (T p q (col (f x))) *ᵥ (T p q (col (f x)) *ᵥ p) = p := by rw [mulVec_mulVec, t1.1, one_mulVec]
        have e2 : star w *ᵥ (w *ᵥ Pi.single j 1) = Pi.single j 1 := by rw [mulVec_mulVec, hw.1, one_mulVec]
        rw [t2] at e1; rw [hwe] at e2; rw [e1, e2]
      · exact h1.2.2 j hj'
    have hstar : ContDiff ℝ 1 (star : Matrix (Fin N) (Fin N) ℂ → _) := by
      let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ := LinearMap.toContinuousLinearMap
        { toFun := star, map_add' := star_add, map_smul' := fun c a => by rw [star_smul, star_trivial]; rfl }
      exact L.contDiff
    have hL : ∃ K', LipschitzOnWith K' (fun x => Ψ (f x)) (cubeBdry k) := lipschitz_comp hK fun x hx =>
      (contDiffAt_const.mul (hstar.contDiffAt.comp _
        ((contDiff_T (dot_ne hp (hvS x hx) (hpm x hx))).comp _ col.contDiff.contDiffAt))).mul contDiffAt_id
    obtain ⟨H, H1, H2, H3⟩ := ih _ hL hΨ
    refine ⟨fun x => T p q (V x) * w * H x, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · refine ContinuousOn.mul (ContinuousOn.mul (fun x hx => ?_) continuousOn_const) H1
      exact (contDiff_T (dot_ne hp (hV2 x hx).1 (hV2 x hx).2)).continuousAt.comp_continuousWithinAt (hV1 x hx)
    · exact G_mul (G_mul (T_spec hp hqS (hV2 x hx).1 (hV2 x hx).2 hqp).1 hw) (G_mono hsub (H2 x hx))
    · have t1 := (T_spec hp hqS (hvS x hx) (hpm x hx) hqp).1
      simp only [H3 x hx, hV3 x hx, Ψ]
      rw [mul_assoc, ← mul_assoc w, ← mul_assoc w, G_mul_star hw, one_mul, ← mul_assoc, G_mul_star t1, one_mul]

end YangMills.FluxCover.SUn

#print axioms YangMills.FluxCover.SUn.fill_G
