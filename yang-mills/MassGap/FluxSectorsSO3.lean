import MassGap.FluxSectors
import MassGap.GoalSanity

/-! # `SO(3)` as a gauge group, and its double cover by `SU(2)`

`SO3.group` is the group of real unitary 3 by 3 matrices of determinant 1, with the real skew matrices as Lie algebra.
`SO3.isSimple`, `SO3.isConnected` and `SO3.cover : DoubleCover SO3.group` are proved, so
`massGapStrongFor_of_fluxSectors` applies to an actual group (`SO3.massGapStrong`). The clauses stay open. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.LocalBox.SO3
open Filter Set Function Sanity
open scoped Matrix.Norms.Frobenius

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

/-! ## The group -/

/-- Matrices with real entries. -/
def realMat : Subalgebra ℝ M3 where
  carrier := {X | ∀ i j, (X i j).im = 0}
  mul_mem' := by
    intro a b ha hb i j
    have ha' : ∀ i j, (a i j).im = 0 := ha
    have hb' : ∀ i j, (b i j).im = 0 := hb
    simp [Matrix.mul_apply, Fin.sum_univ_three, ha', hb']
  add_mem' := by
    intro a b ha hb i j
    have ha' : (a i j).im = 0 := ha i j
    have hb' : (b i j).im = 0 := hb i j
    simp [ha', hb']
  algebraMap_mem' := by
    intro r i j
    by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]

/-- `O(3)`. -/
def O3 : GaugeGroup := ofAlgebra 2 realMat (by
  intro X hX i j
  simp [Matrix.star_apply, hX j i])

theorem det_sq (u : UnitaryRepresentation 2) (hu : u ∈ O3.image) : u.val.det * u.val.det = 1 := by
  have hr : ∀ i j, (u.val i j).im = 0 := hu
  have hs : star u.val = u.val.transpose := by
    ext i j
    simp [Matrix.star_apply, Complex.ext_iff, hr j i]
  have h := Matrix.mem_unitaryGroup_iff.mp u.2
  rw [hs] at h
  have := congrArg Matrix.det h
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this

theorem exp_half (X : M3) (t : ℝ) :
    NormedSpace.exp (t • X) = NormedSpace.exp ((t / 2) • X) * NormedSpace.exp ((t / 2) • X) := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]

/-- `SO(3)` in its defining representation. -/
def group : GaugeGroup where
  n := 2
  image :=
    { carrier := {u | u ∈ O3.image ∧ u.val.det = 1}
      mul_mem' := fun ha hb => ⟨O3.image.mul_mem ha.1 hb.1, by
        change (_ * _ : M3).det = 1
        rw [Matrix.det_mul, ha.2, hb.2, one_mul]⟩
      one_mem' := ⟨O3.image.one_mem, Matrix.det_one⟩
      inv_mem' := fun {u} hu => ⟨O3.image.inv_mem hu.1, by
        have h : (u * u⁻¹).val.det = 1 := by rw [mul_inv_cancel]; exact Matrix.det_one
        change (u.val * (u⁻¹).val).det = 1 at h
        rwa [Matrix.det_mul, hu.2, one_mul] at h⟩ }
  imageClosed := O3.imageClosed.inter
    (isClosed_eq (continuous_subtype_val.matrix_det) continuous_const)
  lieAlgebra := O3.lieAlgebra
  generates := fun X => by
    refine (O3.generates X).trans ?_
    constructor
    · intro h t
      obtain ⟨u, hu⟩ := h (t / 2)
      have hu' : (u.1.val : M3) = NormedSpace.exp ((t / 2) • X) := hu
      have e : NormedSpace.exp (t • X) = (u.1.val : M3) * u.1.val := by
        rw [hu']; exact exp_half X t
      refine ⟨⟨u.1 * u.1, O3.image.mul_mem u.2 u.2, ?_⟩, ?_⟩
      · change (_ * _ : M3).det = 1
        rw [Matrix.det_mul]; exact det_sq u.1 u.2
      · exact e.symm
    · intro h t
      obtain ⟨u, hu⟩ := h t
      exact ⟨⟨u.1, u.2.1⟩, hu⟩

theorem mem_iff (u : UnitaryRepresentation 2) :
    u ∈ group.image ↔ (∀ i j, (u.val i j).im = 0) ∧ u.val.det = 1 := Iff.rfl

/-! ## The Lie algebra is simple -/

def e1 : M3 := !![0, 0, 0; 0, 0, -2; 0, 2, 0]
def e2 : M3 := !![0, 0, 2; 0, 0, 0; -2, 0, 0]
def e3 : M3 := !![0, -2, 0; 2, 0, 0; 0, 0, 0]

theorem span (X : M3) : ((∀ i j, (X i j).im = 0) ∧ star X = -X) ↔
    ∃ a b c : ℝ, X = a • e1 + b • e2 + c • e3 := by
  constructor
  · rintro ⟨h, hs⟩
    have hk : ∀ i j, (X j i).re = -(X i j).re := fun i j => by
      have := congrArg Complex.re (congrFun (congrFun hs i) j)
      simpa [Matrix.star_apply] using this
    have h0 := hk 0 0
    have h1 := hk 1 1
    have h2 := hk 2 2
    refine ⟨(X 2 1).re / 2, (X 0 2).re / 2, (X 1 0).re / 2, ?_⟩
    have k1 := hk 2 1
    have k2 := hk 0 2
    have k3 := hk 1 0
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [e1, e2, e3, h] <;> linarith
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [e1, e2, e3]
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Matrix.star_apply, e1, e2, e3]

theorem isSimple : group.IsSimple := by
  refine isSimple_of_triple group e1 e2 e3 (fun X => span X) ?_ ?_ ?_ ?_
  · change e1 * e2 - e2 * e1 = (2 : ℝ) • e3
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [e1, e2, e3]
  · change e2 * e3 - e3 * e2 = (2 : ℝ) • e1
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [e1, e2, e3]
  · change e3 * e1 - e1 * e3 = (2 : ℝ) • e2
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [e1, e2, e3]
  · intro h
    have h' : e3 = 0 := h
    have := congrFun (congrFun h' 1) 0
    simp [e3] at this

/-! ## Rotations from quaternions -/

/-- The rotation of the quaternion `w + x i + y j + z k`, before normalization. -/
def rotR (w x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![w^2 + x^2 - y^2 - z^2, 2 * (x*y - w*z), 2 * (x*z + w*y);
     2 * (x*y + w*z), w^2 - x^2 + y^2 - z^2, 2 * (y*z - w*x);
     2 * (x*z - w*y), 2 * (y*z + w*x), w^2 - x^2 - y^2 + z^2]

/-- The rotation of `!![a, b; -star b, star a]`. -/
def rot (a b : ℂ) : M3 := (rotR a.re a.im b.re b.im).map Complex.ofReal

theorem rotR_mul (w x y z w' x' y' z' : ℝ) : rotR w x y z * rotR w' x' y' z' =
    rotR (w*w' - x*x' - y*y' - z*z') (w*x' + x*w' + y*z' - z*y')
      (w*y' - x*z' + y*w' + z*x') (w*z' + x*y' - y*x' + z*w') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotR, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem rotR_orth {w x y z : ℝ} (h : w^2 + x^2 + y^2 + z^2 = 1) :
    rotR w x y z * (rotR w x y z).transpose = 1 := by
  have e : (rotR w x y z).transpose = rotR w (-x) (-y) (-z) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotR] <;> ring
  rw [e, rotR_mul]
  have h1 : w*w - x*(-x) - y*(-y) - z*(-z) = 1 := by linear_combination h
  rw [h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotR] <;> ring

theorem rotR_det {w x y z : ℝ} (h : w^2 + x^2 + y^2 + z^2 = 1) : (rotR w x y z).det = 1 := by
  have e : (rotR w x y z).det = (w^2 + x^2 + y^2 + z^2)^3 := by
    simp [rotR, Matrix.det_fin_three]; ring
  rw [e, h, one_pow]

/-- The matrix of an element of `SU(2)`. -/
def mat (u : SU2.image) : Matrix (Fin 2) (Fin 2) ℂ := u.1.val

theorem norm_one (u : SU2.image) :
    (mat u 0 0).re^2 + (mat u 0 0).im^2 + (mat u 0 1).re^2 + (mat u 0 1).im^2 = 1 := by
  have h0 : mat u * star (mat u) = 1 := Matrix.mem_unitaryGroup_iff.mp u.1.2
  have h := congrFun (congrFun h0 0) 0
  have := congrArg Complex.re h
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at this
  linarith

theorem map_mul' (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal :=
  (Matrix.map_mul (f := Complex.ofRealHom)).symm

theorem rot_mem {a b : ℂ} (h : a.re^2 + a.im^2 + b.re^2 + b.im^2 = 1) :
    ∃ hu : rot a b ∈ Matrix.unitaryGroup (Fin 3) ℂ, (⟨rot a b, hu⟩ : UnitaryRepresentation 2) ∈ group.image := by
  have hs : star (rot a b) = (rotR a.re a.im b.re b.im).transpose.map Complex.ofReal := by
    ext i j; simp [rot, Matrix.star_apply]
  have hu : rot a b ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, hs, rot]
    rw [map_mul', rotR_orth h]
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.map_apply, Matrix.one_apply_eq]
    · simp [Matrix.map_apply, Matrix.one_apply_ne hij]
  refine ⟨hu, fun i j => ?_, ?_⟩
  · simp [rot]
  · change (rot a b).det = 1
    have := (Complex.ofRealHom.map_det (rotR a.re a.im b.re b.im)).symm
    rw [rotR_det h, map_one] at this
    exact this

/-- The covering map. -/
def cov (u : SU2.image) : group.image :=
  ⟨⟨rot (mat u 0 0) (mat u 0 1), (rot_mem (norm_one u)).choose⟩, (rot_mem (norm_one u)).choose_spec⟩

theorem cov_val (u : SU2.image) : (cov u).1.val = rot (mat u 0 0) (mat u 0 1) := rfl

def hom : SU2.image →* group.image := MonoidHom.mk' cov fun u v => by
  apply Subtype.ext; apply Subtype.ext
  change rot ((mat u * mat v) 0 0)
    ((mat u * mat v) 0 1) =
    rot (mat u 0 0) (mat u 0 1) * rot (mat v 0 0) (mat v 0 1)
  have hv : mat v 1 1 = star (mat v 0 0) ∧ mat v 1 0 = -star (mat v 0 1) := v.2
  unfold rot
  rw [map_mul', rotR_mul]
  congr 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hv.1, hv.2]
  congr 1 <;> simp <;> ring

theorem continuous_hom : Continuous hom := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have h : ∀ i j, Continuous fun u : SU2.image => (mat u i j : ℂ) := fun i j =>
    (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i j
  have h0 := h 0 0
  have h1 := h 0 1
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [rot, rotR] <;> fun_prop

/-! ## The kernel -/

theorem kernel (x : SU2.image) : hom x = 1 ↔ x.val.val = 1 ∨ x.val.val = -1 := by
  change _ ↔ mat x = 1 ∨ mat x = -1
  have hx : mat x 1 1 = star (mat x 0 0) ∧ mat x 1 0 = -star (mat x 0 1) := x.2
  have hn := norm_one x
  constructor
  · intro h
    have h' : rot (mat x 0 0) (mat x 0 1) = 1 := congrArg (fun u : group.image => u.1.val) h
    have d0 := congrArg Complex.re (congrFun (congrFun h' 0) 0)
    have d1 := congrArg Complex.re (congrFun (congrFun h' 1) 1)
    have d2 := congrArg Complex.re (congrFun (congrFun h' 2) 2)
    simp [rot, rotR] at d0 d1 d2
    norm_cast at d0 d1 d2
    have a1 : (mat x 0 0).im = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.1; linarith
    have a2 : (mat x 0 1).re = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.1; linarith
    have a3 : (mat x 0 1).im = 0 := by
      apply pow_eq_zero_iff (two_ne_zero) |>.1; linarith
    rw [a1, a2, a3] at hn
    have : (mat x 0 0).re = 1 ∨ (mat x 0 0).re = -1 := by
      have h0 : ((mat x 0 0).re - 1) * ((mat x 0 0).re + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h
      · left; linarith
      · right; linarith
    rcases this with a0 | a0
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [hx, a0, a1, a2, a3]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [hx, a0, a1, a2, a3]
  · intro h
    apply Subtype.ext; apply Subtype.ext
    change rot (mat x 0 0) (mat x 0 1) = 1
    rcases h with h | h <;> rw [h] <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [rot, rotR]

/-! ## Every rotation comes from a quaternion -/

/-- The case of trace above `-1`. -/
theorem lift_real {R : Matrix (Fin 3) (Fin 3) ℝ} (h1 : R * R.transpose = 1) (hd : R.det = 1)
    (ht : 0 < 1 + R 0 0 + R 1 1 + R 2 2) :
    ∃ w x y z : ℝ, w^2 + x^2 + y^2 + z^2 = 1 ∧ rotR w x y z = R := by
  have h2 : R.transpose * R = 1 := mul_eq_one_comm.1 h1
  have hadj : R.adjugate = R.transpose := by
    calc R.adjugate = R.transpose * (R * R.adjugate) := by rw [← mul_assoc, h2, one_mul]
      _ = R.transpose := by rw [Matrix.mul_adjugate, hd, one_smul, mul_one]
  have r : ∀ i j, (R * R.transpose) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by rw [h1]
  have c : ∀ i j, (R.transpose * R) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by rw [h2]
  have a : ∀ i j, R.adjugate i j = R.transpose i j := fun i j => by rw [hadj]
  have r00 := r 0 0; have r11 := r 1 1; have r22 := r 2 2
  have r01 := r 0 1; have r02 := r 0 2; have r12 := r 1 2
  have c00 := c 0 0; have c11 := c 1 1; have c22 := c 2 2
  have c01 := c 0 1; have c02 := c 0 2; have c12 := c 1 2
  have a00 := a 0 0; have a11 := a 1 1; have a22 := a 2 2
  have a01 := a 0 1; have a02 := a 0 2; have a12 := a 1 2
  have a10 := a 1 0; have a20 := a 2 0; have a21 := a 2 1
  clear r c a
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.adjugate_fin_three] at *
  obtain ⟨w, hw, hw2⟩ : ∃ w : ℝ, 0 < w ∧ 4 * w^2 = 1 + R 0 0 + R 1 1 + R 2 2 :=
    ⟨Real.sqrt (1 + R 0 0 + R 1 1 + R 2 2) / 2, by positivity, by
      rw [div_pow, Real.sq_sqrt ht.le]; ring⟩
  have hw0 : w ≠ 0 := hw.ne'
  generalize e00 : R 0 0 = p00, e01 : R 0 1 = p01, e02 : R 0 2 = p02, e10 : R 1 0 = p10, e11 : R 1 1 = p11, e12 : R 1 2 = p12,
    e20 : R 2 0 = p20, e21 : R 2 1 = p21, e22 : R 2 2 = p22 at *
  have A : (p21 - p12)^2 = 4*w^2 * (1 + p00 - p11 - p22) := by rw [hw2]; linarith
  have B : (p02 - p20)^2 = 4*w^2 * (1 - p00 + p11 - p22) := by rw [hw2]; linarith
  have C : (p10 - p01)^2 = 4*w^2 * (1 - p00 - p11 + p22) := by rw [hw2]; linarith
  have D : (p21 - p12) * (p02 - p20) = 4*w^2 * (p01 + p10) := by rw [hw2]; linarith
  have E : (p21 - p12) * (p10 - p01) = 4*w^2 * (p02 + p20) := by rw [hw2]; linarith
  have F : (p02 - p20) * (p10 - p01) = 4*w^2 * (p12 + p21) := by rw [hw2]; linarith
  have h4 : (4 * w) ≠ 0 := by positivity
  have hx2 : ((p21 - p12) / (4*w))^2 = (1 + p00 - p11 - p22) / 4 := by
    rw [div_pow, A]; field_simp
  have hy2 : ((p02 - p20) / (4*w))^2 = (1 - p00 + p11 - p22) / 4 := by
    rw [div_pow, B]; field_simp
  have hz2 : ((p10 - p01) / (4*w))^2 = (1 - p00 - p11 + p22) / 4 := by
    rw [div_pow, C]; field_simp
  have hxy : (p21 - p12) / (4*w) * ((p02 - p20) / (4*w)) = (p01 + p10) / 4 := by
    rw [div_mul_div_comm, D]; field_simp
  have hxz : (p21 - p12) / (4*w) * ((p10 - p01) / (4*w)) = (p02 + p20) / 4 := by
    rw [div_mul_div_comm, E]; field_simp
  have hyz : (p02 - p20) / (4*w) * ((p10 - p01) / (4*w)) = (p12 + p21) / 4 := by
    rw [div_mul_div_comm, F]; field_simp
  have hwx : w * ((p21 - p12) / (4*w)) = (p21 - p12) / 4 := by field_simp
  have hwy : w * ((p02 - p20) / (4*w)) = (p02 - p20) / 4 := by field_simp
  have hwz : w * ((p10 - p01) / (4*w)) = (p10 - p01) / 4 := by field_simp
  refine ⟨w, (p21 - p12) / (4*w), (p02 - p20) / (4*w), (p10 - p01) / (4*w), ?_, ?_⟩
  · linarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotR, e00, e01, e02, e10, e11, e12, e20, e21, e22] <;> linarith

/-- Every rotation is the rotation of a unit quaternion. -/
theorem lift_all {R : Matrix (Fin 3) (Fin 3) ℝ} (h1 : R * R.transpose = 1) (hd : R.det = 1) :
    ∃ w x y z : ℝ, w^2 + x^2 + y^2 + z^2 = 1 ∧ rotR w x y z = R := by
  -- multiply by a half turn about an axis to make the trace larger than `-1`
  have key : ∀ x y z : ℝ, x^2 + y^2 + z^2 = 1 →
      0 < 1 + (R * rotR 0 x y z) 0 0 + (R * rotR 0 x y z) 1 1 + (R * rotR 0 x y z) 2 2 →
      ∃ w x y z : ℝ, w^2 + x^2 + y^2 + z^2 = 1 ∧ rotR w x y z = R := by
    intro x y z hu ht
    have hu' : (0:ℝ)^2 + x^2 + y^2 + z^2 = 1 := by linarith
    have ho := rotR_orth hu'
    obtain ⟨a, b, c, d, hn, he⟩ := lift_real (R := R * rotR 0 x y z)
      (by rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc (rotR 0 x y z), ho, one_mul, h1])
      (by rw [Matrix.det_mul, hd, rotR_det hu', one_mul]) ht
    have hsq : rotR 0 x y z * rotR 0 x y z = 1 := by
      have e : (rotR 0 x y z).transpose = rotR 0 x y z := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [rotR]
      rwa [e] at ho
    refine ⟨_, _, _, _, ?_, (rotR_mul a b c d 0 x y z).symm.trans ?_⟩
    · linear_combination (a^2 + b^2 + c^2 + d^2) * hu + hn
    · rw [he, mul_assoc, hsq, mul_one]
  by_cases h0 : 0 < 1 + R 0 0 + R 1 1 + R 2 2
  · exact lift_real h1 hd h0
  by_cases hx : 0 < 1 + R 0 0 - R 1 1 - R 2 2
  · refine key 1 0 0 (by norm_num) ?_
    simp [rotR, Matrix.mul_apply, Fin.sum_univ_three]; linarith
  by_cases hy : 0 < 1 - R 0 0 + R 1 1 - R 2 2
  · refine key 0 1 0 (by norm_num) ?_
    simp [rotR, Matrix.mul_apply, Fin.sum_univ_three]; linarith
  · refine key 0 0 1 (by norm_num) ?_
    simp [rotR, Matrix.mul_apply, Fin.sum_univ_three]; linarith

theorem surjective : Surjective hom := by
  intro R
  let R' : Matrix (Fin 3) (Fin 3) ℝ := (R.1.val : M3).map Complex.re
  have hr : ∀ i j, ((R.1.val : M3) i j).im = 0 := R.2.1
  have hR : R'.map Complex.ofReal = (R.1.val : M3) := by
    ext i j; exact Complex.ext rfl (by simp [hr i j])
  have hinj : Injective fun A : Matrix (Fin 3) (Fin 3) ℝ => A.map Complex.ofReal :=
    Matrix.map_injective Complex.ofReal_injective
  have h1 : R' * R'.transpose = 1 := by
    apply hinj
    change (R' * R'.transpose).map Complex.ofReal = (1 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal
    have hs : R'.transpose.map Complex.ofReal = star (R.1.val : M3) := by
      rw [← hR]; ext i j
      change ((R' j i : ℝ) : ℂ) = star ((R' j i : ℝ) : ℂ)
      simp
    rw [← map_mul', hR, hs]
    refine (Matrix.mem_unitaryGroup_iff.mp R.1.2).trans ?_
    exact (Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one).symm
  have hd : R'.det = 1 := by
    apply Complex.ofReal_injective
    have := Complex.ofRealHom.map_det R'
    refine this.trans ?_
    change (R'.map Complex.ofReal).det = _
    rw [hR, Complex.ofReal_one]; exact R.2.2
  obtain ⟨w, x, y, z, hn, he⟩ := lift_all h1 hd
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![⟨w, x⟩, ⟨y, z⟩; -star ⟨y, z⟩, star ⟨w, x⟩]
  have hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> linarith
  refine ⟨⟨⟨A, hA⟩, by change _ ∧ _; constructor <;> simp [A]⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  change (rotR w x y z).map Complex.ofReal = (R.1.val : M3)
  rw [he, hR]

/-! ## The gauge group and the strong goal -/

/-- `SO(3)` is `SU(2)/{1, -1}`. -/
def cover : DoubleCover group := ⟨hom, continuous_hom, surjective, kernel⟩

theorem isConnected : group.IsConnected := by
  haveI : ConnectedSpace SU2.image := isConnected_SU2
  exact surjective.connectedSpace continuous_hom

/-- **The strong goal for `SO(3)`, an actual group.** `published` is the published theorem, not verified here;
`opens` is **open**. -/
theorem massGapStrong (published : UpstreamFullExistence)
    (opens : ∀ (B : Strong.Maxwell.Reference group) (C : WilsonFamily group), Strong.Realizes B C →
      CoreBox C (fluxSectors C cover.toCover) ∧ CoreSmooth C (fluxSectors C cover.toCover) ∧
      RuleReached C (fluxRule C cover.toCover) (fluxCore C cover.toCover) ∧ PowerInsertions C ∧
      PowerRare C (fluxCore C cover.toCover)) : YangMillsMassGapStrongFor group :=
  massGapStrongFor_of_fluxSectors published isSimple cover opens

end YangMills.LocalBox.SO3

#print axioms YangMills.LocalBox.SO3.mem_iff
#print axioms YangMills.LocalBox.SO3.isSimple
#print axioms YangMills.LocalBox.SO3.isConnected
#print axioms YangMills.LocalBox.SO3.cover
#print axioms YangMills.LocalBox.SO3.massGapStrong
