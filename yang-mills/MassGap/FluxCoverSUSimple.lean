import MassGap.FluxCoverSU
import MassGap.FluxCoverGraded

/-! # `SU(N)` and `SU(N)/Z_N` have a simple Lie algebra

`SU.isSimple` and `PSU.isSimple`, for every `N ≥ 2`. With `PSU.fluxCover` this makes the reduction of the strong goal apply to `SU(N)/Z_N`. The
clauses `GradedCore`, `CoreGrowth` and `PowerInsertions` stay hypotheses: `PSU.massGapStrongFor_of_graded`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FluxCover.SUn
open Function Set Matrix LocalBox

variable {m : ℕ}

/-- The skew matrices of trace zero. -/
def su (m : ℕ) : Submodule ℝ (Mat (m + 2)) := (SU m).lieAlgebra

theorem mem_su {X : Mat (m + 2)} : X ∈ su m ↔ star X = -X ∧ X.trace = 0 := Iff.rfl

section Ideal
variable {I : Submodule ℝ (Mat (m + 2))} (hI : I ≤ su m) (hid : ∀ X ∈ su m, ∀ Y ∈ I, X * Y - Y * X ∈ I)

/-- The complex span of an ideal. -/
def cx (I : Submodule ℝ (Mat (m + 2))) : Submodule ℂ (Mat (m + 2)) where
  carrier := {Z | ∃ X ∈ I, ∃ Y ∈ I, Z = X + Complex.I • Y}
  add_mem' := by
    rintro _ _ ⟨X, hX, Y, hY, rfl⟩ ⟨X', hX', Y', hY', rfl⟩
    exact ⟨_, I.add_mem hX hX', _, I.add_mem hY hY', by rw [smul_add]; abel⟩
  zero_mem' := ⟨0, I.zero_mem, 0, I.zero_mem, by simp⟩
  smul_mem' := by
    rintro c _ ⟨X, hX, Y, hY, rfl⟩
    refine ⟨c.re • X - c.im • Y, I.sub_mem (I.smul_mem _ hX) (I.smul_mem _ hY), c.im • X + c.re • Y, I.add_mem (I.smul_mem _ hX) (I.smul_mem _ hY), ?_⟩
    ext i j
    apply Complex.ext <;> simp <;> ring

include hid in
/-- It is an ideal for all matrices of trace zero. -/
theorem cx_br {W Z : Mat (m + 2)} (hW : W.trace = 0) (hZ : Z ∈ cx I) : W * Z - Z * W ∈ cx I := by
  obtain ⟨X, hX, Y, hY, rfl⟩ := hZ
  have hs : (star W).trace = 0 := by rw [star_eq_conjTranspose, trace_conjTranspose, hW, star_zero]
  have h1 : (1 / 2 : ℝ) • (W - star W) ∈ su m := by
    refine mem_su.2 ⟨?_, by rw [trace_smul, trace_sub, hW, hs, sub_zero, smul_zero]⟩
    rw [star_smul, star_sub, star_star, star_trivial, ← smul_neg, neg_sub]
  have h2 : (-(Complex.I / 2)) • (W + star W) ∈ su m := by
    refine mem_su.2 ⟨?_, by rw [trace_smul, trace_add, hW, hs, add_zero, smul_zero]⟩
    rw [star_smul, star_add, star_star, add_comm (star W), ← neg_smul]; congr 1
    simp [Complex.ext_iff]; norm_num
  have e : W = (1 / 2 : ℝ) • (W - star W) + Complex.I • ((-(Complex.I / 2)) • (W + star W)) := by
    rw [smul_smul]
    have : Complex.I * -(Complex.I / 2) = (1 / 2 : ℝ) := by
      rw [mul_neg, mul_div_assoc', Complex.I_mul_I]; push_cast; ring
    rw [this, Complex.coe_smul, ← smul_add]
    have : W - star W + (W + star W) = (2 : ℝ) • W := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  obtain ⟨A, hA⟩ : ∃ A, A = (1 / 2 : ℝ) • (W - star W) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (-(Complex.I / 2)) • (W + star W) := ⟨_, rfl⟩
  rw [← hA] at e h1; rw [← hB] at e h2
  refine ⟨_, I.sub_mem (hid _ h1 _ hX) (hid _ h2 _ hY), _, I.add_mem (hid _ h1 _ hY) (hid _ h2 _ hX), ?_⟩
  rw [e]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  abel

/-- The matrix units. -/
abbrev E (i j : Fin (m + 2)) : Mat (m + 2) := Matrix.single i j 1

theorem E_mul (i j k : Fin (m + 2)) : E i j * E j k = E i k := by simp [E]
theorem E_mul_ne {i j k l : Fin (m + 2)} (h : j ≠ k) : E i j * E k l = 0 := by simp [E, h]
theorem E_mul_mul (i j : Fin (m + 2)) (Z : Mat (m + 2)) : E j i * Z * E j i = Z i j • E j i := by
  ext a b; simp only [E, mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h1 : j = a <;> by_cases h2 : i = b <;> simp [h1, h2]
theorem E_trace {i j : Fin (m + 2)} (h : i ≠ j) : (E i j).trace = 0 := by simp [E, h]

variable {P : Submodule ℂ (Mat (m + 2))} (hP : ∀ W Z : Mat (m + 2), W.trace = 0 → Z ∈ P → W * Z - Z * W ∈ P)

include hP in
/-- An entry off the diagonal gives a matrix unit. -/
theorem unit_of_entry {Z : Mat (m + 2)} (hZ : Z ∈ P) {i j : Fin (m + 2)} (hij : i ≠ j) (h : Z i j ≠ 0) : E j i ∈ P := by
  have h1 := hP _ _ (E_trace hij.symm) (hP _ _ (E_trace hij.symm) hZ)
  have e : E j i * (E j i * Z - Z * E j i) - (E j i * Z - Z * E j i) * E j i = (-2 * Z i j) • E j i := by
    have h2 : E j i * E j i = 0 := E_mul_ne hij
    rw [mul_sub, sub_mul, ← mul_assoc, h2, zero_mul, ← mul_assoc, E_mul_mul, mul_assoc Z, h2, mul_zero, mul_smul, neg_smul, two_smul]; abel
  rw [e] at h1
  have := P.smul_mem (-2 * Z i j)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) h), one_smul] at this

include hP in
theorem unit_swap {i j : Fin (m + 2)} (hij : i ≠ j) (h : E i j ∈ P) : E j i ∈ P := unit_of_entry hP h hij (by simp [E])

include hP in
theorem unit_row {i j k : Fin (m + 2)} (hki : k ≠ i) (hkj : k ≠ j) (h : E i j ∈ P) : E k j ∈ P := by
  have := hP _ _ (E_trace hki) h
  rwa [E_mul, E_mul_ne hkj.symm, sub_zero] at this

include hP in
theorem unit_col {i j k : Fin (m + 2)} (hkj : k ≠ j) (hki : k ≠ i) (h : E i j ∈ P) : E i k ∈ P := by
  have := P.neg_mem (hP _ _ (E_trace hkj.symm) h)
  rwa [E_mul, E_mul_ne hki, zero_sub, neg_neg] at this

include hP in
theorem unit_all {i j : Fin (m + 2)} (hij : i ≠ j) (h : E i j ∈ P) (k l : Fin (m + 2)) (hkl : k ≠ l) : E k l ∈ P := by
  -- first the row, then the column
  have key : ∀ i j : Fin (m + 2), i ≠ j → E i j ∈ P → k ≠ j → E k l ∈ P := fun i j _ h hkj => by
    have h1 : E k j ∈ P := by
      rcases eq_or_ne k i with rfl | hki
      · exact h
      · exact unit_row hP hki hkj h
    rcases eq_or_ne l j with rfl | hlj
    · exact h1
    · exact unit_col hP hlj hkl.symm h1
  rcases eq_or_ne k j with rfl | hkj
  · exact key _ _ hij.symm (unit_swap hP hij h) hij.symm
  · exact key _ _ hij h hkj

include hP in
/-- **A nonzero complex ideal contains every matrix of trace zero.** -/
theorem all_of_ne {Z : Mat (m + 2)} (hZ : Z ∈ P) (hZ0 : Z ≠ 0) (hZt : Z.trace = 0) {X : Mat (m + 2)} (hX : X.trace = 0) : X ∈ P := by
  obtain ⟨i, j, hij, h⟩ : ∃ i j : Fin (m + 2), i ≠ j ∧ E i j ∈ P := by
    by_cases hd : ∃ i j, i ≠ j ∧ Z i j ≠ 0
    · obtain ⟨i, j, hij, h⟩ := hd; exact ⟨j, i, hij.symm, unit_of_entry hP hZ hij h⟩
    · push Not at hd
      have hdiag : Z = diagonal fun i => Z i i := by
        ext i j
        rcases eq_or_ne i j with rfl | hij
        · simp
        · rw [hd i j hij, diagonal_apply_ne _ hij]
      obtain ⟨i, hi⟩ : ∃ i, Z i i ≠ Z 0 0 := by
        by_contra hc; push Not at hc
        have h1 : Z.trace = ((m + 2 : ℕ) : ℂ) * Z 0 0 := by
          exact (Finset.sum_congr rfl fun i _ => (hc i : diag Z i = Z 0 0)).trans (by simp)
        rw [hZt] at h1
        have h2 : Z 0 0 = 0 := (mul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast (by omega : m + 2 ≠ 0))
        apply hZ0; rw [hdiag]; ext a b; simp [diagonal_apply, hc, h2]
      have hi0 : i ≠ 0 := by rintro rfl; exact hi rfl
      refine ⟨i, 0, hi0, ?_⟩
      have h1 := hP _ _ (E_trace hi0) hZ
      have e : E i 0 * Z - Z * E i 0 = (Z 0 0 - Z i i) • E i 0 := by
        conv_lhs => rw [hdiag]
        ext a b
        simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, E, Matrix.single_apply, smul_eq_mul]
        split_ifs with h
        · rw [← h.1, ← h.2]; ring
        · ring
      rw [e] at h1
      have := P.smul_mem (Z 0 0 - Z i i)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hi.symm), one_smul] at this
  have hall := unit_all hP hij h
  have hdg : ∀ i, E i i - E 0 0 ∈ P := fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [sub_self]; exact P.zero_mem
    · have := hP _ _ (E_trace hi) (hall 0 i hi.symm); rwa [E_mul, E_mul] at this
  have e : X = ∑ i, ∑ j, (if i = j then X i i • (E i i - E 0 0) else X i j • E i j) := by
    have h1 : ∀ i j, (if i = j then X i i • (E i i - E 0 0) else X i j • E i j) = X i j • E i j - if i = j then X i i • E 0 0 else 0 := fun i j => by
      split_ifs with h
      · subst h; rw [smul_sub]
      · rw [sub_zero]
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_smul]
    have h2 : ∑ i, X i i = 0 := hX
    rw [h2, zero_smul, sub_zero]
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp [E, Matrix.smul_single]
  rw [e]
  refine P.sum_mem fun i _ => P.sum_mem fun j _ => ?_
  split_ifs with h
  · exact P.smul_mem _ (hdg i)
  · exact P.smul_mem _ (hall i j h)

include hI hid in
/-- **`su(N)` has no proper ideal.** -/
theorem ideal_eq : I = ⊥ ∨ I = su m := by
  by_cases h0 : I = ⊥
  · exact Or.inl h0
  right
  obtain ⟨Z, hZ, hZ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  refine le_antisymm hI fun X hX => ?_
  have hXs := mem_su.1 hX
  obtain ⟨A, hA, B, hB, e⟩ := all_of_ne (P := cx I) (fun _ _ hW h => cx_br hid hW h) ⟨Z, hZ, 0, I.zero_mem, by simp⟩ hZ0 (mem_su.1 (hI hZ)).2 hXs.2
  -- a matrix that is skew and Hermitian vanishes
  have h1 : star (Complex.I • B) = Complex.I • B := by rw [star_smul, (mem_su.1 (hI hB)).1]; simp
  have h2 : star (Complex.I • B) = -(Complex.I • B) := by
    have : Complex.I • B = X - A := by rw [e]; abel
    rw [this, star_sub, hXs.1, (mem_su.1 (hI hA)).1]; abel
  have h3 : Complex.I • B = 0 := by
    ext i j
    have := congrFun (congrFun (h1.symm.trans h2) i) j
    exact self_eq_neg.1 this
  rw [e, h3, add_zero]; exact hA
end Ideal

/-- Two elements of `su(N)` that do not commute. -/
theorem exists_br : ∃ X ∈ su m, ∃ Y ∈ su m, X * Y - Y * X ≠ 0 := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  refine ⟨E 0 1 - E 1 0, mem_su.2 ⟨?_, ?_⟩, Complex.I • (E 0 1 + E 1 0), mem_su.2 ⟨?_, ?_⟩, fun h => ?_⟩
  · simp [E, star_eq_conjTranspose]
  · rw [trace_sub, E_trace h01, E_trace h01.symm, sub_self]
  · simp [E, star_eq_conjTranspose, Matrix.single_neg]
  · rw [trace_smul, trace_add, E_trace h01, E_trace h01.symm, add_zero, smul_zero]
  · have h1 := congrFun (congrFun h 0) 0
    simp only [mul_smul_comm, smul_mul_assoc, sub_mul, mul_add, add_mul, mul_sub, E_mul, E_mul_ne h01, E_mul_ne h01.symm] at h1
    simp [E, Complex.ext_iff] at h1

/-- **`SU(N)` is simple**, `N ≥ 2`. -/
theorem SU.isSimple (m : ℕ) : (SU m).IsSimple := ⟨exists_br, fun _ hI hid => ideal_eq hI hid⟩

/-! ## The quotient -/

theorem act_mul (Y Y' : Big m) (X : Mat (m + 2)) : act' (Y * Y') X = act' Y (act' Y' X) := by
  ext i j
  have h : (fun s => act' Y' X ((e m).symm s).1 ((e m).symm s).2) = Y' *ᵥ fun s => X ((e m).symm s).1 ((e m).symm s).2 := by
    funext s; simp [act']
  rw [act', act', of_apply, of_apply, h, mulVec_mulVec]

theorem dK_br {A B : Mat (m + 2)} (hA : A ∈ su m) (hB : B ∈ su m) : dK m (A * B - B * A) = dK m A * dK m B - dK m B * dK m A := by
  have hsub : ∀ (Y Y' : Big m) (X : Mat (m + 2)), act' (Y - Y') X = act' Y X - act' Y' X := fun Y Y' X => by
    ext i j; simp [act_apply, sub_mul, Finset.sum_sub_distrib]
  refine act_inj fun X => ?_
  rw [hsub, act_mul, act_mul, act_dK, act_dK, act_dK, act_dK, act_dK, star_sub, star_mul, star_mul, (mem_su.1 hA).1, (mem_su.1 hB).1]
  noncomm_ring

theorem dK_inj {A : Mat (m + 2)} (hA : A ∈ su m) (h : dK m A = 0) : A = 0 := by
  have h1 : ∀ X, A * X = X * A := fun X => by
    have h2 := act_dK A X
    have h0 : act' (0 : Big m) X = 0 := by ext i j; simp [act_apply]
    rw [h, h0, (mem_su.1 hA).1, mul_neg, ← sub_eq_add_neg] at h2
    exact sub_eq_zero.1 h2.symm
  have h2 := scalar_of_commute h1
  have h3 := (mem_su.1 hA).2
  rw [h2, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h3
  rw [h2, (mul_eq_zero.1 h3).resolve_right (by exact_mod_cast (by omega : m + 2 ≠ 0)), zero_smul]

/-- **`SU(N)/Z_N` is simple**, `N ≥ 2`. -/
theorem PSU.isSimple (m : ℕ) : (PSU m).IsSimple := by
  constructor
  · obtain ⟨X, hX, Y, hY, h⟩ := exists_br (m := m)
    refine ⟨dK m X, ⟨X, hX, rfl⟩, dK m Y, ⟨Y, hY, rfl⟩, fun h0 => h ?_⟩
    have h1 : X * Y - Y * X ∈ su m := by
      refine mem_su.2 ⟨?_, by rw [trace_sub, trace_mul_comm, sub_self]⟩
      rw [star_sub, star_mul, star_mul, (mem_su.1 hX).1, (mem_su.1 hY).1]; noncomm_ring
    exact dK_inj h1 ((dK_br hX hY).trans h0)
  · intro J hJ hid
    have hJ' : J ≤ (su m).map (dK m) := hJ
    have key := ideal_eq (I := J.comap (dK m) ⊓ su m) inf_le_right (fun X hX Y hY => by
      refine ⟨?_, ?_⟩
      · change dK m (X * Y - Y * X) ∈ J
        rw [dK_br hX hY.2]; exact hid _ ⟨X, hX, rfl⟩ _ hY.1
      · have hY2 := hY.2
        refine mem_su.2 ⟨?_, by rw [trace_sub, trace_mul_comm, sub_self]⟩
        rw [star_sub, star_mul, star_mul, (mem_su.1 hX).1, (mem_su.1 hY2).1]; noncomm_ring)
    rcases key with h | h
    · left
      refine (Submodule.eq_bot_iff _).2 fun Y hY => ?_
      obtain ⟨A, hA, rfl⟩ := hJ' hY
      have : A ∈ J.comap (dK m) ⊓ su m := ⟨hY, hA⟩
      rw [h] at this
      have h0 : A = 0 := (Submodule.mem_bot ℝ).1 this
      exact (congrArg (dK m) h0).trans (map_zero _)
    · right
      refine le_antisymm hJ ?_
      rintro _ ⟨A, hA, rfl⟩
      have : A ∈ su m := hA
      rw [← h] at this; exact this.1

/-- **The strong goal for `SU(N)/Z_N`**, `N ≥ 2`, from clauses about one family. `GradedCore` and `CoreGrowth` are **open**. The covering data
are proved. -/
theorem PSU.massGapStrongFor_of_graded (m : ℕ) : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧
    ∀ (B : Strong.Maxwell.Reference (PSU m)) (C : WilsonFamily (PSU m)), Strong.Realizes B C →
      GradedCore C (sectors C (PSU.fluxCover m) δ c) → CoreGrowth C (sectors C (PSU.fluxCover m) δ c) → PowerInsertions C →
        YangMillsMassGapStrongFor (PSU m) :=
  FluxCover.massGapStrongFor_of_graded (PSU.fluxCover m)

end YangMills.FluxCover.SUn

#print axioms YangMills.FluxCover.SUn.SU.isSimple
#print axioms YangMills.FluxCover.SUn.PSU.isSimple
#print axioms YangMills.FluxCover.SUn.PSU.massGapStrongFor_of_graded
