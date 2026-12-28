import YangMills.TrackE.Balls

/-!
# Track E: small balls and a maximal torus in SU(2)

* `su2_m_lower`: `1/n³ ≤ m (16π/n)`, from the parametrisation of SU(2) by three angles.
* `diagT`: the diagonal one-parameter subgroup, of period `1`.
* `diagT_sep`: distinct `M`-th division points of it are at distance at least `4/M`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackE

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B Complex

theorem fr_le_of_entries {A : Matrix (Fin 2) (Fin 2) ℂ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i j, ‖A i j‖ ≤ e) : fr A ≤ 2 * e := by
  have h1 : fr A ^ 2 ≤ (2 * e) ^ 2 := by
    unfold fr
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have : ∀ i j, ‖(toE A) (i, j)‖ ^ 2 ≤ e ^ 2 := fun i j =>
      pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    simp only [Fin.sum_univ_two]
    linarith [this 0 0, this 0 1, this 1 0, this 1 1]
  exact (pow_le_pow_iff_left₀ (fr_nonneg _) (by positivity) two_ne_zero).1 h1

theorem entry_le_fr {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) : ‖A i j‖ ≤ fr A :=
  PiLp.norm_apply_le (toE A) (i, j)

/-! ## Angles -/

theorem norm_expI_sub (a b : ℝ) : ‖exp (a * I) - exp (b * I)‖ ≤ |a - b| := by
  have h : exp (a * I) - exp (b * I) = exp (b * I) * (exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem polar_sub {ρ ρ' α α' δ : ℝ} (hρ : |ρ| ≤ 1) (h1 : |ρ - ρ'| ≤ δ) (h2 : |α - α'| ≤ δ) :
    ‖(ρ : ℂ) * exp (α * I) - ρ' * exp (α' * I)‖ ≤ 2 * δ := by
  have h : (ρ : ℂ) * exp (α * I) - ρ' * exp (α' * I) =
      ρ * (exp (α * I) - exp (α' * I)) + ((ρ - ρ' : ℝ) : ℂ) * exp (α' * I) := by push_cast; ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [norm_expI_sub α α', norm_nonneg (exp (α * I) - exp (α' * I)), abs_nonneg ρ]

/-- SU(2) by three angles. -/
def ang (θ α γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ) * exp (α * I), -((Real.sin θ : ℂ) * exp ((-γ : ℝ) * I));
     (Real.sin θ : ℂ) * exp (γ * I), (Real.cos θ : ℂ) * exp ((-α : ℝ) * I)]

theorem ang_sub {θ θ' α α' γ γ' δ : ℝ} (hδ : 0 ≤ δ) (h1 : |θ - θ'| ≤ δ) (h2 : |α - α'| ≤ δ)
    (h3 : |γ - γ'| ≤ δ) : fr (ang θ α γ - ang θ' α' γ') ≤ 4 * δ := by
  have hc : |Real.cos θ - Real.cos θ'| ≤ δ := (Real.abs_cos_sub_cos_le θ θ').trans h1
  have hs : |Real.sin θ - Real.sin θ'| ≤ δ := (Real.abs_sin_sub_sin_le θ θ').trans h1
  have h2' : |-α - -α'| ≤ δ := by rwa [neg_sub_neg, abs_sub_comm]
  have h3' : |-γ - -γ'| ≤ δ := by rwa [neg_sub_neg, abs_sub_comm]
  have := fr_le_of_entries (A := ang θ α γ - ang θ' α' γ') (e := 2 * δ) (by positivity) ?_
  · linarith
  · intro i j
    fin_cases i <;> fin_cases j
    · exact polar_sub (Real.abs_cos_le_one θ) hc h2
    · show ‖-((Real.sin θ : ℂ) * exp ((-γ : ℝ) * I)) - -((Real.sin θ' : ℂ) * exp ((-γ' : ℝ) * I))‖ ≤ _
      rw [neg_sub_neg, norm_sub_rev]
      exact polar_sub (Real.abs_sin_le_one θ) hs h3'
    · exact polar_sub (Real.abs_sin_le_one θ) hs h3
    · exact polar_sub (Real.abs_cos_le_one θ) hc h2'

theorem su2_ang (u : UGroup.su2.carrier) : ∃ θ α γ : ℝ, |θ| ≤ Real.pi ∧ |α| ≤ Real.pi ∧
    |γ| ≤ Real.pi ∧ (u : Matrix (Fin 2) (Fin 2) ℂ) = ang θ α γ := by
  obtain ⟨A, hA⟩ := u
  obtain ⟨hU, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.1 hA
  have h1 : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have hadj : star A = A.adjugate := by
    have h2 : A * A.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
    calc star A = star A * (A * A.adjugate) := by rw [h2, mul_one]
      _ = A.adjugate := by rw [← mul_assoc, h1, one_mul]
  rw [Matrix.adjugate_fin_two] at hadj
  have e11 : A 1 1 = (starRingEnd ℂ) (A 0 0) := by
    have := congrFun (congrFun hadj 0) 0
    simpa using this.symm
  have e01 : A 0 1 = -(starRingEnd ℂ) (A 1 0) := by
    have := congrFun (congrFun hadj 0) 1
    simp [Matrix.star_apply] at this
    rw [this, neg_neg]
  have hn : ‖A 0 0‖ ^ 2 + ‖A 1 0‖ ^ 2 = 1 := by
    have := congrFun (congrFun h1 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq] at this
    have h3 : ((‖A 0 0‖ ^ 2 + ‖A 1 0‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← this]; push_cast
      rw [← Complex.mul_conj', ← Complex.mul_conj']
      simp only [Complex.star_def]; ring
    exact_mod_cast h3
  have ha0 := norm_nonneg (A 0 0)
  have hb0 := norm_nonneg (A 1 0)
  have ha1 : ‖A 0 0‖ ≤ 1 := by nlinarith
  set θ := Real.arccos ‖A 0 0‖ with hθ
  have hcos : Real.cos θ = ‖A 0 0‖ := Real.cos_arccos (by linarith) ha1
  have hsin : Real.sin θ = ‖A 1 0‖ := by
    rw [hθ, Real.sin_arccos, show 1 - ‖A 0 0‖ ^ 2 = ‖A 1 0‖ ^ 2 by linarith, Real.sqrt_sq hb0]
  have hconj : ∀ z : ℂ, (starRingEnd ℂ) z = (‖z‖ : ℂ) * exp ((-arg z : ℝ) * I) := fun z => by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    congr 2; push_cast; ring
  refine ⟨θ, arg (A 0 0), arg (A 1 0), ?_, Complex.abs_arg_le_pi _, Complex.abs_arg_le_pi _, ?_⟩
  · rw [abs_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_le_pi _
  · ext i j
    fin_cases i <;> fin_cases j
    · show A 0 0 = (Real.cos θ : ℂ) * exp (arg (A 0 0) * I)
      rw [hcos, Complex.norm_mul_exp_arg_mul_I]
    · show A 0 1 = -((Real.sin θ : ℂ) * exp ((-arg (A 1 0) : ℝ) * I))
      rw [hsin, e01, hconj]
    · show A 1 0 = (Real.sin θ : ℂ) * exp (arg (A 1 0) * I)
      rw [hsin, Complex.norm_mul_exp_arg_mul_I]
    · show A 1 1 = (Real.cos θ : ℂ) * exp ((-arg (A 0 0) : ℝ) * I)
      rw [hcos, e11, hconj]

/-- Grid points of `[-π, π]`. -/
def grid (n : ℕ) (k : Fin n) : ℝ := -Real.pi + 2 * Real.pi / n * (k : ℕ)

theorem exists_grid {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : |t| ≤ Real.pi) :
    ∃ k : Fin n, |t - grid n k| ≤ 2 * Real.pi / n := by
  have hπ := Real.pi_pos
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set w := 2 * Real.pi / n with hw
  have hw0 : 0 < w := by positivity
  have hwn : w * n = 2 * Real.pi := by rw [hw]; field_simp
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  set s := (t + Real.pi) / w with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hw0.le
  have hsw : w * s = t + Real.pi := by rw [hs]; field_simp
  have hsn : s ≤ n := by rw [hs, div_le_iff₀ hw0]; linarith
  by_cases h : ⌊s⌋₊ < n
  · refine ⟨⟨⌊s⌋₊, h⟩, ?_⟩
    have a1 := Nat.floor_le hs0
    have a2 := Nat.lt_floor_add_one s
    have : t - grid n ⟨⌊s⌋₊, h⟩ = w * (s - ⌊s⌋₊) := by simp only [grid]; rw [mul_sub, hsw]; ring
    rw [this, abs_of_nonneg (mul_nonneg hw0.le (by linarith))]
    nlinarith
  · refine ⟨⟨n - 1, by omega⟩, ?_⟩
    have hsn' : s = n := le_antisymm hsn ((Nat.cast_le.2 (not_lt.1 h)).trans (Nat.floor_le hs0))
    have hc : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have : t - grid n ⟨n - 1, by omega⟩ = w := by
      simp only [grid, hc]; rw [hsn'] at hsw; linear_combination -hsw
    rw [this, abs_of_pos hw0]

/-- **Lower bound for Haar balls in SU(2).** -/
theorem su2_m_lower {n : ℕ} (hn : 0 < n) :
    1 / (n : ℝ) ^ 3 ≤ m UGroup.su2 (16 * Real.pi / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hcov : (Set.univ : Set UGroup.su2.carrier) ⊆ ⋃ k ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)),
      {u | fr ((u : Matrix (Fin 2) (Fin 2) ℂ) - ang (grid n k.1) (grid n k.2.1) (grid n k.2.2)) ≤
        8 * Real.pi / n} := by
    intro u _
    obtain ⟨θ, α, γ, h1, h2, h3, hu⟩ := su2_ang u
    obtain ⟨k1, hk1⟩ := exists_grid hn h1
    obtain ⟨k2, hk2⟩ := exists_grid hn h2
    obtain ⟨k3, hk3⟩ := exists_grid hn h3
    refine Set.mem_iUnion₂.2 ⟨(k1, k2, k3), Finset.mem_univ _, ?_⟩
    show fr _ ≤ _
    rw [hu]
    refine (ang_sub (by positivity) hk1 hk2 hk3).trans (le_of_eq (by ring))
  have h : (1 : ℝ) ≤ (n : ℝ) ^ 3 * m UGroup.su2 (16 * Real.pi / n) := by
    calc (1 : ℝ) = (haarG UGroup.su2).real Set.univ := probReal_univ.symm
      _ ≤ _ := measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ _ := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)),
            m UGroup.su2 (16 * Real.pi / n) := by
          refine Finset.sum_le_sum fun k _ => (haar_near_le _ _).trans (le_of_eq ?_)
          congr 1; ring
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rwa [div_le_iff₀' (by positivity)]

/-! ## The diagonal torus -/

/-- `diag(e^{2πit}, e^{-2πit})`. -/
def diagT (t : ℝ) : UGroup.su2.carrier :=
  ⟨Matrix.diagonal ![exp ((2 * Real.pi * t : ℝ) * I), exp ((-(2 * Real.pi * t) : ℝ) * I)], by
    refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      have h : ∀ a : ℝ, star (exp (a * I)) * exp (a * I) = 1 := fun a => by
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        simp
      fin_cases i <;> exact h _
    · rw [Matrix.det_diagonal, Fin.prod_univ_two]
      show exp _ * exp _ = 1
      rw [← Complex.exp_add]; push_cast; simp⟩

theorem diagT_add (a b : ℝ) : diagT (a + b) = diagT a * diagT b := by
  refine Subtype.ext ?_
  show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · show exp _ = exp _ * exp _
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  · show exp _ = exp _ * exp _
    rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem two_div_le_sin {M k : ℕ} (h1 : 1 ≤ k) (h2 : k + 1 ≤ M) :
    2 / (M : ℝ) ≤ Real.sin (Real.pi * (k / M)) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hπ := Real.pi_pos
  have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have h2' : (k : ℝ) + 1 ≤ M := by exact_mod_cast h2
  have key : ∀ x : ℝ, 1 / M ≤ x → x ≤ 1 / 2 → 2 / (M : ℝ) ≤ Real.sin (Real.pi * x) := by
    intro x hx1 hx2
    have hx0 : 0 ≤ x := le_trans (by positivity) hx1
    have h := Real.mul_le_sin (x := Real.pi * x) (by positivity) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    rw [e] at h
    calc 2 / (M : ℝ) = 2 * (1 / M) := by ring
      _ ≤ 2 * x := by linarith
      _ ≤ _ := h
  by_cases h : (k : ℝ) / M ≤ 1 / 2
  · exact key _ (by gcongr) h
  · have h3 := key (1 - k / M) (by rw [le_sub_iff_add_le, ← add_div, div_le_one hM]; linarith)
      (by linarith [not_le.1 h])
    rwa [show Real.pi * (1 - (k : ℝ) / M) = Real.pi - Real.pi * (k / M) by ring,
      Real.sin_pi_sub] at h3

theorem diagT_sep {M : ℕ} (i j : Fin M) (hij : i ≠ j) :
    4 / (M : ℝ) ≤ dG (diagT ((i : ℕ) / M)) (diagT ((j : ℕ) / M)) := by
  wlog hlt : j.val < i.val generalizing i j
  · rw [dG_comm]
    exact this j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) fun h => hij (Fin.ext h))
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  refine le_trans ?_ (entry_le_fr _ 0 0)
  show 4 / (M : ℝ) ≤ ‖exp ((2 * Real.pi * ((i : ℕ) / M) : ℝ) * I) -
    exp ((2 * Real.pi * ((j : ℕ) / M) : ℝ) * I)‖
  set k := i.val - j.val with hk
  have hkc : (k : ℝ) = (i : ℕ) - (j : ℕ) := by rw [hk, Nat.cast_sub hlt.le]
  have h : exp ((2 * Real.pi * ((i : ℕ) / M) : ℝ) * I) - exp ((2 * Real.pi * ((j : ℕ) / M) : ℝ) * I) =
      exp ((2 * Real.pi * ((j : ℕ) / M) : ℝ) * I) *
        (exp (I * ((2 * Real.pi * (k / M) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one, hkc]; congr 2; push_cast; ring
  have hs := two_div_le_sin (M := M) (k := k) (by omega) (by omega)
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * ((k : ℝ) / M) / 2 = Real.pi * (k / M) by ring, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  calc 4 / (M : ℝ) = 2 * (2 / M) := by ring
    _ ≤ _ := by linarith

end YangMills.TrackE
