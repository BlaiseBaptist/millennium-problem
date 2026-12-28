import YangMills.TrackX.General
import YangMills.TrackX.Rows

/-!
# Track BH, part 2: which pairs `(defect L, defect (2L))` does `Syl.SymSpec` permit?

`Permitted L u u'`: some `Z` with `Syl.SymSpec Z` has defect `u` at `L` and `u'` at `2L`.
-/

set_option autoImplicit false

noncomputable section

open Syl

namespace YangMills.TrackBH

/-- The isotropic defect of an abstract family of box partition functions. -/
def iso (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ) : ℝ := A4 Z L (2 * L) (2 * L) (2 * L)

/-- `(u, u')` occurs as `(defect L, defect (2L))` for some family with `SymSpec`. -/
def Permitted (L : ℕ) (u u' : ℝ) : Prop := ∃ Z, SymSpec Z ∧ iso Z L = u ∧ iso Z (2 * L) = u'

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ}

/-! ## Outer bounds -/

/-- Convexity of `log f` at the times `t, 2t, 4t`: `3 log f(2t) ≤ 2 log f(t) + log f(4t)`. -/
theorem spec_three {f : ℕ → ℝ} (h : Spec f) {t : ℕ} (ht : 2 ≤ t) :
    3 * Real.log (f (2 * t)) ≤ 2 * Real.log (f t) + Real.log (f (4 * t)) := by
  have p1 := h.pos ht
  have p2 := h.pos (by omega : 2 ≤ 2 * t)
  have p4 := h.pos (by omega : 2 ≤ 4 * t)
  obtain ⟨ι, μ, j0, h0, -, -, hs⟩ := h
  set l := f (2 * t) / f t with hl
  have hl0 : 0 < l := div_pos p2 p1
  have hle : ∀ i, 3 * μ i ^ (2 * t) ≤ 2 * l * μ i ^ t + (l ^ 2)⁻¹ * μ i ^ (4 * t) := by
    intro i
    have hy : 0 ≤ μ i ^ t := pow_nonneg (h0 i) t
    rw [show μ i ^ (2 * t) = (μ i ^ t) ^ 2 by rw [← pow_mul]; ring_nf,
      show μ i ^ (4 * t) = (μ i ^ t) ^ 4 by rw [← pow_mul]; ring_nf]
    set y := μ i ^ t
    have : 2 * l * y + (l ^ 2)⁻¹ * y ^ 4 - 3 * y ^ 2 = y * (y - l) ^ 2 * (y + 2 * l) / l ^ 2 := by
      field_simp; ring
    have h2 : 0 ≤ y * (y - l) ^ 2 * (y + 2 * l) / l ^ 2 := by positivity
    linarith
  have hsum := hasSum_le hle ((hs (2 * t) (by omega)).mul_left 3)
    (((hs t ht).mul_left (2 * l)).add ((hs (4 * t) (by omega)).mul_left (l ^ 2)⁻¹))
  have e1 : 2 * l * f t = 2 * f (2 * t) := by rw [hl]; field_simp
  have e2 : (l ^ 2)⁻¹ * f (4 * t) = f t ^ 2 * f (4 * t) / f (2 * t) ^ 2 := by rw [hl]; field_simp
  rw [e1, e2] at hsum
  have h3 : f (2 * t) ≤ f t ^ 2 * f (4 * t) / f (2 * t) ^ 2 := by linarith
  rw [le_div_iff₀ (by positivity)] at h3
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul p2.ne' (by positivity), Real.log_mul (by positivity) p4.ne', Real.log_pow,
    Real.log_pow] at h4
  push_cast at h4; linarith

theorem iso_nonneg (hZ : SymSpec Z) {L : ℕ} (hL : 2 ≤ L) : 0 ≤ iso Z L := by
  have hs := hZ.spec (2 * L) (2 * L) (2 * L) (by omega) (by omega) (by omega)
  have h := hs.log_le hL (by omega : L ≤ 2 * L)
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  rw [show ((2 * L : ℕ) : ℝ) / L = 2 by push_cast; field_simp] at h
  unfold iso A4 Af; linarith

/-- **The a priori bound `defect(2L) ≤ 27 · defect(L)`**, with no smallness assumption. -/
theorem iso_double_le (hZ : SymSpec Z) {L : ℕ} (hL : 2 ≤ L) : iso Z (2 * L) ≤ 27 * iso Z L := by
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have e2 : ((2 * (2 * L) : ℕ) : ℝ) / (2 * L : ℕ) = 2 := by push_cast; field_simp
  have n2 : 2 ≤ 2 * L := by omega
  have n4 : 2 ≤ 2 * (2 * L) := by omega
  -- doubling one transverse side at most doubles `log Z`
  have dbl : ∀ b c d, 2 ≤ b → 2 ≤ c → 2 ≤ d →
      Real.log (Z (2 * (2 * L)) b c d) ≤ 2 * Real.log (Z (2 * L) b c d) := fun b c d hb hc hd => by
    have := (hZ.spec b c d hb hc hd).log_le n2 (by omega : 2 * L ≤ 2 * (2 * L))
    rwa [e2] at this
  have three : ∀ b c d, 2 ≤ b → 2 ≤ c → 2 ≤ d → 3 * Real.log (Z (2 * L) b c d) ≤
      2 * Real.log (Z L b c d) + Real.log (Z (2 * (2 * L)) b c d) := fun b c d hb hc hd => by
    have := spec_three (hZ.spec b c d hb hc hd) hL
    rwa [show 4 * L = 2 * (2 * L) by ring] at this
  have a1 := dbl L (2 * L) (2 * L) hL n2 n2
  have a2 := dbl L (2 * (2 * L)) (2 * L) hL n4 n2
  have a3 := dbl L (2 * (2 * L)) (2 * (2 * L)) hL n4 n4
  have b1 := three (2 * L) (2 * L) (2 * L) n2 n2 n2
  have b2 := three (2 * (2 * L)) (2 * L) (2 * L) n4 n2 n2
  have b3 := three (2 * (2 * L)) (2 * (2 * L)) (2 * L) n4 n4 n2
  have b4 := three (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) n4 n4 n4
  unfold iso A4 Af
  simp only
  generalize 2 * (2 * L) = q at *
  generalize 2 * L = p at *
  -- bring every box to a standard order
  rw [hZ.s01 q L p p, hZ.s01 p L p p] at a1
  rw [hZ.s01 q L q p, hZ.s01 p L q p, hZ.s12 L p q p] at a2
  rw [hZ.s01 q L q q, hZ.s01 p L q q, hZ.s12 L p q q, hZ.s23 L q p q] at a3
  rw [hZ.s01 p q p p] at b2
  rw [hZ.s01 p q q p, hZ.s12 q p q p] at b3
  rw [hZ.s01 p q q q, hZ.s12 q p q q, hZ.s23 q q p q] at b4
  rw [hZ.s01 p q q q, hZ.s12 q p q q, hZ.s23 q q p q]
  linarith

/-! ## Inner bounds -/

/-- Products of families: the permitted set is closed under addition. -/
theorem symSpec_mul {Z' : ℕ → ℕ → ℕ → ℕ → ℝ} (h : SymSpec Z) (h' : SymSpec Z') :
    SymSpec (fun a b c d => Z a b c d * Z' a b c d) where
  s01 a b c d := by rw [h.s01, h'.s01]
  s12 a b c d := by rw [h.s12, h'.s12]
  s23 a b c d := by rw [h.s23, h'.s23]
  spec b c d hb hc hd := by
    obtain ⟨ι, μ, j, h0, ht, hp, hs⟩ := h.spec b c d hb hc hd
    obtain ⟨ι', μ', j', h0', ht', hp', hs'⟩ := h'.spec b c d hb hc hd
    refine ⟨ι × ι', fun i => μ i.1 * μ' i.2, (j, j'), fun i => mul_nonneg (h0 _) (h0' _),
      fun i => mul_le_mul (ht _) (ht' _) (h0' _) hp.le, mul_pos hp hp', fun t h2 => ?_⟩
    simp only [mul_pow]
    have hsum := (hs t h2).summable.mul_of_nonneg (hs' t h2).summable
      (fun i => pow_nonneg (h0 i) t) (fun i => pow_nonneg (h0' i) t)
    exact (hs t h2).mul (hs' t h2) hsum

theorem permitted_add {L : ℕ} (hL : 2 ≤ L) {u u' v v' : ℝ} (h : Permitted L u u')
    (h' : Permitted L v v') : Permitted L (u + v) (u' + v') := by
  obtain ⟨Z, hZ, rfl, rfl⟩ := h
  obtain ⟨Z', hZ', rfl, rfl⟩ := h'
  have key : ∀ M, 2 ≤ M → iso (fun a b c d => Z a b c d * Z' a b c d) M = iso Z M + iso Z' M := by
    intro M hM
    have p := fun t (ht : 2 ≤ t) =>
      ((hZ.spec (2 * M) (2 * M) (2 * M) (by omega) (by omega) (by omega)).pos ht).ne'
    have p' := fun t (ht : 2 ≤ t) =>
      ((hZ'.spec (2 * M) (2 * M) (2 * M) (by omega) (by omega) (by omega)).pos ht).ne'
    unfold iso A4 Af
    simp only
    rw [Real.log_mul (p M hM) (p' M hM), Real.log_mul (p _ (by omega)) (p' _ (by omega))]
    ring
  exact ⟨_, symSpec_mul hZ hZ', key L hL, key (2 * L) (by omega)⟩

/-- `1 + N h^V`: one vacuum and `N` further states of energy proportional to the volume. -/
def gas (N : ℕ) (h : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => 1 + N * h ^ (a * b * c * d)

theorem gas_symSpec (N : ℕ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : SymSpec (gas N h) where
  s01 a b c d := by unfold gas; rw [mul_comm a b]
  s12 a b c d := by unfold gas; rw [mul_right_comm a b c]
  s23 a b c d := by unfold gas; rw [mul_right_comm (a * b) c d]
  spec b c d hb hc hd := by
    refine ⟨Option (Fin N), fun i => i.elim 1 fun _ => h ^ (b * c * d), none, ?_, ?_, one_pos, ?_⟩
    · rintro (_ | i)
      · exact zero_le_one
      · exact pow_nonneg h0 _
    · rintro (_ | i)
      · exact le_rfl
      · exact pow_le_one₀ h0 h1
    · intro t _
      have e : gas N h t b c d =
          ∑ i : Option (Fin N), (i.elim 1 fun _ => h ^ (b * c * d) : ℝ) ^ t := by
        rw [Fintype.sum_option]
        simp only [Option.elim, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← pow_mul, gas]
        rw [show b * c * d * t = t * b * c * d by ring]
      show HasSum _ (gas N h t b c d)
      rw [e]; exact hasSum_fintype _

theorem iso_gas (N : ℕ) (h : ℝ) (L : ℕ) : iso (gas N h) L =
    2 * Real.log (1 + N * h ^ (8 * L ^ 4)) - Real.log (1 + N * (h ^ (8 * L ^ 4)) ^ 2) := by
  unfold iso A4 Af gas
  simp only
  rw [← pow_mul, show L * (2 * L) * (2 * L) * (2 * L) = 8 * L ^ 4 by ring,
    show 2 * L * (2 * L) * (2 * L) * (2 * L) = 8 * L ^ 4 * 2 by ring]

/-- **Fixed points.** `(log N, log N)` is permitted at every `L`, for every `N ≥ 1`
(`N` coexisting phases). In particular `log 2`, as in Track J. -/
theorem permitted_log (L : ℕ) {N : ℕ} (hN : 1 ≤ N) : Permitted L (Real.log N) (Real.log N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨gas n 1, gas_symSpec n zero_le_one le_rfl, ?_, ?_⟩ <;>
  · rw [iso_gas]; simp only [one_pow, mul_one]; push_cast; rw [add_comm (1 : ℝ)]; ring

/-- **No lower bound.** For every `u > 0` and `ε > 0` some `(u, u')` with `0 ≤ u' ≤ ε` is
permitted. So `defect(2L)` cannot be bounded below by a positive function of `defect(L)`. -/
theorem permitted_small {L : ℕ} (hL : 1 ≤ L) {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    ∃ u', 0 ≤ u' ∧ u' ≤ ε ∧ Permitted L u u' := by
  set c := Real.exp u - 1 with hc
  have hc0 : 0 < c := by have := Real.add_one_lt_exp hu.ne'; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (max c (2 * c ^ 2 / ε))
  have hNc : c ≤ N := (le_max_left _ _).trans hN
  have hNe : 2 * c ^ 2 / ε ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := hc0.trans_le hNc
  have hcont : Continuous fun h : ℝ => iso (gas N h) L := by
    simp only [iso_gas]
    refine (continuous_const.mul (Continuous.log (by fun_prop) fun h => ?_)).sub
      (Continuous.log (by fun_prop) fun h => ?_)
    · have : 0 ≤ h ^ (8 * L ^ 4) := by
        rw [show 8 * L ^ 4 = 2 * (4 * L ^ 4) by ring, pow_mul]; positivity
      positivity
    · positivity
  obtain ⟨h, ⟨h0, h1⟩, he⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) hcont.continuousOn
    (show u ∈ Set.Icc _ _ by
      constructor
      · simp only [iso_gas]; rw [zero_pow (by positivity)]; simpa using hu.le
      · simp only [iso_gas, one_pow, mul_one]
        have : u ≤ Real.log (1 + N) := (Real.le_log_iff_exp_le (by positivity)).2 (by linarith)
        linarith)
  simp only at he
  have hZ := gas_symSpec N h0 h1
  set r := h ^ (8 * L ^ 4) with hr
  have r0 : 0 ≤ r := pow_nonneg h0 _
  have r1 : r ≤ 1 := pow_le_one₀ h0 h1
  -- `N r ≤ c`
  have hNr : N * r ≤ c := by
    have h2 : Real.log (1 + N * r ^ 2) ≤ Real.log (1 + N * r) :=
      Real.log_le_log (by positivity) (by nlinarith [mul_nonneg r0 (sub_nonneg.2 r1)])
    rw [iso_gas] at he
    have h3 : Real.log (1 + N * r) ≤ u := by linarith
    have := (Real.log_le_iff_le_exp (by positivity)).1 h3
    linarith
  have e16 : h ^ (8 * (2 * L) ^ 4) = r ^ 16 := by rw [hr, ← pow_mul]; ring_nf
  have hlow : 0 ≤ iso (gas N h) (2 * L) := iso_nonneg hZ (by omega)
  refine ⟨_, hlow, ?_, gas N h, hZ, he, rfl⟩
  rw [iso_gas, e16]
  have g1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (N : ℝ) * r ^ 16)
  have g2 := Real.log_nonneg (by linarith [show 0 ≤ (N : ℝ) * (r ^ 16) ^ 2 by positivity] :
    (1 : ℝ) ≤ 1 + N * (r ^ 16) ^ 2)
  have g3 : (N : ℝ) * r ^ 16 ≤ N * r ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r0 r1 (by norm_num)) hN0.le
  have g4 : (N : ℝ) * r ^ 2 ≤ c ^ 2 / N := by
    rw [le_div_iff₀ hN0]
    calc (N : ℝ) * r ^ 2 * N = (N * r) ^ 2 := by ring
      _ ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hNr 2
  have g5 : 2 * (c ^ 2 / N) ≤ ε := by
    rw [div_le_iff₀ hε] at hNe
    rw [← mul_div_assoc, div_le_iff₀ hN0]; linarith
  linarith

/-- `n^(-(a-2)(b-2)(c-2)(d-2))`. -/
def grow (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d =>
  Real.exp (-(Real.log n * (((a : ℝ) - 2) * ((b : ℝ) - 2) * ((c : ℝ) - 2) * ((d : ℝ) - 2))))

theorem grow_symSpec {n : ℕ} (hn : 1 ≤ n) : SymSpec (grow n) where
  s01 a b c d := by unfold grow; congr 3; ring
  s12 a b c d := by unfold grow; congr 3; ring
  s23 a b c d := by unfold grow; congr 3; ring
  spec b c d hb hc hd := by
    obtain ⟨b, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos : 0 < n ^ (2 * (b * c * d)) := by positivity
    refine ⟨Fin (n ^ (2 * (b * c * d))), fun _ => Real.exp (-(Real.log n * (b * c * d : ℕ))),
      ⟨0, hpos⟩, fun _ => (Real.exp_pos _).le, fun _ => le_rfl, Real.exp_pos _, fun t _ => ?_⟩
    have e : grow n t (b + 2) (c + 2) (d + 2) = ∑ _i : Fin (n ^ (2 * (b * c * d))),
        Real.exp (-(Real.log n * (b * c * d : ℕ))) ^ t := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Real.exp_nat_mul,
        Nat.cast_pow, ← Real.exp_log (pow_pos hn0 _), ← Real.exp_add, Real.log_pow, grow]
      congr 1; push_cast; ring
    show HasSum _ (grow n t (b + 2) (c + 2) (d + 2))
    rw [e]; exact hasSum_fintype _

theorem iso_grow (n L : ℕ) : iso (grow n) L = 2 * Real.log n * (2 * L - 2) ^ 3 := by
  unfold iso A4 Af grow
  simp only [Real.log_exp]
  push_cast; ring

/-- **Growth is permitted at every `L`**: `defect(2L) > 8 · defect(L) > 0` occurs. -/
theorem permitted_growth {L : ℕ} (hL : 2 ≤ L) : ∃ u u', 0 < u ∧ 8 * u < u' ∧ Permitted L u u' := by
  refine ⟨_, _, ?_, ?_, grow 2, grow_symSpec (by norm_num), iso_grow 2 L, iso_grow 2 (2 * L)⟩
  all_goals
    have hl : (0 : ℝ) < Real.log (2 : ℕ) := Real.log_pos (by norm_num)
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
    push_cast
  · have : (0 : ℝ) < 2 * (m + 2) - 2 := by have : (0 : ℝ) ≤ m := by positivity
                                           linarith
    push_cast at hl; positivity
  · push_cast at hl
    have hm : (0 : ℝ) ≤ m := by positivity
    have : 8 * (2 * ((m : ℝ) + 2) - 2) ^ 3 < (2 * (2 * (m + 2)) - 2) ^ 3 := by
      rw [show 8 * (2 * ((m : ℝ) + 2) - 2) ^ 3 = (4 * m + 4) ^ 3 by ring]
      exact pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    nlinarith

/-- **`27` is the best constant** in `iso_double_le` over all `L ≥ 2`: equality occurs at `L = 2`. -/
theorem permitted_27 : ∃ u, 0 < u ∧ Permitted 2 u (27 * u) := by
  refine ⟨_, ?_, grow 2, grow_symSpec (by norm_num), iso_grow 2 2, ?_⟩
  · have hl : (0 : ℝ) < Real.log (2 : ℕ) := Real.log_pos (by norm_num)
    push_cast at hl ⊢; norm_num [hl]
  · rw [iso_grow]; push_cast; ring

end YangMills.TrackBH

#print axioms YangMills.TrackBH.iso_double_le
#print axioms YangMills.TrackBH.permitted_add
#print axioms YangMills.TrackBH.permitted_log
#print axioms YangMills.TrackBH.permitted_small
#print axioms YangMills.TrackBH.permitted_growth
#print axioms YangMills.TrackBH.permitted_27
