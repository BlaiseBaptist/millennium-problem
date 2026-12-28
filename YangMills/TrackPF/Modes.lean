import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Track PF: Fourier modes on `(ℤ/N)³` and the lattice sum

* `parseval`: `Σ_p |Σ_x χ_p(x) f(x)|² = N³ Σ_x f(x)²`.
* `one_sub_char`: `|1 - e^{2πi q/N}|² ≥ 16 |q|²/N²`, `|q|` the distance to `0` in `ℤ/N`.
* `lattice_sum`: `Σ_{p ≠ 0} 1/|p|_∞² ≤ 27 N`. This is where three dimensions enter.
-/

set_option autoImplicit false

noncomputable section

open scoped ComplexConjugate

namespace YangMills.TrackPF

/-- Sites of the periodic cube. -/
abbrev T3 (N : ℕ) := Fin 3 → ZMod N

variable {N : ℕ} [NeZero N]

/-- The mode `p`. -/
def ch (p x : T3 N) : ℂ := ZMod.stdAddChar (∑ i, p i * x i)

theorem ch_add (p x y : T3 N) : ch p (x + y) = ch p x * ch p y := by
  unfold ch
  rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp [mul_add]

theorem norm_ch (p x : T3 N) : ‖ch p x‖ = 1 := by
  unfold ch; rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

theorem ch_zero_left (x : T3 N) : ch 0 x = 1 := by simp [ch]

theorem ch_neg (p x : T3 N) : ch p (-x) = conj (ch p x) := by
  have h : ch p (-x) * ch p x = 1 := by rw [← ch_add]; simp [ch]
  have h2 : conj (ch p x) * ch p x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ch]; simp
  have h3 : ch p x ≠ 0 := by intro h0; rw [h0] at h; simp at h
  exact mul_right_cancel₀ h3 (h.trans h2.symm)

theorem ch_single (p : T3 N) (d : Fin 3) : ch p (Pi.single d 1) = ZMod.stdAddChar (p d) := by
  unfold ch; congr 1; simp [Pi.single_apply]

theorem sum_ch (x : T3 N) : ∑ p : T3 N, ch p x = if x = 0 then (N : ℂ) ^ 3 else 0 := by
  split_ifs with h
  · subst h; simp [ch]
  · obtain ⟨d, hd⟩ : ∃ d, x d ≠ 0 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    let ψ : AddChar (T3 N) ℂ :=
      { toFun := fun p => ch p x
        map_zero_eq_one' := ch_zero_left x
        map_add_eq_mul' := fun p q => by
          simp only [ch, ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by simp [add_mul] }
    have hψ : ψ ≠ 0 := by
      intro h0
      have h1 : ψ (Pi.single d 1) = 1 := by rw [h0]; rfl
      have h2 : ψ (Pi.single d 1) = ZMod.stdAddChar (x d) := by
        show ch _ _ = _
        unfold ch; congr 1; simp [Pi.single_apply]
      rw [h2] at h1
      exact hd (ZMod.injective_stdAddChar (by rw [h1, AddChar.map_zero_eq_one]))
    exact AddChar.sum_eq_zero_iff_ne_zero.2 hψ

/-- The amplitude of a real field in the mode `p`. -/
def amp (f : T3 N → ℝ) (p : T3 N) : ℂ := ∑ x, ch p x * f x

theorem parseval (f : T3 N → ℝ) :
    ∑ p, ‖amp f p‖ ^ 2 = (N : ℝ) ^ 3 * ∑ x, f x ^ 2 := by
  have h : ((∑ p, ‖amp f p‖ ^ 2 : ℝ) : ℂ) = (((N : ℝ) ^ 3 * ∑ x, f x ^ 2 : ℝ) : ℂ) := by
    push_cast
    have e : ∀ p, ((‖amp f p‖ : ℂ)) ^ 2 = ∑ x, ∑ y, ch p (x - y) * (f x * f y) := by
      intro p
      rw [← Complex.mul_conj', amp, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, sub_eq_add_neg, ch_add, ch_neg]; ring
    simp_rw [e]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_ch, sub_eq_zero]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  exact_mod_cast h

/-- Distance to zero in `ℤ/N`. -/
def ab (q : ZMod N) : ℕ := q.valMinAbs.natAbs

omit [NeZero N] in
theorem ab_pos {q : ZMod N} (hq : q ≠ 0) : 0 < ab q := by
  unfold ab
  rw [Int.natAbs_pos]
  intro h; exact hq ((ZMod.valMinAbs_eq_zero q).1 h)

theorem one_sub_char (q : ZMod N) :
    16 * (ab q : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ ‖1 - (ZMod.stdAddChar q : ℂ)‖ ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  set j := q.valMinAbs with hj
  have e : (ZMod.stdAddChar q : ℂ) = Complex.exp (Complex.I * ((2 * Real.pi * j / N : ℝ) : ℂ)) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs q, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring
  rw [norm_sub_rev, e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  have hle : (|(j : ℝ)|) ≤ N / 2 := by
    have := ZMod.natAbs_valMinAbs_le q
    have h2 : ((q.valMinAbs.natAbs : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := Nat.cast_le.2 this
    rw [Nat.cast_natAbs, Int.cast_abs] at h2
    exact h2.trans Nat.cast_div_le
  have hx : |2 * Real.pi * j / N / 2| = Real.pi * |(j : ℝ)| / N := by
    rw [show 2 * Real.pi * (j : ℝ) / N / 2 = Real.pi * j / N by ring, abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos hN]
  have hs := Real.mul_abs_le_abs_sin (x := 2 * Real.pi * j / N / 2) (by
    rw [hx, div_le_iff₀ hN]
    nlinarith [Real.pi_pos])
  rw [hx] at hs
  have h4 : 4 * |(j : ℝ)| / N ≤ |(2 : ℝ)| * |Real.sin (2 * Real.pi * j / N / 2)| := by
    rw [abs_two]
    calc _ = 2 * (2 / Real.pi * (Real.pi * |(j : ℝ)| / N)) := by
            field_simp; ring
      _ ≤ _ := by linarith
  have hab : (ab q : ℝ) = |(j : ℝ)| := by unfold ab; rw [Nat.cast_natAbs, Int.cast_abs]
  calc _ = (4 * |(j : ℝ)| / N) ^ 2 := by rw [hab]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h4 2

theorem card_ab_le (r : ℕ) : (Finset.univ.filter fun q : ZMod N => ab q ≤ r).card ≤ 2 * r + 1 := by
  have h : ((Finset.univ.filter fun q : ZMod N => ab q ≤ r).image ZMod.valMinAbs) ⊆
      Finset.Icc (-(r : ℤ)) r := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
    have := (Finset.mem_filter.1 hq).2
    unfold ab at this
    rw [Finset.mem_Icc]; omega
  have h2 := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ (fun a b hab => (ZMod.valMinAbs_inj).1 hab),
    Int.card_Icc] at h2
  omega

/-- `|p|_∞`. -/
def sz (p : T3 N) : ℕ := Finset.univ.sup fun d => ab (p d)

omit [NeZero N] in
theorem sz_attained (p : T3 N) : ∃ d, sz p = ab (p d) := by
  obtain ⟨d, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨0, Finset.mem_univ _⟩
    fun d => ab (p d)
  exact ⟨d, h⟩

omit [NeZero N] in
theorem ab_le_sz (p : T3 N) (d : Fin 3) : ab (p d) ≤ sz p :=
  Finset.le_sup (f := fun d => ab (p d)) (Finset.mem_univ d)

omit [NeZero N] in
theorem sz_pos {p : T3 N} (hp : p ≠ 0) : 0 < sz p := by
  obtain ⟨d, hd⟩ : ∃ d, p d ≠ 0 := by
    by_contra hc; push Not at hc; exact hp (funext hc)
  exact (ab_pos hd).trans_le (ab_le_sz p d)

theorem lattice_sum : ∑ p : T3 N, (if p = 0 then (0 : ℝ) else 1 / (sz p : ℝ) ^ 2) ≤ 27 * N := by
  classical
  let G : Fin 3 → T3 N → ℝ := fun d p =>
    if p d ≠ 0 ∧ ∀ j, ab (p (d.succAbove j)) ≤ ab (p d) then 1 / (ab (p d) : ℝ) ^ 2 else 0
  have hG0 : ∀ d p, 0 ≤ G d p := fun d p => by simp only [G]; split_ifs <;> positivity
  have h1 : ∀ p : T3 N, (if p = 0 then (0 : ℝ) else 1 / (sz p : ℝ) ^ 2) ≤ ∑ d, G d p := by
    intro p
    split_ifs with hp
    · exact Finset.sum_nonneg fun d _ => hG0 d p
    · obtain ⟨d, hd⟩ := sz_attained p
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun d _ => hG0 d p) (Finset.mem_univ d))
      have h0 : p d ≠ 0 := by
        intro h
        have := sz_pos hp
        rw [hd, h] at this; simp [ab] at this
      simp only [G]
      rw [if_pos ⟨h0, fun j => (ab_le_sz p _).trans hd.le⟩, hd]
  have h2 : ∀ d, ∑ p, G d p ≤ 9 * N := by
    intro d
    rw [← (Fin.insertNthEquiv (fun _ : Fin 3 => ZMod N) d).sum_comp, Fintype.sum_prod_type]
    have h3 : ∀ t : ZMod N, ∑ y : Fin 2 → ZMod N,
        G d (Fin.insertNthEquiv (fun _ : Fin 3 => ZMod N) d (t, y)) ≤ 9 := by
      intro t
      rcases eq_or_ne t 0 with rfl | ht
      · refine (Finset.sum_eq_zero fun y _ => ?_).le.trans (by norm_num)
        simp [G, Fin.insertNthEquiv]
      have hpos : (0 : ℝ) < ab t := Nat.cast_pos.2 (ab_pos ht)
      have e : ∀ y : Fin 2 → ZMod N, G d (Fin.insertNthEquiv (fun _ : Fin 3 => ZMod N) d (t, y)) =
          if y ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.univ.filter fun q : ZMod N => ab q ≤ ab t)
            then 1 / (ab t : ℝ) ^ 2 else 0 := by
        intro y
        simp only [G, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove, Fintype.mem_piFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        simp [ht]
      simp_rw [e]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Fintype.card_piFinset]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hc : ((Finset.univ.filter fun q : ZMod N => ab q ≤ ab t).card : ℝ) ≤ 3 * ab t := by
        have h := card_ab_le (N := N) (ab t)
        have h' := ab_pos ht
        exact_mod_cast h.trans (by omega)
      push_cast
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      calc _ ≤ (3 * (ab t : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
        _ = _ := by ring
    calc _ ≤ ∑ _t : ZMod N, (9 : ℝ) := Finset.sum_le_sum fun t _ => h3 t
      _ = 9 * N := by simp [ZMod.card]; ring
  calc _ ≤ ∑ p, ∑ d, G d p := Finset.sum_le_sum fun p _ => h1 p
    _ = ∑ d, ∑ p, G d p := Finset.sum_comm
    _ ≤ ∑ _d : Fin 3, 9 * (N : ℝ) := Finset.sum_le_sum fun d _ => h2 d
    _ = 27 * N := by simp; ring

end YangMills.TrackPF
