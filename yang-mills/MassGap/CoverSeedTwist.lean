import MassGap.FluxSeedTwist
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # From the flux class zero to all flux classes, for any finite abelian group of fluxes

**The mass gap is not proved.** This file is about real functions of a flux and four sides. It is `FluxSeedTwist.lean` with fluxes in a finite abelian group `A` in place
of `ℤ₂`.

The shifts of the electric flux have roots of unity as eigenvalues. A state then carries a **character** of the group of fluxes. This matters: a single root of unity can have
a positive real part, so one nonnegative trace does not show that the dominant state is invariant. The multiples of one flux do (`root_neg`, `top_char`): a root of unity
that is not `1` has a power with real part at most `-1/2`. So all constants are those of `ℤ₂` and do not depend on `A`. Only the weight `8` becomes `|A|³`.

* `Twisted.near`: the class zero satisfies `FluxSeed.Near`, so `FluxSeed.defect_le` applies to it;
* `Twisted.le_zero`, `Twisted.all_close`: no class is larger than the class zero, and all `|A|⁶` classes are close if the class zero has a small defect;
* `Twisted.flip`: opposite electric fluxes have nearly equal partition functions, as reflection demands;
* `twisted_const`: the structure is not empty. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.CoverSeed
open YangMillsMassGap Real Set Syl Function
open FluxSeed (Near Through tail_sq abs_log_sub_le)

/-! ## Roots of unity -/

/-- **A root of unity other than `1` has a power with real part at most `-1/2`.** -/
theorem root_neg {ω : ℂ} {N : ℕ} (hN : 0 < N) (h : ω ^ N = 1) (h1 : ω ≠ 1) : ∃ l : ℕ, (ω ^ l).re ≤ -(1 / 2) := by
  by_contra hn
  push Not at hn
  have zero : ∀ x : ℂ, x ^ N = 1 → x ≠ 1 → ∑ l ∈ Finset.range N, x ^ l = 0 := fun x hx hx1 => by
    rw [geom_sum_eq hx1, hx, sub_self, zero_div]
  have nrm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h hN.ne'
  have s1 : ∑ l ∈ Finset.range N, (ω ^ l).re = 0 := by rw [← Complex.re_sum, zero ω h h1, Complex.zero_re]
  have s2 : 0 ≤ ∑ l ∈ Finset.range N, ((ω ^ 2) ^ l).re := by
    by_cases h2 : ω ^ 2 = 1
    · simp [h2]
    · rw [← Complex.re_sum, zero _ (by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]) h2, Complex.zero_re]
  have sq : ∀ l, (ω ^ l).re ^ 2 = (1 + ((ω ^ 2) ^ l).re) / 2 := fun l => by
    have a : ‖ω ^ l‖ ^ 2 = 1 := by rw [norm_pow, nrm, one_pow, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at a
    rw [← pow_mul, mul_comm 2 l, pow_mul, pow_two (ω ^ l), Complex.mul_re]
    linarith
  have le1 : ∀ l, (ω ^ l).re ≤ 1 := fun l => (Complex.re_le_norm _).trans (by rw [norm_pow, nrm, one_pow])
  have s3 : ∑ l ∈ Finset.range N, ((ω ^ l).re + 1 / 2) * (1 - (ω ^ l).re) ≤ 0 := by
    have : ∀ l ∈ Finset.range N, ((ω ^ l).re + 1 / 2) * (1 - (ω ^ l).re) = 1 / 2 * (ω ^ l).re - 1 / 2 * ((ω ^ 2) ^ l).re := fun l _ => by
      have := sq l; linear_combination -this
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s1]
    linarith
  have pos : ∀ l ∈ Finset.range N, 0 ≤ ((ω ^ l).re + 1 / 2) * (1 - (ω ^ l).re) := fun l _ => mul_nonneg (by linarith [hn l]) (by linarith [le1 l])
  have all := (Finset.sum_eq_zero_iff_of_nonneg pos).1 (le_antisymm s3 (Finset.sum_nonneg pos))
  have one : ∀ l ∈ Finset.range N, (ω ^ l).re = 1 := fun l hl => by
    rcases mul_eq_zero.1 (all l hl) with e | e
    · linarith [hn l]
    · linarith
  rw [Finset.sum_congr rfl one] at s1
  simp at s1; omega

/-- **Why signs are not enough.** For a group of odd order a sign that is a character is `1`. So the condition of `FluxSeedTwist.lean`, copied to such a group, would say that the electric flux has no
effect at all. -/
theorem sign_trivial {x : ℂ} {N : ℕ} (hN : Odd N) (h : x ^ N = 1) (hs : x = 1 ∨ x = -1) : x = 1 := by
  rcases hs with e | e
  · exact e
  · rw [e, hN.neg_one_pow] at h; rw [e, h]

/-! ## One spectrum with characters -/

section Spectrum
variable {ι : Type} {μ : ι → ℝ} {j0 : ι}

theorem summable_weighted (h0 : ∀ i, 0 ≤ μ i) {t : ℕ} (sm : Summable fun i => μ i ^ t) {c : ι → ℝ} (hc : ∀ i, |c i| ≤ 1) : Summable fun i => c i * μ i ^ t :=
  Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (h0 i) t)]; exact mul_le_of_le_one_left (pow_nonneg (h0 i) t) (hc i)) sm)

/-- Weights of absolute value at most `1` cannot matter if the dominant state has weight `1`. -/
theorem weighted_ge (h0 : ∀ i, 0 ≤ μ i) (hp : 0 < μ j0) {t : ℕ} (sm : Summable fun i => μ i ^ t) {c : ι → ℝ} (hc : ∀ i, |c i| ≤ 1) (hj : c j0 = 1)
    {e : ℝ} (h1 : ∑' i, μ i ^ t ≤ (1 + e) * μ j0 ^ t) : (1 - 2 * e) * ∑' i, μ i ^ t ≤ ∑' i, c i * μ i ^ t := by
  classical
  have hm := pow_pos hp t
  have top := sm.le_tsum j0 fun i _ => pow_nonneg (h0 i) t
  have sc := summable_weighted h0 sm hc
  have e0 : 0 ≤ e := by nlinarith
  have d1 : ∑' i, (μ i ^ t - c i * μ i ^ t) ≤ 2 * (e * μ j0 ^ t) := by
    have a : HasSum (fun i => 2 * (μ i ^ t - if i = j0 then μ j0 ^ t else 0)) (2 * (∑' i, μ i ^ t - μ j0 ^ t)) :=
      (sm.hasSum.sub (hasSum_ite_eq j0 (μ j0 ^ t))).mul_left 2
    refine (hasSum_le (fun i => ?_) (sm.sub sc).hasSum a).trans (by linarith)
    by_cases hi : i = j0
    · subst hi; simp [hj]
    · have := mul_le_mul_of_nonneg_right (abs_le.1 (hc i)).1 (pow_nonneg (h0 i) t)
      simp only [if_neg hi]; linarith
  rw [sm.tsum_sub sc] at d1
  nlinarith

variable {G : Type} [AddCommGroup G] [Finite G]

theorem char_re_le (χ : AddChar G ℂ) (k : G) : |(χ k).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_apply k).le

/-- **The dominant state is invariant**, if the traces with all multiples of `k` are not very negative. -/
theorem top_char (h0 : ∀ i, 0 ≤ μ i) (hp : 0 < μ j0) {t : ℕ} (sm : Summable fun i => μ i ^ t) (χ : ι → AddChar G ℂ) (k : G) {e : ℝ} (he : e ≤ 1 / 8)
    (h1 : ∑' i, μ i ^ t ≤ (1 + e) * μ j0 ^ t) (h2 : ∀ l : ℕ, -(1 / 4) * ∑' i, μ i ^ t ≤ ∑' i, (χ i (l • k)).re * μ i ^ t) : χ j0 k = 1 := by
  classical
  by_contra hne
  have hm := pow_pos hp t
  obtain ⟨l, hl⟩ := root_neg (N := Nat.card G) Nat.card_pos (by rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero', AddChar.map_zero_eq_one]) hne
  rw [← AddChar.map_nsmul_eq_pow] at hl
  have a : HasSum (fun i => μ i ^ t - if i = j0 then 3 / 2 * μ j0 ^ t else 0) (∑' i, μ i ^ t - 3 / 2 * μ j0 ^ t) :=
    sm.hasSum.sub (hasSum_ite_eq j0 _)
  have b := hasSum_le (fun i => ?_) (summable_weighted h0 sm fun i => char_re_le (χ i) (l • k)).hasSum a
  · have := h2 l
    nlinarith
  · by_cases hi : i = j0
    · subst hi; simp only [if_true]; nlinarith
    · simp only [if_neg hi, sub_zero]
      exact mul_le_of_le_one_left (pow_nonneg (h0 i) t) ((abs_le.1 (char_re_le (χ i) _)).2)

end Spectrum

/-! ## All classes -/

variable {A : Type} [AddCommGroup A] [Fintype A]

variable (A) in
/-- The number of electric fluxes. -/
def wgt : ℝ := (Fintype.card A : ℝ) ^ 3

theorem wgt_pos : 0 < wgt A := pow_pos (by exact_mod_cast Fintype.card_pos) 3

/-- The part of the flux in the planes through `a`, and the rest. -/
def onPart (a : Axis) (φ : Directions → A) : Directions → A := open Classical in fun p => if Through a p then φ p else 0
def offPart (a : Axis) (φ : Directions → A) : Directions → A := open Classical in fun p => if Through a p then 0 else φ p

theorem off_add_on (a : Axis) (φ : Directions → A) : offPart a φ + onPart a φ = φ := by
  funext p; by_cases h : Through a p <;> simp [offPart, onPart, h]

/-- The partition functions `Z φ s` of the flux classes for the sides `s`, and what positivity in each direction gives for them. For a direction `a` and a class `φ` without flux in the
planes through `a`, the classes `φ + k`, with `k` in these planes, are the traces of one nonnegative operator times commuting unitary shifts. Each eigenstate carries a character of the
group of fluxes. -/
structure Twisted (Z : (Directions → A) → (Axis → ℕ) → ℝ) (ε : ℝ) (lo hi : ℕ) : Prop where
  nonneg : ∀ φ s, 0 ≤ Z φ s
  pos : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → 0 < Z 0 s
  symm : ∀ (τ : Equiv.Perm Axis) (s : Axis → ℕ), Z 0 (s ∘ τ) = Z 0 s
  spec : ∀ (a : Axis) (φ : Directions → A) (s : Axis → ℕ), (∀ p, Through a p → φ p = 0) → (∀ i, lo ≤ s i ∧ s i ≤ hi) →
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι) (χ : ι → AddChar (Directions → A) ℂ), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
      (∀ t, 2 ≤ t → Summable fun i => μ i ^ t) ∧
      ∀ k : Directions → A, (∀ p, ¬ Through a p → k p = 0) → ∀ t, lo ≤ t → t ≤ hi →
        ‖((wgt A * Z (φ + k) (update s a t) : ℝ) : ℂ) - ∑' i, χ i k * ((μ i ^ t : ℝ) : ℂ)‖ ≤ ε * (wgt A * Z 0 (update s a t))

section Classes
variable {Z : (Directions → A) → (Axis → ℕ) → ℝ} {ε : ℝ} {lo hi : ℕ}

/-- The class zero as a function of four sides. -/
def zeroClass (Z : (Directions → A) → (Axis → ℕ) → ℝ) (t b c d : ℕ) : ℝ := wgt A * Z 0 ![t, b, c, d]

theorem Twisted.update_eq (h : Twisted Z ε lo hi) (s : Axis → ℕ) (a : Axis) (t : ℕ) :
    wgt A * Z 0 (update s a t) = zeroClass Z t (s (Equiv.swap 0 a 1)) (s (Equiv.swap 0 a 2)) (s (Equiv.swap 0 a 3)) := by
  unfold zeroClass
  rw [← h.symm (Equiv.swap 0 a)]
  congr 2
  funext i
  fin_cases a <;> fin_cases i <;> rfl

/-- The real parts, and the case without electric flux. -/
theorem Twisted.real_spec (h : Twisted Z ε lo hi) (a : Axis) (φ : Directions → A) (s : Axis → ℕ) (hφ : ∀ p, Through a p → φ p = 0) (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι) (χ : ι → AddChar (Directions → A) ℂ), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
      (∀ t, 2 ≤ t → Summable fun i => μ i ^ t) ∧
      (∀ t, lo ≤ t → t ≤ hi → |wgt A * Z φ (update s a t) - ∑' i, μ i ^ t| ≤ ε * (wgt A * Z 0 (update s a t))) ∧
      ∀ k : Directions → A, (∀ p, ¬ Through a p → k p = 0) → ∀ t, 2 ≤ t → lo ≤ t → t ≤ hi →
        |wgt A * Z (φ + k) (update s a t) - ∑' i, (χ i k).re * μ i ^ t| ≤ ε * (wgt A * Z 0 (update s a t)) := by
  obtain ⟨ι, μ, j0, χ, m0, top, mp, sm, cl⟩ := h.spec a φ s hφ hs
  refine ⟨ι, μ, j0, χ, m0, top, mp, sm, fun t t1 t2 => ?_, fun k hk t ht t1 t2 => ?_⟩
  · have := cl 0 (fun _ _ => rfl) t t1 t2
    simp only [AddChar.map_zero_eq_one, one_mul, add_zero] at this
    rwa [← Complex.ofReal_tsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
  · refine le_trans ?_ (cl k hk t t1 t2)
    have sc : Summable fun i => χ i k * ((μ i ^ t : ℝ) : ℂ) := by
      refine Summable.of_norm ((sm t ht).congr fun i => ?_)
      rw [norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (m0 i) t)]
    have e : ∑' i, (χ i k).re * μ i ^ t = (∑' i, χ i k * ((μ i ^ t : ℝ) : ℂ)).re := by
      rw [Complex.re_tsum sc]
      congr 1; funext i; rw [Complex.re_mul_ofReal]
    rw [e, ← Complex.ofReal_re (wgt A * _), ← Complex.sub_re]
    exact Complex.abs_re_le_norm _

/-- **The class zero descends.** -/
theorem Twisted.near (h : Twisted Z ε lo hi) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 2) : Near (zeroClass Z) (2 * ε) lo hi where
  s01 a b c d := by
    unfold zeroClass; rw [← h.symm (Equiv.swap 0 1)]; congr 2; funext i; fin_cases i <;> rfl
  s12 a b c d := by
    unfold zeroClass; rw [← h.symm (Equiv.swap 1 2)]; congr 2; funext i; fin_cases i <;> rfl
  s23 a b c d := by
    unfold zeroClass; rw [← h.symm (Equiv.swap 2 3)]; congr 2; funext i; fin_cases i <;> rfl
  spec b c d b1 b2 c1 c2 d1 d2 := by
    have hs : ∀ i, lo ≤ (![b, b, c, d] : Axis → ℕ) i ∧ (![b, b, c, d] : Axis → ℕ) i ≤ hi := fun i => by fin_cases i <;> simp [*]
    obtain ⟨ι, μ, j0, χ, m0, top, mp, sm, cl, -⟩ := h.real_spec 0 0 _ (fun _ _ => rfl) hs
    refine ⟨fun t => ∑' i, μ i ^ t, ⟨ι, μ, j0, m0, top, mp, fun t ht => (sm t ht).hasSum⟩, fun t t1 t2 => ?_⟩
    have := cl t t1 t2
    have e : update (![b, b, c, d] : Axis → ℕ) 0 t = ![t, b, c, d] := by funext i; fin_cases i <;> rfl
    rw [e] at this
    exact abs_log_sub_le (mul_pos wgt_pos (h.pos _ fun i => by fin_cases i <;> simp [*])) ε0 ε1 this

/-- One direction: flux in the planes through `a` does not increase the partition function. -/
theorem Twisted.le_off (h : Twisted Z ε lo hi) (a : Axis) (φ : Directions → A) (l2 : 2 ≤ lo) {s : Axis → ℕ}
    (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) : Z φ s ≤ Z (offPart a φ) s + 2 * ε * Z 0 s := by
  obtain ⟨ι, μ, j0, χ, m0, -, -, sm, cl0, cl⟩ := h.real_spec a (offPart a φ) s (fun p hp => by simp [offPart, hp]) hs
  have h1 := cl (onPart a φ) (fun p hp => by simp [onPart, hp]) (s a) (l2.trans (hs a).1) (hs a).1 (hs a).2
  have h2 := cl0 (s a) (hs a).1 (hs a).2
  rw [off_add_on, update_eq_self] at h1
  rw [update_eq_self] at h2
  have sm := sm (s a) (l2.trans (hs a).1)
  have t : ∑' i, (χ i (onPart a φ)).re * μ i ^ s a ≤ ∑' i, μ i ^ s a :=
    Summable.tsum_le_tsum (fun i => mul_le_of_le_one_left (pow_nonneg (m0 i) _) (abs_le.1 (char_re_le (χ i) _)).2)
      (summable_weighted m0 sm fun i => char_re_le (χ i) _) sm
  have h1 := abs_le.1 h1
  have h2 := abs_le.1 h2
  have : wgt A * Z φ s ≤ wgt A * (Z (offPart a φ) s + 2 * ε * Z 0 s) := by linarith
  exact le_of_mul_le_mul_left this wgt_pos

/-- Three directions meet every plane. -/
theorem off_all (φ : Directions → A) : offPart 1 (offPart 2 (offPart 3 φ)) = 0 := by
  funext p
  obtain ⟨⟨i, j⟩, hp⟩ := p
  have hp : i < j := hp
  simp only [offPart, Through, Pi.zero_apply]
  fin_cases j
  · exact absurd hp (Fin.not_lt_zero i)
  · simp
  · simp
  · simp

/-- **No class is larger than the class zero.** -/
theorem Twisted.le_zero (h : Twisted Z ε lo hi) (φ : Directions → A) (l2 : 2 ≤ lo) {s : Axis → ℕ}
    (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) : Z φ s ≤ (1 + 6 * ε) * Z 0 s := by
  have h1 := h.le_off 3 φ l2 hs
  have h2 := h.le_off 2 (offPart 3 φ) l2 hs
  have h3 := h.le_off 1 (offPart 2 (offPart 3 φ)) l2 hs
  rw [off_all] at h3
  linarith

theorem onPart_nsmul (a : Axis) (φ : Directions → A) (l : ℕ) {p : Directions} (hp : ¬ Through a p) : (l • onPart a φ) p = 0 := by
  simp [onPart, hp]

/-- One direction, from below. `q` bounds the defect of the class zero in the direction `a`. -/
theorem Twisted.ge_off (h : Twisted Z ε lo hi) (ε0 : 0 ≤ ε) (a : Axis) (φ : Directions → A) (l2 : 2 ≤ lo) {n : ℕ} (ln : lo ≤ n) {s : Axis → ℕ}
    (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) (sa : s a = 2 * n) {q η : ℝ} (η0 : 0 ≤ η)
    (hq : 2 * log (wgt A * Z 0 (update s a n)) - log (wgt A * Z 0 s) ≤ q) (low : (1 - η) * Z 0 s ≤ Z (offPart a φ) s)
    (small : q + 16 * ε + 2 * η ≤ 1 / 4) (q0 : 0 ≤ q) :
    (1 - (η + 2 * ε + 2 * (q + 16 * ε + 2 * η) ^ 2)) * Z 0 s ≤ Z φ s := by
  have w0 := wgt_pos (A := A)
  have hn : n ≤ hi := by have := (hs a).2; omega
  have hs' : ∀ i, lo ≤ update s a n i ∧ update s a n i ≤ hi := fun i => by
    by_cases hi' : i = a
    · subst hi'; simpa using ⟨ln, hn⟩
    · simpa [update_of_ne hi'] using hs i
  obtain ⟨ι, μ, j0, χ, m0, top, mp, sm, cl0, cl⟩ := h.real_spec a (offPart a φ) s (fun p hp => by simp [offPart, hp]) hs
  have h2 := cl0 (s a) (hs a).1 (hs a).2
  have h3 := cl0 n ln hn
  have h1 : ∀ l : ℕ, |wgt A * Z (offPart a φ + l • onPart a φ) s - ∑' i, (χ i (l • onPart a φ)).re * μ i ^ (2 * n)| ≤ ε * (wgt A * Z 0 s) := fun l => by
    have := cl (l • onPart a φ) (fun p hp => onPart_nsmul a φ l hp) (s a) (l2.trans (hs a).1) (hs a).1 (hs a).2
    rwa [update_eq_self, sa] at this
  rw [update_eq_self] at h2
  have up := mul_le_mul_of_nonneg_left (h.le_zero (offPart a φ) l2 hs') w0.le
  have low := mul_le_mul_of_nonneg_left low w0.le
  obtain ⟨X, hX⟩ : ∃ X, X = wgt A * Z 0 s := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = wgt A * Z 0 (update s a n) := ⟨_, rfl⟩
  have p1 : 0 < X := by rw [hX]; exact mul_pos w0 (h.pos _ hs)
  have p2 : 0 < Y := by rw [hY]; exact mul_pos w0 (h.pos _ hs')
  rw [show wgt A * ((1 - η) * Z 0 s) = (1 - η) * X by rw [hX]; ring] at low
  rw [show wgt A * ((1 + 6 * ε) * Z 0 (update s a n)) = (1 + 6 * ε) * Y by rw [hY]; ring] at up
  rw [← hX] at h2 hq
  rw [← hY] at h3 hq
  simp_rw [← hX] at h1
  have h2 := abs_le.1 h2
  have h3 := abs_le.1 h3
  rw [sa] at h2
  have T := tail_sq m0 top mp sm (by omega : 2 ≤ n) (x := Y) (y := X) (α := 7 * ε) (β := η + ε) (q := q) p2 p1 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hq (by linarith)
  obtain ⟨d, hd⟩ : ∃ d, d = q + 16 * ε + 2 * η := ⟨_, rfl⟩
  rw [show q + 2 * (7 * ε) + 2 * (η + ε) = d by rw [hd]; ring] at T
  rw [← hd] at small ⊢
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have d2 : d ^ 2 ≤ 1 / 16 := by nlinarith
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' i, μ i ^ (2 * n) := ⟨_, rfl⟩
  rw [← hS] at h2
  have Slow : 1 / 2 * X ≤ S := by nlinarith
  have inv := top_char m0 mp (sm (2 * n) (by omega)) χ (onPart a φ) (by linarith : d ^ 2 ≤ 1 / 8) T fun l => by
    have a1 := (abs_le.1 (h1 l)).2
    have a2 := mul_nonneg w0.le (h.nonneg (offPart a φ + l • onPart a φ) s)
    rw [← hS]; nlinarith
  have G := weighted_ge m0 mp (sm (2 * n) (by omega)) (fun i => char_re_le (χ i) (onPart a φ)) (by rw [inv, Complex.one_re]) T
  have h1 := abs_le.1 (h1 1)
  rw [one_smul, off_add_on] at h1
  rw [← hS] at G
  have a1 : (1 - η - ε) * X ≤ S := by linarith
  have a2 : (1 - 2 * d ^ 2) * ((1 - η - ε) * X) ≤ (1 - 2 * d ^ 2) * S := mul_le_mul_of_nonneg_left a1 (by linarith)
  have a3 : (1 - η - ε - 2 * d ^ 2) * X ≤ (1 - 2 * d ^ 2) * ((1 - η - ε) * X) := by
    have : 0 ≤ 2 * d ^ 2 * (η + ε) * X := by positivity
    nlinarith
  have fin : wgt A * ((1 - (η + 2 * ε + 2 * d ^ 2)) * Z 0 s) ≤ wgt A * Z φ s := by
    rw [show wgt A * ((1 - (η + 2 * ε + 2 * d ^ 2)) * Z 0 s) = (1 - (η + 2 * ε + 2 * d ^ 2)) * X by rw [hX]; ring]
    nlinarith
  exact le_of_mul_le_mul_left fin w0

/-- **All classes agree on the large torus** `(2 n)⁴`, if the defect of the class zero at `n × (2 n)³` is at most `q`. The constants do not depend on `A`. -/
theorem Twisted.all_close (h : Twisted Z ε lo hi) (ε0 : 0 ≤ ε) (φ : Directions → A) (l2 : 2 ≤ lo) {n : ℕ} (ln : lo ≤ n) (hn : 2 * n ≤ hi) {q : ℝ}
    (q0 : 0 ≤ q) (hq : A4 (zeroClass Z) n (2 * n) (2 * n) (2 * n) ≤ q) (small : q + 16 * ε ≤ 1 / 20) :
    (1 - 2 * (q + 16 * ε)) * Z 0 (fun _ => 2 * n) ≤ Z φ fun _ => 2 * n := by
  have hs : ∀ i : Axis, lo ≤ (fun _ : Axis => 2 * n) i ∧ (fun _ : Axis => 2 * n) i ≤ hi := fun _ => ⟨by dsimp only; omega, hn⟩
  have hq' : ∀ a, 2 * log (wgt A * Z 0 (update (fun _ => 2 * n) a n)) - log (wgt A * Z 0 fun _ => 2 * n) ≤ q := fun a => by
    have e := h.update_eq (fun _ => 2 * n) a n
    have e' := h.update_eq (fun _ => 2 * n) a (2 * n)
    rw [show update (fun _ : Axis => 2 * n) a (2 * n) = fun _ => 2 * n from update_eq_self a _] at e'
    rw [e, e']; exact hq
  obtain ⟨u, hu⟩ : ∃ u, u = q + 16 * ε := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have ue : 2 * ε ≤ u / 8 := by rw [hu]; linarith
  rw [← hu] at small ⊢
  have p1 := h.pos _ hs
  have uu : u ^ 2 ≤ u / 20 := by nlinarith
  have w1 : (1 - 0.225 * u) * Z 0 (fun _ => 2 * n) ≤ Z (offPart 2 (offPart 3 φ)) fun _ => 2 * n := by
    have := h.ge_off ε0 1 (offPart 2 (offPart 3 φ)) l2 ln hs rfl le_rfl (hq' 1) (by rw [off_all]; linarith) (by rw [← hu]; linarith) q0
    rw [← hu] at this
    refine (mul_le_mul_of_nonneg_right ?_ p1.le).trans this
    nlinarith
  have w2 : (1 - 0.565 * u) * Z 0 (fun _ => 2 * n) ≤ Z (offPart 3 φ) fun _ => 2 * n := by
    have := h.ge_off ε0 2 (offPart 3 φ) l2 ln hs rfl (by positivity) (hq' 2) w1 (by rw [← hu]; linarith) q0
    rw [← hu] at this
    refine (mul_le_mul_of_nonneg_right ?_ p1.le).trans this
    nlinarith
  have := h.ge_off ε0 3 φ l2 ln hs rfl (by positivity) (hq' 3) w2 (by rw [← hu]; linarith) q0
  rw [← hu] at this
  refine (mul_le_mul_of_nonneg_right ?_ p1.le).trans this
  nlinarith

/-- **Opposite electric fluxes.** The spectral form implies that `Z (φ + k)` and `Z (φ - k)` nearly agree. This is a test of the form: reflection in the direction `a` keeps the planes without `a` and
reverses the planes through `a`, so it demands the same. For `ℤ₂` it says nothing. -/
theorem Twisted.flip (h : Twisted Z ε lo hi) (a : Axis) (φ k : Directions → A) (l2 : 2 ≤ lo) (hφ : ∀ p, Through a p → φ p = 0) (hk : ∀ p, ¬ Through a p → k p = 0)
    {s : Axis → ℕ} (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) : |Z (φ + k) s - Z (φ - k) s| ≤ 2 * ε * Z 0 s := by
  obtain ⟨ι, μ, j0, χ, -, -, -, -, -, cl⟩ := h.real_spec a φ s hφ hs
  have h1 := cl k hk (s a) (l2.trans (hs a).1) (hs a).1 (hs a).2
  have h2 := cl (-k) (fun p hp => by simp [hk p hp]) (s a) (l2.trans (hs a).1) (hs a).1 (hs a).2
  have e : ∀ i, (χ i (-k)).re = (χ i k).re := fun i => by rw [AddChar.map_neg_eq_conj, Complex.conj_re]
  simp_rw [e] at h2
  rw [← sub_eq_add_neg] at h2
  rw [update_eq_self] at h1 h2
  have h1 := abs_le.1 h1
  have h2 := abs_le.1 h2
  have w0 := wgt_pos (A := A)
  refine abs_le.2 ⟨le_of_mul_le_mul_left ?_ w0, le_of_mul_le_mul_left ?_ w0⟩ <;> linarith

end Classes

/-- The structure is not empty: one state, no error, equal classes. -/
theorem twisted_const (lo hi : ℕ) : Twisted (fun (_ : Directions → A) _ => (wgt A)⁻¹) 0 lo hi where
  nonneg _ _ := (inv_pos.2 wgt_pos).le
  pos _ _ := inv_pos.2 wgt_pos
  symm _ _ := rfl
  spec a φ s _ _ := ⟨Unit, fun _ => 1, (), fun _ => 1, fun _ => zero_le_one, fun _ => le_rfl, one_pos, fun _ _ => (hasSum_fintype _).summable, fun k _ t _ _ => by
    simp [mul_inv_cancel₀ (wgt_pos (A := A)).ne']⟩

end YangMills.CoverSeed

#print axioms YangMills.CoverSeed.Twisted.all_close
#print axioms YangMills.CoverSeed.Twisted.near
#print axioms YangMills.CoverSeed.Twisted.flip
#print axioms YangMills.CoverSeed.twisted_const
