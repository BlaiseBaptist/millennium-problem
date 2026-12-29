import YangMills.TrackA.Purity

/-!
# Track BG, part 1: the one-direction defect on boxes of any shape

`F a b c d = log Z(a, b, c, d)`. If the cubic defect decays, `16 F(t⁴) - F((2t)⁴) ≤ K e^{-m t}`, then
for all sides `s₁ ≤ s₂ ≤ s₃`, `s₁` large, there is `t` with `4 t ≤ s₃ < 8 t` and
`2 F(t, s₁, s₂, s₃) - F(2t, s₁, s₂, s₃) ≤ 6 e^{-m t / 4}`, with no bound on the ratios of the sides.

Proof: the E8 doubling machine (vendor, José Cláudio da Silva Junior, MIT) is run with one side
frozen (three growing directions), then with two frozen sides, starting each time from the previous
stage. A frozen side is replaced by a dummy linear direction, for which the machine applies as is.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackBG

open YangMillsMassGap YangMillsMassGap.E8 YangMillsMassGap.RPrime

variable {F : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- `C t^k e^{-m t} ≤ 1` for large `t`. -/
theorem poly_exp_le (C : ℝ) (k : ℕ) {m : ℝ} (hm : 0 < m) :
    ∃ n₀ : ℕ, ∀ t : ℕ, n₀ ≤ t → C * (t : ℝ) ^ k * Real.exp (-(m * t)) ≤ 1 := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := Real.exp (-m))
    (by rw [abs_of_pos (Real.exp_pos _)]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
  have h2 := (h.const_mul C)
  rw [mul_zero] at h2
  obtain ⟨n₀, hn⟩ := Filter.eventually_atTop.1 (h2.eventually (ge_mem_nhds one_pos))
  refine ⟨n₀, fun t ht => ?_⟩
  have := hn t ht
  rw [← Real.exp_nat_mul] at this
  calc _ = C * ((t : ℝ) ^ k * Real.exp (t * -m)) := by ring_nf
    _ ≤ 1 := this

theorem dbl_scale {x y c : ℝ} (hc : 1 ≤ c) (hy : c * x ≤ 0.07)
    (h : x ≤ 0.07 → y ≤ 0.581 * x ^ 2) (hx : 0 ≤ x) : c * y ≤ 0.581 * (c * x) ^ 2 := by
  have h1 : x ≤ 0.07 := by nlinarith
  have h2 := h h1
  have h3 : c * y ≤ c * (0.581 * x ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : c * (0.581 * x ^ 2) ≤ c * (c * (0.581 * x ^ 2)) :=
    le_mul_of_one_le_left (by positivity) hc
  nlinarith

/-- One frozen side `s`; the first direction is a dummy. -/
def F3 (F : ℕ → ℕ → ℕ → ℕ → ℝ) (s : ℕ) (a b c d : ℕ) : ℝ := a * F s b c d

/-- Two frozen sides. -/
def F2 (F : ℕ → ℕ → ℕ → ℕ → ℝ) (s s' : ℕ) (a b c d : ℕ) : ℝ := (a * b : ℝ) * F s s' c d

theorem hyp2_F3 (h : Hyp2 F) {s : ℕ} (hs : 2 ≤ s) : Hyp2 (F3 F s) := by
  have one : ∀ {a : ℕ}, 2 ≤ a → (1 : ℝ) ≤ a := fun ha => by exact_mod_cast (by omega : 1 ≤ _)
  constructor
  · intro a b c d _ _ _ _; unfold F3; push_cast; linarith
  · intro a b c d ha hb hc hd; unfold F3
    have := mul_le_mul_of_nonneg_left (h.sub1 s b c d hs hb hc hd) (by linarith [one ha] : (0 : ℝ) ≤ a)
    linarith
  · intro a b c d ha hb hc hd; unfold F3
    have := mul_le_mul_of_nonneg_left (h.sub2 s b c d hs hb hc hd) (by linarith [one ha] : (0 : ℝ) ≤ a)
    linarith
  · intro a b c d ha hb hc hd; unfold F3
    have := mul_le_mul_of_nonneg_left (h.sub3 s b c d hs hb hc hd) (by linarith [one ha] : (0 : ℝ) ≤ a)
    linarith
  · intro t b c d _ _ _ _ _; unfold F3; push_cast
    nlinarith [sq_nonneg (2 * ((t : ℝ) * F s b c d) - 2 * t * F s b c d)]
  · intro a t c d ha ht hc hd h0; unfold F3 at *
    have e := dbl_scale (one ha) (x := 2 * F s t c d - F s (2 * t) c d) (by linarith)
      (h.dbl1 s t c d hs ht hc hd) (by linarith [h.sub1 s t c d hs ht hc hd])
    calc _ = _ := by ring
      _ ≤ _ := e
      _ = _ := by ring
  · intro a b t d ha hb ht hd h0; unfold F3 at *
    have e := dbl_scale (one ha) (x := 2 * F s b t d - F s b (2 * t) d) (by linarith)
      (h.dbl2 s b t d hs hb ht hd) (by linarith [h.sub2 s b t d hs hb ht hd])
    calc _ = _ := by ring
      _ ≤ _ := e
      _ = _ := by ring
  · intro a b c t ha hb hc ht h0; unfold F3 at *
    have e := dbl_scale (one ha) (x := 2 * F s b c t - F s b c (2 * t)) (by linarith)
      (h.dbl3 s b c t hs hb hc ht) (by linarith [h.sub3 s b c t hs hb hc ht])
    calc _ = _ := by ring
      _ ≤ _ := e
      _ = _ := by ring

theorem hyp2_F2 (h : Hyp2 F) {s s' : ℕ} (hs : 2 ≤ s) (hs' : 2 ≤ s') : Hyp2 (F2 F s s') := by
  have one : ∀ {a b : ℕ}, 2 ≤ a → 2 ≤ b → (1 : ℝ) ≤ (a : ℝ) * b := fun {a b} ha hb => by
    exact_mod_cast Nat.mul_pos (by omega : 0 < a) (by omega : 0 < b)
  constructor
  · intro a b c d _ _ _ _; unfold F2; push_cast; linarith
  · intro a b c d _ _ _ _; unfold F2; push_cast; linarith
  · intro a b c d ha hb hc hd; unfold F2
    have := mul_le_mul_of_nonneg_left (h.sub2 s s' c d hs hs' hc hd)
      (by linarith [one ha hb] : (0 : ℝ) ≤ (a : ℝ) * b)
    linarith
  · intro a b c d ha hb hc hd; unfold F2
    have := mul_le_mul_of_nonneg_left (h.sub3 s s' c d hs hs' hc hd)
      (by linarith [one ha hb] : (0 : ℝ) ≤ (a : ℝ) * b)
    linarith
  · intro t b c d _ _ _ _ _; unfold F2; push_cast
    nlinarith [sq_nonneg (2 * ((t : ℝ) * b * F s s' c d) - 2 * t * b * F s s' c d)]
  · intro a t c d _ _ _ _ _; unfold F2; push_cast
    nlinarith [sq_nonneg (2 * ((a : ℝ) * t * F s s' c d) - a * (2 * t) * F s s' c d)]
  · intro a b t d ha hb ht hd h0; unfold F2 at *
    have e := dbl_scale (one ha hb) (x := 2 * F s s' t d - F s s' (2 * t) d) (by linarith)
      (h.dbl2 s s' t d hs hs' ht hd) (by linarith [h.sub2 s s' t d hs hs' ht hd])
    calc _ = _ := by ring
      _ ≤ _ := e
      _ = _ := by ring
  · intro a b c t ha hb hc ht h0; unfold F2 at *
    have e := dbl_scale (one ha hb) (x := 2 * F s s' c t - F s s' c (2 * t)) (by linarith)
      (h.dbl3 s s' c t hs hs' hc ht) (by linarith [h.sub3 s s' c t hs hs' hc ht])
    calc _ = _ := by ring
      _ ≤ _ := e
      _ = _ := by ring

/-- `D₃(t) = 8 F(s, t, t, t) - F(s, 2t, 2t, 2t)`. -/
def D3 (F : ℕ → ℕ → ℕ → ℕ → ℝ) (s t : ℕ) : ℝ := 8 * F s t t t - F s (2 * t) (2 * t) (2 * t)

/-- `D₂(t) = 4 F(s, s', t, t) - F(s, s', 2t, 2t)`. -/
def D2 (F : ℕ → ℕ → ℕ → ℕ → ℝ) (s s' t : ℕ) : ℝ := 4 * F s s' t t - F s s' (2 * t) (2 * t)

theorem Ddef_F3 (s t : ℕ) : Ddef (F3 F s) t = 2 * t * D3 F s t := by
  unfold Ddef F3 D3; push_cast; ring

theorem Ddef_F2 (s s' t : ℕ) : Ddef (F2 F s s') t = 4 * (t : ℝ) ^ 2 * D2 F s s' t := by
  unfold Ddef F2 D2; push_cast; ring

/-- Iteration of a stage: a small start gives exponential decay along `2^j t`. -/
theorem stage_iterate {H : ℕ → ℕ → ℕ → ℕ → ℝ} (h : Hyp2 H) {t : ℕ} (ht : 2 ≤ t) {m : ℝ}
    (h0 : 78 * Ddef H t ≤ Real.exp (-(m * t))) (h1 : Real.exp (-(m * t)) ≤ 0.6) (j : ℕ) :
    78 * Ddef H (2 ^ j * t) ≤ Real.exp (-(m * ((2 ^ j * t : ℕ) : ℝ))) := by
  have hD0 := D_nonneg2 h t ht
  have := E8_iterate2 h t ht (by linarith) j
  refine this.trans ((pow_le_pow_left₀ (by linarith) h0 _).trans (le_of_eq ?_))
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

section compare

variable (hm : MonoSite F)
include hm

/-- Stage 1: `4t ≤ s ≤ 8t`, from the cubic defect. -/
theorem D3_le {s t : ℕ} (ht : 2 ≤ t) (h4 : 4 * t ≤ s) (h8 : s ≤ 8 * t) {E : ℝ}
    (e0 : Ddef F t ≤ E) (e1 : Ddef F (2 * t) ≤ E) (e2 : Ddef F (4 * t) ≤ E)
    (hE : 0 ≤ E) : D3 F s t ≤ 5 * E := by
  have a : fsite F s t t t ≤ fsite F t t t t := hm.m0 t s t t t ht (by omega) ht ht ht
  have b : fsite F (8 * t) (8 * t) (8 * t) (8 * t) ≤ fsite F s (2 * t) (2 * t) (2 * t) :=
    (hm.m0 s (8 * t) (8 * t) (8 * t) (8 * t) (by omega) h8 (by omega) (by omega) (by omega)).trans <|
      (hm.m1 s (2 * t) (8 * t) (8 * t) (8 * t) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans <|
      (hm.m2 s (2 * t) (2 * t) (8 * t) (8 * t) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans
      (hm.m3 s (2 * t) (2 * t) (2 * t) (8 * t) (by omega) (by omega) (by omega) (by omega) (by omega))
  have tp : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have s8 : (s : ℝ) ≤ 8 * t := by exact_mod_cast h8
  have sp : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  unfold D3 Ddef at *
  rw [show 2 * (2 * t) = 4 * t by ring, show 2 * (4 * t) = 8 * t by ring] at *
  rw [F_eq_fsite F (a := s) (b := t) (c := t) (d := t) (by omega) (by omega) (by omega) (by omega),
    F_eq_fsite F (a := s) (b := 2 * t) (by omega) (by omega) (by omega) (by omega)]
  rw [F_eq_fsite F (a := t) (by omega) (by omega) (by omega) (by omega),
    F_eq_fsite F (a := 2 * t) (by omega) (by omega) (by omega) (by omega)] at e0
  rw [F_eq_fsite F (a := 2 * t) (by omega) (by omega) (by omega) (by omega),
    F_eq_fsite F (a := 4 * t) (by omega) (by omega) (by omega) (by omega)] at e1
  rw [F_eq_fsite F (a := 4 * t) (by omega) (by omega) (by omega) (by omega),
    F_eq_fsite F (a := 8 * t) (by omega) (by omega) (by omega) (by omega)] at e2
  push_cast at *
  generalize fsite F s t t t = p at *
  generalize fsite F s (2 * t) (2 * t) (2 * t) = q at *
  generalize fsite F t t t t = x0 at *
  generalize fsite F (2 * t) (2 * t) (2 * t) (2 * t) = x1 at *
  generalize fsite F (4 * t) (4 * t) (4 * t) (4 * t) = x2 at *
  generalize fsite F (8 * t) (8 * t) (8 * t) (8 * t) = x3 at *
  have t4 : (0 : ℝ) < (t : ℝ) ^ 4 := by positivity
  have k : 64 * (t : ℝ) ^ 4 * (x0 - x3) ≤ 5 * E := by nlinarith
  have k1 : 8 * (s : ℝ) * t ^ 3 * (p - q) ≤ 5 * E := by
    rcases le_total 0 (p - q) with h | h
    · calc 8 * (s : ℝ) * t ^ 3 * (p - q) ≤ 8 * (8 * t) * t ^ 3 * (p - q) := by gcongr
        _ ≤ 8 * (8 * t) * t ^ 3 * (x0 - x3) := by gcongr
        _ ≤ 5 * E := by linarith [k]
    · have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 8 * (s : ℝ) * t ^ 3) h
      linarith
  linarith

/-- Stage 2. -/
theorem D2_le {s s' t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (h4 : 4 * t ≤ s') (h8 : s' ≤ 8 * t) {E : ℝ}
    (e0 : D3 F s t ≤ E) (e1 : D3 F s (2 * t) ≤ E) (e2 : D3 F s (4 * t) ≤ E)
    (hE : 0 ≤ E) : D2 F s s' t ≤ 5 * E := by
  have a : fsite F s s' t t ≤ fsite F s t t t := hm.m1 s t s' t t hs ht (by omega) ht ht
  have b : fsite F s (8 * t) (8 * t) (8 * t) ≤ fsite F s s' (2 * t) (2 * t) :=
      (hm.m1 s s' (8 * t) (8 * t) (8 * t) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans <|
      (hm.m2 s s' (2 * t) (8 * t) (8 * t) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans
      (hm.m3 s s' (2 * t) (2 * t) (8 * t) (by omega) (by omega) (by omega) (by omega) (by omega))
  have tp : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have s8 : (s' : ℝ) ≤ 8 * t := by exact_mod_cast h8
  have sp : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have sp' : (0 : ℝ) < s' := by exact_mod_cast (by omega : 0 < s')
  unfold D2 D3 at *
  rw [show 2 * (2 * t) = 4 * t by ring, show 2 * (4 * t) = 8 * t by ring] at *
  rw [F_eq_fsite F (a := s) (b := s') (c := t) (d := t) (by omega) (by omega) (by omega) (by omega),
    F_eq_fsite F (a := s) (b := s') (c := 2 * t) (by omega) (by omega) (by omega) (by omega)]
  rw [F_eq_fsite F (b := t) (by omega) (by omega) (by omega) (by omega),
    F_eq_fsite F (b := 2 * t) (by omega) (by omega) (by omega) (by omega)] at e0
  rw [F_eq_fsite F (b := 2 * t) (by omega) (by omega) (by omega) (by omega),
    F_eq_fsite F (b := 4 * t) (by omega) (by omega) (by omega) (by omega)] at e1
  rw [F_eq_fsite F (b := 4 * t) (by omega) (by omega) (by omega) (by omega),
    F_eq_fsite F (b := 8 * t) (by omega) (by omega) (by omega) (by omega)] at e2
  push_cast at *
  generalize fsite F s s' t t = p at *
  generalize fsite F s s' (2 * t) (2 * t) = q at *
  generalize fsite F s t t t = x0 at *
  generalize fsite F s (2 * t) (2 * t) (2 * t) = x1 at *
  generalize fsite F s (4 * t) (4 * t) (4 * t) = x2 at *
  generalize fsite F s (8 * t) (8 * t) (8 * t) = x3 at *
  have k : 32 * (s : ℝ) * t ^ 3 * (x0 - x3) ≤ 5 * E := by nlinarith
  have k1 : 4 * (s : ℝ) * s' * t ^ 2 * (p - q) ≤ 5 * E := by
    rcases le_total 0 (p - q) with h | h
    · calc 4 * (s : ℝ) * s' * t ^ 2 * (p - q) ≤ 4 * (s : ℝ) * (8 * t) * t ^ 2 * (p - q) := by gcongr
        _ ≤ 4 * (s : ℝ) * (8 * t) * t ^ 2 * (x0 - x3) := by gcongr
        _ ≤ 5 * E := by linarith [k]
    · have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * (s : ℝ) * s' * t ^ 2) h
      linarith
  linarith

/-- Stage 3: the one-direction defect. -/
theorem D1_le {s s' s'' t : ℕ} (hs : 2 ≤ s) (hs' : 2 ≤ s') (ht : 2 ≤ t) (h4 : 4 * t ≤ s'')
    (h8 : s'' ≤ 8 * t) {E : ℝ}
    (e0 : D2 F s s' t ≤ E) (e1 : D2 F s s' (2 * t) ≤ E) (e2 : D2 F s s' (4 * t) ≤ E)
    (hE : 0 ≤ E) : 2 * F s s' s'' t - F s s' s'' (2 * t) ≤ 6 * E := by
  have a : fsite F s s' s'' t ≤ fsite F s s' t t := hm.m2 s s' t s'' t hs hs' ht (by omega) ht
  have b : fsite F s s' (8 * t) (8 * t) ≤ fsite F s s' s'' (2 * t) :=
      (hm.m2 s s' s'' (8 * t) (8 * t) (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans
      (hm.m3 s s' s'' (2 * t) (8 * t) (by omega) (by omega) (by omega) (by omega) (by omega))
  have tp : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have s8 : (s'' : ℝ) ≤ 8 * t := by exact_mod_cast h8
  have sp : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have sp' : (0 : ℝ) < s' := by exact_mod_cast (by omega : 0 < s')
  have sp'' : (0 : ℝ) < s'' := by exact_mod_cast (by omega : 0 < s'')
  unfold D2 at *
  rw [show 2 * (2 * t) = 4 * t by ring, show 2 * (4 * t) = 8 * t by ring] at *
  rw [F_eq_fsite F (c := s'') (d := t) (by omega) (by omega) (by omega) (by omega),
    F_eq_fsite F (c := s'') (d := 2 * t) (by omega) (by omega) (by omega) (by omega)]
  rw [F_eq_fsite F (c := t) (by omega) (by omega) (by omega) (by omega),
    F_eq_fsite F (c := 2 * t) (by omega) (by omega) (by omega) (by omega)] at e0
  rw [F_eq_fsite F (c := 2 * t) (by omega) (by omega) (by omega) (by omega),
    F_eq_fsite F (c := 4 * t) (by omega) (by omega) (by omega) (by omega)] at e1
  rw [F_eq_fsite F (c := 4 * t) (by omega) (by omega) (by omega) (by omega),
    F_eq_fsite F (c := 8 * t) (by omega) (by omega) (by omega) (by omega)] at e2
  push_cast at *
  generalize fsite F s s' s'' t = p at *
  generalize fsite F s s' s'' (2 * t) = q at *
  generalize fsite F s s' t t = x0 at *
  generalize fsite F s s' (2 * t) (2 * t) = x1 at *
  generalize fsite F s s' (4 * t) (4 * t) = x2 at *
  generalize fsite F s s' (8 * t) (8 * t) = x3 at *
  have k : 16 * (s : ℝ) * s' * t ^ 2 * (x0 - x3) ≤ 6 * E := by nlinarith
  have k1 : 2 * (s : ℝ) * s' * s'' * t * (p - q) ≤ 6 * E := by
    rcases le_total 0 (p - q) with h | h
    · calc 2 * (s : ℝ) * s' * s'' * t * (p - q) ≤ 2 * (s : ℝ) * s' * (8 * t) * t * (p - q) := by gcongr
        _ ≤ 2 * (s : ℝ) * s' * (8 * t) * t * (x0 - x3) := by gcongr
        _ ≤ 6 * E := by linarith [k]
    · have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * (s : ℝ) * s' * s'' * t) h
      linarith
  linarith

end compare

/-- **Defect on boxes of any shape.** -/
theorem defect_any_shape (h : Hyp2 F) (hm : MonoSite F) {m K : ℝ} (hmp : 0 < m) {t₁ : ℕ}
    (hD : ∀ p, t₁ ≤ p → Ddef F (2 * p) ≤ K * Real.exp (-(m * ((2 * p : ℕ) : ℝ)))) :
    ∃ n₀ : ℕ, ∀ s s' s'' : ℕ, n₀ ≤ s → s ≤ s' → s' ≤ s'' →
      ∃ t : ℕ, n₀ ≤ 8 * t ∧ 2 ≤ t ∧ 4 * t ≤ s'' ∧
        2 * F s s' s'' t - F s s' s'' (2 * t) ≤ 6 * Real.exp (-(m / 4 * t)) := by
  obtain ⟨n1, hn1⟩ := poly_exp_le (780 * |K|) 1 (half_pos hmp)
  obtain ⟨n2, hn2⟩ := poly_exp_le (1560) 2 (by positivity : 0 < m / 4)
  obtain ⟨n3, hn3⟩ := poly_exp_le 2 0 (by positivity : 0 < m / 4)
  set N := t₁ + n1 + n2 + n3 + 2 with hN
  refine ⟨16 * N, fun s s' s'' hs h1 h2 => ?_⟩
  set p := s / 8 with hp
  have hpN : N ≤ p := by omega
  have hp4 : 4 * (2 * p) ≤ s := by omega
  have hp8 : s ≤ 8 * (2 * p) := by omega
  set t0 := 2 * p with ht0
  have e34 : ∀ t : ℕ, N ≤ t → Real.exp (-(m / 4 * t)) ≤ 0.6 := fun t ht => by
    have := hn3 t (by omega); rw [pow_zero, mul_one] at this; linarith
  have e2' : ∀ t : ℕ, N ≤ t → Real.exp (-(m / 2 * t)) ≤ 0.6 := fun t ht => by
    refine le_trans (Real.exp_le_exp.2 ?_) (e34 t ht)
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  -- stage 1
  have hK : ∀ q, t0 ≤ 2 * q → Ddef F (2 * q) ≤ |K| * Real.exp (-(m * t0)) := fun q hq => by
    refine (hD q (by omega)).trans ?_
    have : (t0 : ℝ) ≤ ((2 * q : ℕ) : ℝ) := by exact_mod_cast hq
    exact mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
      (abs_nonneg K)
  have s1 : D3 F s t0 ≤ 5 * (|K| * Real.exp (-(m * t0))) := by
    refine D3_le hm (by omega) hp4 hp8 (hK p le_rfl) (hK (2 * p) (by omega)) ?_ (by positivity)
    rw [show 4 * t0 = 2 * (2 * t0) by ring]; exact hK (2 * t0) (by omega)
  have b1 : 78 * Ddef (F3 F s) t0 ≤ Real.exp (-(m / 2 * t0)) := by
    rw [Ddef_F3]
    have h3 := hn1 t0 (by omega)
    have es : Real.exp (-(m * t0)) = Real.exp (-(m / 2 * t0)) * Real.exp (-(m / 2 * t0)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 78 * (2 * (t0 : ℝ) * D3 F s t0)
        ≤ 78 * (2 * (t0 : ℝ) * (5 * (|K| * Real.exp (-(m * t0))))) := by gcongr
      _ = (780 * |K| * (t0 : ℝ) ^ 1 * Real.exp (-(m / 2 * t0))) * Real.exp (-(m / 2 * t0)) := by
          rw [es]; ring
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le h3
  have hs2 : 2 ≤ s := by omega
  have r1 : ∀ j, D3 F s (2 ^ j * t0) ≤ Real.exp (-(m / 2 * ((2 ^ j * t0 : ℕ) : ℝ))) := fun j => by
    have h3 := stage_iterate (hyp2_F3 h hs2) (by omega) b1 (e2' t0 (by omega)) j
    have h4 : 2 ≤ 2 ^ j * t0 := le_trans (by omega) (Nat.le_mul_of_pos_left t0 (by positivity))
    have h5 := D_nonneg2 (hyp2_F3 h hs2) _ h4
    rw [Ddef_F3] at h3 h5
    have h6 : (1 : ℝ) ≤ ((2 ^ j * t0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ j * t0)
    generalize ((2 ^ j * t0 : ℕ) : ℝ) = x at *
    have h7 : 0 ≤ D3 F s (2 ^ j * t0) := by
      by_contra hc; push Not at hc
      have := mul_neg_of_pos_of_neg (by linarith : 0 < 2 * x) hc
      linarith
    nlinarith
  -- stage 2
  obtain ⟨j, hj1, hj2⟩ := dyadic_bracket (c := 4 * t0) (n := s') (by omega) (by omega)
  set t := 2 ^ j * t0 with ht
  have htt : t0 ≤ t := Nat.le_mul_of_pos_left t0 (by positivity)
  have j1 : 4 * t ≤ s' := by rw [ht]; linarith [hj1]
  have j2 : s' ≤ 8 * t := by rw [pow_succ] at hj2; rw [ht]; nlinarith [hj2]
  have mono : ∀ {c : ℝ} {x y : ℕ}, 0 < c → x ≤ y →
      Real.exp (-(c * (y : ℝ))) ≤ Real.exp (-(c * (x : ℝ))) := fun {c x y} hc hxy => by
    have : (x : ℝ) ≤ y := by exact_mod_cast hxy
    exact Real.exp_le_exp.2 (by nlinarith)
  have s2 : D2 F s s' t ≤ 5 * Real.exp (-(m / 2 * t)) := by
    refine D2_le hm hs2 (by omega) j1 j2 (r1 j) ?_ ?_ (Real.exp_pos _).le
    · have := r1 (j + 1)
      rw [show 2 ^ (j + 1) * t0 = 2 * t by rw [ht, pow_succ]; ring] at this
      exact this.trans (mono (by positivity) (by omega))
    · have := r1 (j + 2)
      rw [show 2 ^ (j + 2) * t0 = 4 * t by rw [ht, pow_add]; ring] at this
      exact this.trans (mono (by positivity) (by omega))
  have hs2' : 2 ≤ s' := by omega
  have b2 : 78 * Ddef (F2 F s s') t ≤ Real.exp (-(m / 4 * t)) := by
    rw [Ddef_F2]
    have h3 := hn2 t (by omega)
    have es : Real.exp (-(m / 2 * t)) = Real.exp (-(m / 4 * t)) * Real.exp (-(m / 4 * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 78 * (4 * (t : ℝ) ^ 2 * D2 F s s' t)
        ≤ 78 * (4 * (t : ℝ) ^ 2 * (5 * Real.exp (-(m / 2 * t)))) := by gcongr
      _ = (1560 * (t : ℝ) ^ 2 * Real.exp (-(m / 4 * t))) * Real.exp (-(m / 4 * t)) := by
          rw [es]; ring
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le h3
  have r2 : ∀ i, D2 F s s' (2 ^ i * t) ≤ Real.exp (-(m / 4 * ((2 ^ i * t : ℕ) : ℝ))) := fun i => by
    have h3 := stage_iterate (hyp2_F2 h hs2 hs2') (by omega) b2 (e34 t (by omega)) i
    have h4 : 2 ≤ 2 ^ i * t := le_trans (by omega) (Nat.le_mul_of_pos_left t (by positivity))
    have h5 := D_nonneg2 (hyp2_F2 h hs2 hs2') _ h4
    rw [Ddef_F2] at h3 h5
    have h6 : (1 : ℝ) ≤ ((2 ^ i * t : ℕ) : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 ^ i * t))
    generalize ((2 ^ i * t : ℕ) : ℝ) ^ 2 = x at *
    have h7 : 0 ≤ D2 F s s' (2 ^ i * t) := by
      by_contra hc; push Not at hc
      have := mul_neg_of_pos_of_neg (by linarith : 0 < 4 * x) hc
      linarith
    nlinarith
  -- stage 3
  obtain ⟨i, hi1, hi2⟩ := dyadic_bracket (c := 4 * t) (n := s'') (by omega) (by omega)
  set u := 2 ^ i * t with hu
  have huu : t ≤ u := Nat.le_mul_of_pos_left t (by positivity)
  have i1 : 4 * u ≤ s'' := by rw [hu]; linarith [hi1]
  have i2 : s'' ≤ 8 * u := by rw [pow_succ] at hi2; rw [hu]; nlinarith [hi2]
  refine ⟨u, by omega, by omega, i1, ?_⟩
  refine D1_le hm hs2 hs2' (by omega) i1 i2 (r2 i) ?_ ?_ (Real.exp_pos _).le
  · have := r2 (i + 1)
    rw [show 2 ^ (i + 1) * t = 2 * u by rw [hu, pow_succ]; ring] at this
    exact this.trans (mono (by positivity) (by omega))
  · have := r2 (i + 2)
    rw [show 2 ^ (i + 2) * t = 4 * u by rw [hu, pow_add]; ring] at this
    exact this.trans (mono (by positivity) (by omega))

end YangMills.TrackBG

#print axioms YangMills.TrackBG.defect_any_shape
