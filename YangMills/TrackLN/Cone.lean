import Mathlib

/-!
# Track LN: the Migdal-Kadanoff orbit of the O(N) model at `N = ∞`, two dimensions

A bond weight `exp(N u(s·s'))` is the curve `t ↦ (t, q)`, `q = 1/u'(t)`. One step (square, then convolve twice) moves the
curve pointwise by the polynomial map `Φ(t, q) = (2t² + tq/2 - 1, tq + q²/4)`. That this is the step is a saddle-point computation on paper.

* `cone_step`: `Φ` keeps the cone `0 ≤ dq ≤ q dt/(3t)`. So `u` stays concave and its nonlinearity is bounded, at every scale.
* `orbit_mono`: the integrated form for every iterate of the Wilson weight.
* `step_of_extreme`: with it the step for all `n` follows from one inequality `Extreme` between numbers of the Green function.
* `extreme_strong`, `extreme_weak`: `Extreme` at strong and at weak coupling. The middle is `num/cert.rs` (interval arithmetic).
* `margin`: the one-loop margin, `1/12 < log 2 / (2π)`.
-/

namespace YangMills.TrackLN

/-- The new bond expectation. -/
noncomputable def newT (t q : ℝ) : ℝ := 2 * t ^ 2 + t * q / 2 - 1
/-- The new inverse coupling. -/
noncomputable def newQ (t q : ℝ) : ℝ := t * q + q ^ 2 / 4

theorem cone_step {t q dt dq : ℝ} (ht : 0 < t) (hq : 0 < q) (hz : newT t q ≤ 1)
    (hdt : 0 < dt) (hdq : 0 ≤ dq) (hc : 3 * t * dq ≤ q * dt) :
    0 < (4 * t + q / 2) * dt + t / 2 * dq ∧ 0 ≤ q * dt + (t + q / 2) * dq ∧
      3 * newT t q * (q * dt + (t + q / 2) * dq) ≤ newQ t q * ((4 * t + q / 2) * dt + t / 2 * dq) := by
  refine ⟨by positivity, by positivity, ?_⟩
  unfold newT at hz ⊢
  unfold newQ
  have htq : 0 < t * q := mul_pos ht hq
  have ht1 : t ^ 2 ≤ 1 := by nlinarith
  have hA : 0 ≤ 3 - 2 * t ^ 2 + q ^ 2 / 8 := by nlinarith [sq_nonneg q]
  have hAB : 0 ≤ 12 * t - 12 * t ^ 3 - 4 * t ^ 2 * q - t * q ^ 2 / 4 + 3 * q / 2 := by
    have h1 : 0 ≤ t * (4 - 4 * t ^ 2 - t * q) := mul_nonneg ht.le (by linarith)
    have h2 : 0 ≤ q * (4 - 4 * t ^ 2 - t * q) := mul_nonneg hq.le (by linarith)
    nlinarith [mul_nonneg hq.le (sub_nonneg.2 ht1)]
  set A := 3 - 2 * t ^ 2 + q ^ 2 / 8 with hAdef
  set B := 3 * (2 * t ^ 2 + t * q / 2 - 1) * (t + q / 2) - q * t * (t + q / 4) / 2 with hBdef
  have hB : B ≤ 3 * t * A := by rw [hAdef, hBdef]; nlinarith
  have key : B * dq ≤ q * A * dt := by
    rcases le_total B 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h hdq).trans (by positivity)
    · calc B * dq ≤ 3 * t * A * dq := mul_le_mul_of_nonneg_right hB hdq
        _ = A * (3 * t * dq) := by ring
        _ ≤ A * (q * dt) := mul_le_mul_of_nonneg_left hc hA
        _ = q * A * dt := by ring
  have : (t * q + q ^ 2 / 4) * ((4 * t + q / 2) * dt + t / 2 * dq)
      - 3 * (2 * t ^ 2 + t * q / 2 - 1) * (q * dt + (t + q / 2) * dq) = q * A * dt - B * dq := by
    rw [hAdef, hBdef]; ring
  linarith

/-- The orbit of the Wilson weight `u = t/q₀`, parametrized by the starting value of `t`. -/
noncomputable def orb (q₀ : ℝ) : ℕ → ℝ → ℝ × ℝ
  | 0, x => (x, q₀)
  | n + 1, x => (newT (orb q₀ n x).1 (orb q₀ n x).2, newQ (orb q₀ n x).1 (orb q₀ n x).2)

/-- All bond expectations up to step `n` lie in `(0, 1]`. -/
def Good (q₀ : ℝ) (n : ℕ) (x : ℝ) : Prop := ∀ k ≤ n, 0 < (orb q₀ k x).1 ∧ (orb q₀ k x).1 ≤ 1

theorem Good.mono {q₀ x : ℝ} {n m : ℕ} (h : Good q₀ n x) (hm : m ≤ n) : Good q₀ m x :=
  fun k hk => h k (hk.trans hm)

theorem orb_deriv {q₀ : ℝ} (hq₀ : 0 < q₀) : ∀ (n : ℕ) {x : ℝ}, Good q₀ n x →
    0 < (orb q₀ n x).2 ∧ ∃ dt dq, HasDerivAt (fun y => (orb q₀ n y).1) dt x ∧
      HasDerivAt (fun y => (orb q₀ n y).2) dq x ∧ 0 < dt ∧ 0 ≤ dq ∧
      3 * (orb q₀ n x).1 * dq ≤ (orb q₀ n x).2 * dt
  | 0, x, _ => ⟨hq₀, 1, 0, hasDerivAt_id x, hasDerivAt_const x q₀, one_pos, le_rfl, by simp [orb, hq₀.le]⟩
  | n + 1, x, h => by
    obtain ⟨hq, dt, dq, h1, h2, hdt, hdq, hc⟩ := orb_deriv hq₀ n (h.mono n.le_succ)
    have ht := (h n n.le_succ).1
    obtain ⟨a, b, c⟩ := cone_step ht hq (h (n + 1) le_rfl).2 hdt hdq hc
    refine ⟨by simp only [orb, newQ]; positivity, _, _, ?_, ?_, a, b, c⟩
    · have := (((h1.pow 2).const_mul 2).add ((h1.mul h2).div_const 2)).sub_const 1
      refine this.congr_deriv ?_
      simp; ring
    · have := (h1.mul h2).add ((h2.pow 2).div_const 4)
      refine this.congr_deriv ?_
      simp; ring

/-- Order along the orbit curve: `t` and `q` increase together, and `q³/t` decreases. -/
theorem orbit_mono {q₀ : ℝ} (hq₀ : 0 < q₀) (n : ℕ) {x y : ℝ} (hxy : x ≤ y) (hx : Good q₀ n x) (hy : Good q₀ n y) :
    (orb q₀ n x).1 ≤ (orb q₀ n y).1 ∧ (orb q₀ n x).2 ≤ (orb q₀ n y).2 ∧
      (orb q₀ n y).2 ^ 3 / (orb q₀ n y).1 ≤ (orb q₀ n x).2 ^ 3 / (orb q₀ n x).1 := by
  -- the order of the two coordinates, for all pairs, by induction
  have ord : ∀ m ≤ n, ∀ w ∈ Set.Icc x y, ∀ v ∈ Set.Icc x y, w ≤ v → Good q₀ m w ∧
      (orb q₀ m w).1 ≤ (orb q₀ m v).1 ∧ 0 < (orb q₀ m w).2 ∧ (orb q₀ m w).2 ≤ (orb q₀ m v).2 := by
    intro m
    induction m with
    | zero =>
      intro _ w hw v _ hwv
      refine ⟨fun k hk => ?_, hwv, hq₀, le_rfl⟩
      obtain rfl : k = 0 := by omega
      exact ⟨(hx 0 (Nat.zero_le _)).1.trans_le hw.1, hw.2.trans (hy 0 (Nat.zero_le _)).2⟩
    | succ m ih =>
      intro hm w hw v hv hwv
      have step : ∀ a ∈ Set.Icc x y, ∀ b ∈ Set.Icc x y, a ≤ b →
          (orb q₀ (m + 1) a).1 ≤ (orb q₀ (m + 1) b).1 ∧ 0 < (orb q₀ (m + 1) a).2 ∧
            (orb q₀ (m + 1) a).2 ≤ (orb q₀ (m + 1) b).2 := by
        intro a ha b hb hab
        obtain ⟨g, h1, h2, h3⟩ := ih (by omega) a ha b hb hab
        have h0 := (g m le_rfl).1
        have hb0 := h0.trans_le h1
        have hb2 := h2.trans_le h3
        simp only [orb, newT, newQ]
        refine ⟨?_, by positivity, ?_⟩
        · gcongr
        · gcongr
      have hxm : x ∈ Set.Icc x y := ⟨le_rfl, hxy⟩
      have hym : y ∈ Set.Icc x y := ⟨hxy, le_rfl⟩
      refine ⟨fun k hk => ?_, step w hw v hv hwv⟩
      rcases Nat.lt_or_ge k (m + 1) with h | h
      · exact (ih (by omega) w hw v hv hwv).1 k (by omega)
      · obtain rfl : k = m + 1 := by omega
        exact ⟨(hx _ hm).1.trans_le (step x hxm w hw hw.1).1, (step w hw y hym hw.2).1.trans (hy _ hm).2⟩
  have hxm : x ∈ Set.Icc x y := ⟨le_rfl, hxy⟩
  have hym : y ∈ Set.Icc x y := ⟨hxy, le_rfl⟩
  obtain ⟨_, h1, _, h3⟩ := ord n le_rfl x hxm y hym hxy
  refine ⟨h1, h3, ?_⟩
  have good : ∀ w ∈ Set.Icc x y, Good q₀ n w := fun w hw => (ord n le_rfl w hw y hym hw.2).1
  have der : ∀ w ∈ Set.Icc x y, ∃ d ≤ 0, HasDerivAt (fun y => (orb q₀ n y).2 ^ 3 / (orb q₀ n y).1) d w := by
    intro w hw
    obtain ⟨hq, dt, dq, d1, d2, _, _, hc⟩ := orb_deriv hq₀ n (good w hw)
    have ht := (good w hw n le_rfl).1
    refine ⟨_, ?_, (d2.pow 3).div d1 ht.ne'⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have := mul_le_mul_of_nonneg_left hc (sq_nonneg (orb q₀ n w).2)
    simp
    nlinarith
  have anti : AntitoneOn (fun y => (orb q₀ n y).2 ^ 3 / (orb q₀ n y).1) (Set.Icc x y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x y) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
    · obtain ⟨d, _, h⟩ := der w hw; exact h.continuousAt.continuousWithinAt
    · obtain ⟨d, _, h⟩ := der w (interior_subset hw); exact h.differentiableAt.differentiableWithinAt
    · obtain ⟨d, hd, h⟩ := der w (interior_subset hw); rw [h.deriv]; exact hd
  exact anti hxm hym hxy

/-- The one inequality left. `(t, q)` is the saddle of `f`, `(t', Q)` the point of the Green-function curve at twice the mass.
Every point `(x, y)` the cone allows on the curve of `f` that is sent to `t'` has new inverse coupling below `Q`. -/
def Extreme (t q t' Q : ℝ) : Prop := ∀ x y : ℝ, 0 < x → 0 < y → newT x y = t' →
  (t ≤ x → q ≤ y ∧ y ^ 3 / x ≤ q ^ 3 / t) → (x ≤ t → y ≤ q) → newQ x y < Q

/-- **All steps at once.** If the weight `f_n` has its saddle at `(t, q)`, then at the bond expectation `t'` the weight
`f_(n+1)` has inverse coupling below `Q`, that is, a coupling above the one that belongs to twice the mass. -/
theorem step_of_extreme {q₀ t' Q : ℝ} (hq₀ : 0 < q₀) (n : ℕ) {x₀ y₀ : ℝ} (hx : Good q₀ n x₀) (hy : Good q₀ n y₀)
    (hE : Extreme (orb q₀ n x₀).1 (orb q₀ n x₀).2 t' Q) (ht' : (orb q₀ (n + 1) y₀).1 = t') :
    (orb q₀ (n + 1) y₀).2 < Q := by
  refine hE _ _ (hy n le_rfl).1 (orb_deriv hq₀ n hy).1 ht' (fun h => ?_) (fun h => ?_)
  · rcases le_total x₀ y₀ with h' | h'
    · exact (orbit_mono hq₀ n h' hx hy).2
    · obtain ⟨a, b, c⟩ := orbit_mono hq₀ n h' hy hx
      have e : (orb q₀ n y₀).1 = (orb q₀ n x₀).1 := le_antisymm a h
      have := (orb_deriv hq₀ n hy).1
      have h0 := (hx n le_rfl).1
      rw [e, div_le_div_iff_of_pos_right h0] at c
      refine ⟨le_of_pow_le_pow_left₀ (by norm_num) this.le c, ?_⟩
      rw [e]; gcongr
  · rcases le_total y₀ x₀ with h' | h'
    · exact (orbit_mono hq₀ n h' hy hx).2.1
    · obtain ⟨a, _, c⟩ := orbit_mono hq₀ n h' hx hy
      have e : (orb q₀ n y₀).1 = (orb q₀ n x₀).1 := le_antisymm h a
      have h0 := (hx n le_rfl).1
      rw [e, div_le_div_iff_of_pos_right h0] at c
      exact le_of_pow_le_pow_left₀ (by norm_num) (orb_deriv hq₀ n hx).1.le c

/-- On the Green-function curve `t = a - q/4`, `a = 1 + μ/4` (every square torus and infinite volume). -/
theorem newQ_saddle (a q : ℝ) : newQ (a - q / 4) q = a * q := by unfold newQ; ring

/-- Strong coupling, `a = 1 + μ/4 ≥ 9/4`. `hI` is `I ≥ (1/4a)(1 + 1/4a²)`, `hQ` is `I(μ') ≤ 1/μ'`, `μ' = μ(4+μ) = 16a² - 16a`. -/
theorem extreme_strong {a q t' Q : ℝ} (ha : 9 / 4 ≤ a) (hq : 0 < q) (hI : q * (1 + 4 * a ^ 2) ≤ 16 * a ^ 3)
    (hQ : 16 * a ^ 2 - 16 * a ≤ Q) (ht' : t' ≤ 1) : Extreme (a - q / 4) q t' Q := by
  intro x y hx hy hT h1 h2
  have ha0 : 0 < a := by linarith
  have hq4 : q ≤ 4 * a := by
    by_contra h; push Not at h
    nlinarith [mul_lt_mul_of_pos_right h (show 0 < 1 + 4 * a ^ 2 by positivity)]
  have htq : q ^ 2 ≤ 16 * a ^ 2 * ((a - q / 4) * q) := by nlinarith
  have ht : 0 < a - q / 4 := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg (sq_nonneg a) (mul_nonneg (neg_nonneg.2 h) hq.le), pow_pos hq 2]
  have hxy : 0 < x * y := mul_pos hx hy
  have hxy4 : x * y ≤ 4 := by unfold newT at hT; nlinarith [sq_nonneg x]
  have hy2 : y ^ 2 ≤ 32 * a ^ 2 := by
    rcases le_total (a - q / 4) x with h | h
    · have := (h1 h).2
      rw [div_le_div_iff₀ hx ht] at this
      have h4 : y ^ 4 * ((a - q / 4) * q) ≤ q ^ 4 * 4 := by
        calc y ^ 4 * ((a - q / 4) * q) = (y ^ 3 * (a - q / 4)) * (y * q) := by ring
          _ ≤ (q ^ 3 * x) * (y * q) := by gcongr
          _ = q ^ 4 * (x * y) := by ring
          _ ≤ q ^ 4 * 4 := by gcongr
      have h5 : y ^ 4 * q ^ 2 ≤ (64 * a ^ 2 * q ^ 2) * q ^ 2 := by
        calc y ^ 4 * q ^ 2 ≤ y ^ 4 * (16 * a ^ 2 * ((a - q / 4) * q)) := by gcongr
          _ = 16 * a ^ 2 * (y ^ 4 * ((a - q / 4) * q)) := by ring
          _ ≤ 16 * a ^ 2 * (q ^ 4 * 4) := by gcongr
          _ = _ := by ring
      have h6 := le_of_mul_le_mul_right h5 (pow_pos hq 2)
      have h7 : (y ^ 2) ^ 2 ≤ (32 * a ^ 2) ^ 2 := by
        have : q ^ 2 ≤ (4 * a) ^ 2 := by gcongr
        nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 64 * a ^ 2 by positivity)]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h7
    · have := h2 h
      nlinarith
  unfold newQ
  nlinarith

/-- Weak coupling, `q ≤ 1/3`, `μ ≤ q²/10⁶`. `hG` is the doubling of the Green function: `I(μ) - I(μ') ≥ 0.11`, true value `log 2/(2π) = 0.1103`;
the cone costs `1/12`. -/
theorem extreme_weak {μ q Q : ℝ} (hμ : 0 ≤ μ) (hμq : μ ≤ q ^ 2 / 10 ^ 6) (hq : 0 < q) (hq3 : q ≤ 1 / 3)
    (hQ0 : 0 < Q) (hG : 11 / 100 ≤ 1 / q - 1 / Q) :
    Extreme (1 + μ / 4 - q / 4) q (1 + μ * (4 + μ) / 4 - Q / 4) Q := by
  intro x y hx hy hT h1 h2
  have hQ : q + 11 / 100 * q ^ 2 ≤ Q := by
    have e : 1 / q - 1 / Q = (Q - q) / (q * Q) := by field_simp
    rw [e, le_div_iff₀ (by positivity)] at hG
    have : q ≤ Q := by nlinarith [mul_pos hq hQ0]
    nlinarith [mul_le_mul_of_nonneg_left this hq.le]
  have hμ1 : μ ≤ q / 10 ^ 6 := by nlinarith
  set t := 1 + μ / 4 - q / 4 with ht
  have ht0 : 11 / 12 ≤ t := by rw [ht]; linarith
  rcases le_total x t with h | h
  · have hyq := h2 h
    have : newQ x y ≤ t * q + q ^ 2 / 4 := by unfold newQ; gcongr
    have e : t * q + q ^ 2 / 4 = q + μ * q / 4 := by rw [ht]; ring
    have : μ * q / 4 ≤ q ^ 2 / 10 ^ 6 := by nlinarith
    nlinarith [pow_pos hq 2]
  · obtain ⟨hqy, hc⟩ := h1 h
    rw [div_le_div_iff₀ hx (by linarith)] at hc
    -- cube root below its tangent
    have hlin : 3 * t * y ≤ q * (2 * t + x) := by
      by_contra hn; push Not at hn
      have hpos : 0 ≤ q * (2 * t + x) := by positivity
      have h3 : (q * (2 * t + x)) ^ 3 < (3 * t * y) ^ 3 := by gcongr
      have amgm : 27 * t ^ 2 * x ≤ (2 * t + x) ^ 3 := by
        nlinarith [mul_nonneg (show 0 ≤ 8 * t + x by positivity) (sq_nonneg (x - t))]
      have h4 : (3 * t * y) ^ 3 ≤ q ^ 3 * (27 * t ^ 2 * x) := by
        calc (3 * t * y) ^ 3 = 27 * t ^ 2 * (y ^ 3 * t) := by ring
          _ ≤ 27 * t ^ 2 * (q ^ 3 * x) := by gcongr
          _ = _ := by ring
      have h5 : q ^ 3 * (27 * t ^ 2 * x) ≤ q ^ 3 * (2 * t + x) ^ 3 := by gcongr
      nlinarith
    unfold newT at hT
    have hν : μ * (4 + μ) / 4 ≤ q ^ 2 / 10 ^ 5 := by nlinarith
    have htq : 1 - q / 4 ≤ t := by rw [ht]; linarith
    have hxy : (1 - q / 4) * q ≤ x * y := mul_le_mul (htq.trans h) hqy hq.le hx.le
    have hxu : x ≤ 1 - 3 * q / 16 + q ^ 2 / 39 := by
      have h5 : 0 ≤ 1 - 2 * x + x ^ 2 := by have := sq_nonneg (1 - x); linarith [this, show (1 - x) ^ 2 = 1 - 2 * x + x ^ 2 by ring]
      have h6 : (1 - q / 4) * q = q - q ^ 2 / 4 := by ring
      have := pow_pos hq 2
      linarith
    have hyu : y ≤ q * (1 + 13 / 500 * q) := by
      have h6 : x - t ≤ q / 16 + q ^ 2 / 39 := by linarith
      have h7 : 3 * t * (y - q) ≤ q * (q / 16 + q ^ 2 / 39) := by
        calc 3 * t * (y - q) ≤ q * (x - t) := by linarith
          _ ≤ _ := by gcongr
      have h8 : 11 / 4 * (y - q) ≤ 3 * t * (y - q) := by
        apply mul_le_mul_of_nonneg_right <;> linarith
      have h9 : q * (q / 16 + q ^ 2 / 39) ≤ q * (q / 16 + q / 117) := by
        have : q ^ 2 ≤ q / 3 := by have := mul_le_mul_of_nonneg_left hq3 hq.le; linarith [this, show q * q = q ^ 2 by ring]
        have h10 : q / 16 + q ^ 2 / 39 ≤ q / 16 + q / 117 := by linarith
        exact mul_le_mul_of_nonneg_left h10 hq.le
      have e1 : q * (q / 16 + q / 117) = (1 / 16 + 1 / 117) * q ^ 2 := by ring
      have e2 : q * (1 + 13 / 500 * q) = q + 13 / 500 * q ^ 2 := by ring
      have := pow_pos hq 2
      linarith
    have hfin : newQ x y ≤ (1 - 3 * q / 16 + q ^ 2 / 39) * (q * (1 + 13 / 500 * q)) + (q * (1 + 13 / 500 * q)) ^ 2 / 4 := by
      unfold newQ
      have := hx.le.trans hxu
      gcongr
    have hq2 := pow_pos hq 2
    have hq3' : q ^ 3 ≤ q ^ 2 / 3 := by
      have := mul_le_mul_of_nonneg_left hq3 hq2.le; linarith [this, show q ^ 2 * q = q ^ 3 by ring]
    have hq4' : q ^ 4 ≤ q ^ 3 / 3 := by
      have := mul_le_mul_of_nonneg_left hq3 (pow_pos hq 3).le; linarith [this, show q ^ 3 * q = q ^ 4 by ring]
    have e : (1 - 3 * q / 16 + q ^ 2 / 39) * (q * (1 + 13 / 500 * q)) + (q * (1 + 13 / 500 * q)) ^ 2 / 4
        = q + (13 / 500 - 3 / 16 + 1 / 4) * q ^ 2 + (1 / 39 - 39 / 8000 + 13 / 1000) * q ^ 3
          + (13 / 19500 + 169 / 1000000) * q ^ 4 := by ring
    rw [e] at hfin
    linarith

/-- The one-loop margin per step: the cone costs `1/12`, the doubling of the length gives `log 2/(2π)`. -/
theorem margin : (1 : ℝ) / 12 < Real.log 2 / (2 * Real.pi) := by
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [Real.pi_lt_d2, Real.log_two_gt_d9]

end YangMills.TrackLN
