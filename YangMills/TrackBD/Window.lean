import YangMills.TrackZ.ScaleSum

/-!
# Track BD, part 5: a bound on the derivative inside one window of the defect is enough for T2

`WindowBoundOn G B Γ`: for `β ∈ [0, B]` and all large `L`, **if** `0.037 ≤ defect(β, L) ≤ 0.058`
**then** `∂_β defect(β, L) ≤ Γ(L)`. Nothing is asked where the defect is large or small.

* `IsCritical.summable_window`: at a critical coupling any such `Γ` has `Σ_n 1/Γ(400ⁿ L) < ∞` for
  some `L`. So the growth that must be exceeded at a transition is the Osgood one: `Γ(L) = C log L`
  excludes a critical coupling, and so does any `Γ` with a divergent sum.
* `allCouplings_of_window`, `allCouplings_of_logWindow`: the conditional theorems.

The proof uses purity at every step: a seed at `(β, L)` gives `defect(β, 400 L) < 0.037`, and the
defect at scale `400 L` then needs a coupling step of at least `0.02/Γ(400 L)` to reach `0.058`.
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap Set Filter Topology
open YangMills.TrackB

namespace YangMills.TrackBD

variable {d : ℕ} (G : G5A.UGroup d)

/-- **The hypothesis.** A one-sided bound `Γ(L)` on the `β`-derivative of the defect, asked only at
the couplings and scales where the defect lies in `[0.037, 0.058]`. -/
def WindowBoundOn (B : ℝ) (Γ : ℕ → ℝ) : Prop :=
  ∃ L₁ : ℕ, ∀ β, 0 ≤ β → β ≤ B → ∀ L, L₁ ≤ L → 0.037 ≤ defect G β L → defect G β L ≤ 0.058 →
    deriv (fun b => defect G b L) β ≤ Γ L

variable {G}

/-- One step: a defect below `0.037` stays below `0.058` for a coupling step `0.02/γ`. -/
theorem window_step {β γ τ : ℝ} {S : ℕ} (hγ : 0 < γ) (hτ : γ * τ ≤ 0.02)
    (h0 : defect G β S ≤ 0.037)
    (hw : ∀ x, β ≤ x → x < β + τ → 0.037 ≤ defect G x S → defect G x S ≤ 0.058 →
      deriv (fun b => defect G b S) x ≤ γ) :
    ∀ x ∈ Icc β (β + τ), defect G x S ≤ 0.058 := by
  have key := image_le_of_deriv_right_lt_deriv_boundary (f := fun b => defect G b S)
    (f' := fun b => deriv (fun b => defect G b S) b) (a := β) (b := β + τ)
    (B := fun x => 0.037 + 1.05 * γ * (x - β)) (B' := fun _ => 1.05 * γ)
    (continuous_defect G S).continuousOn
    (fun x _ => (analyticAt_defect G S x).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (by simpa using h0)
    (fun x => by
      have := (((hasDerivAt_id x).sub_const β).const_mul (1.05 * γ)).const_add (0.037 : ℝ)
      simpa using this)
    (fun x hx he => by
      have h1 : 0 ≤ γ * (x - β) := mul_nonneg hγ.le (by linarith [hx.1])
      have h2 : γ * (x - β) ≤ γ * τ := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hγ.le
      have := hw x hx.1 hx.2 (by rw [he]; linarith) (by rw [he]; linarith)
      linarith)
  intro x hx
  have h1 : γ * (x - β) ≤ γ * τ := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hγ.le
  have := key hx
  linarith

/-- **What a critical coupling forces inside the window.** If `Γ > 0` bounds the derivative there,
then `Σ_n 1/Γ(400ⁿ⁺¹ L)` converges for some `L ≥ 256`. -/
theorem IsCritical.summable_window {βc : ℝ} (h : IsCritical G βc) {Γ : ℕ → ℝ} (hΓ : ∀ L, 0 < Γ L)
    (hw : WindowBoundOn G βc Γ) : ∃ L : ℕ, 256 ≤ L ∧ Summable fun n : ℕ => 1 / Γ (400 ^ (n + 1) * L) := by
  obtain ⟨L₁, hw⟩ := hw
  have hpos : 0 < βc := by linarith [h.ge]
  obtain ⟨L₀, hL₀⟩ := h.2.1 0 le_rfl hpos
  obtain ⟨M, hM, hMs⟩ := TrackZ.exists_scale_small G le_rfl hL₀ (ε := 0.058) (by norm_num)
  set L := max M L₁ with hLdef
  have hL256 : 256 ≤ L := (hL₀.1.trans hM).trans (le_max_left _ _)
  refine ⟨L, hL256, ?_⟩
  set τ : ℕ → ℝ := fun n => 0.02 / Γ (400 ^ (n + 1) * L) with hτ
  have hτ0 : ∀ n, 0 < τ n := fun n => div_pos (by norm_num) (hΓ _)
  have key : ∀ n, ∑ j ∈ Finset.range n, τ j < βc ∧
      SeedAt G (∑ j ∈ Finset.range n, τ j) (400 ^ n * L) := by
    intro n
    induction n with
    | zero => simpa using ⟨hpos, hL256, hMs L (le_max_left _ _)⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      set b := ∑ j ∈ Finset.range n, τ j with hb
      have hb0 : 0 ≤ b := Finset.sum_nonneg fun j _ => (hτ0 j).le
      have hS : 400 ^ (n + 1) * L = 400 * (400 ^ n * L) := by ring
      have hSL : L ≤ 400 ^ (n + 1) * L := Nat.le_mul_of_pos_left _ (by positivity)
      have hstep : ∀ x ∈ Icc b (b + τ n), x ≤ βc → defect G x (400 ^ (n + 1) * L) ≤ 0.058 := by
        intro x hx hxc
        refine window_step (τ := x - b) (hΓ (400 ^ (n + 1) * L)) ?_ ?_ ?_ x ⟨hx.1, by linarith⟩
        · calc _ ≤ Γ (400 ^ (n + 1) * L) * τ n :=
                mul_le_mul_of_nonneg_left (by linarith [hx.2]) (hΓ _).le
            _ = 0.02 := by rw [hτ]; exact mul_div_cancel₀ _ (hΓ _).ne'
        · rw [hS]; exact (defect_upgrade G hb0 h2).le
        · exact fun y hy hy2 => hw y (hb0.trans hy) (by linarith) _
            ((le_max_right _ _).trans hSL)
      rw [Finset.sum_range_succ, ← hb]
      have hlt : b + τ n < βc := by
        by_contra hge
        exact h.not_seeded ⟨_, hL256.trans hSL, hstep βc ⟨h1.le, not_lt.1 hge⟩ le_rfl⟩
      exact ⟨hlt, hL256.trans hSL, hstep _ ⟨by linarith [hτ0 n], le_rfl⟩ hlt.le⟩
  have hs : Summable τ := summable_of_sum_range_le (fun n => (hτ0 n).le) fun n => (key n).1.le
  refine (hs.mul_left 50).congr fun n => ?_
  rw [hτ]; ring

variable (G)

/-- **Conditional theorem.** A window bound with divergent `Σ_n 1/Γ(400ⁿ L)` on every `[0, B]` gives
the seed at every coupling. -/
theorem allCouplings_of_window
    (h : ∀ B : ℝ, ∃ Γ : ℕ → ℝ, (∀ L, 0 < Γ L) ∧
      (∀ L, 256 ≤ L → ¬ Summable fun n : ℕ => 1 / Γ (400 ^ (n + 1) * L)) ∧ WindowBoundOn G B Γ) :
    AllCouplings G := by
  by_contra hn
  obtain ⟨βc, hc⟩ := (not_allCouplings_iff G).1 hn
  obtain ⟨Γ, h1, h2, h3⟩ := h βc
  obtain ⟨L, hL, hs⟩ := IsCritical.summable_window hc h1 h3
  exact h2 L hL hs

/-- **The logarithmic window bound**: on each `[0, B]`, inside the window,
`∂_β defect(β, L) ≤ C (1 + log L)`. -/
def LogWindowBound : Prop := ∀ B : ℝ, ∃ C : ℝ, WindowBoundOn G B fun L => C * (1 + Real.log L)

theorem not_summable_log {C : ℝ} (hC : 0 < C) {L : ℕ} (hL : 0 < L) :
    ¬ Summable fun n : ℕ => 1 / (C * (1 + Real.log ((400 ^ (n + 1) * L : ℕ) : ℝ))) := by
  intro hs
  set a := Real.log 400 with ha
  have ha0 : 0 < a := Real.log_pos (by norm_num)
  have hl0 : 0 ≤ Real.log L := Real.log_natCast_nonneg L
  set K := C * (1 + Real.log L + a) with hK
  have hK0 : 0 < K := by positivity
  have h1 : Summable fun n : ℕ => 1 / K * (1 / ((n + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
    have e : Real.log ((400 ^ (n + 1) * L : ℕ) : ℝ) = (n + 1) * a + Real.log L := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    rw [e, ← one_div_mul_one_div_rev, one_div_mul_one_div_rev, one_div_mul_one_div_rev]
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : 1 + ((n + 1) * a + Real.log L) ≤ (1 + Real.log L + a) * (n + 1) := by nlinarith
    calc _ ≤ C * ((1 + Real.log L + a) * (n + 1)) := mul_le_mul_of_nonneg_left this hC.le
      _ = _ := by ring
  have h2 := (summable_mul_left_iff (one_div_pos.2 hK0).ne').1 h1
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h2)

/-- **`LogWindowBound` gives the seed at every coupling.** -/
theorem allCouplings_of_logWindow (h : LogWindowBound G) : AllCouplings G := by
  refine allCouplings_of_window G fun B => ?_
  obtain ⟨C, L₁, hC⟩ := h B
  have hC1 : 0 < max C 1 := lt_max_of_lt_right one_pos
  have hl : ∀ L : ℕ, 0 < 1 + Real.log (L : ℝ) := fun L => by
    linarith [Real.log_natCast_nonneg L]
  refine ⟨fun L => max C 1 * (1 + Real.log L), fun L => mul_pos hC1 (hl L),
    fun L hL => not_summable_log hC1 (by omega), L₁, fun β h0 h1 L hL h2 h3 => ?_⟩
  exact (hC β h0 h1 L hL h2 h3).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hl L).le)

/-- **T2 from the logarithmic window bound for SU(2).** The hypothesis is not proved. -/
theorem su2AllCouplings_of_logWindow (h : LogWindowBound G5A.UGroup.su2) : SU2AllCouplings :=
  allCouplings_of_logWindow _ h

end YangMills.TrackBD

#print axioms YangMills.TrackBD.IsCritical.summable_window
#print axioms YangMills.TrackBD.su2AllCouplings_of_logWindow
