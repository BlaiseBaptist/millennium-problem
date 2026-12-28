import MassGap.DecimationSU2
import MassGap.StrongAssembly
import YangMills.TrackTD.Main

/-! # The SU(2) goal from the published theorem and one inequality

Not a proof of the mass gap. `TunedStepAlong` is **open**.

A tuned decimation (Track TD) lowers a potential `Pot` of the width by a fixed amount per step. Here the
amount is chosen for each spacing `N` and period `p` so that strong coupling is reached after exactly
`k₀ + k₁ + ⌈log₂ D⌉` steps, `D = denominator N`. The passing box then has side at most
`2^(k₀+k₁+1) L₀ D`: bounded physical size by construction. No two-loop calibration and no comparison of
spacings is assumed. The schedule uses only `C.beta N p` and `C.denominator N`.

* `seedAlong_of_tunedStepAlong`, `su2_massGapStrong_of_tunedStepAlong`: the theorem.
* `passes_iff_diagonal`: only the steps with `n + m + 1 = total` are used, and those alone say
  exactly that every tuned weight passes at its box. That form is a seed under a new name.
* `zeta_along`: from the published slope alone, the power stays within `0.1/κ` of the usual value `4`.
* `calibrated_iff_drop`: the drop per step is at most `log 2` exactly when the couplings are
  calibrated. Calibration is not assumed, but the inequality is not expected without it.
* `Calibrated.shift`: slowly converging couplings do not spoil this.
* `margin_along`: with such a drop every step has the margin that Track TD found. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open Filter TrackF TrackME TrackTD
open Sanity (SU2)

namespace TunedAlong

/-! ## The schedule -/

/-- The drop of the potential per step: from the width `β` to the width `s` in `m` equal steps. -/
def drop (M β s : ℝ) (m : ℕ) : ℝ := (Pot M β β - Pot M β s) / m

/-- The value of the potential after `n` steps; the first `k₀` steps are free. -/
def level (k₀ m : ℕ) (M β s : ℝ) (n : ℕ) : ℝ := Pot M β β - ((n - k₀ : ℕ) : ℝ) * drop M β s m

open Classical in
/-- The target width after `n` steps. -/
def width (k₀ m : ℕ) (M β s : ℝ) (n : ℕ) : ℝ :=
  if h : ∃ κ, 0 < κ ∧ κ ≤ β ∧ Pot M β κ = level k₀ m M β s n then h.choose else β

section schedule
variable {k₀ m : ℕ} {M β s : ℝ}

theorem Pot_mono (hM : 0 ≤ M) (hs : 0 < s) (hsβ : s ≤ β) : Pot M β s ≤ Pot M β β := by
  rcases hsβ.eq_or_lt with h | h
  · rw [h]
  · exact (Pot_lt hM (hs.le.trans hsβ) hs h).le

theorem drop_nonneg (hM : 0 ≤ M) (hs : 0 < s) (hsβ : s ≤ β) : 0 ≤ drop M β s m :=
  div_nonneg (sub_nonneg.2 (Pot_mono hM hs hsβ)) (Nat.cast_nonneg _)

theorem width_spec (hM : 0 < M) (hs : 0 < s) (hsβ : s ≤ β) (n : ℕ) :
    0 < width k₀ m M β s n ∧ width k₀ m M β s n ≤ β ∧
      Pot M β (width k₀ m M β s n) = level k₀ m M β s n := by
  have h : ∃ κ, 0 < κ ∧ κ ≤ β ∧ Pot M β κ = level k₀ m M β s n := by
    refine exists_width hM (hs.trans_le hsβ) ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n - k₀)) (drop_nonneg (m := m) hM.le hs hsβ)
    unfold level; linarith
  unfold width
  rw [dif_pos h]
  exact h.choose_spec

/-- The first `k₀` target widths are `β`. -/
theorem width_free (hM : 0 < M) (hs : 0 < s) (hsβ : s ≤ β) {n : ℕ} (hn : n ≤ k₀) :
    width k₀ m M β s n = β := by
  have h := width_spec (k₀ := k₀) (m := m) hM hs hsβ n
  have hβ := hs.trans_le hsβ
  refine Pot_inj hM.le hβ.le h.1 hβ ?_
  rw [h.2.2, level, Nat.sub_eq_zero_of_le hn]; simp

/-- **The last target width is `s`, exactly**, whatever `β` and `m` are. -/
theorem width_end (hM : 0 < M) (hs : 0 < s) (hsβ : s ≤ β) (hm : 0 < m) :
    width k₀ m M β s (k₀ + m) = s := by
  have h := width_spec (k₀ := k₀) (m := m) hM hs hsβ (k₀ + m)
  refine Pot_inj hM.le (hs.le.trans hsβ) h.1 hs ?_
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [h.2.2, level, Nat.add_sub_cancel_left, drop, mul_div_cancel₀ _ hm']
  ring

/-- After the free steps each step lowers the potential by `drop`. -/
theorem width_step (hM : 0 < M) (hs : 0 < s) (hsβ : s ≤ β) {n : ℕ} (hn : k₀ ≤ n) :
    Pot M β (width k₀ m M β s (n + 1)) = Pot M β (width k₀ m M β s n) - drop M β s m := by
  rw [(width_spec hM hs hsβ _).2.2, (width_spec hM hs hsβ _).2.2, level, level, Nat.sub_add_comm hn]
  push_cast; ring

theorem width_anti (hM : 0 < M) (hs : 0 < s) (hsβ : s ≤ β) (n : ℕ) :
    width k₀ m M β s (n + 1) ≤ width k₀ m M β s n := by
  refine le_of_Pot_le hM.le (hs.le.trans hsβ) (width_spec hM hs hsβ n).1 ?_
  rw [(width_spec hM hs hsβ _).2.2, (width_spec hM hs hsβ _).2.2, level, level]
  have : ((n - k₀ : ℕ) : ℝ) ≤ ((n + 1 - k₀ : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have := mul_le_mul_of_nonneg_right this (drop_nonneg (m := m) hM.le hs hsβ)
  linarith

/-- One step changes the logarithm of the two-loop length by at most `drop`. -/
theorem Psi_step_le (hM : 0 < M) (hs : 0 < s) (hsβ : s ≤ β) (n : ℕ) :
    Psi (width k₀ m M β s n) - Psi (width k₀ m M β s (n + 1)) ≤ drop M β s m := by
  rcases lt_or_ge n k₀ with hn | hn
  · rw [width_free hM hs hsβ hn.le, width_free hM hs hsβ hn, sub_self]
    exact drop_nonneg hM.le hs hsβ
  · have h1 := width_step (m := m) hM hs hsβ hn
    have h2 := width_spec (k₀ := k₀) (m := m) hM hs hsβ n
    have h3 := width_spec (k₀ := k₀) (m := m) hM hs hsβ (n + 1)
    have hβ := hs.le.trans hsβ
    have ha := width_anti (k₀ := k₀) (m := m) hM hs hsβ n
    have h4 := (mul_nonneg (dens_pos hβ h2.1).le (sub_nonneg.2 ha)).trans (Slk_diff hβ h3.1 ha)
    have h5 := mul_nonneg hM.le h4
    unfold Pot at h1
    linarith

/-- **The margin.** If the drop is at most `log 2`, each step after the free ones has at least the
margin of Track TD's schedule, `log 2 · q/(1+q)` with `q = M · dens β κ / c₀`. -/
theorem margin_along (hM : 0 < M) (hs : 0 < s) (hsβ : s ≤ β) (hd : drop M β s m ≤ Real.log 2)
    {n : ℕ} (hn : k₀ ≤ n) :
    Real.log 2 * (M * dens β (width k₀ m M β s n) / (c₀ + M * dens β (width k₀ m M β s n))) ≤
      margin (width k₀ m M β s n) (width k₀ m M β s (n + 1)) := by
  have hβ := hs.le.trans hsβ
  have hp := (width_spec (k₀ := k₀) (m := m) hM hs hsβ (n + 1)).1
  have hp0 := (width_spec (k₀ := k₀) (m := m) hM hs hsβ n).1
  have ha := width_anti (k₀ := k₀) (m := m) hM hs hsβ n
  have hP := width_step (m := m) hM hs hsβ hn
  set κ := width k₀ m M β s n
  set κ' := width k₀ m M β s (n + 1)
  have hc := c₀_pos
  have hg := dens_pos hβ hp0
  have h1 := mul_le_mul_of_nonneg_left (Slk_diff hβ hp ha) hM.le
  have h2 := Psi_diff_le hp.le ha
  have e : M * (Slk β κ - Slk β κ') ≤ margin κ κ' := by
    unfold Pot at hP; unfold margin; linarith
  have h3 : Real.log 2 - margin κ κ' ≤ c₀ * (κ - κ') := by unfold margin; linarith
  have hq : 0 ≤ M * dens β κ := by positivity
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  have h4 := mul_le_mul_of_nonneg_left h3 hq
  have h5 := mul_le_mul_of_nonneg_left (h1.trans e) hc.le
  nlinarith

end schedule

/-! ## The weights -/

section orbit
variable {d : ℕ}

/-- The Wilson weight, then tuned steps with target widths `w 1, w 2, …`. -/
def orbit (G : G5A.UGroup d) (T : MaxTorus G.carrier) (w : ℕ → ℝ) (β : ℝ) : ℕ → G.carrier → ℝ
  | 0 => wilsonW G β
  | n + 1 => tune (G5B.haarG G) T (orbit G T w β n) (w (n + 1))

variable {G : G5A.UGroup d} {T : MaxTorus G.carrier} {w : ℕ → ℝ} {β : ℝ}

theorem orbit_cont_pos (n : ℕ) : Continuous (orbit G T w β n) ∧ ∀ x, 0 < orbit G T w β n x := by
  induction n with
  | zero => exact ⟨continuous_wilsonW G β, wilsonW_pos G β⟩
  | succ n ih => exact tune_cont_pos _ ih.1 ih.2 T _

/-- A weight that comes out of a step with target `endWidth L₀` passes on the box `L₀`. -/
theorem orbit_end {N L₀ : ℕ} (hN : 0 < N) (hw : w N = endWidth L₀) :
    defectW G (orbit G T w β N) L₀ ≤ 0.0385 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hV := plaq_nonneg L₀
  have he := endWidth_pos L₀
  have h1 := orbit_cont_pos (G := G) (T := T) (w := w) (β := β) n
  have h2 := orbit_cont_pos (G := G) (T := T) (w := w) (β := β) (n + 1)
  have hC : Curv T (orbit G T w β (n + 1)) (endWidth L₀) := by
    rw [← hw]
    exact tune_curv _ h1.1 h1.2 T (by rw [hw]; exact he.le)
  have hlog := abs_log_le_of_osc (G5B.haarG G) h2.1 h2.2
    (integral_rstep (G5B.haarG G) h1.1 h1.2 _) (hC.osc he.le h2.1 h2.2)
  refine (TrackSF.defectW_le h2.1 h2.2 (by positivity) hlog L₀).trans ?_
  change plaq L₀ * _ ≤ _
  have e : plaq L₀ * (endWidth L₀ * Real.pi ^ 2) = 0.0385 * (plaq L₀ / (plaq L₀ + 1)) := by
    unfold endWidth; field_simp
  rw [e]
  exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by linarith)).2 (by linarith))

/-- **The diagonal steps are a seed under a new name.** For any weights `f` whose last one passes, the
inequalities with `n + m + 1 = N` say exactly that every `f n` passes at the box `2^(N-n) L₀`. -/
theorem passes_iff_diagonal {f : ℕ → G.carrier → ℝ} {N L₀ : ℕ} {ε δ : ℝ} (hε : ε ≤ δ)
    (hN : defectW G (f N) L₀ ≤ ε) :
    (∀ n m, n + m + 1 = N → defectW G (f n) (2 * (2 ^ m * L₀)) ≤
      max (defectW G (f (n + 1)) (2 ^ m * L₀)) δ) ↔
    ∀ n m, n + m = N → defectW G (f n) (2 ^ m * L₀) ≤ δ := by
  have e (m : ℕ) : 2 * (2 ^ m * L₀) = 2 ^ (m + 1) * L₀ := by ring
  constructor
  · intro h n m hnm
    refine (WilsonFamily.telescope_eq (W := fun n L => defectW G (f n) L) (δ := δ)
      (fun n m hnm => ?_) m n hnm).trans (max_le (hN.trans hε) le_rfl)
    rw [← e]; exact h n m hnm
  · intro h n m hnm
    rw [e]
    exact (h n (m + 1) (by omega)).trans (le_max_right _ _)

end orbit

end TunedAlong

open TunedAlong

/-! ## The inequality along the couplings -/

namespace WilsonFamily

section General
variable {g : GaugeGroup}

/-- The tuned steps at spacing `N`: `⌈log₂ D⌉ + k₁`. One step halves the inverse spacing. -/
def scaleSteps (C : WilsonFamily g) (k₁ N : ℕ) : ℕ := Nat.clog 2 (C.denominator N) + k₁

variable {C : WilsonFamily g}

theorem den_le_two_pow (k₁ N : ℕ) : (C.denominator N : ℕ) ≤ 2 ^ C.scaleSteps k₁ N :=
  (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))

theorem two_pow_le_den (k₁ : ℕ) {N : ℕ} (hN : 1 < (C.denominator N : ℕ)) :
    2 ^ C.scaleSteps k₁ N ≤ 2 ^ (k₁ + 1) * (C.denominator N : ℕ) := by
  have h := (Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hN).le
  have h0 : 0 < Nat.clog 2 (C.denominator N) := Nat.clog_pos (by norm_num) hN
  have e : 2 ^ C.scaleSteps k₁ N = 2 ^ (k₁ + 1) * 2 ^ (Nat.clog 2 (C.denominator N)).pred := by
    unfold scaleSteps
    rw [← pow_add]; congr 1
    rw [Nat.pred_eq_sub_one]; omega
  rw [e]
  exact Nat.mul_le_mul_left _ h

/-- **Boxes of side `2^(k₀ + scaleSteps) L₀` have bounded physical size**, so they are a seed. -/
theorem seedAlong_of_boxes {k₀ k₁ L₀ : ℕ} (hL₀ : 0 < L₀)
    (pass : ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∀ L : ℕ+,
      (L : ℕ) = 2 ^ (k₀ + C.scaleSteps k₁ N) * L₀ → BoxTest g C.haar (C.beta N p) L) :
    C.SeedAlongCouplings := by
  refine ⟨((2 ^ k₀ * 2 ^ (k₁ + 1) * L₀ : ℕ) : ℝ), pass.mono fun p hp => (hp.and_eventually
    (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256)).mono ?_⟩
  rintro N ⟨h, h256⟩
  have h1 := den_le_two_pow (C := C) k₁ N
  have h2 := two_pow_le_den (C := C) k₁ (N := N) (by omega)
  have h3 : 2 ^ C.scaleSteps k₁ N ≤ 2 ^ (k₀ + C.scaleSteps k₁ N) * L₀ :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_right _ hL₀)
  refine ⟨⟨2 ^ (k₀ + C.scaleSteps k₁ N) * L₀, by positivity⟩, h256.trans (h1.trans h3), h _ rfl, ?_⟩
  have : 2 ^ (k₀ + C.scaleSteps k₁ N) * L₀ ≤ 2 ^ k₀ * 2 ^ (k₁ + 1) * L₀ * (C.denominator N : ℕ) := by
    rw [pow_add]
    calc _ ≤ 2 ^ k₀ * (2 ^ (k₁ + 1) * (C.denominator N : ℕ)) * L₀ := by gcongr
      _ = _ := by ring
  exact_mod_cast this

theorem log_den_le (k₁ N : ℕ) :
    Real.log (C.spacingInv N) ≤ C.scaleSteps k₁ N * Real.log 2 := by
  rw [← Real.log_pow]
  exact Real.log_le_log (C.spacingInv_pos N) (by
    unfold spacingInv; exact_mod_cast den_le_two_pow (C := C) k₁ N)

theorem le_log_den (k₁ : ℕ) {N : ℕ} (hN : 1 < (C.denominator N : ℕ)) :
    C.scaleSteps k₁ N * Real.log 2 ≤ (k₁ + 1) * Real.log 2 + Real.log (C.spacingInv N) := by
  have h : ((2 : ℝ)) ^ C.scaleSteps k₁ N ≤ 2 ^ (k₁ + 1) * C.spacingInv N := by
    unfold spacingInv; exact_mod_cast two_pow_le_den (C := C) k₁ hN
  have := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (by positivity) (C.spacingInv_pos N).ne', Real.log_pow] at this
  push_cast at this
  exact this

end General

variable (C : WilsonFamily SU2)

/-- The target widths at spacing `N` and period `p`. -/
def tunedWidth (k₀ k₁ : ℕ) (M : ℝ) (L₀ N p : ℕ) : ℕ → ℝ :=
  width k₀ (C.scaleSteps k₁ N) M (C.beta N p) (endWidth L₀)

/-- The tuned weights at spacing `N` and period `p`. -/
def tunedOrbit (k₀ k₁ : ℕ) (M : ℝ) (L₀ N p : ℕ) : ℕ → G5A.UGroup.su2.carrier → ℝ :=
  orbit G5A.UGroup.su2 torusSU2 (C.tunedWidth k₀ k₁ M L₀ N p) (C.beta N p)

/-- **OPEN.** The one inequality. At every large period and infinitely many spacings, along the tuned
weights of that spacing: doubling the box lowers the defect at least as much as one tuned step does,
unless it is already at most `δ`. -/
def TunedStepAlong (k₀ k₁ : ℕ) (M δ : ℝ) (L₀ : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∀ n m : ℕ, n + m + 1 ≤ k₀ + C.scaleSteps k₁ N →
    StepAt G5A.UGroup.su2 torusSU2 δ (C.tunedOrbit k₀ k₁ M L₀ N p n)
      (C.tunedWidth k₀ k₁ M L₀ N p (n + 1)) (2 ^ m * L₀)

variable {C}

/-- **The seed along the couplings from the one inequality.** No calibration, no comparison of
spacings; of the published clauses only `β → ∞`. -/
theorem seedAlong_of_tunedStepAlong (reg : WilsonRegularity C) {k₀ k₁ L₀ : ℕ} {M δ : ℝ} (hM : 0 < M)
    (hL₀ : 2 ≤ L₀) (hδ : δ ≤ 0.058) (h : C.TunedStepAlong k₀ k₁ M δ L₀) : C.SeedAlongCouplings := by
  haveI := C.probability
  haveI := C.invariantHaar
  refine seedAlong_of_boxes (k₀ := k₀) (k₁ := k₁) (L₀ := L₀) (by omega) (h.mono fun p hp =>
    (hp.and_eventually ((reg.tendsto_beta 1).and
      (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 2))).mono ?_)
  rintro N ⟨step, hβ, hD⟩ L hL
  have hm : 0 < C.scaleSteps k₁ N := Nat.add_pos_left (Nat.clog_pos (by norm_num) hD) _
  have he := endWidth_pos L₀
  have hend := orbit_end (G := G5A.UGroup.su2) (T := torusSU2) (β := C.beta N p)
    (w := C.tunedWidth k₀ k₁ M L₀ N p) (N := k₀ + C.scaleSteps k₁ N) (L₀ := L₀) (by omega)
    (width_end hM he ((endWidth_lt_one L₀).le.trans (hβ p)) hm)
  have hend' : defectW G5A.UGroup.su2 (C.tunedOrbit k₀ k₁ M L₀ N p (k₀ + C.scaleSteps k₁ N)) L₀ ≤
      max 0.0385 δ := hend.trans (le_max_left _ _)
  have t := (passes_iff_diagonal le_rfl hend').1
    (fun n m hnm => (step n m hnm.le).trans (max_le_max_left _ (le_max_right _ _)))
    0 (k₀ + C.scaleSteps k₁ N) (by omega)
  rw [boxTest_SU2_iff, hL]
  have e : defect G5A.UGroup.su2 (C.beta N p) (2 ^ (k₀ + C.scaleSteps k₁ N) * L₀) =
      defectW G5A.UGroup.su2 (C.tunedOrbit k₀ k₁ M L₀ N p 0)
        (2 ^ (k₀ + C.scaleSteps k₁ N) * L₀) := (defectW_wilson _ _ _).symm
  rw [e]
  exact t.trans (max_le (by norm_num) hδ)

/-- Without a seed along the couplings the inequality fails, for every choice of the constants. -/
theorem not_tunedStepAlong_of_noSeed (reg : WilsonRegularity C) (no : ¬ C.SeedAlongCouplings)
    {k₀ k₁ L₀ : ℕ} {M δ : ℝ} (hM : 0 < M) (hL₀ : 2 ≤ L₀) (hδ : δ ≤ 0.058) :
    ¬ C.TunedStepAlong k₀ k₁ M δ L₀ := fun h => no (seedAlong_of_tunedStepAlong reg hM hL₀ hδ h)

/-! ## What the published clauses say about the schedule -/

theorem scaleRate_eq : scaleRate = c₀ := rfl

/-- The whole fall of the potential is `Psi β` up to a constant. -/
theorem fall_bounds {M β s : ℝ} (hM : 0 < M) (hs : 0 < s) (hβ : 1 ≤ β) :
    Pot M β β - Pot M β s ≤ Psi β + (3 * M - Psi s - M * Real.log (s / (1 + s))) ∧
      (s ≤ β → Psi β ≤ Pot M β β - Pot M β s + (Psi s + 4 * M)) := by
  have h0 : 0 < β := by linarith
  have a1 := (Slk_le_two h0 le_rfl).trans (add_le_add_left (log_ratio_nonpos h0) 2)
  have a2 := le_Slk h0.le hs
  have a3 := mul_le_mul_of_nonneg_left (sub_le_sub a1 a2) hM.le
  refine ⟨by unfold Pot; linarith, fun hsβ => ?_⟩
  have b1 := (Slk_le_two hs hsβ).trans (add_le_add_left (log_ratio_nonpos hs) 2)
  have b2 := le_Slk h0.le h0
  have b3 : -1 ≤ Real.log (β / (1 + β)) := by
    have h1 : (1 / 2 : ℝ) ≤ β / (1 + β) := by rw [le_div_iff₀ (by linarith)]; linarith
    have h2 := Real.log_le_log (by norm_num) h1
    rw [one_div, Real.log_inv] at h2
    linarith [Real.log_two_lt_d9]
  have b4 := mul_le_mul_of_nonneg_left (show Slk β s - Slk β β ≤ 4 by linarith) hM.le
  unfold Pot; linarith

/-- **The published slope makes one step one halving of the spacing**: for every `ε > 0` the drop per
step is eventually at most `(1 + ε) log 2`, uniformly in the period. This allows every drift. -/
theorem drop_le (h : Upstream.Realizes C) {M s ε : ℝ} (hM : 0 < M) (hs : 0 < s) (hε : 0 < ε)
    (k₁ : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ p,
      drop M (C.beta N p) s (C.scaleSteps k₁ N) ≤ (1 + ε) * Real.log 2 := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K := 3 * M - Psi s - M * Real.log (s / (1 + s)) with hK
  have hlog := Real.tendsto_log_atTop.comp C.tendsto_den
  filter_upwards [exp_beta_le h scaleRate_pos (show scaleRate < (1 + ε / 2) * scaleRate by
      nlinarith [scaleRate_pos]), h.construction.1.tendsto_beta 1,
    hlog.eventually_ge_atTop (2 * K / ε), hlog.eventually_gt_atTop 0,
    C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 2] with N h1 h2 h3 h4 hD p
  simp only [Function.comp] at h3 h4
  have hm : 0 < C.scaleSteps k₁ N := Nat.add_pos_left (Nat.clog_pos (by norm_num) hD) _
  have hm' : (0 : ℝ) < C.scaleSteps k₁ N := by exact_mod_cast hm
  have h5 := Real.log_le_log (Real.exp_pos _) (h1 p)
  rw [Real.log_exp, Real.log_rpow (C.spacingInv_pos N), scaleRate_eq] at h5
  have h6 := (fall_bounds hM hs (h2 p)).1
  have h7 := Psi_diff_le le_rfl (show 0 ≤ C.beta N p by linarith [h2 p])
  have e0 : Psi 0 = 0 := by simp [Psi]
  rw [div_le_iff₀ hε] at h3
  have h8 := log_den_le (C := C) k₁ N
  rw [drop, div_le_iff₀ hm']
  rw [e0] at h7
  have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 1 + ε by linarith)
  nlinarith

theorem tunedOrbit_class (k₀ k₁ : ℕ) (M : ℝ) (L₀ N p n : ℕ) :
    IsClass (C.tunedOrbit k₀ k₁ M L₀ N p n) := by
  induction n with
  | zero => exact isClass_wilson _
  | succ n ih => exact isClass_rstep ih _

/-- **The schedule is reachable.** For a published family, at all fine spacings and every period, as long
as the width `κ` is at least `50`, the tuned step uses a power at least `4 - 0.1/κ`. -/
theorem zeta_along (h : Upstream.Realizes C) {M : ℝ} (hM : 0 < M) (k₀ k₁ L₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p n, 50 ≤ C.tunedWidth k₀ k₁ M L₀ N p n →
      4 - 0.1 / C.tunedWidth k₀ k₁ M L₀ N p n ≤ zeta TrackF.hS torusSU2
        (C.tunedOrbit k₀ k₁ M L₀ N p n) (C.tunedWidth k₀ k₁ M L₀ N p (n + 1)) := by
  have he := endWidth_pos L₀
  filter_upwards [drop_le h hM he (show (0 : ℝ) < 0.003 by norm_num) k₁,
    h.construction.1.tendsto_beta 1] with N hd hβ p n hκ
  have hsβ := (endWidth_lt_one L₀).le.trans (hβ p)
  have hβ0 : 0 ≤ C.beta N p := by linarith [hβ p]
  have hc := orbit_cont_pos (G := G5A.UGroup.su2) (T := torusSU2)
    (w := C.tunedWidth k₀ k₁ M L₀ N p) (β := C.beta N p) n
  have hC : Curv torusSU2 (C.tunedOrbit k₀ k₁ M L₀ N p n) (C.tunedWidth k₀ k₁ M L₀ N p n) := by
    cases n with
    | zero =>
      have : C.tunedWidth k₀ k₁ M L₀ N p 0 = C.beta N p := width_free hM he hsβ (Nat.zero_le _)
      rw [this]; exact curv_wilson_su2 hβ0
    | succ n =>
      have h' := orbit_cont_pos (G := G5A.UGroup.su2) (T := torusSU2)
        (w := C.tunedWidth k₀ k₁ M L₀ N p) (β := C.beta N p) n
      exact tune_curv _ h'.1 h'.2 _ (width_spec hM he hsβ _).1.le
  have ha : C.tunedWidth k₀ k₁ M L₀ N p (n + 1) ≤ C.tunedWidth k₀ k₁ M L₀ N p n :=
    width_anti hM he hsβ n
  have hp : 0 < C.tunedWidth k₀ k₁ M L₀ N p (n + 1) := (width_spec hM he hsβ _).1
  have hPsi : Psi (C.tunedWidth k₀ k₁ M L₀ N p n) - Psi (C.tunedWidth k₀ k₁ M L₀ N p (n + 1)) ≤ _ :=
    (Psi_step_le hM he hsβ n).trans (hd p)
  have hcl := tunedOrbit_class (C := C) k₀ k₁ M L₀ N p n
  set κ := C.tunedWidth k₀ k₁ M L₀ N p n
  set κ' := C.tunedWidth k₀ k₁ M L₀ N p (n + 1)
  have hl := Real.log_two_lt_d9
  have h1 : κ - κ' ≤ 0.32 := by linarith [le_Psi_diff' hp.le ha]
  have h2 : κ - κ' ≤ 0.2595 := by
    have h3 := le_Psi_diff hp.le ha
    have h4 : 51 / 121 / (1 + κ') ≤ (0.0085 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; norm_num; linarith
    have h5 := mul_le_mul_of_nonneg_right
      (show (2.681 : ℝ) ≤ c₀ - 51 / 121 / (1 + κ') by linarith [c₀_gt]) (sub_nonneg.2 ha)
    linarith
  refine le_trans ?_ (zeta_ge hc.1 hc.2 hcl hC (by linarith) ha (by linarith))
  have hk : 0 < κ := by linarith
  have h6 : 7 / (3 * κ ^ 2) ≤ 0.047 / κ := by
    rw [div_le_div_iff₀ (by positivity) hk]; nlinarith
  have h7 : (4 * (κ - κ') - 1) / κ ≤ 0.038 / κ := by gcongr; linarith
  have h8 : 0.1 / κ = 0.038 / κ + 0.047 / κ + 0.015 / κ := by ring
  have h9 : 0 < 0.015 / κ := by positivity
  linarith

/-- `Psi` is the logarithm of the two-loop length up to a constant (Track TD, `Budget.lean`). -/
theorem Psi_twoLoop {β : ℝ} (hβ : 1 ≤ β) : 0 < twoLoopLength β ∧
    Real.log (twoLoopLength β) ≤ Psi β ∧
    Psi β ≤ Real.log (twoLoopLength β) + 51 / 121 * Real.log (2 * c₀) := by
  have h0 : 0 < β := by linarith
  have hc := c₀_gt
  have e : 6 * Real.pi ^ 2 * β / 11 = 2 * c₀ * β := by unfold c₀; ring
  have e2 : 3 * Real.pi ^ 2 * β / 11 = c₀ * β := by unfold c₀; ring
  have l : Real.log (twoLoopLength β) =
      -(51 / 121) * (Real.log (2 * c₀) + Real.log β) + c₀ * β := by
    unfold twoLoopLength
    rw [e, e2, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_rpow (by positivity), Real.log_mul (by positivity) h0.ne']
  have h1 := Real.log_le_log h0 (show β ≤ 1 + β by linarith)
  have h2 := Real.log_le_log (show 0 < 1 + β by linarith) (show 1 + β ≤ 2 * c₀ * β by nlinarith)
  rw [Real.log_mul (by positivity) h0.ne'] at h2
  refine ⟨?_, ?_, ?_⟩
  · unfold twoLoopLength; rw [e]; positivity
  · rw [l]; unfold Psi; linarith
  · rw [l]; unfold Psi; linarith

/-- **Where calibration went.** The couplings are calibrated by the two-loop length if and only if,
for some number `k₁` of extra steps, the drop per step is at most `log 2`: the box then doubles at least as
fast as the two-loop length halves. The theorems above do not assume this. -/
theorem calibrated_iff_drop (reg : WilsonRegularity C) {M s : ℝ} (hM : 0 < M) (hs : 0 < s)
    (hs1 : s ≤ 1) : C.Calibrated twoLoopLength ↔ ∃ k₁ : ℕ, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      drop M (C.beta N p) s (C.scaleSteps k₁ N) ≤ Real.log 2 := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pos (k₁ N : ℕ) (hD : 2 ≤ (C.denominator N : ℕ)) : (0 : ℝ) < C.scaleSteps k₁ N := by
    exact_mod_cast Nat.add_pos_left (Nat.clog_pos (by norm_num) hD) _
  have ev := (reg.tendsto_beta 1).and (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 2)
  constructor
  · rintro ⟨A, hA, cal⟩
    set K := Real.log A + 51 / 121 * Real.log (2 * c₀) +
      (3 * M - Psi s - M * Real.log (s / (1 + s))) with hK
    obtain ⟨k₁, hk⟩ := exists_nat_ge (K / Real.log 2)
    rw [div_le_iff₀ l2] at hk
    refine ⟨k₁, cal.mono fun p hp => (hp.and_eventually ev).mono ?_⟩
    rintro N ⟨h1, h2, hD⟩
    obtain ⟨b1, -, b3⟩ := Psi_twoLoop (h2 p)
    have h3 := Real.log_le_log b1 h1
    rw [Real.log_mul hA.ne' (by exact_mod_cast (C.denominator N).ne_zero)] at h3
    have h4 := (fall_bounds hM hs (h2 p)).1
    have h5 : Real.log ((C.denominator N : ℕ) : ℝ) + k₁ * Real.log 2 ≤
        C.scaleSteps k₁ N * Real.log 2 := by
      have := log_den_le (C := C) 0 N
      unfold spacingInv at this
      simp only [scaleSteps, add_zero] at this ⊢
      push_cast; linarith
    rw [drop, div_le_iff₀ (pos k₁ N hD)]
    linarith
  · rintro ⟨k₁, h⟩
    refine ⟨Real.exp ((k₁ + 1) * Real.log 2 + (Psi s + 4 * M)), Real.exp_pos _,
      h.mono fun p hp => (hp.and_eventually ev).mono ?_⟩
    rintro N ⟨h1, h2, hD⟩
    obtain ⟨b1, b2, -⟩ := Psi_twoLoop (h2 p)
    rw [drop, div_le_iff₀ (pos k₁ N hD)] at h1
    have h3 := (fall_bounds hM hs (h2 p)).2 (hs1.trans (h2 p))
    have h4 := le_log_den (C := C) k₁ (N := N) (by omega)
    have hd : (0 : ℝ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
    rw [← Real.log_le_log_iff b1 (by positivity), Real.log_mul (Real.exp_pos _).ne' hd.ne',
      Real.log_exp]
    unfold spacingInv at h4
    linarith

/-- **Slow couplings do no harm.** If the bare couplings are raised by at most a constant, or lowered
by any amount, calibration survives. So a correction such as `c / log D`, which refutes a comparison with a
power rate (`Referee.md`, A1), only changes `k₁`. -/
theorem Calibrated.shift {b : ℕ → ℕ → ℝ} {c : ℝ} (cal : C.Calibrated twoLoopLength)
    (reg : WilsonRegularity C) (hb : ∀ᶠ N : ℕ in atTop, ∀ p, 1 ≤ b N p)
    (h : ∀ᶠ N : ℕ in atTop, ∀ p, b N p ≤ C.beta N p + c) :
    WilsonFamily.Calibrated { C with beta := b } twoLoopLength := by
  obtain ⟨A, hA, cal⟩ := cal
  have hc := c₀_pos
  refine ⟨A * Real.exp (51 / 121 * Real.log (2 * c₀) + c₀ * |c|), by positivity,
    cal.mono fun p hp => (hp.and_eventually ((reg.tendsto_beta 1).and (hb.and h))).mono ?_⟩
  rintro N ⟨h1, h2, h3, h4⟩
  obtain ⟨b1, b2, -⟩ := Psi_twoLoop (h3 p)
  obtain ⟨a1, -, a3⟩ := Psi_twoLoop (h2 p)
  have h5 : Psi (b N p) ≤ Psi (C.beta N p) + c₀ * |c| := by
    have hp1 := h2 p
    have hp3 := h3 p
    have h6 : b N p ≤ C.beta N p + |c| := (h4 p).trans (by gcongr; exact le_abs_self c)
    have h7 := abs_nonneg c
    rcases le_total (b N p) (C.beta N p) with h8 | h8
    · have := le_Psi_diff' (by linarith) h8
      have := mul_nonneg hc.le h7
      linarith
    · have := Psi_diff_le (by linarith) h8
      have := mul_le_mul_of_nonneg_left (show b N p - C.beta N p ≤ |c| by linarith) hc.le
      linarith
  have hd : (0 : ℝ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
  have h9 := Real.log_le_log a1 h1
  rw [Real.log_mul hA.ne' hd.ne'] at h9
  show twoLoopLength (b N p) ≤ _ * ((C.denominator N : ℕ) : ℝ)
  rw [← Real.log_le_log_iff b1 (by positivity), Real.log_mul (by positivity) hd.ne',
    Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

end WilsonFamily

/-! ## The goal -/

open WilsonFamily

/-- **The strong SU(2) goal from the published theorem and one open inequality.** `published` is the
published existence theorem, not verified by us. `step` is **open**. Its constants may depend on the
family. Nothing is assumed about calibration or about different spacings. -/
theorem su2_massGapStrong_of_tunedStepAlong (published : UpstreamFullExistence)
    (step : ∀ (B : Strong.Maxwell.Reference SU2) (C : WilsonFamily SU2), Strong.Realizes B C →
      ∃ (k₀ k₁ L₀ : ℕ) (M δ : ℝ), 0 < M ∧ 2 ≤ L₀ ∧ δ ≤ 0.058 ∧ C.TunedStepAlong k₀ k₁ M δ L₀) :
    YangMillsMassGapStrongFor SU2 :=
  su2_massGapStrong published fun B C hC => by
    obtain ⟨k₀, k₁, L₀, M, δ, hM, hL₀, hδ, h⟩ := step B C hC
    exact seedAlong_of_tunedStepAlong hC.upstream.construction.1 hM hL₀ hδ h

/-- **One family is enough.** `step` is **open**. -/
theorem su2_massGapStrong_of_family {B : Strong.Maxwell.Reference SU2} {C : WilsonFamily SU2}
    (published : Strong.Realizes B C) {k₀ k₁ L₀ : ℕ} {M δ : ℝ} (hM : 0 < M) (hL₀ : 2 ≤ L₀)
    (hδ : δ ≤ 0.058) (step : C.TunedStepAlong k₀ k₁ M δ L₀) : YangMillsMassGapStrongFor SU2 :=
  ⟨B, C, published.withMassGap (published.localDecay_of_seed
    (seedAlong_of_tunedStepAlong published.upstream.construction.1 hM hL₀ hδ step))⟩

end YangMills

#print axioms YangMills.TunedAlong.margin_along
#print axioms YangMills.TunedAlong.passes_iff_diagonal
#print axioms YangMills.WilsonFamily.seedAlong_of_tunedStepAlong
#print axioms YangMills.WilsonFamily.zeta_along
#print axioms YangMills.WilsonFamily.calibrated_iff_drop
#print axioms YangMills.WilsonFamily.Calibrated.shift
#print axioms YangMills.su2_massGapStrong_of_tunedStepAlong
#print axioms YangMills.su2_massGapStrong_of_family
