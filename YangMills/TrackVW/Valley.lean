import YangMills.TrackVW.Fluct
import YangMills.TrackVL.Valley
import YangMills.TrackWC.Bounds

/-!
# Track VW, part 6: the valley of flat connections, from both sides

`Out N β s`: the part of the partition function with all constant modes in the upper half sphere and some of them outside the ball `Bn s`.
`out_up`, `out_lo`: it is the one-loop integral `kap / β³ · ∫ rho (2θ)^(-2)` over the torus, times the Gaussian factor `Gf`, with
explicit errors. No asymptotic expansion is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset MeasureTheory Quaternion YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackE YangMills.TrackWC YangMills.TrackD YangMills.TrackVL
open scoped ENNReal

namespace YangMills.TrackVW

/-! ## Distance from the centre -/

/-- Squared length of the imaginary part. -/
def Ss (u : S2) : ℝ := nsq (c4 u).2
theorem Ss_nonneg (u : S2) : 0 ≤ Ss u := nsq_nonneg _
theorem measurable_Ss : Measurable Ss := (continuous_nsq.comp (continuous_snd.comp continuous_c4)).measurable
theorem Ss_eq (u : S2) : Ss u = 1 - (c4 u).1 ^ 2 := by have := c4_norm u; unfold Ss; linarith
theorem Ss_conj (g u : S2) : Ss (g * u * g⁻¹) = Ss u := by rw [Ss_eq, Ss_eq, c4_conj_fst]

/-- The threshold that corresponds to the ball `Bn s`. -/
def s0 (s : ℝ) : ℝ := s ^ 2 / (1 + s ^ 2)
theorem s0_pos {s : ℝ} (hs : 0 < s) : 0 < s0 s := by unfold s0; positivity
theorem s0_le (s : ℝ) : s0 s ≤ 1 := by unfold s0; rw [div_le_one (by positivity)]; linarith

theorem mem_Bn_iff {u : S2} (hu : u ∈ Up) (s : ℝ) : u ∈ Bn s ↔ Ss u < s0 s := by
  show (u ∈ Up ∧ Ss u < s ^ 2 * (c4 u).1 ^ 2) ↔ _
  rw [and_iff_right hu, s0, lt_div_iff₀ (by positivity)]
  have := Ss_eq u
  constructor <;> intro h <;> nlinarith

theorem fst_cT (q : V3) (h0 : q 0 = 0) (θ : ℝ) : (c4 (ug q * Tq θ)).1 = (√(1 + nsq q))⁻¹ * Real.cos θ := by
  show (qt (ug q * Tq θ)).re = _
  rw [qt_mul, qt_ug, qt_Tq]; simp [h0]

theorem Zc_zero (i : Fin 4) (z : Fin 3 → ℂ) (μ : Fin 4) : Zc i z μ 0 = 0 := by
  rcases Fin.eq_self_or_eq_succAbove i μ with rfl | ⟨j, rfl⟩
  · rw [Zc_same]; rfl
  · rw [Zc_succ]; rfl

variable {i : Fin 4} {θ : Fin 4 → ℝ} {z : Fin 3 → ℂ}

theorem Ss_Hc (μ : Fin 4) : Ss (Hc i θ z μ) = 1 - (1 + nsq (Zc i z μ))⁻¹ * Real.cos (θ μ) ^ 2 := by
  rw [Ss_eq, Hc, fst_cT _ (Zc_zero i z μ), mul_pow, inv_pow, Real.sq_sqrt (by linarith [nsq_nonneg (Zc i z μ)])]

theorem Ss_lo (μ : Fin 4) : Real.sin (θ μ) ^ 2 ≤ Ss (Hc i θ z μ) := by
  rw [Ss_Hc]
  have h := nsq_nonneg (Zc i z μ)
  have h1 : (1 + nsq (Zc i z μ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  nlinarith [Real.sin_sq_add_cos_sq (θ μ), mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.cos (θ μ)))]

theorem Ss_same : Ss (Hc i θ z i) = Real.sin (θ i) ^ 2 := by
  rw [Ss_Hc, Zc_same, nsq_eq_zero.2 rfl]
  have := Real.sin_sq_add_cos_sq (θ i)
  norm_num; linarith

theorem Ss_hi {δ : ℝ} (hz : z ∈ Az δ) (μ : Fin 4) : Ss (Hc i θ z μ) ≤ Real.sin (θ μ) ^ 2 + δ ^ 2 := by
  have h2 : nsq (Zc i z μ) ≤ δ ^ 2 := by
    rcases Fin.eq_self_or_eq_succAbove i μ with rfl | ⟨j, rfl⟩
    · rw [Zc_same, nsq_eq_zero.2 rfl]; positivity
    · rw [Zc_succ, nsq_mk3, zero_pow two_ne_zero, zero_add]; exact pow_le_pow_left₀ (norm_nonneg _) (hz j).le 2
  rw [Ss_Hc]
  have h := nsq_nonneg (Zc i z μ)
  have h1 : 1 - nsq (Zc i z μ) ≤ (1 + nsq (Zc i z μ))⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith
  have hc : Real.cos (θ μ) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  nlinarith [Real.sin_sq_add_cos_sq (θ μ), mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.cos (θ μ))),
    mul_le_mul_of_nonneg_left hc h]

/-- The box of the angles. -/
def Ub : Set (Fin 4 → ℝ) := Set.univ.pi fun _ => Ia
theorem measurableSet_Ub : MeasurableSet Ub := MeasurableSet.univ_pi fun _ => measurableSet_Ia

theorem Hc_mem_Up (hθ : θ ∈ Ub) (μ : Fin 4) : Hc i θ z μ ∈ Up := by
  show 0 < (c4 (ug (Zc i z μ) * Tq (θ μ))).1
  rw [fst_cT _ (Zc_zero i z μ)]
  exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by linarith [nsq_nonneg (Zc i z μ)]))) (cos_Ia (hθ μ trivial))

/-- The angles outside the core. -/
def RR (s : ℝ) : Set (Fin 4 → ℝ) := {θ | ∃ μ, s0 s ≤ Real.sin (θ μ) ^ 2}
theorem measurableSet_RR (s : ℝ) : MeasurableSet (RR s) := by
  have : RR s = ⋃ μ, {θ : Fin 4 → ℝ | s0 s ≤ Real.sin (θ μ) ^ 2} := by ext; simp [RR]
  rw [this]
  exact MeasurableSet.iUnion fun μ => (isClosed_le continuous_const (by fun_prop)).measurableSet

variable (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]

/-- The one-loop weight of the valley. -/
def Rw (θ : Fin 4 → ℝ) : ℝ≥0∞ := ENNReal.ofReal ((rho N (fun μ => 2 * θ μ) ^ 2)⁻¹)
/-- The one-loop integral over the valley. -/
def Vv (s : ℝ) : ℝ≥0∞ := ∫⁻ θ in Ub ∩ RR s, Rw N θ
/-- The constant of the valley. It depends on the shape of the box only. -/
def kap : ℝ := (2 * Real.pi) ^ 4 * (N 0 : ℝ) ^ 4 / (4 * nV N)
/-- The part of the partition function outside the core. -/
def Out (β s : ℝ) : ℝ≥0∞ := ∫⁻ h in (Set.univ.pi fun _ => Up) \ Set.univ.pi fun _ => Bn s, G0 N β h ∂(Measure.pi fun _ => sig)

theorem measurable_Rw : Measurable (Rw N) := by
  refine ENNReal.measurable_ofReal.comp ?_
  exact (((continuous_rho N).measurable.comp (by fun_prop)).pow_const 2).inv

variable {N}

theorem kap_pos : 0 < kap N := by
  have := nV_pos (N := N)
  have h : (0 : ℝ) < N 0 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have := Real.pi_pos
  unfold kap; positivity

theorem two_mem {θ : Fin 4 → ℝ} (hθ : θ ∈ Ub) (μ : Fin 4) : |2 * θ μ| ≤ Real.pi := by
  have h := hθ μ trivial
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem GG_sin {L : ℕ} (hB : Bx L N) {θ : Fin 4 → ℝ} (hθ : θ ∈ Ub) {i : Fin 4} (hi : 0 < Real.sin (θ i) ^ 2) {β : ℝ} (hβ : 0 < β) :
    ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (Real.sin (θ i) ^ 2) * GG i θ β N) =
      gN N β * (ENNReal.ofReal (kap N / β ^ 3) * Rw N θ) := by
  have hcw : cw (2 * θ i) = 4 * Real.sin (θ i) ^ 2 := by
    unfold cw; rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (θ i)]
  have hp := Real.pi_pos
  have hV := nV_pos (N := N)
  have hk := kap_pos (N := N)
  have hs0 : 0 ≤ Real.sin (θ i) ^ 2 := hi.le
  rw [GG_eq hB (two_mem hθ) i (by rw [hcw]; linarith) hβ, hcw, Rw]
  calc _ = gN N β * (ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (Real.sin (θ i) ^ 2) * ENNReal.ofReal ((2 * Real.pi / β) ^ 3 *
        (N 0 : ℝ) ^ 4 / (nV N * (4 * Real.sin (θ i) ^ 2) * rho N (fun μ => 2 * θ μ) ^ 2)))) := by ring
    _ = _ := by
      rw [← ENNReal.ofReal_mul hs0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      unfold kap
      generalize rho N (fun μ => 2 * θ μ) = r
      by_cases hr : r = 0
      · simp [hr]
      · have hsn : Real.sin (θ i) ≠ 0 := fun h => by rw [h] at hi; norm_num at hi
        field_simp

theorem GG_ne_top {L : ℕ} (hB : Bx L N) {θ : Fin 4 → ℝ} (hθ : θ ∈ Ub) {i : Fin 4} (hi : 0 < Real.sin (θ i) ^ 2) {β : ℝ} (hβ : 0 < β) :
    GG i θ β N ≠ ∞ := by
  have hcw : cw (2 * θ i) = 4 * Real.sin (θ i) ^ 2 := by
    unfold cw; rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (θ i)]
  rw [GG_eq hB (two_mem hθ) i (by rw [hcw]; linarith) hβ]
  exact ENNReal.mul_ne_top (gN_ne_top _) ENNReal.ofReal_ne_top

theorem GG_half {L : ℕ} (hB : Bx L N) {θ : Fin 4 → ℝ} (hθ : θ ∈ Ub) {i : Fin 4} (hi : 0 < Real.sin (θ i) ^ 2) {β : ℝ} (hβ : 0 < β) :
    GG i θ (β / 2) N ≤ ENNReal.ofReal (8 ^ (nO N + 1)) * GG i θ β N := by
  have hcw : cw (2 * θ i) = 4 * Real.sin (θ i) ^ 2 := by
    unfold cw; rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (θ i)]
  have hc : 0 < cw (2 * θ i) := by rw [hcw]; linarith
  have hp := Real.pi_pos
  have hV := nV_pos (N := N)
  rw [GG_eq hB (two_mem hθ) i hc hβ, GG_eq hB (two_mem hθ) i hc (by positivity : 0 < β / 2)]
  refine (mul_le_mul_left (gN_half (N := N) β) _).trans (le_of_eq ?_)
  rw [pow_succ (8 : ℝ), ENNReal.ofReal_mul (by positivity)]
  have e : (2 * Real.pi / (β / 2)) ^ 3 * (N 0 : ℝ) ^ 4 / (nV N * cw (2 * θ i) * rho N (fun μ => 2 * θ μ) ^ 2) =
      8 * ((2 * Real.pi / β) ^ 3 * (N 0 : ℝ) ^ 4 / (nV N * cw (2 * θ i) * rho N (fun μ => 2 * θ μ) ^ 2)) := by
    rw [show 2 * Real.pi / (β / 2) = 2 * (2 * Real.pi / β) by field_simp]; ring
  rw [e, ENNReal.ofReal_mul (by norm_num)]; ring

/-! ## Upper bound -/

/-- The mode `i` is the largest one. -/
def Vi (s : ℝ) (i : Fin 4) : Set (Fin 4 → S2) :=
  {h | s0 s ≤ Ss (h i) ∧ ∀ j, Ss (h j) ≤ Ss (h i) ∧ (j < i → Ss (h j) < Ss (h i))}
/-- The same for the angles. -/
def Ri (s : ℝ) (i : Fin 4) : Set (Fin 4 → ℝ) :=
  {θ | s0 s ≤ Real.sin (θ i) ^ 2 ∧ ∀ j, Real.sin (θ j) ^ 2 ≤ Real.sin (θ i) ^ 2 ∧ (j < i → Real.sin (θ j) ^ 2 < Real.sin (θ i) ^ 2)}

theorem measurableSet_Vi (s : ℝ) (i : Fin 4) : MeasurableSet (Vi s i) := by
  have h : ∀ j, Measurable fun h : Fin 4 → S2 => Ss (h j) := fun j => measurable_Ss.comp (measurable_pi_apply j)
  have : Vi s i = {h | s0 s ≤ Ss (h i)} ∩ ⋂ j, ({h | Ss (h j) ≤ Ss (h i)} ∩ {h | j < i → Ss (h j) < Ss (h i)}) := by
    ext; simp [Vi]
  rw [this]
  refine (measurableSet_le measurable_const (h i)).inter (MeasurableSet.iInter fun j => (measurableSet_le (h j) (h i)).inter ?_)
  by_cases hj : j < i
  · simp only [hj, true_implies]; exact measurableSet_lt (h j) (h i)
  · simp only [hj, false_implies, Set.setOf_true]; exact MeasurableSet.univ

theorem measurableSet_Ri (s : ℝ) (i : Fin 4) : MeasurableSet (Ri s i) := by
  have h : ∀ j : Fin 4, Measurable fun θ : Fin 4 → ℝ => Real.sin (θ j) ^ 2 := fun j => by fun_prop
  have : Ri s i = {θ | s0 s ≤ Real.sin (θ i) ^ 2} ∩ ⋂ j, ({θ | Real.sin (θ j) ^ 2 ≤ Real.sin (θ i) ^ 2} ∩
      {θ | j < i → Real.sin (θ j) ^ 2 < Real.sin (θ i) ^ 2}) := by
    ext; simp [Ri]
  rw [this]
  refine (measurableSet_le measurable_const (h i)).inter (MeasurableSet.iInter fun j => (measurableSet_le (h j) (h i)).inter ?_)
  by_cases hj : j < i
  · simp only [hj, true_implies]; exact measurableSet_lt (h j) (h i)
  · simp only [hj, false_implies, Set.setOf_true]; exact MeasurableSet.univ

/-- One of the modes is the first largest one. -/
theorem exists_Vi {s : ℝ} {h : Fin 4 → S2} (hh : ∃ μ, s0 s ≤ Ss (h μ)) : ∃ i, h ∈ Vi s i := by
  obtain ⟨m, _, hm⟩ := exists_max_image univ (fun μ => Ss (h μ)) univ_nonempty
  have hne : (univ.filter fun i => ∀ j, Ss (h j) ≤ Ss (h i)).Nonempty := ⟨m, by simpa using fun j => hm j (mem_univ j)⟩
  set i := (univ.filter fun i => ∀ j, Ss (h j) ≤ Ss (h i)).min' hne with hi
  have h1 : ∀ j, Ss (h j) ≤ Ss (h i) := (mem_filter.1 (min'_mem _ hne)).2
  obtain ⟨μ, hμ⟩ := hh
  refine ⟨i, hμ.trans (h1 μ), fun j => ⟨h1 j, fun hj => lt_of_le_of_ne (h1 j) fun he => ?_⟩⟩
  have := min'_le (univ.filter fun i => ∀ j, Ss (h j) ≤ Ss (h i)) j (by simpa [he] using h1)
  exact absurd hj (not_lt.2 this)

theorem Ri_disj {s : ℝ} {θ : Fin 4 → ℝ} {i j : Fin 4} (hi : θ ∈ Ri s i) (hj : θ ∈ Ri s j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd ((hj.2 i).2 h) (not_lt.2 (hi.2 j).1)
  · exact h
  · exact absurd ((hi.2 j).2 h) (not_lt.2 (hj.2 i).1)

theorem Vi_Ri {s : ℝ} {i : Fin 4} {θ : Fin 4 → ℝ} {z : Fin 3 → ℂ} (h : Hc i θ z ∈ Vi s i) : θ ∈ Ri s i := by
  have h1 := h.1
  rw [Ss_same] at h1
  refine ⟨h1, fun j => ?_⟩
  have h2 := h.2 j
  rw [Ss_same] at h2
  exact ⟨(Ss_lo j).trans h2.1, fun hj => (Ss_lo j).trans_lt (h2.2 hj)⟩

theorem sum_Ri (s : ℝ) (f : (Fin 4 → ℝ) → ℝ≥0∞) (θ : Fin 4 → ℝ) : ∑ i, (Ri s i).indicator f θ ≤ (RR s).indicator f θ := by
  classical
  by_cases h : ∃ i, θ ∈ Ri s i
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i (fun j _ hj => Set.indicator_of_notMem (fun h' => hj (Ri_disj h' hi)) _) (by simp),
      Set.indicator_of_mem hi, Set.indicator_of_mem (show θ ∈ RR s from ⟨i, hi.1⟩)]
  · rw [sum_eq_zero fun i _ => Set.indicator_of_notMem (fun h' => h ⟨i, h'⟩) f]
    exact zero_le

/-- The constant of the far fluctuations. -/
def Cf0 : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi) * (4 * ((∫⁻ z, dz z) * volume Ub))

theorem Cf0_ne_top : Cf0 ≠ ∞ := by
  have : volume Ub ≠ ∞ := by
    unfold Ub Ia
    rw [volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top lint_dz_ne_top this))

/-- **Upper bound for the valley.** -/
theorem out_up {L : ℕ} (hB : Bx L N) {β s δ : ℝ} (hβ : 0 < β) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Out N β s ≤ cH ^ 4 * (Gf N β * (ex (le3 N β δ) * (ENNReal.ofReal (kap N / β ^ 3) * Vv N s))) +
      cH ^ 4 * (ex (-lE N β (√(s0 s)) δ) * Cf0) := by
  have hsp := s0_pos hs
  have hσ : 0 < √(s0 s) := Real.sqrt_pos.2 hsp
  have hUp : MeasurableSet (Set.univ.pi fun _ : Fin 4 => Up) := MeasurableSet.univ_pi fun _ => measurableSet_Up
  have h1 : Out N β s ≤ ∑ i, ∫⁻ h in Set.univ.pi fun _ => Up, (Vi s i).indicator (G0 N β) h ∂(Measure.pi fun _ => sig) := by
    rw [← lintegral_finsetSum _ fun i _ => (measurable_G0 β).indicator (measurableSet_Vi s i)]
    unfold Out
    rw [← lintegral_indicator (hUp.diff (MeasurableSet.univ_pi fun _ => measurableSet_Bn s)), ← lintegral_indicator hUp]
    refine lintegral_mono fun h => ?_
    by_cases hh : h ∈ (Set.univ.pi fun _ : Fin 4 => Up) \ Set.univ.pi fun _ => Bn s
    · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh.1]
      obtain ⟨i, hi⟩ := exists_Vi (s := s) (h := h) (by
        have h2 := hh.2
        simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at h2
        obtain ⟨μ, hμ⟩ := h2
        exact ⟨μ, not_lt.1 fun h' => hμ ((mem_Bn_iff (hh.1 μ trivial) s).2 h')⟩)
      refine le_trans ?_ (single_le_sum (f := fun i => (Vi s i).indicator (G0 N β) h) (fun _ _ => zero_le) (mem_univ i))
      dsimp only
      rw [Set.indicator_of_mem hi]
    · rw [Set.indicator_of_notMem hh]; exact zero_le
  have h2 : ∀ i, ∫⁻ h in Set.univ.pi fun _ => Up, (Vi s i).indicator (G0 N β) h ∂(Measure.pi fun _ => sig) ≤
      cH ^ 4 * ∫⁻ θ in Ub, ((Ri s i).indicator (fun θ => cH ^ nO N * (ex (le3 N β δ) * (gN N β *
        (ENNReal.ofReal (kap N / β ^ 3) * Rw N θ)))) θ + ENNReal.ofReal (2 * Real.pi) * (ex (-lE N β (√(s0 s)) δ) * ∫⁻ z, dz z)) := fun i => by
    have hc : ∀ (g : S2) (h : Fin 4 → S2), (Vi s i).indicator (G0 N β) (fun μ => g * h μ * g⁻¹) = (Vi s i).indicator (G0 N β) h := fun g h => by
      have e : (fun μ => g * h μ * g⁻¹) ∈ Vi s i ↔ h ∈ Vi s i := by simp only [Vi, Set.mem_setOf_eq, Ss_conj]
      by_cases hh : h ∈ Vi s i
      · rw [Set.indicator_of_mem hh, Set.indicator_of_mem (e.2 hh), G0_conj]
      · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem fun h' => hh (e.1 h')]
    rw [lintegral_mixed ((measurable_G0 β).indicator (measurableSet_Vi s i)) hc i, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ub fun θ hθ => ?_) _
    by_cases hr : θ ∈ Ri s i
    · rw [Set.indicator_of_mem hr]
      have hsi : 0 < Real.sin (θ i) ^ 2 := hsp.trans_le hr.1
      have hσ1 : √(s0 s) ≤ |Real.sin (θ i)| := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hr.1
      have h3 : ∫⁻ z, dz z * (Vi s i).indicator (G0 N β) (Hc i θ z) ≤ ∫⁻ z, dz z * G0 N β (Hc i θ z) :=
        lintegral_mono fun z => mul_le_mul_right (Set.indicator_le_self _ _ _) _
      have h4 := h3.trans (in_up (N := N) hβ.le hσ hσ1 hδ hδ1)
      have hs1 : ENNReal.ofReal (Real.sin (θ i) ^ 2) ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.sin_sq_le_one _)
      calc _ ≤ ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (Real.sin (θ i) ^ 2) * (cH ^ nO N * (ex (le3 N β δ) * GG i θ β N) +
            ex (-lE N β (√(s0 s)) δ) * ∫⁻ z, dz z)) := by gcongr
        _ = cH ^ nO N * (ex (le3 N β δ) * (ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (Real.sin (θ i) ^ 2) * GG i θ β N))) +
            ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (Real.sin (θ i) ^ 2) * (ex (-lE N β (√(s0 s)) δ) * ∫⁻ z, dz z)) := by ring
        _ ≤ _ := by
            rw [GG_sin hB hθ hsi hβ]
            exact add_le_add le_rfl (mul_le_mul_right (mul_le_of_le_one_left' hs1) _)
    · have h0 : ∀ z, dz z * (Vi s i).indicator (G0 N β) (Hc i θ z) = 0 := fun z => by
        rw [Set.indicator_of_notMem fun h => hr (Vi_Ri h), mul_zero]
      simp only [h0, lintegral_zero, mul_zero]; exact zero_le
  have hm : ∀ i, Measurable fun θ => (Ri s i).indicator (fun θ => cH ^ nO N * (ex (le3 N β δ) * (gN N β *
        (ENNReal.ofReal (kap N / β ^ 3) * Rw N θ)))) θ := fun i =>
    Measurable.indicator (((((measurable_Rw N).const_mul _).const_mul _).const_mul _).const_mul _) (measurableSet_Ri s i)
  refine h1.trans ((sum_le_sum fun i _ => h2 i).trans ?_)
  rw [← mul_sum, ← mul_add]
  refine mul_le_mul_right ?_ _
  simp only [lintegral_add_right _ measurable_const, sum_add_distrib]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [← lintegral_finsetSum _ fun i _ => hm i]
    refine (lintegral_mono fun θ => sum_Ri s _ θ).trans (le_of_eq ?_)
    rw [setLIntegral_indicator (measurableSet_RR s), Set.inter_comm, lintegral_const_mul' _ _ (ENNReal.pow_ne_top cH_ne_top),
      lintegral_const_mul' _ _ (ex_ne_top _), lintegral_const_mul' _ _ (gN_ne_top _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    unfold Gf Vv; ring
  · rw [setLIntegral_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Cf0]
    push_cast; ring

/-! ## Lower bound -/

/-- The angle `i` is not small against the others. -/
def Ti (ε : ℝ) (i : Fin 4) : Set (Fin 4 → ℝ) := {θ | ∀ j, ε * Real.sin (θ j) ^ 2 ≤ Real.sin (θ i) ^ 2}
theorem measurableSet_Ti (ε : ℝ) (i : Fin 4) : MeasurableSet (Ti ε i) := by
  have : Ti ε i = ⋂ j, {θ : Fin 4 → ℝ | ε * Real.sin (θ j) ^ 2 ≤ Real.sin (θ i) ^ 2} := by ext; simp [Ti]
  rw [this]
  exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) (by fun_prop)

/-- The weight of the direction `i`. -/
def qi (δ : ℝ) (θ : Fin 4 → ℝ) (i : Fin 4) : ℝ := Real.sin (θ i) ^ 2 / (∑ j, Real.sin (θ j) ^ 2 + 4 * δ ^ 2)

theorem sum_qi {s δ ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) {θ : Fin 4 → ℝ} (hθ : θ ∈ RR s) :
    ENNReal.ofReal ((1 - 4 * ε) / (1 + 4 * δ ^ 2 / s0 s)) ≤ ∑ i, (Ti ε i).indicator (fun θ => ENNReal.ofReal (qi δ θ i)) θ := by
  classical
  have hsp := s0_pos hs
  obtain ⟨μ, hμ⟩ := hθ
  set S := ∑ j, Real.sin (θ j) ^ 2 with hS
  have hj : ∀ j, Real.sin (θ j) ^ 2 ≤ S := fun j => single_le_sum (f := fun j => Real.sin (θ j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  have hS0 : s0 s ≤ S := hμ.trans (hj μ)
  have hSp : 0 < S := hsp.trans_le hS0
  clear_value S
  have hD : 0 < S + 4 * δ ^ 2 := by positivity
  have e : ∀ i, (Ti ε i).indicator (fun θ => ENNReal.ofReal (qi δ θ i)) θ = ENNReal.ofReal (if θ ∈ Ti ε i then qi δ θ i else 0) := fun i => by
    by_cases h : θ ∈ Ti ε i
    · rw [Set.indicator_of_mem h, if_pos h]
    · rw [Set.indicator_of_notMem h, if_neg h, ENNReal.ofReal_zero]
  have hq : ∀ i, 0 ≤ qi δ θ i := fun i => by unfold qi; rw [← hS]; positivity
  rw [sum_congr rfl fun i _ => e i, ← ENNReal.ofReal_sum_of_nonneg fun i _ => by split_ifs; exacts [hq i, le_rfl]]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∀ i, (Real.sin (θ i) ^ 2 - ε * S) / (S + 4 * δ ^ 2) ≤ if θ ∈ Ti ε i then qi δ θ i else 0 := fun i => by
    split_ifs with h
    · unfold qi; rw [← hS]; gcongr; linarith [mul_nonneg hε hSp.le]
    · refine div_nonpos_of_nonpos_of_nonneg ?_ hD.le
      simp only [Ti, Set.mem_setOf_eq, not_forall, not_le] at h
      obtain ⟨j, hj'⟩ := h
      linarith [mul_le_mul_of_nonneg_left (hj j) hε]
  refine le_trans ?_ (sum_le_sum fun i _ => h1 i)
  rw [← sum_div, sum_sub_distrib, ← hS, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have e2 : S - 4 * (ε * S) = (1 - 4 * ε) * S := by ring
  rw [e2]
  have h2 : S + 4 * δ ^ 2 ≤ (1 + 4 * δ ^ 2 / s0 s) * S := by
    have : 4 * δ ^ 2 ≤ 4 * δ ^ 2 / s0 s * S := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsp]; gcongr
    linarith
  have hA : 0 < 1 + 4 * δ ^ 2 / s0 s := by positivity
  have h0 : 0 ≤ 1 - 4 * ε := by linarith
  rw [div_le_div_iff₀ hA hD]
  calc _ ≤ (1 - 4 * ε) * ((1 + 4 * δ ^ 2 / s0 s) * S) := by gcongr
    _ = _ := by ring

/-- The share of the direction `i`. -/
def pt (i : Fin 4) (h : Fin 4 → S2) : ℝ≥0∞ := ENNReal.ofReal (Ss (h i) / ∑ j, Ss (h j))

theorem measurable_pt (i : Fin 4) : Measurable (pt i) := by
  have h : ∀ j, Measurable fun h : Fin 4 → S2 => Ss (h j) := fun j => measurable_Ss.comp (measurable_pi_apply j)
  exact ENNReal.measurable_ofReal.comp ((h i).div (Finset.measurable_sum _ fun j _ => h j))

theorem sum_pt (h : Fin 4 → S2) : ∑ i, pt i h ≤ 1 := by
  unfold pt
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (Ss_nonneg _) (sum_nonneg fun j _ => Ss_nonneg _), ← sum_div,
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (div_self_le_one _)

/-- The lower factor. -/
def Dn (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (β s δ ε τ : ℝ) : ℝ≥0∞ :=
  dn δ ^ (nO N + 3) * (ex (-le3 N β δ) * (ENNReal.ofReal (1 - τ) * ENNReal.ofReal ((1 - 4 * ε) / (1 + 4 * δ ^ 2 / s0 s))))

theorem near_ge {L : ℕ} (hB : Bx L N) {θ : Fin 4 → ℝ} (hθ : θ ∈ Ub) {i : Fin 4} {β σ δ τ : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hσ1 : σ ≤ |Real.sin (θ i)|) (hδ : 0 < δ) (hτ0 : 0 ≤ τ)
    (hτ : ex (-(1 / 2 * lE N β σ δ)) * ENNReal.ofReal (8 ^ (nO N + 1)) ≤ ENNReal.ofReal τ) :
    ENNReal.ofReal (1 - τ) * GG i θ β N ≤
      ∫⁻ z in Az δ, ∫⁻ y in Set.univ.pi fun _ : Off N => Bl δ, ex (-(β / 2 * QT θ (Yc i z y))) := by
  have hi : 0 < Real.sin (θ i) ^ 2 := by
    have : 0 < |Real.sin (θ i)| := hσ.trans_le hσ1
    rw [← sq_abs]; positivity
  have hf := GG_ne_top hB hθ hi hβ
  have h1 := (GG_near (N := N) (i := i) hβ hσ hσ1 hδ).trans (add_le_add le_rfl
    ((mul_le_mul_right (GG_half hB hθ hi hβ) _).trans ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_left hτ _))))
  have h2 : ENNReal.ofReal τ * GG i θ β N ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  rw [ENNReal.ofReal_sub _ hτ0, ENNReal.ofReal_one, ENNReal.sub_mul fun _ _ => hf, one_mul]
  exact tsub_le_iff_right.2 h1

/-- **Lower bound for the valley.** -/
theorem out_lo {L : ℕ} (hB : Bx L N) {β s δ ε τ : ℝ} (hβ : 0 < β) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hτ0 : 0 ≤ τ) (hτ : ex (-(1 / 2 * lE N β (√(ε * s0 s)) δ)) * ENNReal.ofReal (8 ^ (nO N + 1)) ≤ ENNReal.ofReal τ) :
    cH ^ 4 * (Gf N β * (Dn N β s δ ε τ * (ENNReal.ofReal (kap N / β ^ 3) * Vv N s))) ≤ Out N β s := by
  have hsp := s0_pos hs
  have hσ : 0 < √(ε * s0 s) := Real.sqrt_pos.2 (by positivity)
  have hd : dn δ ≠ ∞ := ENNReal.ofReal_ne_top
  have hUp : MeasurableSet (Set.univ.pi fun _ : Fin 4 => Up) := MeasurableSet.univ_pi fun _ => measurableSet_Up
  set O : Set (Fin 4 → S2) := (Set.univ.pi fun _ : Fin 4 => Up) \ Set.univ.pi fun _ => Bn s with hO
  have hOm : MeasurableSet O := hUp.diff (MeasurableSet.univ_pi fun _ => measurableSet_Bn s)
  have hOc : ∀ (g : S2) (h : Fin 4 → S2), (fun μ => g * h μ * g⁻¹) ∈ O ↔ h ∈ O := fun g h => by
    have a1 : ∀ u : S2, g * u * g⁻¹ ∈ Up ↔ u ∈ Up := fun u => by
      show 0 < (c4 (g * u * g⁻¹)).1 ↔ 0 < (c4 u).1; rw [c4_conj_fst]
    have a2 : ∀ u : S2, g * u * g⁻¹ ∈ Bn s ↔ u ∈ Bn s := fun u => by
      show (g * u * g⁻¹ ∈ Up ∧ Ss (g * u * g⁻¹) < s ^ 2 * (c4 (g * u * g⁻¹)).1 ^ 2) ↔ (u ∈ Up ∧ Ss u < s ^ 2 * (c4 u).1 ^ 2)
      rw [a1, c4_conj_fst, Ss_conj]
    simp only [hO, Set.mem_sdiff, Set.mem_pi, Set.mem_univ, true_implies, a1, a2]
  let Φ : Fin 4 → (Fin 4 → S2) → ℝ≥0∞ := fun i h => O.indicator (G0 N β) h * pt i h
  have hΦ : ∀ i, Measurable (Φ i) := fun i => ((measurable_G0 β).indicator hOm).mul (measurable_pt i)
  have h1 : ∑ i, ∫⁻ h in Set.univ.pi fun _ => Up, Φ i h ∂(Measure.pi fun _ => sig) ≤ Out N β s := by
    rw [← lintegral_finsetSum _ fun i _ => hΦ i]
    unfold Out
    rw [← lintegral_indicator hOm, ← lintegral_indicator hUp]
    refine lintegral_mono fun h => ?_
    by_cases hh : h ∈ Set.univ.pi fun _ : Fin 4 => Up
    · rw [Set.indicator_of_mem hh, ← mul_sum]
      exact mul_le_of_le_one_right' (sum_pt h)
    · rw [Set.indicator_of_notMem hh]; exact zero_le
  set C : ℝ≥0∞ := dn δ ^ (nO N + 3) * (cH ^ nO N * (ex (-le3 N β δ) * ENNReal.ofReal (1 - τ))) with hC
  have hCt : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hd) (ENNReal.mul_ne_top (ENNReal.pow_ne_top cH_ne_top)
    (ENNReal.mul_ne_top (ex_ne_top _) ENNReal.ofReal_ne_top))
  let X : (Fin 4 → ℝ) → ℝ≥0∞ := fun θ => C * (gN N β * (ENNReal.ofReal (kap N / β ^ 3) * Rw N θ))
  have hX : Measurable X := (((measurable_Rw N).const_mul _).const_mul _).const_mul _
  have hqm : ∀ i, Measurable fun θ : Fin 4 → ℝ => ENNReal.ofReal (qi δ θ i) := fun i => by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold qi
    exact Measurable.div (by fun_prop) (by fun_prop)
  have h2 : ∀ i, cH ^ 4 * ∫⁻ θ in Ub ∩ RR s, (Ti ε i).indicator (fun θ => ENNReal.ofReal (qi δ θ i)) θ * X θ ≤
      ∫⁻ h in Set.univ.pi fun _ => Up, Φ i h ∂(Measure.pi fun _ => sig) := fun i => by
    have hc : ∀ (g : S2) (h : Fin 4 → S2), Φ i (fun μ => g * h μ * g⁻¹) = Φ i h := fun g h => by
      show O.indicator (G0 N β) (fun μ => g * h μ * g⁻¹) * pt i (fun μ => g * h μ * g⁻¹) = _
      have e : pt i (fun μ => g * h μ * g⁻¹) = pt i h := by unfold pt; simp only [Ss_conj]
      rw [e]
      by_cases hh : h ∈ O
      · show _ = O.indicator (G0 N β) h * _
        rw [Set.indicator_of_mem hh, Set.indicator_of_mem ((hOc g h).2 hh), G0_conj]
      · show _ = O.indicator (G0 N β) h * _
        rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem fun h' => hh ((hOc g h).1 h')]
    rw [lintegral_mixed (hΦ i) hc i]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set (s := Ub ∩ RR s) Set.inter_subset_left)
    refine setLIntegral_mono' (measurableSet_Ub.inter (measurableSet_RR s)) fun θ hθ => ?_
    obtain ⟨hθ1, μ, hμ⟩ := hθ
    by_cases hT : θ ∈ Ti ε i
    · rw [Set.indicator_of_mem hT]
      have hsi : ε * s0 s ≤ Real.sin (θ i) ^ 2 := (mul_le_mul_of_nonneg_left hμ hε.le).trans (hT μ)
      have hsp2 : 0 < Real.sin (θ i) ^ 2 := lt_of_lt_of_le (by positivity) hsi
      have hσ1 : √(ε * s0 s) ≤ |Real.sin (θ i)| := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsi
      have k1 : ENNReal.ofReal (qi δ θ i) * ∫⁻ z in Az δ, dz z * G0 N β (Hc i θ z) ≤ ∫⁻ z, dz z * Φ i (Hc i θ z) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine le_trans (setLIntegral_mono' (measurableSet_Az δ) fun z hz => ?_) (setLIntegral_le_lintegral _ _)
        have hmem : Hc i θ z ∈ O := ⟨fun ν _ => Hc_mem_Up hθ1 ν, fun h' => by
          have := (mem_Bn_iff (Hc_mem_Up hθ1 μ) s).1 (h' μ trivial)
          linarith [Ss_lo (i := i) (θ := θ) (z := z) μ]⟩
        show _ ≤ dz z * (O.indicator (G0 N β) (Hc i θ z) * pt i (Hc i θ z))
        rw [Set.indicator_of_mem hmem, mul_comm (G0 N β _), mul_left_comm]
        refine mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
        unfold qi
        rw [Ss_same]
        have hpos : 0 < ∑ j, Ss (Hc i θ z j) := hsp2.trans_le ((Ss_lo i).trans
          (single_le_sum (f := fun j => Ss (Hc i θ z j)) (fun _ _ => Ss_nonneg _) (mem_univ i)))
        refine div_le_div_of_nonneg_left hsp2.le hpos ?_
        refine (sum_le_sum fun j _ => Ss_hi hz j).trans (le_of_eq ?_)
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      have k2 := near_ge hB hθ1 (i := i) hβ hσ hσ1 hδ hτ0 hτ
      have k3 := in_lo (N := N) (i := i) (θ := θ) hβ.le hδ hδ1
      have k4 : C * GG i θ β N ≤ ∫⁻ z in Az δ, dz z * G0 N β (Hc i θ z) := by
        refine le_trans ?_ k3
        rw [hC]
        calc _ = dn δ ^ (nO N + 3) * (cH ^ nO N * (ex (-le3 N β δ) * (ENNReal.ofReal (1 - τ) * GG i θ β N))) := by ring
          _ ≤ _ := by gcongr
      calc _ = ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (Real.sin (θ i) ^ 2) * (ENNReal.ofReal (qi δ θ i) * (C * GG i θ β N))) := by
            show _ * (C * (gN N β * (ENNReal.ofReal (kap N / β ^ 3) * Rw N θ))) = _
            rw [← GG_sin hB hθ1 hsp2 hβ]; ring
        _ ≤ ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (Real.sin (θ i) ^ 2) * (ENNReal.ofReal (qi δ θ i) *
              ∫⁻ z in Az δ, dz z * G0 N β (Hc i θ z))) := by gcongr
        _ ≤ _ := by gcongr
    · rw [Set.indicator_of_notMem hT, zero_mul]; exact zero_le
  refine le_trans ?_ ((sum_le_sum fun i _ => h2 i).trans h1)
  have hY : ∀ i, Measurable fun θ => (Ti ε i).indicator (fun θ => ENNReal.ofReal (qi δ θ i)) θ * X θ := fun i =>
    ((hqm i).indicator (measurableSet_Ti ε i)).mul hX
  rw [← mul_sum, ← lintegral_finsetSum _ fun i _ => hY i]
  refine mul_le_mul_right ?_ _
  have h3 : ∀ θ ∈ Ub ∩ RR s, ENNReal.ofReal ((1 - 4 * ε) / (1 + 4 * δ ^ 2 / s0 s)) * X θ ≤
      ∑ i, (Ti ε i).indicator (fun θ => ENNReal.ofReal (qi δ θ i)) θ * X θ := fun θ hθ => by
    rw [← sum_mul]; exact mul_le_mul_left (sum_qi hs hε.le hε4 hθ.2) _
  refine le_trans (le_of_eq ?_) (setLIntegral_mono' (measurableSet_Ub.inter (measurableSet_RR s)) h3)
  show _ = ∫⁻ θ in Ub ∩ RR s, _ * (C * (gN N β * (ENNReal.ofReal (kap N / β ^ 3) * Rw N θ)))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ hCt, lintegral_const_mul' _ _ (gN_ne_top _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hC]
  unfold Gf Vv Dn; ring

end YangMills.TrackVW
