import YangMills.Target

/-!
# Track V: what the OpenAI existence proof supplies at its terminal scale

Reference (read only, untrusted, credited): `/tmp/ym-ref/openai/repo`. Citations are `file:line`
in that repository.

The construction runs a block-spin flow from cutoff level `N` down to level `0`, where the lattice
spacing is `1` in physical units (`YM/Lattice/Scale.lean:101`). Reduced to what it says about
partition functions, it gives the fields of `Supplied` below. Three further statements are needed
to reach `SU2ScalingSeed`; they are separate, named hypotheses of the headline theorem:

* `RectFlow`: the same flow on the `L × (2L)³` box. The construction has hypercubic tori only.
* `TerminalSeed`: the missing terminal-scale estimate. Given `RectFlow` it is literally the seed
  inequality (`terminal_eq_seed0`), so the construction does not make the seed easier.
* `TwoLoopCoverage`: every large `β` is a bare coupling of the flow, at a two-loop length.

Checks: `Supplied` holds for every family of log partition functions (`supplied_taut`), so it
carries no information about the defect; with the family `Z ≡ 2` it holds while `TerminalSeed`
and the conclusion fail (`not_terminalSeed_twoVacua`, `not_scalingSeed_twoVacua`); with `Z ≡ 1`
all hypotheses hold together (`hypotheses_consistent`).
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap Filter

namespace YangMills.TrackV

/-- A family of log partition functions, `F β a b c d = log Z_β(a × b × c × d)`. -/
abbrev LogZ := ℝ → ℕ → ℕ → ℕ → ℕ → ℝ

/-- The Wilson SU(2) family of `Target.lean`. -/
def su2LogZ : LogZ := fun β => R5.FwG G5A.UGroup.su2 β

/-- `SU2ScalingSeed` with the family of log partition functions as a parameter. -/
def ScalingSeed (F : LogZ) : Prop :=
  ∃ K β₀ : ℝ, 0 < K ∧ 0 < β₀ ∧ ∀ β, β₀ ≤ β →
    ∃ L : ℕ, (256 ≤ L ∧ E8.seed0 (F β) L ≤ 0.058) ∧ (L : ℝ) ≤ K * twoLoopLength β

theorem scalingSeed_su2 : ScalingSeed su2LogZ ↔ SU2ScalingSeed := Iff.rfl

/-- The scalar data of the flow at its terminal level `0`. The index `b` is the offset of the
terminal coupling from `bar`: the terminal coupling of entry `(N, p, b)` is `bar + b`
(`YM/RG/History.lean:239` for `b = 0`, `YM/UVExtension/Reports/Ultraviolet.lean:81` otherwise). -/
structure TerminalData where
  /-- `Gauge.slopeConstant = 11 C_A / (24 π²)`, `YM/Gauge/Colors.lean:184`. -/
  slope : ℝ
  /-- `Calendar.bar`, `YM/RG/History.lean:67`. -/
  bar : ℝ
  /-- Radius of admissible offsets, `Upland.Arc.radius`, `YM/UVExtension/Upland/Plinth.lean:45`. -/
  radius : ℝ
  /-- Per-site constant of the level `0` vacuum bound, `YM/Vac/Treasury.lean:29`. -/
  treasury : ℝ
  /-- `Schedule.denominator N`: the number of fine sites per unit length. -/
  den : ℕ → ℕ
  /-- `Schedule.period p`: the side of the torus in physical units. -/
  period : ℕ → ℕ
  /-- The bare coupling `β N p N` at cutoff `N`, period `p`, offset `b`. -/
  bare : ℕ → ℕ → ℝ → ℝ
  /-- `log ∫ (rep N p 0).eval` over the unit lattice of side `period p`. -/
  logW : ℕ → ℕ → ℝ → ℝ
  /-- The field-independent constant `Rep.v` of the level `0` representation. -/
  v : ℕ → ℕ → ℝ → ℝ

namespace TerminalData

variable (D : TerminalData)

/-- `Calendar.hatBeta N = bar + slope · log (denominator N)`, `YM/RG/History.lean:79`. -/
def hat (N : ℕ) : ℝ := D.bar + D.slope * Real.log (D.den N)

/-- Side of the fine torus in lattice units, `YM/Lattice/Scale.lean:67`. -/
def side (N p : ℕ) : ℕ := D.period p * D.den N

/-- Half of the side: the `L` of the seed. -/
def half (N p : ℕ) : ℕ := D.side N p / 2

end TerminalData

/-- What the construction supplies about partition functions, with the place it is stated. -/
structure Supplied (F : LogZ) (D : TerminalData) : Prop where
  /-- `YM/Gauge/Casimir.lean:174`. -/
  slope_pos : 0 < D.slope
  /-- `Calendar.Fits.delayed` at level `0`, `YM/RG/History.lean:107`. -/
  one_lt_bar : 1 < D.bar
  /-- `flat_pos`, `YM/UVExtension/Camp/Motto.lean:18`. -/
  radius_pos : 0 < D.radius
  /-- `flat_limit`, `YM/UVExtension/Camp/Motto.lean:19`: offsets stay within `bar / 16`. -/
  radius_le : D.radius ≤ D.bar / 16
  /-- `YM/Lattice/Scale.lean:48`. -/
  den_zero : D.den 0 = 1
  /-- `YM/Lattice/Scale.lean:60`. -/
  den_strict : StrictMono D.den
  /-- `YM/Lattice/Scale.lean:33`. -/
  period_four : ∀ p, 4 ∣ D.period p
  /-- Sides are positive naturals, `YM/Lattice/Site.lean:17`. -/
  period_pos : ∀ p, 0 < D.period p
  /-- `YM/Lattice/Scale.lean:34`. -/
  period_strict : StrictMono D.period
  /-- `History.Conv.band` at level `N`, `YM/RG/History.lean:218`. -/
  band : ∀ N p, D.hat N / 2 ≤ D.bare N p 0 ∧ D.bare N p 0 ≤ 2 * D.hat N
  /-- `History.Running` at level `N`, `YM/RG/History.lean:229`: one-loop precision only. -/
  running : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ p,
    |D.bare N p 0 - D.hat N| ≤ ε * Real.log (D.den N)
  /-- `History.partition_eq`, `YM/RG/History.lean:242` (offsets: `Ultraviolet.lean:83`): the
  terminal density integrates to the Wilson partition function of the hypercubic fine torus. -/
  exact : ∀ N p b, |b| < D.radius →
    D.logW N p b = F (D.bare N p b) (D.side N p) (D.side N p) (D.side N p) (D.side N p)
  /-- `Rep.denominator`, `YM/Vac/Shelter.lean:114`, and `saved`, `YM/FullVolume/Scalar.lean:97`:
  the only bound on `log Z` is extensive, and relative to the constant `v`. -/
  lower : ∀ N p b, |b| < D.radius →
    D.v N p b * (D.period p : ℝ) ^ 4 - D.treasury * (D.period p : ℝ) ^ 4 ≤ D.logW N p b

/-- **Missing (transport).** The flow on the half-time box at the same bare coupling: `logR` is
the log of the terminal weight of `L × (2L)³`. The construction has `Site n = (ℤ/n)⁴` only
(`YM/Lattice/Site.lean:19`). -/
def RectFlow (F : LogZ) (D : TerminalData) (logR : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ N p b, |b| < D.radius →
    logR N p b = F (D.bare N p b) (D.half N p) (D.side N p) (D.side N p) (D.side N p)

/-- **Missing (the terminal-scale estimate).** At one physical period `p₀`, the terminal weights
of the half-time box and of the cube satisfy the seed inequality, uniformly in the cutoff. -/
def TerminalSeed (D : TerminalData) (logR : ℕ → ℕ → ℝ → ℝ) (p₀ : ℕ) : Prop :=
  ∀ N b, |b| < D.radius → 512 ≤ D.side N p₀ → 2 * logR N p₀ b - D.logW N p₀ b ≤ 0.058

/-- **Missing (transport).** Every `β ≥ β₀` is a bare coupling of the flow at period `p₀`, at a
cutoff whose fine side is at most `K` two-loop lengths. `Supplied.running` gives the length only
up to a factor `exp(o(β))`. -/
def TwoLoopCoverage (D : TerminalData) (p₀ : ℕ) (K β₀ : ℝ) : Prop :=
  ∀ β, β₀ ≤ β → ∃ N b, |b| < D.radius ∧ D.bare N p₀ b = β ∧ 512 ≤ D.side N p₀ ∧
    (D.side N p₀ : ℝ) ≤ K * twoLoopLength β

section Reduction

variable {F : LogZ} {D : TerminalData} {logR : ℕ → ℕ → ℝ → ℝ}

theorem Supplied.two_mul_half (hS : Supplied F D) (N p : ℕ) : 2 * D.half N p = D.side N p :=
  Nat.mul_div_cancel' (Dvd.dvd.mul_right ((by norm_num : 2 ∣ 4).trans (hS.period_four p)) _)

/-- Given the two flow identities, the terminal quantity is the rectangular defect itself. -/
theorem terminal_eq_seed0 (hS : Supplied F D) (hR : RectFlow F D logR) (N p : ℕ) {b : ℝ}
    (hb : |b| < D.radius) :
    2 * logR N p b - D.logW N p b = E8.seed0 (F (D.bare N p b)) (D.half N p) := by
  rw [hR N p b hb, hS.exact N p b hb, E8.seed0, hS.two_mul_half]

/-- The reduction for an arbitrary family. -/
theorem scalingSeed_of_terminal {p₀ : ℕ} {K β₀ : ℝ} (hS : Supplied F D)
    (hR : RectFlow F D logR) (hT : TerminalSeed D logR p₀) (hK : 0 < K) (hβ₀ : 0 < β₀)
    (hC : TwoLoopCoverage D p₀ K β₀) : ScalingSeed F := by
  refine ⟨K, β₀, hK, hβ₀, fun β hβ => ?_⟩
  obtain ⟨N, b, hb, hbare, h512, hlen⟩ := hC β hβ
  have h2 := hS.two_mul_half N p₀
  refine ⟨D.half N p₀, ⟨by omega, ?_⟩, ?_⟩
  · have h := hT N b hb h512
    rwa [terminal_eq_seed0 hS hR N p₀ hb, hbare] at h
  · have h : (D.half N p₀ : ℝ) ≤ D.side N p₀ := by exact_mod_cast (by omega : D.half N p₀ ≤ _)
    exact h.trans hlen

/-- **Headline.** What the construction supplies, the flow on the half-time box, the terminal
seed and two-loop coverage together give `SU2ScalingSeed`. -/
theorem su2ScalingSeed_of_terminal {D : TerminalData} {logR : ℕ → ℕ → ℝ → ℝ} {p₀ : ℕ}
    {K β₀ : ℝ} (hS : Supplied su2LogZ D) (hR : RectFlow su2LogZ D logR)
    (hT : TerminalSeed D logR p₀) (hK : 0 < K) (hβ₀ : 0 < β₀)
    (hC : TwoLoopCoverage D p₀ K β₀) : SU2ScalingSeed :=
  scalingSeed_su2.1 (scalingSeed_of_terminal hS hR hT hK hβ₀ hC)

/-- Conversely the terminal seed is no weaker than the seed at the bare couplings of the flow. -/
theorem terminalSeed_of_seed {p₀ : ℕ} (hS : Supplied F D) (hR : RectFlow F D logR)
    (h : ∀ N b, |b| < D.radius → 512 ≤ D.side N p₀ →
      E8.seed0 (F (D.bare N p₀ b)) (D.half N p₀) ≤ 0.058) : TerminalSeed D logR p₀ := by
  intro N b hb h512
  rw [terminal_eq_seed0 hS hR N p₀ hb]
  exact h N b hb h512

end Reduction

/-! ## `Supplied` holds for every family: it does not contain the seed -/

/-- Tautological terminal data for any family: blocks of `3`, periods `4(p+1)`, `bar = 32`, and
the "terminal weight" defined to be the partition function. -/
def tautData (F : LogZ) : TerminalData where
  slope := 1
  bar := 32
  radius := 2
  treasury := 0
  den N := 3 ^ N
  period p := 4 * (p + 1)
  bare N _ b := 32 + 1 * Real.log ((3 ^ N : ℕ) : ℝ) + b
  logW N p b := F (32 + 1 * Real.log ((3 ^ N : ℕ) : ℝ) + b) (4 * (p + 1) * 3 ^ N)
    (4 * (p + 1) * 3 ^ N) (4 * (p + 1) * 3 ^ N) (4 * (p + 1) * 3 ^ N)
  v N p b := F (32 + 1 * Real.log ((3 ^ N : ℕ) : ℝ) + b) (4 * (p + 1) * 3 ^ N)
    (4 * (p + 1) * 3 ^ N) (4 * (p + 1) * 3 ^ N) (4 * (p + 1) * 3 ^ N) / ((4 * (p + 1) : ℕ) : ℝ) ^ 4

/-- The matching weight of the half-time box. -/
def tautRect (F : LogZ) : ℕ → ℕ → ℝ → ℝ := fun N p b =>
  F ((tautData F).bare N p b) ((tautData F).half N p) ((tautData F).side N p)
    ((tautData F).side N p) ((tautData F).side N p)

theorem log_den_nonneg (N : ℕ) : 0 ≤ Real.log ((3 ^ N : ℕ) : ℝ) :=
  Real.log_nonneg (by exact_mod_cast Nat.one_le_pow N 3 (by norm_num))

theorem supplied_taut (F : LogZ) : Supplied F (tautData F) where
  slope_pos := by simp [tautData]
  one_lt_bar := by simp [tautData]
  radius_pos := by simp [tautData]
  radius_le := by norm_num [tautData]
  den_zero := by simp [tautData]
  den_strict := strictMono_nat_of_lt_succ fun n => by
    simp only [tautData]; exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
  period_four p := ⟨p + 1, rfl⟩
  period_pos p := by simp [tautData]
  period_strict := fun a b h => by simp only [tautData]; omega
  band N p := by
    have h := log_den_nonneg N
    simp only [tautData, TerminalData.hat]
    constructor <;> linarith
  running ε hε := Eventually.of_forall fun N p => by
    have h := log_den_nonneg N
    simp only [tautData, TerminalData.hat]
    rw [show (32 + 1 * Real.log ((3 ^ N : ℕ) : ℝ) + 0 - (32 + 1 * Real.log ((3 ^ N : ℕ) : ℝ)) : ℝ)
      = 0 by ring, abs_zero]
    positivity
  exact N p b _ := rfl
  lower N p b _ := by
    have hp : (((4 * (p + 1) : ℕ) : ℝ)) ^ 4 ≠ 0 := by positivity
    simp only [tautData]
    rw [div_mul_cancel₀ _ hp]
    simp

theorem rectFlow_taut (F : LogZ) : RectFlow F (tautData F) (tautRect F) := fun _ _ _ _ => rfl

/-- The two-loop length grows faster than `exp β`. -/
theorem exp_le_twoLoop {β : ℝ} (hβ : 1 ≤ β) : Real.exp β ≤ 9 * twoLoopLength β := by
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  have hπlo : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have hπhi : Real.pi ^ 2 ≤ 16 := by nlinarith
  have hβ0 : (0 : ℝ) < β := by linarith
  set x : ℝ := 6 * Real.pi ^ 2 * β / 11 with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ (by norm_num)]; nlinarith
  have hx9 : x ≤ 9 * β := by rw [hx, div_le_iff₀ (by norm_num)]; nlinarith
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (51 / 121 : ℝ) ≤ 9 * β := by
    calc x ^ (51 / 121 : ℝ) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
      _ ≤ 9 * β := hx9
  have hneg : (9 * β)⁻¹ ≤ x ^ (-(51 / 121 : ℝ)) := by
    rw [Real.rpow_neg hx0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) hpow
  have hexp : Real.exp (2 * β) ≤ Real.exp (3 * Real.pi ^ 2 * β / 11) := by
    apply Real.exp_le_exp.2
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hβe : β ≤ Real.exp β := by linarith [Real.add_one_le_exp β]
  have hlow : (9 * β)⁻¹ * Real.exp (2 * β) ≤ twoLoopLength β := by
    unfold twoLoopLength
    exact mul_le_mul hneg hexp (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _)
  have h2 : Real.exp (2 * β) = Real.exp β * Real.exp β := by rw [← Real.exp_add]; ring_nf
  have hstep : Real.exp β / 9 ≤ (9 * β)⁻¹ * Real.exp (2 * β) := by
    rw [h2, mul_inv, mul_assoc, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← mul_assoc]
    have : 1 ≤ β⁻¹ * Real.exp β := by
      rw [inv_mul_eq_div, le_div_iff₀ hβ0]; linarith
    nlinarith [Real.exp_pos β]
  linarith

/-- Coverage holds for the tautological data, for every family. The slope of that data is `1`,
not the SU(2) value: this is a consistency check on the shape of the hypothesis only. -/
theorem coverage_taut (F : LogZ) : TwoLoopCoverage (tautData F) 0 36 42 := by
  intro β hβ
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl3' : Real.log 3 < 2 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
    linarith
  set t : ℝ := (β - 32) / Real.log 3 with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hl3.le
  set N : ℕ := ⌊t⌋₊ with hN
  have hN1 : (N : ℝ) ≤ t := Nat.floor_le ht0
  have hN2 : t < N + 1 := Nat.lt_floor_add_one t
  have hlo : N * Real.log 3 ≤ β - 32 := by rw [ht, le_div_iff₀ hl3] at hN1; exact hN1
  have hhi : β - 32 < (N + 1) * Real.log 3 := by rw [ht, div_lt_iff₀ hl3] at hN2; exact hN2
  have h5 : 5 ≤ N := by
    apply Nat.le_floor
    rw [ht, le_div_iff₀ hl3]; push_cast; linarith
  have hlog : Real.log ((3 ^ N : ℕ) : ℝ) = N * Real.log 3 := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  refine ⟨N, β - 32 - N * Real.log 3, ?_, ?_, ?_, ?_⟩
  · change |β - 32 - N * Real.log 3| < 2
    rw [abs_lt]; constructor <;> linarith
  · change 32 + 1 * Real.log ((3 ^ N : ℕ) : ℝ) + (β - 32 - N * Real.log 3) = β
    rw [hlog]; ring
  · change 512 ≤ 4 * (0 + 1) * 3 ^ N
    have : 3 ^ 5 ≤ 3 ^ N := Nat.pow_le_pow_right (by norm_num) h5
    omega
  · change (((4 * (0 + 1) * 3 ^ N : ℕ)) : ℝ) ≤ 36 * twoLoopLength β
    have h3 : ((3 : ℝ)) ^ N ≤ Real.exp β := by
      have : (3 : ℝ) ^ N = Real.exp (N * Real.log 3) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [this]; exact Real.exp_le_exp.2 (by linarith)
    have h9 := exp_le_twoLoop (β := β) (by linarith)
    push_cast
    linarith

/-! ## Controls -/

/-- Two degenerate vacua: `Z ≡ 2`, the control family of the seed challenge. -/
def twoVacua : LogZ := fun _ _ _ _ _ => Real.log 2

/-- The trivial theory: `Z ≡ 1`. -/
def oneVacuum : LogZ := fun _ _ _ _ _ => 0

theorem seed0_twoVacua (β : ℝ) (L : ℕ) : E8.seed0 (twoVacua β) L = Real.log 2 := by
  simp only [E8.seed0, twoVacua]; ring

theorem log_two_gt : (0.058 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; norm_num at this ⊢; linarith

/-- `Supplied` holds for `Z ≡ 2` (by `supplied_taut`), and the conclusion fails. Hence `Supplied`
alone, and `Supplied` with `RectFlow` and `TwoLoopCoverage`, do not give the seed. -/
theorem not_scalingSeed_twoVacua : ¬ ScalingSeed twoVacua := by
  rintro ⟨K, β₀, -, -, h⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := h β₀ le_rfl
  rw [seed0_twoVacua] at hL
  exact absurd hL (not_le.2 log_two_gt)

/-- For `Z ≡ 2` the terminal seed fails for every terminal data and every period: `Supplied` and
`RectFlow` do not imply `TerminalSeed`. -/
theorem not_terminalSeed_twoVacua {D : TerminalData} {logR : ℕ → ℕ → ℝ → ℝ} (p₀ : ℕ)
    (hS : Supplied twoVacua D) (hR : RectFlow twoVacua D logR) : ¬ TerminalSeed D logR p₀ := by
  intro hT
  have hb : |(0 : ℝ)| < D.radius := by rw [abs_zero]; exact hS.radius_pos
  have hden : 512 ≤ D.den 512 := hS.den_strict.le_apply
  have hside : 512 ≤ D.side 512 p₀ :=
    hden.trans (Nat.le_mul_of_pos_left _ (hS.period_pos p₀))
  have h := hT 512 0 hb hside
  rw [terminal_eq_seed0 hS hR 512 p₀ hb, seed0_twoVacua] at h
  exact absurd h (not_le.2 log_two_gt)

/-- The four hypotheses of the reduction are jointly satisfiable (for `Z ≡ 1`), so the reduction
is not vacuous. For SU(2) their joint satisfiability is open. -/
theorem hypotheses_consistent :
    ∃ (D : TerminalData) (logR : ℕ → ℕ → ℝ → ℝ) (p₀ : ℕ) (K β₀ : ℝ),
      Supplied oneVacuum D ∧ RectFlow oneVacuum D logR ∧ TerminalSeed D logR p₀ ∧
        0 < K ∧ 0 < β₀ ∧ TwoLoopCoverage D p₀ K β₀ := by
  refine ⟨tautData oneVacuum, tautRect oneVacuum, 0, 36, 42, supplied_taut _, rectFlow_taut _,
    ?_, by norm_num, by norm_num, coverage_taut _⟩
  intro N b _ _
  simp only [tautRect, tautData, oneVacuum]
  norm_num

/-- For the genuine SU(2) family, everything except `TerminalSeed` is satisfied by tautological
data. All the content of the reduction is in `TerminalSeed`. -/
theorem su2_all_but_terminal :
    Supplied su2LogZ (tautData su2LogZ) ∧ RectFlow su2LogZ (tautData su2LogZ) (tautRect su2LogZ) ∧
      TwoLoopCoverage (tautData su2LogZ) 0 36 42 :=
  ⟨supplied_taut _, rectFlow_taut _, coverage_taut _⟩

end YangMills.TrackV

#print axioms YangMills.TrackV.su2ScalingSeed_of_terminal
#print axioms YangMills.TrackV.terminal_eq_seed0
#print axioms YangMills.TrackV.terminalSeed_of_seed
#print axioms YangMills.TrackV.supplied_taut
#print axioms YangMills.TrackV.not_scalingSeed_twoVacua
#print axioms YangMills.TrackV.not_terminalSeed_twoVacua
#print axioms YangMills.TrackV.hypotheses_consistent
#print axioms YangMills.TrackV.su2_all_but_terminal
