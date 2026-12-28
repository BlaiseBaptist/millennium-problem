import MassGap.UVAlong

/-! # The UV bound from the published construction, extended to two periods

The published construction ends at unit spacing on hypercubic tori of side
`period q · denominator N`, with a vacuum constant per unit cell. `TerminalFlow` copies the
scalar facts we use. They concern one torus at a time, and cannot give the UV bound alone:
every family has a `TerminalFlow` (`TerminalFlow.trivial`).

What is missing, and is **not** in the source, is a comparison of two tori at the same bare
coupling: `CouplingWindow` and `VacuumMatch`. With them the UV bound follows
(`uvAlong_of_flow`). Paths below are in `lean/` of the published repository at `c1bb5a55`
(Apache-2.0); statements only, nothing copied, built or verified by us. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open Filter MeasureTheory

namespace WilsonFamily
variable {g : GaugeGroup} (C : WilsonFamily g)

/-- `log Z` per unit cell of the torus of period `q`, at spacing `1 / denominator N`. -/
def cellLogZ (β : ℝ) (N q : ℕ) : ℝ :=
  cubeLogZ g C.haar β (C.period q * C.denominator N) / ((C.period q : ℕ) : ℝ) ^ 4

/-- **Not in the source.** At the bare couplings `beta N p`, the torus of the fixed period `q`
and the family's own torus have the same `log Z` per unit cell, up to `B`. One side is enough.
`log Z` itself is of order `(denominator N)⁴` per unit cell. -/
def CellMatch (q : ℕ) (B : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    C.cellLogZ (C.beta N p) N q - C.cellLogZ (C.beta N p) N p ≤ B

variable {C}

/-- The UV bound at physical side `period q`, from two hypercubic tori of the construction. -/
theorem uvAt_of_cellMatch (reg : WilsonRegularity C) {q : ℕ} {B : ℝ} (h : C.CellMatch q B) :
    C.UVAt (C.period q) ((2 * ((C.period q : ℕ) : ℝ)) ^ 4 * B) := by
  haveI := C.probability
  haveI := C.invariantHaar
  filter_upwards [h, C.periodStrict.tendsto_atTop.eventually_ge_atTop (2 * (C.period q : ℕ))]
    with p hp hqp
  filter_upwards [hp, reg.tendsto_beta 0,
    C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 2] with N hN hβ hd
  have hd0 : (0 : ℝ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
  have hq0 : (0 : ℝ) < (C.period q : ℕ) := by exact_mod_cast (C.period q).pos
  have hp0 : (0 : ℝ) < (C.period p : ℕ) := by exact_mod_cast (C.period p).pos
  refine (defectAt_le_cube g C.haar (hβ p) (n := C.period q * C.denominator N)
    (m := C.period p * C.denominator N) ?_ ?_).trans ?_
  · rw [PNat.mul_coe]; exact hd.trans (Nat.le_mul_of_pos_left _ (C.period q).pos)
  · rw [PNat.mul_coe, PNat.mul_coe, ← mul_assoc]; exact Nat.mul_le_mul_right _ hqp
  · unfold cellLogZ at hN
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hN (by positivity))
    rw [PNat.mul_coe, PNat.mul_coe]
    push_cast
    field_simp

variable (C)

/-- **Facts of the source, one torus at a time** (hypothesis on the constructed family; the
public theorem does not export them). `bare b N q` is the bare coupling of the torus of period
`q` when the coupling at unit spacing is tuned to `bar + b`. `vac b N q m` is the vacuum
constant per site at level `m`.

* `unit`: `YM/Lattice/Scale.lean:41`.
* `center`: offset zero is the family (`reaches`, `YM/RG/History.lean:230`; `Family.beta`,
  `YM/Source/Construction.lean:38`).
* `start`: the constant is zero at the finest level (`starts`, `YM/RG/History.lean:228`; with an
  offset, `YM/UVExtension/Orchard/First.lean:14`).
* `cell`: `log Z = vac · (unit cells) + O(unit cells)`. `log Z` is the same at every level by
  `partition_eq` (`YM/RG/History.lean:233`; with an offset, `offset_tests`,
  `YM/UVExtension/Reports/Ultraviolet.lean:79`). Lower bound: `Rep.denominator`
  (`YM/Vac/Shelter.lean:114`). Upper bound: `Rep.exponent_hi` (`:108`) and `gas_le_one`
  (`YM/SectorNext/VACUUM_NORMALIZATION/Covered.lean:251`). The constant depends on level 0 only,
  as in `treasury` (`YM/Vac/Treasury.lean:29`), so it is uniform in `N`, `q` and `b`.

The last two are asked for `N > 0` only. -/
structure TerminalFlow where
  radius : ℝ
  radius_pos : 0 < radius
  error : ℝ
  bare : ℝ → ℕ → ℕ → ℝ
  vac : ℝ → ℕ → ℕ → ℕ → ℝ
  unit : (C.denominator 0 : ℕ) = 1
  center : ∀ N p, bare 0 N p = C.beta N p
  start : ∀ b N q, |b| < radius → 0 < N → vac b N q N = 0
  cell : ∀ b N q, |b| < radius → 0 < N →
    |C.cellLogZ (bare b N q) N q - vac b N q 0| ≤ error

/-- **The one-torus facts have no content alone**: they hold for every family with unit spacing
at level 0, if the constant is read off from `log Z`. So the two hypotheses below carry the
whole weight. -/
def TerminalFlow.trivial (unit : (C.denominator 0 : ℕ) = 1) : C.TerminalFlow where
  radius := 1
  radius_pos := one_pos
  error := 0
  bare _ N p := C.beta N p
  vac _ N q m := if m = N then 0 else C.cellLogZ (C.beta N q) N q
  unit := unit
  center _ _ := rfl
  start := by simp
  cell b N q _ hN := by simp [hN.ne]

variable {C}

/-- **Extension 1, not in the source.** The own bare coupling of the torus of each large period
`p` is, on the torus of the fixed period `q`, tuned to within `radius` of `bar`.

The source bounds each step of the coupling by a shift that does not depend on the period, up
to `hatBeta ^ (-0.08)` (`modeFee`, `YM/MatchingLedger/Compass/Sail.lean:31`). Over `N` levels
these errors have no bounded sum, so this does not follow. Sharper bounds compare each step with a
formal prediction (`scene_reset_uniform`, `sumsReset`), but that prediction is made on the same
torus, and I found no comparison of it between periods. -/
def TerminalFlow.CouplingWindow (F : C.TerminalFlow) (q : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∃ b : ℝ, |b| < F.radius ∧ F.bare b N q = C.beta N p

/-- **Extension 2, not in the source.** At equal bare coupling, one step from level `m + 1` to
level `m` adds the same constant per site on the tori of periods `q` and `p`, up to
`E / (denominator m)⁶`. One side is enough. The expected error is exponentially small in the
side of the torus, `period q · denominator m`.

The source gives such winding bounds for coefficients of the perturbative action, from which
the constant drops out (`enrolled`, `original` in
`YM/Integration/WilsonFiledPeriodSeam.lean`), and one-step values of the constant up to a power
of `hatBeta` (`YM/LocalTaylorR2/Strange/Lore.lean:74`). The second kind of error is
multiplied by `(denominator m)⁴`, so it is far too large. -/
def TerminalFlow.VacuumMatch (F : C.TerminalFlow) (q : ℕ) (E : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ b : ℝ, |b| < F.radius → F.bare b N q = C.beta N p →
    ∀ m < N,
      let r : ℝ := (C.denominator (m + 1) : ℕ) / (C.denominator m : ℕ)
      (F.vac b N q m - r ^ 4 * F.vac b N q (m + 1)) -
        (F.vac 0 N p m - r ^ 4 * F.vac 0 N p (m + 1)) ≤ E / ((C.denominator m : ℕ) : ℝ) ^ 6

/-- Errors per step add up to a bounded error per unit cell. -/
theorem vac_le_of_steps {den : ℕ → ℝ} (hden : ∀ m : ℕ, (m : ℝ) + 1 ≤ den m) (h0 : den 0 = 1)
    {v w : ℕ → ℝ} {N : ℕ} {E : ℝ} (hE : 0 ≤ E) (hv : v N = 0) (hw : w N = 0)
    (step : ∀ m < N, (v m - (den (m + 1) / den m) ^ 4 * v (m + 1)) -
      (w m - (den (m + 1) / den m) ^ 4 * w (m + 1)) ≤ E / den m ^ 6) : v 0 - w 0 ≤ 2 * E := by
  have key (n : ℕ) (hn : n ≤ N) :
      v 0 - w 0 ≤ den n ^ 4 * (v n - w n) + E * (2 - 2 / ((n : ℝ) + 1)) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := step n hn
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hd : 0 < den n := by linarith [hden n]
      have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hd.le 4)
      have h4 : den n ^ 4 * ((v n - (den (n + 1) / den n) ^ 4 * v (n + 1)) -
          (w n - (den (n + 1) / den n) ^ 4 * w (n + 1))) =
          den n ^ 4 * (v n - w n) - den (n + 1) ^ 4 * (v (n + 1) - w (n + 1)) := by
        field_simp; ring
      have h5 : den n ^ 4 * (E / den n ^ 6) = E * (1 / den n ^ 2) := by field_simp
      rw [h4, h5] at h3
      have h6 : 1 / den n ^ 2 ≤ 1 / ((n : ℝ) + 1) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (hden n) 2)
      have h7 : 1 / ((n : ℝ) + 1) ^ 2 + (2 - 2 / ((n : ℝ) + 1)) ≤ 2 - 2 / ((n : ℝ) + 1 + 1) := by
        have e : 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 1 + 1) - 1 / ((n : ℝ) + 1) ^ 2 =
            n / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1 + 1)) := by field_simp; ring
        have : 0 ≤ (n : ℝ) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1 + 1)) := by positivity
        linarith
      have h8 := mul_le_mul_of_nonneg_left (add_le_add_left h6 (2 - 2 / ((n : ℝ) + 1))) hE
      have h9 := mul_le_mul_of_nonneg_left h7 hE
      push_cast
      nlinarith
  have h := key N le_rfl
  rw [hv, hw, sub_zero, mul_zero, zero_add] at h
  have : 0 ≤ E * (2 / ((N : ℝ) + 1)) := by positivity
  linarith

theorem TerminalFlow.cellMatch (F : C.TerminalFlow) {q : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (window : F.CouplingWindow q) (vacuum : F.VacuumMatch q E) :
    C.CellMatch q (2 * E + 2 * F.error) := by
  filter_upwards [window, vacuum] with p h1 h2
  filter_upwards [h1, h2, eventually_gt_atTop 0] with N h1 h2 hN
  obtain ⟨b, hb, e⟩ := h1
  have hz : |(0 : ℝ)| < F.radius := by rw [abs_zero]; exact F.radius_pos
  have a1 := (abs_le.1 (F.cell b N q hb hN)).2
  have a2 := (abs_le.1 (F.cell 0 N p hz hN)).1
  rw [e] at a1
  rw [F.center] at a2
  have hden (m : ℕ) : (m : ℝ) + 1 ≤ ((C.denominator m : ℕ) : ℝ) := by
    have : m + 1 ≤ (C.denominator m : ℕ) := by
      induction m with
      | zero => exact (C.denominator 0).pos
      | succ m ih => exact ih.trans_lt (C.denominatorStrict (Nat.lt_succ_self m))
    exact_mod_cast this
  have := vac_le_of_steps (den := fun m => ((C.denominator m : ℕ) : ℝ)) hden
    (by exact_mod_cast F.unit) hE (F.start b N q hb hN) (F.start 0 N p hz hN) (h2 b hb e)
  linarith

/-- **The UV bound along the couplings**, from the one-torus facts of the source and the two
extensions. The bound is `U = (2 · period q)⁴ (2E + 2 error)`, at `L = period q · denominator N`. -/
theorem uvAlong_of_flow (reg : WilsonRegularity C) (F : C.TerminalFlow) {q : ℕ} {E : ℝ}
    (hE : 0 ≤ E) (window : F.CouplingWindow q) (vacuum : F.VacuumMatch q E) : C.UVAlong :=
  (uvAt_of_cellMatch reg (F.cellMatch hE window vacuum)).uvAlong

/-- The seed from the source facts, the two extensions and the descent. All but `reg` are open
or unverified. -/
theorem seedAlongCouplings_of_flow (reg : WilsonRegularity C) (F : C.TerminalFlow) {q : ℕ}
    {E : ℝ} (hE : 0 ≤ E) (window : F.CouplingWindow q) (vacuum : F.VacuumMatch q E)
    (descent : C.DescentAt (C.period q)
      ((2 * ((C.period q : ℕ) : ℝ)) ^ 4 * (2 * E + 2 * F.error))) : C.SeedAlongCouplings :=
  (seedAlongCouplings_iff_descentAt
    (uvAt_of_cellMatch reg (F.cellMatch hE window vacuum))).2 descent

end WilsonFamily
end YangMills

#print axioms YangMills.WilsonFamily.uvAt_of_cellMatch
#print axioms YangMills.WilsonFamily.TerminalFlow.trivial
#print axioms YangMills.WilsonFamily.uvAlong_of_flow
#print axioms YangMills.WilsonFamily.seedAlongCouplings_of_flow
