import YangMills.Target
import SylInd

/-!
# Track J: the structure `WilsonLike`

`WilsonLike Z` collects facts about a family `Z β a b c d` of box partition functions that hold for
Wilson's lattice gauge theory with any gauge group (`YangMills/TrackJ/Wilson.lean`):

* `symSpec`: axis symmetry and a transfer spectrum in every direction (`Syl.SymSpec`), `β ≥ 0`;
* `laplace`: `Z β a b c d = ∫ exp (-β s) dν(s)`, `ν` a probability measure on `[0, 12·abcd]`;
* `strong`: the Dobrushin strong-coupling bound, verbatim `Dob.Seed.seed0_bound`.

The other properties one would list (positivity, `Z ≤ 1`, the volume lower bound, `Z 0 = 1`,
monotonicity, log-convexity, analyticity in `β`) are derived here from `laplace`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace YangMills.TrackJ

/-- A coupling-dependent family of box partition functions. -/
abbrev Family := ℝ → ℕ → ℕ → ℕ → ℕ → ℝ

/-- The rectangular defect of an abstract family, `2 log Z(L × (2L)³) − log Z((2L)⁴)`. -/
def defectOf (Z : Family) (β : ℝ) (L : ℕ) : ℝ :=
  2 * Real.log (Z β L (2 * L) (2 * L) (2 * L)) -
    Real.log (Z β (2 * L) (2 * L) (2 * L) (2 * L))

/-- `SeedAt` for an abstract family. -/
def SeedAtOf (Z : Family) (β : ℝ) (L : ℕ) : Prop := 256 ≤ L ∧ defectOf Z β L ≤ 0.058

/-- `SU2AllCouplings` (T2) for an abstract family. -/
def AllCouplingsOf (Z : Family) : Prop := ∀ β, 0 ≤ β → ∃ L, SeedAtOf Z β L

/-- `SU2ScalingSeed` (T3) for an abstract family. -/
def ScalingSeedOf (Z : Family) : Prop :=
  ∃ K β₀ : ℝ, 0 < K ∧ 0 < β₀ ∧ ∀ β, β₀ ≤ β →
    ∃ L : ℕ, SeedAtOf Z β L ∧ (L : ℝ) ≤ K * twoLoopLength β

/-- `Z β a b c d` is the Laplace transform of a probability measure on `[0, 12·abcd]`. -/
def IsLaplace (z : ℝ → ℝ) (M : ℝ) : Prop :=
  ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ s ∂ν, 0 ≤ s ∧ s ≤ M) ∧
    ∀ β, z β = ∫ s, Real.exp (-(β * s)) ∂ν

/-- Facts shared by every Wilson lattice gauge theory. -/
structure WilsonLike (Z : Family) : Prop where
  symSpec : ∀ β, 0 ≤ β → Syl.SymSpec (Z β)
  laplace : ∀ a b c d : ℕ, IsLaplace (fun β => Z β a b c d) (12 * ((a * b * c * d : ℕ) : ℝ))
  strong : ∀ (β s : ℝ) (R L : ℕ), 0 ≤ β → 1 ≤ s → 18 * β * s < 1 → 2 ≤ R → 2 * R + 1 ≤ L →
    |defectOf Z β L| ≤ 6 * (2 * L : ℝ) ^ 4 * (8 * (s⁻¹) ^ (R - 1)) * β

/-! ## An extensive factor does not change the defect -/

/-- Multiplying `Z` by `exp (-c(β)·abcd)` leaves the defect unchanged. -/
theorem defectOf_extensive (Z : Family) (c : ℝ → ℝ) (β : ℝ) (L : ℕ)
    (h1 : Z β L (2 * L) (2 * L) (2 * L) ≠ 0) (h2 : Z β (2 * L) (2 * L) (2 * L) (2 * L) ≠ 0) :
    defectOf (fun β a b c' d => Real.exp (-(c β * ((a * b * c' * d : ℕ) : ℝ))) * Z β a b c' d) β L
      = defectOf Z β L := by
  unfold defectOf
  simp only
  rw [Real.log_mul (Real.exp_pos _).ne' h1, Real.log_mul (Real.exp_pos _).ne' h2, Real.log_exp,
    Real.log_exp]
  push_cast
  ring

/-! ## Consequences of the Laplace representation -/

section Laplace

variable {z : ℝ → ℝ} {M : ℝ}

theorem IsLaplace.integrable {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ᵐ s ∂ν, 0 ≤ s ∧ s ≤ M) (β : ℝ) : Integrable (fun s => Real.exp (-(β * s))) ν := by
  refine Integrable.of_bound (by fun_prop) (Real.exp (|β| * M)) ?_
  filter_upwards [h] with s hs
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc -(β * s) ≤ |β * s| := neg_le_abs _
    _ = |β| * s := by rw [abs_mul, abs_of_nonneg hs.1]
    _ ≤ |β| * M := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)

theorem IsLaplace.zero (h : IsLaplace z M) : z 0 = 1 := by
  obtain ⟨ν, _, _, hz⟩ := h
  simp [hz]

theorem IsLaplace.antitone (h : IsLaplace z M) : Antitone z := by
  obtain ⟨ν, _, hs, hz⟩ := h
  intro a b hab
  rw [hz a, hz b]
  refine integral_mono_ae (IsLaplace.integrable hs b) (IsLaplace.integrable hs a) ?_
  filter_upwards [hs] with s h
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hab h.1))

theorem IsLaplace.le_one (h : IsLaplace z M) {β : ℝ} (hβ : 0 ≤ β) : z β ≤ 1 :=
  h.zero ▸ h.antitone hβ

/-- The volume lower bound `exp (-β M) ≤ Z`. -/
theorem IsLaplace.lower (h : IsLaplace z M) {β : ℝ} (hβ : 0 ≤ β) : Real.exp (-(β * M)) ≤ z β := by
  obtain ⟨ν, _, hs, hz⟩ := h
  rw [hz β]
  calc Real.exp (-(β * M)) = ∫ _s, Real.exp (-(β * M)) ∂ν := by simp
    _ ≤ _ := by
      refine integral_mono_ae (integrable_const _) (IsLaplace.integrable hs β) ?_
      filter_upwards [hs] with s h
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h.2 hβ))

theorem IsLaplace.pos (h : IsLaplace z M) (β : ℝ) : 0 < z β := by
  obtain ⟨ν, _, hs, hz⟩ := h
  rw [hz β]
  exact integral_exp_pos (IsLaplace.integrable hs β)

/-- `Z` is real-analytic in `β`, on the whole line. -/
theorem IsLaplace.analytic (h : IsLaplace z M) (β : ℝ) : AnalyticAt ℝ z β := by
  obtain ⟨ν, _, hs, hz⟩ := h
  have e : z = ProbabilityTheory.mgf (fun s => -s) ν := by
    funext t
    rw [hz t]
    simp only [ProbabilityTheory.mgf, mul_neg]
  have hset : ProbabilityTheory.integrableExpSet (fun s : ℝ => -s) ν = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    have := IsLaplace.integrable hs t
    simpa only [ProbabilityTheory.integrableExpSet, Set.mem_setOf_eq, mul_neg] using this
  rw [e]
  exact ProbabilityTheory.analyticAt_mgf (by rw [hset]; simp)

/-- `log Z` is convex in `β` (Hölder). -/
theorem IsLaplace.logConvex (h : IsLaplace z M) :
    ConvexOn ℝ Set.univ (fun β => Real.log (z β)) := by
  have hpos := h.pos
  obtain ⟨ν, _, hs, hz⟩ := h
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hpq : (1 / a).HolderConjugate (1 / b) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ ha]; linarith, by simpa using hab⟩
  have hmem : ∀ (t c : ℝ), 0 < c →
      MemLp (fun s => Real.exp (-(t * s)) ^ c) (ENNReal.ofReal (1 / c)) ν := by
    intro t c _
    refine MemLp.of_bound (C := Real.exp (|c * t| * M)) ?_ ?_
    · exact (by fun_prop : Measurable fun s : ℝ => Real.exp (-(t * s)) ^ c).aestronglyMeasurable
    · filter_upwards [hs] with s h
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _), ← Real.exp_mul,
        Real.exp_le_exp]
      calc -(t * s) * c = -(c * t * s) := by ring
        _ ≤ |c * t * s| := neg_le_abs _
        _ = |c * t| * s := by rw [abs_mul, abs_of_nonneg h.1]
        _ ≤ _ := mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hpq
    (f := fun s => Real.exp (-(x * s)) ^ a) (g := fun s => Real.exp (-(y * s)) ^ b)
    (Filter.Eventually.of_forall fun s => (Real.rpow_pos_of_pos (Real.exp_pos _) _).le)
    (Filter.Eventually.of_forall fun s => (Real.rpow_pos_of_pos (Real.exp_pos _) _).le)
    (hmem x a ha) (hmem y b hb)
  have e1 : ∀ (t c : ℝ), 0 < c → (∫ s, (Real.exp (-(t * s)) ^ c) ^ (1 / c) ∂ν) = z t := by
    intro t c hc
    rw [hz t]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only
    rw [← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel hc.ne', Real.rpow_one]
  have e2 : (∫ s, Real.exp (-(x * s)) ^ a * Real.exp (-(y * s)) ^ b ∂ν) = z (a * x + b * y) := by
    rw [hz]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1; ring
  rw [e1 x a ha, e1 y b hb, e2, one_div_one_div, one_div_one_div] at key
  calc Real.log (z (a * x + b * y)) ≤ Real.log (z x ^ a * z y ^ b) :=
        Real.log_le_log (hpos _) key
    _ = a * Real.log (z x) + b * Real.log (z y) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos (hpos x) _).ne'
          (Real.rpow_pos_of_pos (hpos y) _).ne', Real.log_rpow (hpos x), Real.log_rpow (hpos y)]

end Laplace

/-- The properties of a `WilsonLike` family that follow from its Laplace representation, together:
normalisation, `exp (-12 β V) ≤ Z ≤ 1`, and `log Z` antitone, convex and analytic in `β`. -/
theorem WilsonLike.elementary {Z : Family} (h : WilsonLike Z) (a b c d : ℕ) :
    Z 0 a b c d = 1 ∧ (∀ β, 0 < Z β a b c d) ∧
    (∀ β, 0 ≤ β → Z β a b c d ≤ 1 ∧ Real.exp (-(β * (12 * ((a * b * c * d : ℕ) : ℝ)))) ≤ Z β a b c d) ∧
    Antitone (fun β => Real.log (Z β a b c d)) ∧
    ConvexOn ℝ Set.univ (fun β => Real.log (Z β a b c d)) ∧
    ∀ β, AnalyticAt ℝ (fun β => Real.log (Z β a b c d)) β := by
  have hl := h.laplace a b c d
  exact ⟨hl.zero, hl.pos, fun β hβ => ⟨hl.le_one hβ, hl.lower hβ⟩,
    fun x y hxy => Real.log_le_log (hl.pos y) (hl.antitone hxy), hl.logConvex,
    fun β => (hl.analytic β).log (hl.pos β)⟩

/-- `log Z` per unit length is antitone in the length of the box (sides `≥ 2`). -/
theorem WilsonLike.freeEnergy_antitone {Z : Family} (h : WilsonLike Z) {β : ℝ} (hβ : 0 ≤ β)
    {m n b c d : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    Real.log (Z β n b c d) / n ≤ Real.log (Z β m b c d) / m := by
  have := ((h.symSpec β hβ).spec b c d hb hc hd).log_le hm hmn
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ hn]
  calc _ ≤ _ := this
    _ = _ := by ring

end YangMills.TrackJ
