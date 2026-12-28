import MassGap.LocalBoxTorus
import MassGap.Sanity
import Mathlib.Probability.CondVar

/-! # What typical boundary conditions give for free

**The mass gap is not proved, and nothing here is evidence for it.** This is a limit on methods. Take the shells around a point and one
observable `f` with `|f| ≤ 1`. The *influence of shell `k`* is the change of the conditional mean of `f` when the links in shell `k` become
known, those further out being known already. Under the Gibbs measure the mean squares of these influences add up to at most `1`:

* `influence_sum_le`: for any decreasing sequence of `σ`-algebras;
* `loud_card_le`: at most `1 / ε` shells have an influence above `ε`;
* `exists_quiet`: among `K` shells there is one, and an event of probability at least `1 - 1 / (K t ^ 2)`, on which the influence is at most `t`;
* `wilson_exists_quiet`: this for the Wilson law of **every** gauge group at **every** coupling, spacing and period.

So a criterion that tests, for typical boundary conditions, one observable against one shell with everything further out held fixed is met
at some shell by every theory, with a gap or without. It cannot give a gap. The boundary conditions that are compared have to be
independent far out as well. Notes: `Infrared.md`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Infrared
open MeasureTheory Finset

section Abstract
variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The change of the conditional mean of `f` between two amounts of information. -/
def influence (μ : Measure Ω) (f : Ω → ℝ) (m m' : MeasurableSpace Ω) : Ω → ℝ := μ[f | m] - μ[f | m']

theorem memLp_of_bound {f : Ω → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1) : MemLp f 2 μ :=
  MemLp.of_bound mf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf x)

/-- Pythagoras for two nested `σ`-algebras. -/
theorem integral_influence_sq {f : Ω → ℝ} (h2 : MemLp f 2 μ) {m m' : MeasurableSpace Ω} (h : m' ≤ m) (hm : m ≤ m₀) :
    ∫ x, influence μ f m m' x ^ 2 ∂μ = ∫ x, (μ[f | m]) x ^ 2 ∂μ - ∫ x, (μ[f | m']) x ^ 2 ∂μ := by
  have hm' := h.trans hm
  have a2 : MemLp (μ[f | m]) 2 μ := h2.condExp one_le_two
  have b2 : MemLp (μ[f | m']) 2 μ := h2.condExp one_le_two
  have iab : Integrable (μ[f | m'] * μ[f | m]) μ := b2.integrable_mul a2
  have cross : ∫ x, (μ[f | m'] * μ[f | m]) x ∂μ = ∫ x, (μ[f | m']) x ^ 2 ∂μ := by
    rw [← integral_condExp hm']
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_condExp (μ := μ) (f := f) (m := m')) iab integrable_condExp,
      condExp_condExp_of_le (μ := μ) (f := f) h hm] with x h1 h3
    rw [h1, Pi.mul_apply, h3, sq]
  have e : ∀ x, influence μ f m m' x ^ 2 =
      (μ[f | m]) x ^ 2 - 2 * (μ[f | m'] * μ[f | m]) x + (μ[f | m']) x ^ 2 := fun x => by
    simp only [influence, Pi.sub_apply, Pi.mul_apply]; ring
  simp_rw [e]
  have i2 : Integrable (fun x => (μ[f | m]) x ^ 2 - 2 * (μ[f | m'] * μ[f | m]) x) μ := a2.integrable_sq.sub (iab.const_mul 2)
  rw [integral_add i2 b2.integrable_sq, integral_sub a2.integrable_sq (iab.const_mul 2),
    integral_const_mul, cross]
  ring

theorem condExp_sq_le_one {f : Ω → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1) {m : MeasurableSpace Ω} (hm : m ≤ m₀) :
    ∫ x, (μ[f | m]) x ^ 2 ∂μ ≤ 1 := by
  have h2 := memLp_of_bound (μ := μ) mf hf
  have i := h2.integrable one_le_two
  have up := condExp_mono (m := m) i (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun x => (abs_le.1 (hf x)).2)
  have lo := condExp_mono (m := m) (integrable_const (-1 : ℝ)) i (Filter.Eventually.of_forall fun x => (abs_le.1 (hf x)).1)
  rw [condExp_const hm] at up lo
  have : ∫ x, (μ[f | m]) x ^ 2 ∂μ ≤ ∫ _, (1 : ℝ) ∂μ := by
    refine integral_mono_ae (h2.condExp one_le_two (m := m)).integrable_sq (integrable_const _) ?_
    filter_upwards [up, lo] with x h1 h3
    exact (sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨h3, h1⟩)
  simpa using this

variable {F : ℕ → MeasurableSpace Ω}

/-- **The influences are square summable, with sum at most `1`.** -/
theorem influence_sum_le {f : Ω → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1) (anti : Antitone F) (le : ∀ k, F k ≤ m₀) (K : ℕ) :
    ∑ k ∈ range K, ∫ x, influence μ f (F k) (F (k + 1)) x ^ 2 ∂μ ≤ 1 := by
  have h2 := memLp_of_bound (μ := μ) mf hf
  rw [sum_congr rfl fun k _ => integral_influence_sq h2 (anti (Nat.le_succ k)) (le k),
    sum_range_sub' fun k => ∫ x, (μ[f | F k]) x ^ 2 ∂μ]
  have h0 : 0 ≤ ∫ x, (μ[f | F K]) x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  linarith [condExp_sq_le_one (μ := μ) mf hf (le 0)]

/-- **At most `1 / ε` shells have a mean square influence above `ε`**, however many shells there are. -/
theorem loud_card_le {f : Ω → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1) (anti : Antitone F) (le : ∀ k, F k ≤ m₀) (K : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    (#{k ∈ range K | ε < ∫ x, influence μ f (F k) (F (k + 1)) x ^ 2 ∂μ} : ℝ) ≤ 1 / ε := by
  set I : ℕ → ℝ := fun k => ∫ x, influence μ f (F k) (F (k + 1)) x ^ 2 ∂μ
  have I0 : ∀ k, 0 ≤ I k := fun k => integral_nonneg fun x => sq_nonneg _
  rw [le_div_iff₀ hε]
  calc (#{k ∈ range K | ε < I k} : ℝ) * ε = ∑ _k ∈ range K with ε < I _k, ε := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ range K with ε < I k, I k := sum_le_sum fun k hk => (mem_filter.1 hk).2.le
    _ ≤ ∑ k ∈ range K, I k := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => I0 k
    _ ≤ 1 := influence_sum_le mf hf anti le K

/-- **A quiet shell.** Outside an event of probability at most `1 / (K t ^ 2)`, its influence is at most `t`. -/
theorem exists_quiet {f : Ω → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ 1) (anti : Antitone F) (le : ∀ k, F k ≤ m₀) {K : ℕ}
    (hK : 0 < K) {t : ℝ} (ht : 0 < t) :
    ∃ k < K, μ.real {x | t ≤ |influence μ f (F k) (F (k + 1)) x|} ≤ 1 / (K * t ^ 2) := by
  have h2 := memLp_of_bound (μ := μ) mf hf
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨k, hk, hI⟩ : ∃ k ∈ range K, ∫ x, influence μ f (F k) (F (k + 1)) x ^ 2 ∂μ ≤ 1 / K := by
    refine exists_le_of_sum_le (nonempty_range_iff.2 hK.ne') ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_one_div_cancel K0.ne']
    exact influence_sum_le mf hf anti le K
  refine ⟨k, mem_range.1 hk, ?_⟩
  have i : Integrable (fun x => influence μ f (F k) (F (k + 1)) x ^ 2) μ :=
    ((h2.condExp one_le_two (m := F k)).sub (h2.condExp one_le_two (m := F (k + 1)))).integrable_sq
  have mk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) i (t ^ 2)
  have e : {x | t ^ 2 ≤ influence μ f (F k) (F (k + 1)) x ^ 2} = {x | t ≤ |influence μ f (F k) (F (k + 1)) x|} := by
    ext x
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, ← sq_abs (influence μ f (F k) (F (k + 1)) x)]
    exact pow_le_pow_iff_left₀ ht.le (abs_nonneg _) two_ne_zero
  rw [e] at mk
  rw [le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left (mk.trans hI) K0.le
  rw [mul_one_div_cancel K0.ne'] at this
  linarith

end Abstract

/-! ## The Wilson law -/

section Wilson
open YangMills.LocalBox
variable {g : GaugeGroup} {P D : ℕ+}

/-- What the links outside the cube of radius `r` around the cell `c` tell. -/
@[reducible] def outside (g : GaugeGroup) (P D : ℕ+) (c : Site P) (r : ℕ) : MeasurableSpace (Configuration g (P * D)) :=
  ⨆ e : {e : Site (P * D) × Axis // linkCell P D e ∉ ball c r}, MeasurableSpace.comap (fun U => U e.1) inferInstance

theorem outside_le (c : Site P) (r : ℕ) : outside g P D c r ≤ MeasurableSpace.pi :=
  iSup_le fun e => (measurable_pi_apply e.1).comap_le

theorem outside_antitone (c : Site P) : Antitone (outside g P D c) := fun r s hrs => by
  refine iSup_le fun e => ?_
  have : linkCell P D e.1 ∉ ball c r := fun h => e.2 (mem_ball.2 fun a => (mem_ball.1 h a).trans hrs)
  exact le_iSup (fun e : {e : Site (P * D) × Axis // linkCell P D e ∉ ball c r} =>
    MeasurableSpace.comap (fun U : Configuration g (P * D) => U e.1) inferInstance) ⟨e.1, this⟩

/-- **For every gauge group and at every coupling, spacing and period**: among the first `K` shells of cells around `c` there is one whose
links move the conditional mean of `f` by less than `t`, given everything further out, except with probability `1 / (K t ^ 2)`.
The free photon and `ℤ₂` satisfy this as well, so it has no infrared content. -/
theorem wilson_exists_quiet (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (c : Site P)
    {f : Configuration g (P * D) → ℝ} (mf : Measurable f) (hf : ∀ U, |f U| ≤ 1) {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : 0 < t) :
    ∃ k < K, (wilsonLaw g (P * D) β haar).real {U | t ≤ |influence (wilsonLaw g (P * D) β haar) f
      (outside g P D c k) (outside g P D c (k + 1)) U|} ≤ 1 / (K * t ^ 2) := by
  haveI := Sanity.wilsonLaw_isProbability (g := g) (P * D) β haar
  exact exists_quiet mf hf (outside_antitone c) (outside_le c) hK ht

end Wilson
end YangMills.Infrared

#print axioms YangMills.Infrared.loud_card_le
#print axioms YangMills.Infrared.wilson_exists_quiet
