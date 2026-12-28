import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Track U: a norm in which exact blocking contracts

A plaquette weight is a continuous `f : G → ℝ` on a compact group with `∫ f = 1` (Haar).
The norm is the sup norm of `f - 1`; the strong coupling fixed point is `f = 1`.

* `decimation`: integrating out the link shared by two plaquettes gives the convolution of their
  weights at the product holonomy. In two dimensions this is the whole blocking step, and it is
  exact: a block of `n + 1` plaquettes carries the weight `cpow μ f n`.
* `doeblin`: `‖f * g - 1‖ ≤ (1 - inf g) ‖f - 1‖`. The factor is `< 1` for every positive weight.
* `twoD_contraction`, `twoD_flow`: the two-dimensional flow reaches `1` from every weight,
  geometrically. No property of the group is used, as it must be: 2D `U(1)` confines too.
* `mkStep_bound`, `mk4_contract`: for the hierarchical (Migdal–Kadanoff) step
  `f ↦ (f^p / ∫ f^p)^{* q}` the same norm gives an explicit one-step inequality; for `p = q = 4`
  (dimension 4, scale 2) it is a contraction by `0.64` once `‖f - 1‖ ≤ 1/20`.
  This is a strong coupling statement and holds for every group.

`continuous_conv` follows Track F's proof.
-/

set_option autoImplicit false

open MeasureTheory

noncomputable section

namespace YangMills.TrackU

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable (μ : Measure G)

/-- Convolution. -/
def conv (g h : G → ℝ) (z : G) : ℝ := ∫ x, g x * h (x⁻¹ * z) ∂μ

/-- `cpow μ f n` is the `(n+1)`-fold convolution of `f`. -/
def cpow (f : G → ℝ) : ℕ → G → ℝ
  | 0 => f
  | n + 1 => conv μ (cpow f n) f

variable [IsProbabilityMeasure μ]

omit [Group G] [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem integrable_of_cont {φ : G → ℝ} (h : Continuous φ) : Integrable φ μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact Integrable.of_bound h.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC x trivial)

theorem continuous_conv {g h : G → ℝ} (hg : Continuous g) (hh : Continuous h) :
    Continuous (conv μ g h) := by
  have hF : Continuous fun p : G × G => g p.2 * h (p.2⁻¹ * p.1) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine continuous_of_dominated (bound := fun _ => C) (fun z => ?_) (fun z => ?_)
    (integrable_const _) ?_
  · exact (by fun_prop : Continuous fun x => g x * h (x⁻¹ * z)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => hC (z, x) trivial
  · exact Filter.Eventually.of_forall fun x => by fun_prop

theorem continuous_cpow {f : G → ℝ} (hf : Continuous f) (n : ℕ) : Continuous (cpow μ f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact continuous_conv μ ih hf

variable [μ.IsMulLeftInvariant]

omit [CompactSpace G] [SecondCountableTopology G] [IsProbabilityMeasure μ] in
/-- **Decimation is exact.** Integrating out the link `v` shared by two plaquettes with
holonomies `a v` and `v⁻¹ b` leaves one plaquette with holonomy `a b` and the convolved weight. -/
theorem decimation (f g : G → ℝ) (a b : G) :
    ∫ v, f (a * v) * g (v⁻¹ * b) ∂μ = conv μ f g (a * b) := by
  have h := integral_mul_left_eq_self (μ := μ) (fun x => f x * g (x⁻¹ * (a * b))) a
  rw [conv, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  show f (a * v) * g (v⁻¹ * b) = f (a * v) * g ((a * v)⁻¹ * (a * b))
  congr 2
  group

variable [μ.IsMulRightInvariant] [μ.IsInvInvariant]

omit [CompactSpace G] [SecondCountableTopology G] [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] in
theorem integral_inv_mul (φ : G → ℝ) (z : G) : ∫ x, φ (x⁻¹ * z) ∂μ = ∫ x, φ x ∂μ := by
  rw [integral_inv_eq_self (fun x => φ (x * z)) μ, integral_mul_right_eq_self]

omit [SecondCountableTopology G] [μ.IsMulLeftInvariant] in
/-- **The contraction.** If `g ≥ m` everywhere and both weights are normalized, then
`|f * g - 1| ≤ (1 - m) sup|f - 1|`. -/
theorem doeblin {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf1 : ∫ x, f x ∂μ = 1) (hg1 : ∫ x, g x ∂μ = 1) {m ε : ℝ} (hm : ∀ x, m ≤ g x)
    (hε : ∀ x, |f x - 1| ≤ ε) (z : G) : |conv μ f g z - 1| ≤ (1 - m) * ε := by
  have c1 : Continuous fun x => (f x - 1) * (g (x⁻¹ * z) - m) := by fun_prop
  have c2 : Continuous fun x => g (x⁻¹ * z) := by fun_prop
  have c3 : Continuous fun x => f x * g (x⁻¹ * z) := by fun_prop
  have e : conv μ f g z - 1 = ∫ x, (f x - 1) * (g (x⁻¹ * z) - m) ∂μ := by
    have h1 : ∀ x, (f x - 1) * (g (x⁻¹ * z) - m)
        = f x * g (x⁻¹ * z) - m * f x - g (x⁻¹ * z) + m := fun x => by ring
    simp_rw [h1]
    have I1 : Integrable (fun x => f x * g (x⁻¹ * z)) μ := integrable_of_cont μ c3
    have I2 : Integrable (fun x => m * f x) μ := integrable_of_cont μ (by fun_prop)
    have I3 : Integrable (fun x => g (x⁻¹ * z)) μ := integrable_of_cont μ c2
    rw [integral_add (f := fun x => f x * g (x⁻¹ * z) - m * f x - g (x⁻¹ * z))
        (g := fun _ => m) ((I1.sub I2).sub I3) (integrable_const _),
      integral_sub (f := fun x => f x * g (x⁻¹ * z) - m * f x) (I1.sub I2) I3,
      integral_sub I1 I2, integral_const_mul, hf1, integral_inv_mul μ g z, hg1]
    simp [conv]
    ring
  have e2 : ∫ x, ε * (g (x⁻¹ * z) - m) ∂μ = (1 - m) * ε := by
    rw [integral_const_mul, integral_sub (integrable_of_cont μ c2) (integrable_const _),
      integral_inv_mul μ g z, hg1]
    simp; ring
  rw [e, ← e2]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono (integrable_of_cont μ c1).abs (integrable_of_cont μ (by fun_prop)) fun x => ?_)
  show |(f x - 1) * (g (x⁻¹ * z) - m)| ≤ ε * (g (x⁻¹ * z) - m)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hm _))]
  exact mul_le_mul_of_nonneg_right (hε x) (sub_nonneg.2 (hm _))

omit [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
/-- Convolution preserves the normalization. -/
theorem integral_conv {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ z, conv μ f g z ∂μ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  have hF : Continuous fun p : G × G => f p.2 * g (p.2⁻¹ * p.1) := by fun_prop
  have hI : Integrable (fun p : G × G => f p.2 * g (p.2⁻¹ * p.1)) (μ.prod μ) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    exact Integrable.of_bound hF.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => hC x trivial)
  unfold conv
  rw [integral_integral_swap hI]
  simp_rw [integral_const_mul]
  have : ∀ x : G, ∫ z, g (x⁻¹ * z) ∂μ = ∫ z, g z ∂μ :=
    fun x => integral_mul_left_eq_self (μ := μ) g x⁻¹
  simp_rw [this]
  rw [integral_mul_const]

omit [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
theorem integral_cpow {f : G → ℝ} (hf : Continuous f) (hf1 : ∫ x, f x ∂μ = 1) (n : ℕ) :
    ∫ z, cpow μ f n z ∂μ = 1 := by
  induction n with
  | zero => exact hf1
  | succ n ih =>
    show ∫ z, conv μ (cpow μ f n) f z ∂μ = 1
    rw [integral_conv μ (continuous_cpow μ hf n) hf, ih, hf1, one_mul]

/-- **Exact contraction in two dimensions.** A block of `n + 1` plaquettes has a weight within
`(1 - m)^n ε` of the strong coupling fixed point, where `m ≤ f` and `|f - 1| ≤ ε`. -/
theorem twoD_contraction {f : G → ℝ} (hf : Continuous f) (hf1 : ∫ x, f x ∂μ = 1) {m ε : ℝ}
    (hm : ∀ x, m ≤ f x) (hε : ∀ x, |f x - 1| ≤ ε) (n : ℕ) (z : G) :
    |cpow μ f n z - 1| ≤ (1 - m) ^ n * ε := by
  induction n generalizing z with
  | zero => simpa [cpow] using hε z
  | succ n ih =>
    have := doeblin μ (continuous_cpow μ hf n) hf (integral_cpow μ hf hf1 n) hf1 hm ih z
    calc |cpow μ f (n + 1) z - 1| ≤ (1 - m) * ((1 - m) ^ n * ε) := this
      _ = (1 - m) ^ (n + 1) * ε := by ring

/-- **The two-dimensional flow reaches strong coupling from every positive weight.** -/
theorem twoD_flow {f : G → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (hf1 : ∫ x, f x ∂μ = 1) :
    ∃ θ C : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ n z, |cpow μ f n z - 1| ≤ C * θ ^ n := by
  obtain ⟨x0, -, hx0⟩ := isCompact_univ.exists_isMinOn ⟨(1 : G), trivial⟩ hf.continuousOn
  have hc : Continuous fun x => |f x - 1| := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hm : ∀ x, f x0 ≤ f x := fun x => hx0 (Set.mem_univ x)
  have hle : f x0 ≤ 1 := by
    calc f x0 = ∫ _x, f x0 ∂μ := by simp
      _ ≤ ∫ x, f x ∂μ := integral_mono (integrable_const _) (integrable_of_cont μ hf) hm
      _ = 1 := hf1
  refine ⟨1 - f x0, C, by linarith, by linarith [hf0 x0], fun n z => ?_⟩
  have := twoD_contraction μ hf hf1 hm (ε := C)
    (fun x => by simpa using hC x trivial) n z
  linarith

/-! ### The hierarchical step -/

/-- The bond-moved weight `f^p / ∫ f^p`. -/
def bondMove (p : ℕ) (f : G → ℝ) (x : G) : ℝ := f x ^ p / ∫ y, f y ^ p ∂μ

/-- The hierarchical step: bond moving with power `p`, then the exact merge of `q + 1` plaquettes. -/
def mkStep (p q : ℕ) (f : G → ℝ) : G → ℝ := cpow μ (bondMove μ p f) q

omit [Group G] [IsTopologicalGroup G] [SecondCountableTopology G] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
theorem bondMove_bounds {f : G → ℝ} (hf : Continuous f) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1)
    (hε : ∀ x, |f x - 1| ≤ ε) (p : ℕ) :
    Continuous (bondMove μ p f) ∧ ∫ x, bondMove μ p f x ∂μ = 1 ∧
      ∀ x, ((1 - ε) / (1 + ε)) ^ p ≤ bondMove μ p f x ∧
        bondMove μ p f x ≤ ((1 + ε) / (1 - ε)) ^ p := by
  have lo : ∀ x, 1 - ε ≤ f x := fun x => by linarith [(abs_le.1 (hε x)).1]
  have hi : ∀ x, f x ≤ 1 + ε := fun x => by linarith [(abs_le.1 (hε x)).2]
  have hlo : (0 : ℝ) < 1 - ε := by linarith
  have plo : ∀ x, (1 - ε) ^ p ≤ f x ^ p := fun x => pow_le_pow_left₀ hlo.le (lo x) p
  have phi : ∀ x, f x ^ p ≤ (1 + ε) ^ p :=
    fun x => pow_le_pow_left₀ (hlo.le.trans (lo x)) (hi x) p
  have cp : Continuous fun x => f x ^ p := by fun_prop
  have Ilo : (1 - ε) ^ p ≤ ∫ y, f y ^ p ∂μ := by
    calc (1 - ε) ^ p = ∫ _y, (1 - ε) ^ p ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const _) (integrable_of_cont μ cp) plo
  have Ihi : ∫ y, f y ^ p ∂μ ≤ (1 + ε) ^ p := by
    calc ∫ y, f y ^ p ∂μ ≤ ∫ _y, (1 + ε) ^ p ∂μ :=
          integral_mono (integrable_of_cont μ cp) (integrable_const _) phi
      _ = _ := by simp
  have Ipos : 0 < ∫ y, f y ^ p ∂μ := lt_of_lt_of_le (pow_pos hlo p) Ilo
  refine ⟨by unfold bondMove; fun_prop, ?_, fun x => ⟨?_, ?_⟩⟩
  · unfold bondMove
    rw [integral_div, div_self Ipos.ne']
  · rw [div_pow, bondMove]
    exact div_le_div₀ (hlo.le.trans (lo x) |> fun h => pow_nonneg h p) (plo x) Ipos Ihi
  · rw [div_pow, bondMove]
    exact div_le_div₀ (by positivity) (phi x) (pow_pos hlo p) Ilo

/-- **The one-step inequality for the hierarchical model.** With `ρ = (1 + ε)/(1 - ε)` and
`sup|f - 1| ≤ ε < 1`:  `sup|Φ f - 1| ≤ (1 - ρ^{-p})^q (ρ^p - 1)`. -/
theorem mkStep_bound {f : G → ℝ} (hf : Continuous f) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1)
    (hε : ∀ x, |f x - 1| ≤ ε) (p q : ℕ) (z : G) :
    |mkStep μ p q f z - 1| ≤
      (1 - ((1 - ε) / (1 + ε)) ^ p) ^ q * (((1 + ε) / (1 - ε)) ^ p - 1) := by
  obtain ⟨hc, hn, hb⟩ := bondMove_bounds μ hf h0 h1 hε p
  have hlo : (0 : ℝ) < 1 - ε := by linarith
  set r := ((1 - ε) / (1 + ε)) ^ p with hr
  set R := ((1 + ε) / (1 - ε)) ^ p with hR
  have hrR : r * R = 1 := by
    rw [hr, hR, ← mul_pow]
    have : (1 - ε) / (1 + ε) * ((1 + ε) / (1 - ε)) = 1 := by field_simp
    rw [this, one_pow]
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by
    rw [hr]
    exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  have hR1 : 1 - r ≤ R - 1 := by nlinarith
  refine twoD_contraction μ hc hn (fun x => (hb x).1) (fun x => ?_) q z
  rw [abs_le]
  exact ⟨by linarith [(hb x).1], by linarith [(hb x).2]⟩

/-- **Dimension 4, scale 2** (`p = 4`, four plaquettes merged): a contraction by `0.64` on the
ball `sup|f - 1| ≤ 1/20`, for every compact group. -/
theorem mk4_contract {f : G → ℝ} (hf : Continuous f) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 20)
    (hε : ∀ x, |f x - 1| ≤ ε) (z : G) : |mkStep μ 4 3 f z - 1| ≤ 0.64 * ε := by
  refine (mkStep_bound μ hf h0 (by linarith) hε 4 3 z).trans ?_
  have hp : (0 : ℝ) < 1 + ε := by linarith
  have hq : (0 : ℝ) < 1 - ε := by linarith
  have a1 : 1 - ((1 - ε) / (1 + ε)) ^ 4 ≤ 8 * ε := by
    rw [div_pow, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    have : (1 - ε) ^ 4 - (1 - 8 * ε) * (1 + ε) ^ 4
        = ε ^ 2 * (32 + 40 * ε + 32 * ε ^ 2 + 8 * ε ^ 3) := by ring
    have h : 0 ≤ ε ^ 2 * (32 + 40 * ε + 32 * ε ^ 2 + 8 * ε ^ 3) := by positivity
    linarith
  have a0 : 0 ≤ 1 - ((1 - ε) / (1 + ε)) ^ 4 :=
    sub_nonneg.2 (pow_le_one₀ (by positivity) ((div_le_one hp).2 (by linarith)))
  have a2 : ((1 + ε) / (1 - ε)) ^ 4 - 1 ≤ 10 * ε := by
    rw [div_pow, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    have : (10 * ε + 1) * (1 - ε) ^ 4 - (1 + ε) ^ 4
        = 2 * ε * (1 - 20 * ε) + ε ^ 3 * (52 - 40 * ε + 10 * ε ^ 2) := by ring
    have h : 0 ≤ 2 * ε * (1 - 20 * ε) + ε ^ 3 * (52 - 40 * ε + 10 * ε ^ 2) := by
      have : 0 ≤ 1 - 20 * ε := by linarith
      have : 0 ≤ 52 - 40 * ε + 10 * ε ^ 2 := by nlinarith
      positivity
    linarith
  have a3 : 0 ≤ ((1 + ε) / (1 - ε)) ^ 4 - 1 :=
    sub_nonneg.2 (one_le_pow₀ ((one_le_div hq).2 (by linarith)))
  calc (1 - ((1 - ε) / (1 + ε)) ^ 4) ^ 3 * (((1 + ε) / (1 - ε)) ^ 4 - 1)
      ≤ (8 * ε) ^ 3 * (10 * ε) := by gcongr
    _ = 5120 * ε ^ 3 * ε := by ring
    _ ≤ 5120 * (1 / 20) ^ 3 * ε := by gcongr
    _ = 0.64 * ε := by norm_num

end YangMills.TrackU

#print axioms YangMills.TrackU.decimation
#print axioms YangMills.TrackU.twoD_flow
#print axioms YangMills.TrackU.mk4_contract
