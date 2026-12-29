import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Track F: the Migdal–Kadanoff flow on a compact group

A plaquette weight is a positive continuous `f : G → ℝ`. One Migdal–Kadanoff step with scale
factor `b` is `f ↦ (f^ζ)^{* b²} / (∫ f^ζ)^{b²}`; in dimension `d` the bond moving power is
`ζ = b^(d-2)`. On normalized character coefficients the convolution is `ĉ ↦ ĉ^{b²}`.

The control is a lower bound on second differences of `log f` along conjugates of a one-parameter
subgroup `γ`:  `Curv γ f κ : log f(kx) + log f(k⁻¹x) - 2 log f(x) ≥ -κ s²`, `k = u γ(s) u⁻¹`.

* taking the power `ζ` multiplies `κ` by `ζ`;
* `m`-fold convolution divides `κ` by `m`, and gains a further factor `1 - exp(-2κπ²)`
  (Jensen, plus: the Haar average of a second difference vanishes).

So in `d ≤ 4` the constant `κ` decreases geometrically and every weight flows to `1`.
Nothing here distinguishes abelian from non-abelian `G`.
The theorem is due to Ito (PRL 55 (1985) 558) and Müller–Schiemann (CMP 97 (1985) 605; LMP 15
(1988) 289); we had no access to their proofs, and the argument below was found independently.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory

noncomputable section

namespace YangMills.TrackF

/-- A one-parameter subgroup whose conjugates of parameter `|s| ≤ π` cover the group.
(Constructed for SU(2) and U(1) in `Groups.lean`; it is data, not an assumption there.) -/
structure MaxTorus (G : Type*) [Group G] where
  γ : ℝ → G
  map_add : ∀ s t, γ (s + t) = γ s * γ t
  cover : ∀ k : G, ∃ u : G, ∃ s : ℝ, |s| ≤ Real.pi ∧ k = u * γ s * u⁻¹

variable {G : Type*} [Group G]

/-- Second differences of `log f` are at least `-κ s²`. -/
def Curv (T : MaxTorus G) (f : G → ℝ) (κ : ℝ) : Prop :=
  ∀ (u : G) (s : ℝ) (x : G), -(κ * s ^ 2) ≤
    Real.log (f (u * T.γ s * u⁻¹ * x)) + Real.log (f (u * T.γ (-s) * u⁻¹ * x))
      - 2 * Real.log (f x)

theorem Curv.mono {T : MaxTorus G} {f : G → ℝ} {κ κ' : ℝ} (h : Curv T f κ) (hk : κ ≤ κ') :
    Curv T f κ' := fun u s x => by
  have := h u s x
  nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg s)]

theorem Curv.pow {T : MaxTorus G} {f : G → ℝ} {κ : ℝ} (h : Curv T f κ) (m : ℕ) :
    Curv T (fun x => f x ^ m) (m * κ) := fun u s x => by
  have := mul_le_mul_of_nonneg_left (h u s x) (Nat.cast_nonneg (α := ℝ) m)
  simp only [Real.log_pow]
  nlinarith

theorem Curv.div_const {T : MaxTorus G} {f : G → ℝ} {κ c : ℝ} (h : Curv T f κ)
    (hf : ∀ x, 0 < f x) (hc : 0 < c) : Curv T (fun x => f x / c) κ := fun u s x => by
  have := h u s x
  simp only [Real.log_div (hf _).ne' hc.ne']
  linarith

variable [TopologicalSpace G] [CompactSpace G]

/-- **Oscillation.** Look at a maximum of `log f`. -/
theorem Curv.osc {T : MaxTorus G} {f : G → ℝ} {κ : ℝ} (h : Curv T f κ) (hκ : 0 ≤ κ)
    (hc : Continuous f) (hf : ∀ x, 0 < f x) (x y : G) :
    Real.log (f x) - Real.log (f y) ≤ κ * Real.pi ^ 2 := by
  have hL : Continuous fun x => Real.log (f x) := hc.log fun x => (hf x).ne'
  obtain ⟨x0, -, hx0⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : G), trivial⟩ hL.continuousOn
  have hmax : ∀ z, Real.log (f z) ≤ Real.log (f x0) := fun z => hx0 (Set.mem_univ z)
  obtain ⟨u, s, hs, hk⟩ := T.cover (y * x0⁻¹)
  have h1 := h u s x0
  rw [← hk, inv_mul_cancel_right] at h1
  have h2 := hmax (u * T.γ (-s) * u⁻¹ * x0)
  have h3 := hmax x
  have h4 : s ^ 2 ≤ Real.pi ^ 2 := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
  nlinarith [mul_le_mul_of_nonneg_left h4 hκ]

variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

section conv

variable (μ : Measure G)

/-- Convolution. -/
def conv (g h : G → ℝ) (z : G) : ℝ := ∫ x, g x * h (x⁻¹ * z) ∂μ

variable [IsProbabilityMeasure μ]

theorem integrable_of_cont {φ : G → ℝ} (h : Continuous φ) : Integrable φ μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact Integrable.of_bound h.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC x trivial)

theorem integral_pos_of_cont {φ : G → ℝ} (h : Continuous φ) (hp : ∀ x, 0 < φ x) :
    0 < ∫ x, φ x ∂μ := by
  obtain ⟨x0, -, hx0⟩ := isCompact_univ.exists_isMinOn ⟨(1 : G), trivial⟩ h.continuousOn
  calc 0 < φ x0 := hp x0
    _ = ∫ _x, φ x0 ∂μ := by simp
    _ ≤ _ := integral_mono (integrable_const _) (integrable_of_cont μ h) fun x => hx0 (Set.mem_univ x)

theorem continuous_conv {g h : G → ℝ} (hg : Continuous g) (hh : Continuous h) :
    Continuous (conv μ g h) := by
  have hF : Continuous fun p : G × G => g p.2 * h (p.2⁻¹ * p.1) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine continuous_of_dominated (bound := fun _ => C) (fun z => ?_) (fun z => ?_)
    (integrable_const _) ?_
  · exact (by fun_prop : Continuous fun x => g x * h (x⁻¹ * z)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => hC (z, x) trivial
  · exact Filter.Eventually.of_forall fun x => by fun_prop

theorem conv_pos {g h : G → ℝ} (hg : Continuous g) (hh : Continuous h) (hg0 : ∀ x, 0 < g x)
    (hh0 : ∀ x, 0 < h x) (z : G) : 0 < conv μ g h z :=
  integral_pos_of_cont μ (by fun_prop) fun x => mul_pos (hg0 _) (hh0 _)

/-- Jensen, in the form used here: if `w ≥ 0`, then `∫ w e^T ≥ (∫ w) exp(∫ w T / ∫ w)`. -/
theorem jensen {w T : G → ℝ} (hw : Continuous w) (hT : Continuous T) (hw0 : ∀ x, 0 < w x) :
    (∫ x, w x * T x ∂μ) / (∫ x, w x ∂μ) ≤
      Real.log (∫ x, w x * Real.exp (T x) ∂μ) - Real.log (∫ x, w x ∂μ) := by
  set Z := ∫ x, w x ∂μ
  have hZ : 0 < Z := integral_pos_of_cont μ hw hw0
  set A := (∫ x, w x * T x ∂μ) / Z
  have hA : ∫ x, w x * T x ∂μ = A * Z := by simp only [A]; field_simp
  have key : Real.exp A * Z ≤ ∫ x, w x * Real.exp (T x) ∂μ := by
    have h1 : ∫ x, Real.exp A * (w x * T x + (1 - A) * w x) ∂μ = Real.exp A * Z := by
      rw [integral_const_mul, integral_add (integrable_of_cont μ (by fun_prop))
        (integrable_of_cont μ (by fun_prop)), integral_const_mul, hA]
      ring
    rw [← h1]
    refine integral_mono (integrable_of_cont μ (by fun_prop))
      (integrable_of_cont μ (by fun_prop)) fun x => ?_
    have h2 : T x - A + 1 ≤ Real.exp (T x - A) := Real.add_one_le_exp _
    have h3 : Real.exp (T x) = Real.exp A * Real.exp (T x - A) := by
      rw [← Real.exp_add]; ring_nf
    have := mul_le_mul_of_nonneg_left h2 (mul_pos (Real.exp_pos A) (hw0 x)).le
    simp only [h3]
    nlinarith
  have := Real.log_le_log (mul_pos (Real.exp_pos A) hZ) key
  rw [Real.log_mul (Real.exp_pos A).ne' hZ.ne', Real.log_exp] at this
  linarith

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant]

/-- One-sided bound: move `z` to `k₁ k₂ z` and spread the motion over the two factors. -/
theorem conv_shift {g h : G → ℝ} (hg : Continuous g) (hh : Continuous h) (hg0 : ∀ x, 0 < g x)
    (hh0 : ∀ x, 0 < h x) (k₁ k₂ z : G) :
    (∫ x, g x * h (x⁻¹ * z) * (Real.log (g (k₁ * x)) - Real.log (g x)
        + (Real.log (h (x⁻¹ * (k₂ * z))) - Real.log (h (x⁻¹ * z)))) ∂μ) / conv μ g h z ≤
      Real.log (conv μ g h (k₁ * k₂ * z)) - Real.log (conv μ g h z) := by
  have hLg : Continuous fun x => Real.log (g x) := hg.log fun x => (hg0 x).ne'
  have hLh : Continuous fun x => Real.log (h x) := hh.log fun x => (hh0 x).ne'
  have h1 : Continuous fun x => Real.log (g (k₁ * x)) := hLg.comp (by fun_prop)
  have h2 : Continuous fun x => Real.log (h (x⁻¹ * (k₂ * z))) := hLh.comp (by fun_prop)
  have h3 : Continuous fun x => Real.log (h (x⁻¹ * z)) := hLh.comp (by fun_prop)
  have J := jensen μ (w := fun x => g x * h (x⁻¹ * z))
    (T := fun x => Real.log (g (k₁ * x)) - Real.log (g x)
        + (Real.log (h (x⁻¹ * (k₂ * z))) - Real.log (h (x⁻¹ * z)))) (by fun_prop)
    ((h1.sub hLg).add (h2.sub h3)) (fun x => mul_pos (hg0 _) (hh0 _))
  have e : conv μ g h (k₁ * k₂ * z) = ∫ x, g x * h (x⁻¹ * z) *
      Real.exp (Real.log (g (k₁ * x)) - Real.log (g x)
        + (Real.log (h (x⁻¹ * (k₂ * z))) - Real.log (h (x⁻¹ * z)))) ∂μ := by
    unfold conv
    rw [← integral_mul_left_eq_self (fun x => g x * h (x⁻¹ * (k₁ * k₂ * z))) k₁]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have e1 : (k₁ * x)⁻¹ * (k₁ * k₂ * z) = x⁻¹ * (k₂ * z) := by group
    simp only [e1]
    rw [Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log (hg0 _), Real.exp_log (hg0 _),
      Real.exp_log (hh0 _), Real.exp_log (hh0 _)]
    have := (hg0 x).ne'
    have := (hh0 (x⁻¹ * z)).ne'
    field_simp
  rw [e]
  exact J

omit [μ.IsMulLeftInvariant] in
theorem integral_inv_mul' (φ : G → ℝ) (z : G) : ∫ x, φ (x⁻¹ * z) ∂μ = ∫ x, φ x ∂μ := by
  rw [integral_inv_eq_self (fun x => φ (x * z)) μ, integral_mul_right_eq_self]

theorem integral_second_diff {A B C : G → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (h1 : ∫ x, A x ∂μ = ∫ x, C x ∂μ) (h2 : ∫ x, B x ∂μ = ∫ x, C x ∂μ) :
    ∫ x, (A x + B x - 2 * C x) ∂μ = 0 := by
  have e1 : ∫ x, (A x + B x - 2 * C x) ∂μ = ∫ x, (A x + B x) ∂μ - ∫ x, 2 * C x ∂μ :=
    integral_sub (integrable_of_cont μ (by fun_prop)) (integrable_of_cont μ (by fun_prop))
  have e2 : ∫ x, (A x + B x) ∂μ = ∫ x, A x ∂μ + ∫ x, B x ∂μ :=
    integral_add (integrable_of_cont μ hA) (integrable_of_cont μ hB)
  rw [e1, e2, integral_const_mul, h1, h2]
  ring

/-- **Convolution improves the curvature bound**, strictly, by an explicit factor. -/
theorem Curv.conv {T : MaxTorus G} {g h : G → ℝ} {κ₁ κ₂ : ℝ} (hg : Continuous g)
    (hh : Continuous h) (hg0 : ∀ x, 0 < g x) (hh0 : ∀ x, 0 < h x) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (Cg : Curv T g κ₁) (Ch : Curv T h κ₂) (a : ℝ) :
    Curv T (TrackF.conv μ g h)
      ((1 - Real.exp (-((κ₁ + κ₂) * Real.pi ^ 2))) * (a ^ 2 * κ₁ + (1 - a) ^ 2 * κ₂)) := by
  intro u s z
  have hLg : Continuous fun x => Real.log (g x) := hg.log fun x => (hg0 x).ne'
  have hLh : Continuous fun x => Real.log (h x) := hh.log fun x => (hh0 x).ne'
  set p := TrackF.conv μ g h z with hp
  have hp0 : 0 < p := conv_pos μ hg hh hg0 hh0 z
  set ε := Real.exp (-((κ₁ + κ₂) * Real.pi ^ 2)) with hε
  set w : G → ℝ := fun x => g x * h (x⁻¹ * z) with hw
  have hwc : Continuous w := by fun_prop
  -- density lower bound
  have hdens : ∀ x, ε * p ≤ w x := by
    intro x
    have : ∀ y, ε * w y ≤ w x := by
      intro y
      have o1 := Cg.osc hκ₁ hg hg0 y x
      have o2 := Ch.osc hκ₂ hh hh0 (y⁻¹ * z) (x⁻¹ * z)
      have hwy : 0 < w y := mul_pos (hg0 _) (hh0 _)
      have hwx : 0 < w x := mul_pos (hg0 _) (hh0 _)
      rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) hwy) hwx,
        Real.log_mul (Real.exp_pos _).ne' hwy.ne', Real.log_exp]
      simp only [hw]
      rw [Real.log_mul (hg0 _).ne' (hh0 _).ne', Real.log_mul (hg0 _).ne' (hh0 _).ne']
      linarith
    calc ε * p = ∫ y, ε * w y ∂μ := by rw [integral_const_mul]; rfl
      _ ≤ ∫ _y, w x ∂μ := integral_mono (integrable_of_cont μ (by fun_prop))
          (integrable_const _) this
      _ = w x := by simp
  -- the two motions
  set k₁ := fun t : ℝ => u * T.γ (a * t) * u⁻¹ with hk₁
  set k₂ := fun t : ℝ => u * T.γ ((1 - a) * t) * u⁻¹ with hk₂
  have hk : ∀ t, u * T.γ t * u⁻¹ = k₁ t * k₂ t := by
    intro t
    have : t = a * t + (1 - a) * t := by ring
    simp only [hk₁, hk₂]
    conv_lhs => rw [this, T.map_add]
    group
  set D₁ : G → ℝ := fun x => Real.log (g (k₁ s * x)) + Real.log (g (k₁ (-s) * x))
    - 2 * Real.log (g x) with hD₁
  set D₂ : G → ℝ := fun x => Real.log (h (x⁻¹ * (k₂ s * z))) + Real.log (h (x⁻¹ * (k₂ (-s) * z)))
    - 2 * Real.log (h (x⁻¹ * z)) with hD₂
  have cg : ∀ k, Continuous fun x => Real.log (g (k * x)) := fun k => hLg.comp (by fun_prop)
  have ch : ∀ y, Continuous fun x : G => Real.log (h (x⁻¹ * y)) := fun y => hLh.comp (by fun_prop)
  have cD₁ : Continuous D₁ := ((cg _).add (cg _)).sub (continuous_const.mul hLg)
  have cD₂ : Continuous D₂ := ((ch _).add (ch _)).sub (continuous_const.mul (ch _))
  have b₁ : ∀ x, -(κ₁ * (a * s) ^ 2) ≤ D₁ x := by
    intro x
    have := Cg u (a * s) x
    simpa only [hD₁, hk₁, mul_neg] using this
  have b₂ : ∀ x, -(κ₂ * ((1 - a) * s) ^ 2) ≤ D₂ x := by
    intro x
    have := Ch (x⁻¹ * u) ((1 - a) * s) (x⁻¹ * z)
    have e : ∀ t, x⁻¹ * (u * T.γ t * u⁻¹ * z) = x⁻¹ * u * T.γ t * (x⁻¹ * u)⁻¹ * (x⁻¹ * z) := by
      intro t; group
    simpa only [hD₂, hk₂, mul_neg, e] using this
  have i₁ : ∫ x, D₁ x ∂μ = 0 := by
    refine integral_second_diff μ (cg _) (cg _) hLg ?_ ?_ <;>
      exact integral_mul_left_eq_self (fun x => Real.log (g x)) _
  have i₂ : ∫ x, D₂ x ∂μ = 0 := by
    refine integral_second_diff μ (ch _) (ch _) (ch z) ?_ ?_ <;>
      rw [integral_inv_mul' μ (fun x => Real.log (h x)), integral_inv_mul' μ (fun x => Real.log (h x))]
  have s₁ := conv_shift μ hg hh hg0 hh0 (k₁ s) (k₂ s) z
  have s₂ := conv_shift μ hg hh hg0 hh0 (k₁ (-s)) (k₂ (-s)) z
  rw [← hk] at s₁ s₂
  set M := κ₁ * (a * s) ^ 2 + κ₂ * ((1 - a) * s) ^ 2 with hM
  have lower : ε * p * M - M * p ≤ ∫ x, w x * (D₁ x + D₂ x) ∂μ := by
    have e1 : ∫ x, (ε * p * (D₁ x + D₂ x + M) - M * w x) ∂μ = ε * p * M - M * p := by
      rw [integral_sub (integrable_of_cont μ (by fun_prop)) (integrable_of_cont μ (by fun_prop)),
        integral_const_mul, integral_const_mul, integral_add (integrable_of_cont μ (by fun_prop))
        (integrable_const _), integral_add (integrable_of_cont μ cD₁) (integrable_of_cont μ cD₂),
        i₁, i₂]
      simp [hp, TrackF.conv, hw]
    rw [← e1]
    refine integral_mono (integrable_of_cont μ (by fun_prop)) (integrable_of_cont μ (by fun_prop))
      fun x => ?_
    have h1 : 0 ≤ D₁ x + D₂ x + M := by have := b₁ x; have := b₂ x; linarith
    have := mul_le_mul_of_nonneg_right (hdens x) h1
    show ε * p * (D₁ x + D₂ x + M) - M * w x ≤ w x * (D₁ x + D₂ x)
    linarith
  have sum : (∫ x, w x * (D₁ x + D₂ x) ∂μ) / p ≤
      Real.log (TrackF.conv μ g h (u * T.γ s * u⁻¹ * z)) +
        Real.log (TrackF.conv μ g h (u * T.γ (-s) * u⁻¹ * z)) - 2 * Real.log p := by
    refine le_trans (le_of_eq ?_) (le_trans (add_le_add s₁ s₂) (le_of_eq (by ring)))
    rw [← hp, ← add_div, ← integral_add]
    · congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hD₁, hD₂, hw]
      ring
    · exact integrable_of_cont μ (hwc.mul (((cg _).sub hLg).add ((ch _).sub (ch _))))
    · exact integrable_of_cont μ (hwc.mul (((cg _).sub hLg).add ((ch _).sub (ch _))))
  have h5 : ε * M - M ≤ (∫ x, w x * (D₁ x + D₂ x) ∂μ) / p := by
    rw [le_div_iff₀ hp0]; linarith
  have h6 : -((1 - ε) * (a ^ 2 * κ₁ + (1 - a) ^ 2 * κ₂) * s ^ 2) = ε * M - M := by
    rw [hM]; ring
  rw [h6]
  exact h5.trans sum

end conv

end YangMills.TrackF
