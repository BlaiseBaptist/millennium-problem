import YangMills.TrackSF.Step

/-!
# Track TD, part 2: the tuned step

`rstep μ ζ f = (f^ζ)^{*4} / (∫ f^ζ)^4` with a REAL power `ζ`; `ζ = 4` is the Migdal-Kadanoff step at `b = 2`, `d = 4`.
Given a target width `κ'`, the tuned step takes the largest `ζ ≤ 8` for which the output has width at most `κ'`
(`Curv T _ κ'`). The tuning is on the OUTPUT, so no two-sided estimate of the flow is needed for the size of the box.

* `tune_curv`: the output has width at most `κ'`. Every compact group with a covering torus, U(1) included.
* `zeta_ge`: SU(2) only (Track SF's sharp step): `ζ ≥ 4 - (4 (κ - κ') - 1)/κ - 7/(3 κ²)`. At the one-loop drop
  `κ - κ' = 0.2575` this is `4 - 0.030/κ - O(1/κ²)`: the step is a small change of Migdal-Kadanoff.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology YangMillsMassGap.G5A

noncomputable section

namespace YangMills.TrackTD

open YangMills.TrackF

section general

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

/-- Bond moving with a real power `ζ`, then a fourfold convolution, normalized. -/
def rstep (ζ : ℝ) (f : G → ℝ) (x : G) : ℝ :=
  convPow μ (fun y => f y ^ ζ) 3 x / (∫ y, f y ^ ζ ∂μ) ^ 4

theorem rstep_four (f : G → ℝ) : rstep μ 4 f = mkStep μ 2 4 f := by
  have : ∀ y, f y ^ (4 : ℝ) = f y ^ 4 := fun y => by
    rw [← Real.rpow_natCast]; norm_num
  funext x
  unfold rstep mkStep
  simp only [this]
  norm_num

variable {f : G → ℝ}

theorem cont_rpow (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (ζ : ℝ) :
    Continuous fun y => f y ^ ζ := hf.rpow_const fun x => Or.inl (hf0 x).ne'

theorem norm_pos (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (ζ : ℝ) :
    0 < (∫ y, f y ^ ζ ∂μ) ^ 4 :=
  pow_pos (integral_pos_of_cont μ (cont_rpow hf hf0 ζ) fun x => Real.rpow_pos_of_pos (hf0 x) _) _

theorem rstep_cont_pos (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (ζ : ℝ) :
    Continuous (rstep μ ζ f) ∧ ∀ x, 0 < rstep μ ζ f x := by
  have h := convPow_cont_pos μ (cont_rpow hf hf0 ζ) (fun x => Real.rpow_pos_of_pos (hf0 x) _) 3
  exact ⟨h.1.div_const _, fun x => div_pos (h.2 x) (norm_pos μ hf hf0 ζ)⟩

theorem integral_rstep [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (ζ : ℝ) : ∫ x, rstep μ ζ f x ∂μ = 1 := by
  unfold rstep
  rw [integral_div, integral_convPow μ (cont_rpow hf hf0 ζ)
    (fun x => Real.rpow_pos_of_pos (hf0 x) _)]
  exact div_self (norm_pos μ hf hf0 ζ).ne'

theorem Curv.rpow {T : MaxTorus G} {κ ζ : ℝ} (h : Curv T f κ) (hf0 : ∀ x, 0 < f x) (hζ : 0 ≤ ζ) :
    Curv T (fun x => f x ^ ζ) (ζ * κ) := fun u s x => by
  have := mul_le_mul_of_nonneg_left (h u s x) hζ
  simp only [Real.log_rpow (hf0 _)]
  linarith

theorem rstep_zero : rstep μ 0 f = fun _ => 1 := by
  have h : ∀ j, convPow μ (fun _ : G => (1 : ℝ)) j = fun _ => 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => funext x; simp [convPow, ih, conv]
  funext x
  simp [rstep, h]

/-- The convolution powers of `f^ζ` are jointly continuous in `ζ` and the group element. -/
theorem cont_joint (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (j : ℕ) :
    Continuous fun q : ℝ × G => convPow μ (fun y => f y ^ q.1) j q.2 := by
  have h1 : Continuous fun q : ℝ × G => f q.2 ^ q.1 :=
    (hf.comp continuous_snd).rpow continuous_fst fun q => Or.inl (hf0 _).ne'
  induction j with
  | zero => exact h1
  | succ j ih =>
    have h2 : Continuous (Function.uncurry fun (q : ℝ × G) (x : G) =>
        convPow μ (fun y => f y ^ q.1) j x * f (x⁻¹ * q.2) ^ q.1) := by
      have a : Continuous fun p : (ℝ × G) × G => ((p.1.1, p.2) : ℝ × G) := by fun_prop
      have b : Continuous fun p : (ℝ × G) × G => ((p.1.1, p.2⁻¹ * p.1.2) : ℝ × G) := by fun_prop
      exact (ih.comp a).mul (h1.comp b)
    have h3 := continuous_iff_continuousAt.2 fun q : ℝ × G => by
      have hQ : IsCompact (Metric.closedBall q.1 1 ×ˢ (Set.univ : Set G) ×ˢ (Set.univ : Set G)) :=
        (isCompact_closedBall q.1 1).prod (isCompact_univ.prod isCompact_univ)
      have h2' : Continuous fun p : ℝ × G × G =>
          convPow μ (fun y => f y ^ p.1) j p.2.2 * f (p.2.2⁻¹ * p.2.1) ^ p.1 := by
        have a : Continuous fun p : ℝ × G × G => (((p.1, p.2.1), p.2.2) : (ℝ × G) × G) := by fun_prop
        exact h2.comp a
      obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn h2'.continuousOn
      refine continuousAt_of_dominated (F := fun (q : ℝ × G) (x : G) =>
        convPow μ (fun y => f y ^ q.1) j x * f (x⁻¹ * q.2) ^ q.1) (bound := fun _ => C) (μ := μ)
        (Eventually.of_forall fun q => ?_) ?_ (integrable_const _)
        (Eventually.of_forall fun x => ?_)
      · exact (h2.comp (by fun_prop : Continuous fun x : G => ((q, x) : (ℝ × G) × G))).aestronglyMeasurable
      · have : ∀ᶠ r : ℝ × G in 𝓝 q, r.1 ∈ Metric.closedBall q.1 1 :=
          (continuous_fst.tendsto q).eventually (Metric.closedBall_mem_nhds _ one_pos)
        filter_upwards [this] with r hr
        exact Eventually.of_forall fun x => hC (r.1, r.2, x) ⟨hr, trivial, trivial⟩
      · exact (h2.comp (by fun_prop : Continuous fun r : ℝ × G => ((r, x) : (ℝ × G) × G))).continuousAt
    exact h3

theorem curv_rstep_iff (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (T : MaxTorus G) (ζ κ : ℝ) :
    Curv T (rstep μ ζ f) κ ↔ Curv T (convPow μ (fun y => f y ^ ζ) 3) κ := by
  have hp := (convPow_cont_pos μ (cont_rpow hf hf0 ζ) (fun x => Real.rpow_pos_of_pos (hf0 x) _) 3).2
  have hc := norm_pos μ hf hf0 ζ
  refine ⟨fun h u s x => ?_, fun h => h.div_const hp hc⟩
  have := h u s x
  simp only [rstep, Real.log_div (hp _).ne' hc.ne'] at this
  linarith

/-- The powers whose output has width at most `κ`. -/
def good (T : MaxTorus G) (f : G → ℝ) (κ : ℝ) : Set ℝ :=
  Set.Icc 0 8 ∩ {ζ | Curv T (rstep μ ζ f) κ}

theorem isClosed_good (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (T : MaxTorus G) (κ : ℝ) :
    IsClosed (good μ T f κ) := by
  refine isClosed_Icc.inter ?_
  have e : {ζ | Curv T (rstep μ ζ f) κ} = ⋂ (u : G) (s : ℝ) (x : G), {ζ | -(κ * s ^ 2) ≤
      Real.log (convPow μ (fun y => f y ^ ζ) 3 (u * T.γ s * u⁻¹ * x)) +
      Real.log (convPow μ (fun y => f y ^ ζ) 3 (u * T.γ (-s) * u⁻¹ * x))
      - 2 * Real.log (convPow μ (fun y => f y ^ ζ) 3 x)} := by
    ext ζ; simp only [Set.mem_setOf_eq, curv_rstep_iff μ hf hf0, Set.mem_iInter]; rfl
  rw [e]
  have c : ∀ z : G, Continuous fun ζ : ℝ => Real.log (convPow μ (fun y => f y ^ ζ) 3 z) := fun z =>
    ((cont_joint μ hf hf0 3).comp (by fun_prop : Continuous fun ζ : ℝ => ((ζ, z) : ℝ × G))).log
      fun ζ => ((convPow_cont_pos μ (cont_rpow hf hf0 ζ)
        (fun x => Real.rpow_pos_of_pos (hf0 x) _) 3).2 z).ne'
  exact isClosed_iInter fun u => isClosed_iInter fun s => isClosed_iInter fun x =>
    isClosed_le continuous_const (((c _).add (c _)).sub (continuous_const.mul (c _)))

/-- The tuned power: the largest `ζ ≤ 8` whose output has width at most `κ`. -/
def zeta (T : MaxTorus G) (f : G → ℝ) (κ : ℝ) : ℝ := sSup (good μ T f κ)

/-- **The tuned step** with target width `κ`. -/
def tune (T : MaxTorus G) (f : G → ℝ) (κ : ℝ) : G → ℝ := rstep μ (zeta μ T f κ) f

theorem zeta_mem (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (T : MaxTorus G) {κ : ℝ} (hκ : 0 ≤ κ) :
    zeta μ T f κ ∈ good μ T f κ := by
  have hc : IsCompact (good μ T f κ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_good μ hf hf0 T κ) Set.inter_subset_left
  refine hc.sSup_mem ⟨0, by simp, ?_⟩
  show Curv T (rstep μ 0 f) κ
  rw [rstep_zero]
  intro u s x
  have := mul_nonneg hκ (sq_nonneg s)
  simp only [Real.log_one]; linarith

theorem le_zeta {T : MaxTorus G} {κ ζ : ℝ} (h : ζ ∈ good μ T f κ) : ζ ≤ zeta μ T f κ :=
  le_csSup ⟨8, fun _ hx => hx.1.2⟩ h

theorem tune_cont_pos (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (T : MaxTorus G) (κ : ℝ) :
    Continuous (tune μ T f κ) ∧ ∀ x, 0 < tune μ T f κ x := rstep_cont_pos μ hf hf0 _

/-- **The output of the tuned step has the target width.** -/
theorem tune_curv (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (T : MaxTorus G) {κ : ℝ} (hκ : 0 ≤ κ) :
    Curv T (tune μ T f κ) κ := (zeta_mem μ hf hf0 T hκ).2

end general

/-! ## SU(2): the tuning is small -/

open YangMills.TrackSF YangMills.TrackBE

theorem isClass_rstep {f : S2 → ℝ} (cf : IsClass f) (ζ : ℝ) : IsClass (rstep hS ζ f) := by
  intro k u
  unfold rstep
  rw [isClass_convPow (fun k u => by simp only [cf k u])]

/-- Track SF's sharp step at a real power. -/
theorem rstep_sharp {f : S2 → ℝ} {κ ζ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (cf : IsClass f) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ) (C : Curv torusSU2 f κ) :
    Curv torusSU2 (rstep hS ζ f) (cst (ζ * κ) 4 4) := by
  rw [curv_rstep_iff hS hf hf0]
  have h := convPow_sharp (cont_rpow hf hf0 ζ) (fun x => Real.rpow_pos_of_pos (hf0 x) ζ)
    (fun k u => by simp only [cf k u]) (mul_nonneg hζ hκ) (Curv.rpow C hf0 hζ) (N := 4) 3 (by norm_num)
  norm_num at h
  exact h

/-- **The tuned power is within `O(1/κ)` of `4`** for SU(2), with the one-loop coefficient. -/
theorem zeta_ge {f : S2 → ℝ} {κ κ' : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (cf : IsClass f) (C : Curv torusSU2 f κ) (hκ : 2 ≤ κ) (h : κ' ≤ κ) (h1 : κ - κ' ≤ 1) :
    4 - (4 * (κ - κ') - 1) / κ - 7 / (3 * κ ^ 2) ≤ zeta hS torusSU2 f κ' := by
  have hk : 0 < κ := by linarith
  set ζ := 4 - (4 * (κ - κ') - 1) / κ - 7 / (3 * κ ^ 2) with hζ
  have e : ζ * κ = 4 * κ - (4 * (κ - κ') - 1) - 7 / (3 * κ) := by rw [hζ]; field_simp
  have b1 : 7 / (3 * κ) ≤ 7 / 6 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have b0 : 0 ≤ 7 / (3 * κ) := by positivity
  have hz0 : 0 ≤ ζ := by
    have : 0 < ζ * κ := by rw [e]; linarith
    exact (pos_of_mul_pos_left this hk.le).le
  have hz8 : ζ ≤ 8 := by
    refine le_of_mul_le_mul_right ?_ hk
    rw [e]; linarith
  refine le_zeta hS ⟨⟨hz0, hz8⟩, (rstep_sharp hf hf0 cf hk.le hz0 C).mono ?_⟩
  have hK : 0 < ζ * κ + 28 / 3 := by nlinarith [mul_nonneg hz0 hk.le]
  have hK4 : 4 * κ ≤ ζ * κ + 28 / 3 := by rw [e]; linarith
  have e2 : cst (ζ * κ) 4 4 = ζ * κ / 4 - 1 / 4 + 7 / 3 / (ζ * κ + 28 / 3) := by
    unfold cst
    rw [show ζ * κ + 8 + 4 / 3 = ζ * κ + 28 / 3 by ring]
    field_simp; ring
  have h3 : 7 / 3 / (ζ * κ + 28 / 3) ≤ 7 / 3 / (4 * κ) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) hK4
  have h4 : 7 / 3 / (4 * κ) = 7 / (3 * κ) / 4 := by field_simp
  rw [e2]
  rw [h4] at h3
  linarith [e]

end YangMills.TrackTD

#print axioms YangMills.TrackTD.tune_curv
#print axioms YangMills.TrackTD.zeta_ge
