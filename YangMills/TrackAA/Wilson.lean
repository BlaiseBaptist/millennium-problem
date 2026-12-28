import YangMills.TrackAA.Decomp

/-!
# Track AA, part 3: Mack–Petkova comparison, and what it does not reach

`G` is a `UGroup d` containing `-1`, on any finite lattice `X`; `μ = haarConfigG G`.

* `odd_eq`: for `F` odd under the ℤ₂ link variables with character `ψ` and any centre-blind weight
  `ρ`, `∫ F ρ e^{-S} = c₀ ∫ num χP (kap β U) ψ * F ρ dU`: the exact signed formula.
* `odd_comparison`: `|∫ F ρ e^{-S}| ≤ ev χP (fun _ => β) ψ * ∫ ρ e^{-S}` for `|F| ≤ 1`, `β ≥ 0`,
  and EVERY integrable centre-blind `ρ ≥ 0`. The bound does not see `ρ`.
* `wilson_le_Z2`, `su2_wilson_le_Z2`: `|⟨W_w⟩_β| ≤ ⟨σ_w⟩` of the pure ℤ₂ gauge theory at coupling
  `β` on the same lattice, for every path `w` and every `β ≥ 0`.
* `wilson_eq_signed`: `⟨W_w⟩ = ∫ N_w(K(U)) W_w(U) dU / ∫ Z_{ℤ₂}(K(U)) dU`, exactly.
* `AbsDisorder β κ c`: the hypothesis that would extend this (item 4); `absDisorder_self` proves it
  for `κ = β`, `c = 0`; `wilson_of_absDisorder` is what it implies.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TrackAA

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

variable {d : ℕ} {G : UGroup d} {h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier}
variable {X : Type} [Lattice4D X] [Fintype X] [DecidableEq X]

/-! ## Integrability helpers -/

theorem integrable_bdd_mul {ρ f : GaugeConfig G X → ℝ}
    (hρ : Integrable ρ (haarConfigG G (Site := X)))
    (hf : AEStronglyMeasurable f (haarConfigG G (Site := X))) {C : ℝ} (hC : ∀ U, |f U| ≤ C) :
    Integrable (fun U => f U * ρ U) (haarConfigG G (Site := X)) := by
  refine Integrable.mono' (hρ.norm.const_mul C) (hf.mul hρ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun U => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC U) (norm_nonneg _)

theorem integrable_cont_mul {ρ f : GaugeConfig G X → ℝ}
    (hρ : Integrable ρ (haarConfigG G (Site := X))) (hf : Continuous f) :
    Integrable (fun U => f U * ρ U) (haarConfigG G (Site := X)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact integrable_bdd_mul hρ hf.aestronglyMeasurable
    (fun U => by simpa using hC U (Set.mem_univ U))

theorem continuous_wt (β : ℝ) (σ : Link X → ℤˣ) :
    Continuous fun U : GaugeConfig G X => wt χP (kap β U) σ := by
  show Continuous fun U : GaugeConfig G X => Real.exp (∑ p, β * pt U p * sg (χP p σ))
  exact Real.continuous_exp.comp (continuous_finsetSum _ fun p _ =>
    (continuous_const.mul (continuous_pt p)).mul continuous_const)

theorem continuous_num (β : ℝ) (ψ : (Link X → ℤˣ) →* ℤˣ) :
    Continuous fun U : GaugeConfig G X => num χP (kap β U) ψ :=
  continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_wt β σ)

theorem continuous_Zs (β : ℝ) : Continuous fun U : GaugeConfig G X => Zs χP (kap β U) :=
  continuous_finsetSum _ fun σ _ => continuous_wt β σ

/-- The constant `e^{-β|P|} 2^{-|links|}`. -/
def c0 (X : Type) [Lattice4D X] [Fintype X] [DecidableEq X] (β : ℝ) : ℝ :=
  Real.exp (-(β * Fintype.card (Plaquette X))) * (Fintype.card (Link X → ℤˣ) : ℝ)⁻¹

theorem c0_nonneg (β : ℝ) : 0 ≤ c0 X β :=
  mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (Nat.cast_nonneg _))

/-! ## Odd observables -/

section Odd

variable {β : ℝ} (hβ : 0 ≤ β) (ψ : (Link X → ℤˣ) →* ℤˣ) (F ρ : GaugeConfig G X → ℝ)
  (hFm : AEStronglyMeasurable F (haarConfigG G (Site := X))) (hF1 : ∀ U, |F U| ≤ 1)
  (hFc : ∀ σ U, F (act h σ U) = sg (ψ σ) * F U)
  (hρ : Integrable ρ (haarConfigG G (Site := X))) (hρi : ∀ σ U, ρ (act h σ U) = ρ U)

include hβ hFm hF1 hFc hρ hρi

/-- **Exact signed formula** for an observable of ℤ₂ charge `ψ`, with a centre-blind weight. -/
theorem odd_eq :
    ∫ U, F U * ρ U * boltz β U ∂(haarConfigG G (Site := X)) =
      c0 X β * ∫ U, num χP (kap β U) ψ * (F U * ρ U) ∂(haarConfigG G (Site := X)) := by
  have hi : Integrable (fun U => F U * ρ U * boltz β U) (haarConfigG G (Site := X)) := by
    have h1 := integrable_bdd_mul hρ hFm hF1
    have h2 := integrable_bdd_mul h1 (continuous_boltz β).aestronglyMeasurable (C := 1)
      (fun U => by
        rw [abs_of_pos (show 0 < boltz β U from Real.exp_pos _)]; exact boltz_le_one hβ U)
    exact h2.congr (Filter.Eventually.of_forall fun U => by ring)
  rw [master (h := h) β (fun U => F U * ρ U) hi, c0]
  congr 2
  funext U
  rw [num, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hFc, hρi]; ring

variable (hρ0 : ∀ U, 0 ≤ ρ U)

include hρ0

theorem odd_abs_le :
    |∫ U, F U * ρ U * boltz β U ∂(haarConfigG G (Site := X))| ≤
      c0 X β * ∫ U, |num χP (kap β U) ψ| * ρ U ∂(haarConfigG G (Site := X)) := by
  rw [odd_eq hβ ψ F ρ hFm hF1 hFc hρ hρi, abs_mul, abs_of_nonneg (c0_nonneg β)]
  refine mul_le_mul_of_nonneg_left ?_ (c0_nonneg β)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_cont_mul hρ (continuous_num β ψ).abs)
    (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hρ0 U)]
  have := mul_le_mul_of_nonneg_right (hF1 U) (hρ0 U)
  have hn := abs_nonneg (num χP (kap β U) ψ)
  nlinarith

/-- **Mack–Petkova comparison**, in a form blind to every centre-blind reweighting `ρ`. -/
theorem odd_comparison :
    |∫ U, F U * ρ U * boltz β U ∂(haarConfigG G (Site := X))| ≤
      ev χP (fun _ => β) ψ * ∫ U, ρ U * boltz β U ∂(haarConfigG G (Site := X)) := by
  have hE : ∫ U, ρ U * boltz β U ∂(haarConfigG G (Site := X)) =
      c0 X β * ∫ U, Zs χP (kap β U) * ρ U ∂(haarConfigG G (Site := X)) := by
    have := odd_eq (h := h) hβ 1 (fun _ => (1 : ℝ)) ρ aestronglyMeasurable_const (by simp)
      (by simp) hρ hρi
    simp only [one_mul, num_one] at this
    exact this
  refine (odd_abs_le hβ ψ F ρ hFm hF1 hFc hρ hρi hρ0).trans ?_
  rw [hE, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (c0_nonneg β)
  rw [← integral_const_mul]
  refine integral_mono (integrable_cont_mul hρ (continuous_num β ψ).abs)
    ((integrable_cont_mul hρ (continuous_Zs β)).const_mul _) fun U => ?_
  show |num χP (kap β U) ψ| * ρ U ≤ ev χP (fun _ => β) ψ * (Zs χP (kap β U) * ρ U)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (abs_num_le_ev χP (fun p => abs_kap_le hβ U p) ψ) (hρ0 U)

end Odd

/-! ## Wilson loops -/

/-- Normalized trace of the holonomy along `w`: `(1/d) Re tr ∏_{ℓ ∈ w} U_ℓ^{±1}`. -/
def wl (U : GaugeConfig G X) (w : List (Link X × Bool)) : ℝ :=
  (Matrix.trace ((loopHol U w : G.carrier) : Matrix (Fin d) (Fin d) ℂ)).re / d

theorem abs_wl_le (U : GaugeConfig G X) (w : List (Link X × Bool)) : |wl U w| ≤ 1 :=
  abs_re_trace_div_le _

theorem wl_act (σ : Link X → ℤˣ) (U : GaugeConfig G X) (w : List (Link X × Bool)) :
    wl (act h σ U) w = sg (loopChar w σ) * wl U w := by
  unfold wl
  rw [loopHol_act, re_trace_zc, mul_div_assoc]

theorem continuous_loopHol (w : List (Link X × Bool)) :
    Continuous fun U : GaugeConfig G X => loopHol U w := by
  induction w with
  | nil => simpa [loopHol] using continuous_const
  | cons e w ih =>
    simp only [loopHol_cons]
    refine Continuous.mul ?_ ih
    unfold stepHol
    split_ifs
    · exact continuous_apply _
    · exact (continuous_apply _).inv

theorem continuous_wl (w : List (Link X × Bool)) :
    Continuous fun U : GaugeConfig G X => wl U w :=
  (Complex.continuous_re.comp
    ((continuous_subtype_val.comp (continuous_loopHol w)).matrix_trace)).div_const _

/-- Expectations in the Wilson measure are ratios of Haar integrals. -/
theorem ym_integral {β : ℝ} (hβ : 0 ≤ β) (F : GaugeConfig G X → ℝ) :
    ∫ U, F U ∂(ymMeasureG G (Site := X) β) =
      (∫ U, F U * boltz β U ∂(haarConfigG G (Site := X))) / partitionG G (Site := X) β := by
  have hm : Measurable fun U : GaugeConfig G X => ENNReal.ofReal (boltz β U) :=
    ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
  rw [ymMeasureG, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (partition_pos hβ).le, smul_eq_mul, div_eq_inv_mul]
  congr 2
  funext U
  rw [ENNReal.toReal_ofReal (show 0 ≤ boltz β U from (Real.exp_pos _).le), smul_eq_mul, mul_comm]

/-- **Wilson loops are bounded by those of the pure ℤ₂ gauge theory at the same `β`.** -/
theorem wilson_le_Z2 (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β)
    (w : List (Link X × Bool)) :
    |∫ U, wl U w ∂(ymMeasureG G (Site := X) β)| ≤ ev χP (fun _ => β) (loopChar w) := by
  have key := odd_comparison (h := h) hβ (loopChar w) (fun U => wl U w) (fun _ => (1 : ℝ))
    (continuous_wl w).aestronglyMeasurable (fun U => abs_wl_le U w) (fun σ U => wl_act σ U w)
    (integrable_const _) (fun _ _ => rfl) (fun _ => zero_le_one)
  simp only [mul_one, one_mul] at key
  rw [ym_integral hβ, abs_div, abs_of_pos (partition_pos hβ), div_le_iff₀ (partition_pos hβ)]
  exact key

/-- **SU(2) on the box `N`, every `β ≥ 0`, every path `w`.** -/
theorem su2_wilson_le_Z2 {β : ℝ} (hβ : 0 ≤ β) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (w : List (Link (QTorus N) × Bool)) :
    |∫ U, wl U w ∂(ymMeasureG UGroup.su2 (Site := QTorus N) β)| ≤
      ev χP (fun _ => β) (loopChar w) :=
  wilson_le_Z2 neg_one_mem_su2 hβ w

/-- **Exact signed formula for Wilson loops.** The area law at large `β` has to come from
cancellations in the numerator over the gauge field; `AbsDisorder` below discards them. -/
theorem wilson_eq_signed (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β)
    (w : List (Link X × Bool)) :
    ∫ U, wl U w ∂(ymMeasureG G (Site := X) β) =
      (∫ U, num χP (kap β U) (loopChar w) * wl U w ∂(haarConfigG G (Site := X))) /
        ∫ U, Zs χP (kap β U) ∂(haarConfigG G (Site := X)) := by
  have key := odd_eq (h := h) hβ (loopChar w) (fun U => wl U w) (fun _ => (1 : ℝ))
    (continuous_wl w).aestronglyMeasurable (fun U => abs_wl_le U w) (fun σ U => wl_act σ U w)
    (integrable_const _) (fun _ _ => rfl)
  simp only [mul_one] at key
  have hc : c0 X β ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
  rw [ym_integral hβ, key, partition_decomp h β, ← c0, mul_div_mul_left _ _ hc]

/-! ## Item 4: the hypothesis that would carry the comparison to larger `β` -/

variable (G X) in
/-- **Hypothesis (not proved for `κ < β`).** Conditioned on the gauge field, the ℤ₂ variables are
disordered as in a pure ℤ₂ theory at coupling `κ`, up to a perimeter factor `e^{c|w|}`:
`∫ |N_w(K(U))| dU ≤ e^{c |w|} ⟨σ_w⟩_κ ∫ Z_{ℤ₂}(K(U)) dU` for every path `w`. -/
def AbsDisorder (β κ c : ℝ) : Prop :=
  ∀ w : List (Link X × Bool),
    ∫ U, |num χP (kap β U) (loopChar w)| ∂(haarConfigG G (Site := X)) ≤
      Real.exp (c * w.length) * ev χP (fun _ => κ) (loopChar w) *
        ∫ U, Zs χP (kap β U) ∂(haarConfigG G (Site := X))

/-- The hypothesis holds at `κ = β`, `c = 0`. -/
theorem absDisorder_self {β : ℝ} (hβ : 0 ≤ β) : AbsDisorder G X β β 0 := by
  intro w
  rw [zero_mul, Real.exp_zero, one_mul, ← integral_const_mul]
  have i1 : Integrable (fun U : GaugeConfig G X => |num χP (kap β U) (loopChar w)|)
      (haarConfigG G (Site := X)) := by
    simpa using integrable_cont_mul (integrable_const (1 : ℝ)) (continuous_num β (loopChar w)).abs
  have i2 : Integrable (fun U : GaugeConfig G X => Zs χP (kap β U))
      (haarConfigG G (Site := X)) := by
    simpa using integrable_cont_mul (integrable_const (1 : ℝ)) (continuous_Zs β)
  exact integral_mono i1 (i2.const_mul _) fun U =>
    abs_num_le_ev χP (fun p => abs_kap_le hβ U p) (loopChar w)

/-- What the hypothesis implies: Wilson loops bounded by ℤ₂ loops at the coupling `κ`. -/
theorem wilson_of_absDisorder (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β κ c : ℝ}
    (hβ : 0 ≤ β) (H : AbsDisorder G X β κ c) (w : List (Link X × Bool)) :
    |∫ U, wl U w ∂(ymMeasureG G (Site := X) β)| ≤
      Real.exp (c * w.length) * ev χP (fun _ => κ) (loopChar w) := by
  have key := odd_abs_le (h := h) hβ (loopChar w) (fun U => wl U w) (fun _ => (1 : ℝ))
    (continuous_wl w).aestronglyMeasurable (fun U => abs_wl_le U w) (fun σ U => wl_act σ U w)
    (integrable_const _) (fun _ _ => rfl) (fun _ => zero_le_one)
  simp only [mul_one] at key
  rw [ym_integral hβ, abs_div, abs_of_pos (partition_pos hβ), div_le_iff₀ (partition_pos hβ),
    partition_decomp h β]
  refine key.trans ?_
  have := mul_le_mul_of_nonneg_left (H w) (c0_nonneg (X := X) β)
  rw [c0] at this ⊢
  linarith

end YangMills.TrackAA

#print axioms YangMills.TrackAA.odd_comparison
#print axioms YangMills.TrackAA.su2_wilson_le_Z2
#print axioms YangMills.TrackAA.wilson_eq_signed
#print axioms YangMills.TrackAA.absDisorder_self
#print axioms YangMills.TrackAA.wilson_of_absDisorder
