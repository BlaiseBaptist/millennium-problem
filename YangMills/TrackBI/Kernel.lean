import YangMills.TrackBI.Average
import YangMills.TrackBI.DKer
import YangMills.TrackG.Reduction
import YangMills.TrackD.Lip

/-!
# Track BI, part 13: the averaging kernel for SU(2)

Given the fine configuration `U`, the coarse links are independent, and `V ℓ` has density proportional
to `exp (a · Re tr (V ℓ · M*))` with `M = avg R U ℓ`. For quaternions `Re tr (V M*) = 2 ⟪M, V⟫`.
The kernel is Markov, gauge covariant, and covariant under every torus symmetry that maps block points
to block points. It blocks the Wilson weight exactly.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Quaternion YangMillsMassGap YangMillsMassGap.G5A
  YangMillsMassGap.G5B YangMillsMassGap.R5 YangMillsMassGap.LSymm YangMills.TrackG YangMills.TrackD
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackBI

variable {R : ℕ} [hR : NeZero R] {N : Fin 4 → ℕ} [hN : ∀ μ, NeZero (N μ)]

/-- The exponent `a ∑ Re tr (V M*)`. -/
def avE (a : ℝ) (U : Conf (fine R N)) (V : Conf N) : ℝ :=
  ∑ ℓ, ⟪(2 * a) • avg R U ℓ, qt (V ℓ)⟫_ℝ

/-- The density of the averaging kernel. -/
def avD (a : ℝ) (U : Conf (fine R N)) (V : Conf N) : ℝ :=
  Real.exp (avE a U V) / ∫ V' : Conf N, Real.exp (avE a U V') ∂haarConfigG UGroup.su2

theorem continuous_avE (a : ℝ) :
    Continuous (Function.uncurry (avE a : Conf (fine R N) → Conf N → ℝ)) := by
  refine continuous_finsetSum _ fun ℓ _ => ?_
  have h1 : Continuous fun p : Conf (fine R N) × Conf N => avg R p.1 ℓ :=
    (continuous_avg ℓ).comp continuous_fst
  have h2 : Continuous fun p : Conf (fine R N) × Conf N => qt (p.2 ℓ) :=
    continuous_qt.comp ((continuous_apply ℓ).comp continuous_snd)
  exact (h1.const_smul (2 * a)).inner h2

theorem avE_exp_cont (a : ℝ) (U : Conf (fine R N)) :
    Continuous fun V : Conf N => Real.exp (avE a U V) := by
  have h : Continuous fun V : Conf N => avE a U V :=
    continuous_finsetSum _ fun ℓ _ => continuous_const.inner (continuous_qt.comp (continuous_apply ℓ))
  exact Real.continuous_exp.comp h

theorem avZ_pos (a : ℝ) (U : Conf (fine R N)) :
    0 < ∫ V' : Conf N, Real.exp (avE a U V') ∂haarConfigG UGroup.su2 :=
  integral_pos_cont (avE_exp_cont a U) fun _ => Real.exp_pos _

theorem avD_isDens (a : ℝ) :
    IsDens (haarConfigG UGroup.su2) (avD a : Conf (fine R N) → Conf N → ℝ) where
  cont := by
    have h0 : Continuous (Function.uncurry fun (U : Conf (fine R N)) (V : Conf N) =>
        Real.exp (avE a U V)) := Real.continuous_exp.comp (continuous_avE a)
    have h := continuous_parametric_integral_of_continuous
      (μ := haarConfigG UGroup.su2 (Site := QTorus N)) h0 isCompact_univ
    simp only [Measure.restrict_univ] at h
    exact h0.div (h.comp continuous_fst) fun p => (avZ_pos a p.1).ne'
  pos U V := div_pos (Real.exp_pos _) (avZ_pos a U)
  norm U := by
    unfold avD
    rw [integral_div, div_self (avZ_pos a U).ne']

/-- The coarse links are independent, each with the von Mises–Fisher density. -/
theorem avD_eq_prod (a : ℝ) (U : Conf (fine R N)) (V : Conf N) :
    avD a U V = ∏ ℓ, Real.exp ⟪(2 * a) • avg R U ℓ, qt (V ℓ)⟫_ℝ /
      vN ((2 * a) • avg R U ℓ) fun _ => 1 := by
  unfold avD avE
  simp only [Real.exp_sum, Finset.prod_div_distrib]
  congr 1
  have := integral_fintype_prod_eq_prod (μ := fun _ : Link (QTorus N) => sig)
    (fun ℓ (v : S2) => Real.exp ⟪(2 * a) • avg R U ℓ, qt v⟫_ℝ)
  simp only [vN, one_mul]
  exact this

/-- If `T` preserves Haar measure and matches the exponents, it matches the densities. -/
theorem avD_congr {N' : Fin 4 → ℕ} [∀ μ, NeZero (N' μ)] (a : ℝ) {T : Conf N → Conf N'}
    (hT : MeasurePreserving T (haarConfigG UGroup.su2) (haarConfigG UGroup.su2))
    {U : Conf (fine R N)} {U' : Conf (fine R N')} (h : ∀ V, avE a U' (T V) = avE a U V)
    (V : Conf N) : avD a U' (T V) = avD a U V := by
  unfold avD
  rw [h]
  congr 1
  rw [← hT.map_eq, integral_map hT.measurable.aemeasurable
    (avE_exp_cont a U').measurable.aestronglyMeasurable]
  simp only [h]

/-- The averaging kernel at strength `a`. -/
def avK (a : ℝ) (R : ℕ) [NeZero R] (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Kernel (Conf (fine R N)) (Conf N) := dker (haarConfigG UGroup.su2) (avD a)

/-! ## Covariance -/

theorem inner_unit_mul (p q : S2) (x y : ℍ[ℝ]) :
    ⟪qt p * x * star (qt q), qt p * y * star (qt q)⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hq : star (qt q) * qt q = 1 := by rw [← qt_inv, ← qt_mul, inv_mul_cancel, qt_one]
  rw [mul_assoc, mul_assoc, inner_mul_left_unit (norm_qt p), ← re_mul_star, ← re_mul_star,
    star_mul, star_star, mul_assoc, ← mul_assoc (star (qt q)), hq, one_mul]

/-- The coarse gauge transformation: `g` at the block points. -/
def cg (R : ℕ) [NeZero R] (g : GaugeTransformation UGroup.su2 (QTorus (fine R N))) :
    GaugeTransformation UGroup.su2 (QTorus N) := fun y => g (bs R y)

/-- **Gauge covariance of the averaging kernel.** -/
theorem avK_gauge (a : ℝ) (g : GaugeTransformation UGroup.su2 (QTorus (fine R N)))
    (U : Conf (fine R N)) :
    (avK a R N U).map (gaugeAction (cg R g)) = avK a R N (gaugeAction g U) := by
  have hT : MeasurePreserving (gaugeAction (cg R g)) (haarConfigG UGroup.su2 (Site := QTorus N))
      (haarConfigG UGroup.su2) :=
    ⟨measurable_gaugeAction _, haarConfig_gauge_invariant _⟩
  refine dker_map (avD_isDens a) (avD_isDens a) hT (avD_congr a hT fun V => ?_)
  unfold avE
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [avg_gauge, gaugeAction, qt_mul, qt_mul, qt_inv, real_inner_smul_left, real_inner_smul_left]
  congr 1
  exact inner_unit_mul _ _ _ _

theorem measurePreserving_link {N' : Fin 4 → ℕ} [∀ μ, NeZero (N' μ)]
    (e : Link (QTorus N) ≃ Link (QTorus N')) :
    MeasurePreserving (fun (V : Conf N') ℓ => V (e ℓ)) (haarConfigG UGroup.su2)
      (haarConfigG UGroup.su2) :=
  (measurePreserving_piCongrLeft (fun _ : Link (QTorus N') => sig) e).symm

/-- **Covariance under lattice isomorphisms** (translations by blocks, axis permutations). -/
theorem avK_iso {N' : Fin 4 → ℕ} [∀ μ, NeZero (N' μ)] (a : ℝ)
    (φ : QTorus (fine R N) ≃ QTorus (fine R N')) (φ' : QTorus N ≃ QTorus N')
    (π : Equiv.Perm (Fin 4))
    (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) (π μ))
    (hb : ∀ y, φ (bs R y) = bs R (φ' y)) (U : Conf (fine R N')) :
    (avK a R N' U).map (fun V ℓ => V (linkMap φ' π ℓ)) =
      avK a R N fun m => U (linkMap φ π m) := by
  have hT := measurePreserving_link (linkMap φ' π)
  refine dker_map (avD_isDens a) (avD_isDens a) hT (avD_congr a hT fun V => ?_)
  unfold avE
  simp only [avg_iso φ φ' π hφ hb]
  exact (linkMap φ' π).sum_comp fun ℓ => ⟪(2 * a) • avg R U ℓ, qt (V ℓ)⟫_ℝ

theorem inner_star (x y : ℍ[ℝ]) : ⟪star x, star y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp [inner_eq]

/-- **Covariance under reflections** through the block points. -/
theorem avK_refl (a : ℝ) (μ : Fin 4) (U : Conf (fine R N)) :
    (avK a R N U).map (Th μ 0) = avK a R N (Th μ 0 U) := by
  have hT : MeasurePreserving (Th μ 0) (haarConfigG UGroup.su2 (Site := QTorus N))
      (haarConfigG UGroup.su2) := measurePreserving_Th μ 0
  refine dker_map (avD_isDens a) (avD_isDens a) hT (avD_congr a hT fun V => ?_)
  unfold avE
  rw [← (rlE μ 0).sum_comp fun ℓ => ⟪(2 * a) • avg R U ℓ, qt (V ℓ)⟫_ℝ]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  obtain ⟨y, ν⟩ := ℓ
  by_cases h : ν = μ
  · subst h
    rw [avg_refl_self, Th_self, qt_inv, real_inner_smul_left, inner_star, real_inner_smul_left]
    simp [rlE, rl, rs_pos]
  · rw [avg_refl_ne μ U y h, Th_ne μ 0 V y h]
    simp [rlE, rl, rs_neg, h]

/-! ## The family and exact blocking -/

/-- The averaging kernels as a family. The strength may depend on `β` and `R`. -/
def avgKernel (a : ℝ → ℕ → ℝ) : KernelFamily := fun β R _ N _ => avK (a β R) R N

theorem avgKernel_markov (a : ℝ → ℕ → ℝ) : (avgKernel a).Markov :=
  fun _ _ _ _ _ => dker_markov (avD_isDens _)

/-- The exact blocked density of the Wilson weight. -/
def avgDensity (a β : ℝ) (R : ℕ) [NeZero R] (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Conf N → ℝ :=
  push (haarConfigG UGroup.su2 (Site := QTorus (fine R N))) (avD a) (boltz β)

/-- **Exact blocking with the averaging kernel**, at every real coupling. -/
theorem isBlocked_avg (a : ℝ → ℕ → ℝ) (β : ℝ) (R : ℕ) [NeZero R] (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] :
    IsBlocked (haarConfigG UGroup.su2 (Site := QTorus (fine R N)))
      (haarConfigG UGroup.su2 (Site := QTorus N)) (avgKernel a β R N) (boltz β)
      (avgDensity (a β R) β R N) :=
  isBlocked_push (avD_isDens _) (continuous_boltz β) fun _ => Real.exp_pos _

theorem partition_eq_avg (a β : ℝ) (R : ℕ) [NeZero R] (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (hβ : 0 ≤ β) : partitionG UGroup.su2 (Site := QTorus (fine R N)) β =
      ∫ V, avgDensity a β R N V ∂haarConfigG UGroup.su2 (Site := QTorus N) := by
  haveI := avgKernel_markov (fun _ _ => a) β R N
  exact ((isBlocked_avg (fun _ _ => a) β R N).integral_eq (integrable_boltz hβ)
    fun _ => (Real.exp_pos _).le).symm

/-- **Two steps.** `R₁`-averaging then `R₂`-averaging blocks the Wilson weight exactly, and the
composite has the density `compD`. It is not the one-step kernel at `R₁ R₂`. -/
theorem avK_comp (a₁ a₂ β : ℝ) (R₁ R₂ : ℕ) [NeZero R₁] [NeZero R₂] :
    avK a₂ R₂ N ∘ₖ avK a₁ R₁ (fine R₂ N) =
        dker (haarConfigG UGroup.su2) (compD (haarConfigG UGroup.su2) (avD a₁) (avD a₂)) ∧
      IsBlocked (haarConfigG UGroup.su2 (Site := QTorus (fine R₁ (fine R₂ N))))
        (haarConfigG UGroup.su2 (Site := QTorus N)) (avK a₂ R₂ N ∘ₖ avK a₁ R₁ (fine R₂ N)) (boltz β)
        (push (haarConfigG UGroup.su2) (avD a₂) (avgDensity a₁ β R₁ (fine R₂ N))) :=
  ⟨(dker_comp (avD_isDens a₁) (avD_isDens a₂)).1,
    isBlocked_comp (isBlocked_avg (fun _ _ => a₁) β R₁ (fine R₂ N))
      (isBlocked_push (avD_isDens a₂) (continuous_push (avD_isDens a₁) (continuous_boltz β))
        (isBlocked_avg (fun _ _ => a₁) β R₁ (fine R₂ N)).pos)⟩

end YangMills.TrackBI

#print axioms YangMills.TrackBI.avK_gauge
#print axioms YangMills.TrackBI.avK_iso
#print axioms YangMills.TrackBI.avK_refl
#print axioms YangMills.TrackBI.avgKernel_markov
#print axioms YangMills.TrackBI.isBlocked_avg
#print axioms YangMills.TrackBI.avK_comp
