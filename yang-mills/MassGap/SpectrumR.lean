import MassGap.TransferPlan
import MassGap.Decay
import MassGap.Phases
import MassGap.Clustering

/-! # Interface R: clustering of the mixture gives decay in the selected phase

In every phase the truncated correlation of a word with its reflection is a Laplace transform of
a positive measure, so it is nonnegative and log-convex in the time. The mean over phases decays
by the clustering of the mixture (Fubini, and Jensen for the square of the mean). With continuity
in the phase and full support, `Clustering.phase_refinement` gives the rate in every phase, with
the correlation at time `1` as prefactor. -/

noncomputable section
namespace YangMills.Spectrum
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

/-! ## Smearing a phase correlation -/

section Smear
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem continuous_test_mul {n : ℕ} (t : WilsonFamily.SeparatedTest n) {S : Points n → ℂ}
    (hS : ContinuousOn S (WilsonFamily.separated n)) : Continuous fun z => t z * S z := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport t
  · exact t.contDiff.continuous.continuousAt.mul
      (hS.continuousAt ((WilsonFamily.separated n).isOpen.mem_nhds (t.tsupport_subset hz)))
  · have h0 : (fun z => t z * S z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport t).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact (continuousAt_const).congr h0.symm

theorem compact_test_mul {n : ℕ} (t : WilsonFamily.SeparatedTest n) (S : Points n → ℂ) :
    HasCompactSupport fun z => t z * S z := t.hasCompactSupport.mul_right

variable (T) in
/-- The correlation in the phase `χ` smeared with `t`. -/
def smeared (χ : Option T.Character) {n : ℕ} (a : Fin n → T.Tag)
    (t : WilsonFamily.SeparatedTest n) : ℂ := ∫ z, t z * T.correlation χ a z

theorem smeared_bound (hU : T.UniformPhases) {n : ℕ} (a : Fin n → T.Tag)
    (t : WilsonFamily.SeparatedTest n) : ∃ b : Points n → ℝ, Integrable b ∧
      ∀ χ z, ‖t z * T.correlation (some χ) a z‖ ≤ b z := by
  obtain ⟨B, hB⟩ := hU n a (tsupport t) t.hasCompactSupport t.tsupport_subset
  refine ⟨fun z => ‖t z‖ * |B|, ((t.contDiff.continuous.norm).integrable_of_hasCompactSupport
    t.hasCompactSupport.norm).mul_const _, fun χ z => ?_⟩
  rw [norm_mul]
  change _ ≤ ‖t z‖ * |B|
  by_cases hz : z ∈ tsupport t
  · exact mul_le_mul_of_nonneg_left ((hB χ z hz).trans (le_abs_self B)) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hz]; simp

theorem continuous_smeared (R : T.Reconstructed) (hU : T.UniformPhases) {n : ℕ}
    (a : Fin n → T.Tag) (t : WilsonFamily.SeparatedTest n) :
    Continuous fun χ : T.Character => smeared T (some χ) a t := by
  obtain ⟨b, hb, h⟩ := smeared_bound hU a t
  refine continuous_of_dominated (fun χ =>
    (continuous_test_mul t (R.smooth _ a).continuousOn).aestronglyMeasurable)
    (fun χ => ae_of_all _ (h χ)) hb (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ tsupport t
  · exact continuous_const.mul (R.characterContinuity a z (t.tsupport_subset hz))
  · simp only [image_eq_zero_of_notMem_tsupport hz, zero_mul]; exact continuous_const

/-- The mixture identity for smeared correlations. -/
theorem integral_smeared (R : T.Reconstructed) (hU : T.UniformPhases) {n : ℕ}
    (a : Fin n → T.Tag) (t : WilsonFamily.SeparatedTest n) :
    ∫ χ, smeared T (some χ) a t ∂T.phaseMeasure = smeared T none a t := by
  have := R.normalized
  obtain ⟨b, hb, h⟩ := smeared_bound hU a t
  have hm : Measurable (Function.uncurry fun (χ : T.Character) (z : Points n) =>
      t z * T.correlation (some χ) a z) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun z => ?_) fun χ =>
      (continuous_test_mul t (R.smooth _ a).continuousOn).measurable
    by_cases hz : z ∈ tsupport t
    · exact continuous_const.mul (R.characterContinuity a z (t.tsupport_subset hz))
    · simp only [image_eq_zero_of_notMem_tsupport hz, zero_mul]; exact continuous_const
  have hi : Integrable (Function.uncurry fun (χ : T.Character) (z : Points n) =>
      t z * T.correlation (some χ) a z) (T.phaseMeasure.prod volume) :=
    (hb.comp_snd T.phaseMeasure).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => h p.1 p.2)
  unfold smeared
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [integral_const_mul]
  by_cases hz : z ∈ tsupport t
  · rw [R.mixture a z (t.tsupport_subset hz)]
  · simp [image_eq_zero_of_notMem_tsupport hz]

end Smear

/-! ## Log-convexity in every phase -/

section Convex
variable {H : HilbertSpace} {L : FieldLabels} {A : WightmanTheory H L}

/-- Laplace transforms at integer times are nonnegative and log-convex. -/
theorem heat_convex (w : A.W0) (ψ : H.carrier) :
    Clustering.ReflectionConvex fun t : ℕ => A.euclideanDecay ψ ((t : ℝ) + 1) where
  nonneg t := integral_nonneg fun p => (Real.exp_pos _).le
  convex t := by
    have hi : ∀ s : ℕ, Integrable (fun p => Real.exp (-(((s : ℝ) + 1) * time p)))
        (A.energyMomentum.diagonal ψ) := fun s => Clustering.integrable_heat w ψ (by positivity)
    have h : ∀ x : ℝ, 0 ≤ A.euclideanDecay ψ ((t : ℝ) + 1) * (x * x) +
        (-2 * A.euclideanDecay ψ (((t + 1 : ℕ) : ℝ) + 1)) * x +
          A.euclideanDecay ψ (((t + 2 : ℕ) : ℝ) + 1) := fun x => by
      have e : A.euclideanDecay ψ ((t : ℝ) + 1) * (x * x) +
          (-2 * A.euclideanDecay ψ (((t + 1 : ℕ) : ℝ) + 1)) * x +
          A.euclideanDecay ψ (((t + 2 : ℕ) : ℝ) + 1) =
          ∫ p, Real.exp (-(((t : ℝ) + 1) * time p)) * (Real.exp (-time p) - x) ^ 2
            ∂A.energyMomentum.diagonal ψ := by
        unfold WightmanTheory.euclideanDecay
        rw [← integral_mul_const, mul_assoc, ← integral_mul_const, ← integral_const_mul,
          ← integral_add ((hi t).mul_const _) (((hi (t + 1)).mul_const _).const_mul _)]
        refine (integral_add (((hi t).mul_const _).add
          (((hi (t + 1)).mul_const _).const_mul _)) (hi (t + 2))).symm.trans ?_
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        have e1 : Real.exp (-((((t + 1 : ℕ) : ℝ) + 1) * time p)) =
            Real.exp (-(((t : ℝ) + 1) * time p)) * Real.exp (-time p) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have e2 : Real.exp (-((((t + 2 : ℕ) : ℝ) + 1) * time p)) =
            Real.exp (-(((t : ℝ) + 1) * time p)) * Real.exp (-time p) * Real.exp (-time p) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
        simp only [e1, e2, Pi.add_apply]; ring
      rw [e]
      exact integral_nonneg fun p => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have := discrim_le_zero h
    unfold discrim at this
    linarith

end Convex

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- The truncated correlation of a phase in Hamiltonian form is reflection-convex. -/
theorem connected_convex {star' : C.Token → C.Token} {χ : T.Character} {H : HilbertSpace}
    {A : WightmanTheory H T.labels} (ax : A.Axioms) (h : T.HamiltonianForm star' χ A) {n : ℕ}
    (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n) (hf : PosTime f) :
    Clustering.ReflectionConvex fun t => T.connected star' χ v f (t + 1) := by
  obtain ⟨ψ, h1, h2⟩ := h.creates v f hf
  convert heat_convex ax.w0 (ψ - ⟪A.fields.vacuum.1, ψ⟫_ℂ • A.fields.vacuum.1) using 2 with t
  have h3 := WightmanTheory.euclideanDecay_eq_add_vacuum ax.w0 ax.w1.domain.normalizedVacuum
    ax.w2.translation_vacuum ψ (t := (t : ℝ) + 1) (by positivity)
  have h4 : T.connected star' χ v f (t + 1) =
      A.euclideanDecay ψ ((t : ℝ) + 1) - ‖⟪A.fields.vacuum.1, ψ⟫_ℂ‖ ^ 2 := by
    rw [Hierarchy.connected, h1 (t + 1) (Nat.le_add_left 1 t), Complex.ofReal_re, h2]
    push_cast; rfl
  rw [h4, h3]; ring

/-- **Interface R, proved.** -/
theorem mixtureToSelected : MixtureToSelected := by
  intro g C T star' R hU forms m _ clus n v f hf s hs
  have := R.normalized
  have := R.fullSupport
  let P : ℕ → Option T.Character → ℂ := fun s χ =>
    smeared T χ (T.project ∘ pairTokens star' v) (pairTest f hf s)
  let Q : Option T.Character → ℂ := fun χ => smeared T χ (T.project ∘ v) f
  have hP : ∀ s χ, T.paired star' χ v f s = P s χ := fun _ _ => rfl
  have hQ : ∀ χ, T.single χ v f = Q χ := fun _ => rfl
  have cP : ∀ s, Continuous fun χ : T.Character => P s (some χ) := fun s =>
    continuous_smeared R hU _ _
  have cQ : Continuous fun χ : T.Character => Q (some χ) := continuous_smeared R hU _ _
  have hc : ∀ t : ℕ, Continuous fun χ : T.Character => T.connected star' χ v f (t + 1) :=
    fun t => (Complex.continuous_re.comp (cP (t + 1))).sub (cQ.norm.pow 2)
  have key := Clustering.phase_refinement T.phaseMeasure
    (G := fun χ t => T.connected star' χ v f (t + 1)) (ρ := Real.exp (-m))
    (C := ‖T.paired star' none v f 1‖) hc
    (fun t => Phases.integrable_of_continuous _ (hc t)) (fun χ => by
      obtain ⟨H, A, ax, h⟩ := forms χ
      exact connected_convex ax h v f hf) (Real.exp_pos _).le (fun t => ?_) T.selected 0 (s - 1)
  · obtain ⟨s, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel, zero_add] at key
    refine key.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 2; push_cast; ring
  · have i1 : Integrable (fun χ : T.Character => (P (t + 1) (some χ)).re) T.phaseMeasure :=
      Phases.integrable_of_continuous _ (Complex.continuous_re.comp (cP _))
    have i2 : Integrable (fun χ : T.Character => ‖Q (some χ)‖ ^ 2) T.phaseMeasure :=
      Phases.integrable_of_continuous _ (cQ.norm.pow 2)
    have e1 : ∫ χ, (P (t + 1) (some χ)).re ∂T.phaseMeasure = (P (t + 1) none).re := by
      have h := integral_smeared R hU (T.project ∘ pairTokens star' v) (pairTest f hf (t + 1))
      change _ = (smeared T none _ _).re
      rw [← h]
      exact integral_re (Phases.integrable_of_continuous _ (cP (t + 1)))
    have e2 : ‖Q none‖ ^ 2 ≤ ∫ χ, ‖Q (some χ)‖ ^ 2 ∂T.phaseMeasure := by
      have h := Phases.integral_normSq_sub T.phaseMeasure cQ
      have h0 : ∫ χ, Q (some χ) ∂T.phaseMeasure = Q none := integral_smeared R hU _ _
      rw [h0] at h
      have : 0 ≤ ∫ χ, ‖Q (some χ) - Q none‖ ^ 2 ∂T.phaseMeasure :=
        integral_nonneg fun _ => by positivity
      linarith
    have h3 := clus n v f hf (t + 1) (Nat.le_add_left 1 t)
    rw [hP, hQ] at h3
    calc ∫ χ, T.connected star' χ v f (t + 1) ∂T.phaseMeasure
        = (P (t + 1) none).re - ∫ χ, ‖Q (some χ)‖ ^ 2 ∂T.phaseMeasure := by
          rw [← e1, ← integral_sub i1 i2]; rfl
      _ ≤ (P (t + 1) none).re - ‖Q none‖ ^ 2 := by linarith
      _ = (P (t + 1) none - star (Q none) * Q none).re := by
          rw [Complex.sub_re, Complex.star_def, Complex.conj_mul']; norm_cast
      _ ≤ _ := (Complex.re_le_norm _).trans h3
      _ = _ := by
          rw [mul_comm, ← Real.exp_nat_mul]; congr 2; push_cast; ring

end YangMills.Spectrum

#print axioms YangMills.Spectrum.mixtureToSelected
