import MassGap.GradedDefectPhase

/-! # Second reading of `PairDecay`: for a published family it is the gap in every phase

**The mass gap is not proved.** `PairDecay` is open. Here we show what it says for a family that realizes the published statement.

* `Hierarchy.PhasesGap T m`: every phase of the limit `T` (not only the selected one) has no energy in `(0, m)`;
* `Strong.Realizes.pairDecay_iff`: `PairDecay m` holds **exactly if** every sequence of volumes has a refinement with a published limit
  whose phases all have the gap `m`. The number `m` is the same for all limits. No compactness is missing;
* `WilsonFamily.PairDecayUniform`: the same clause for **all** large `N`. For a published family it is equivalent (`pairDecay_iff_uniform`), so
  "infinitely many `N`", different for each `s, s', η`, is harmless;
* `Strong.Realizes.pairDecay_of_localDecay`: for a published family `LocalDecay` implies `PairDecay`;
* `WilsonFamily.PairDecayAlong`: a weaker clause, where `m` may depend on the sequence of volumes. It still gives the goal
  (`withMassGap_of_pairDecayAlong`), and it is equivalent to a gap in every phase of some limit along every sequence;
* `Strong.Realizes.free_constant`: if `K` could depend on `s, s'`, the clause would be true for every published family. So the place of `K` matters. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {g : GaugeGroup} {C : WilsonFamily g}

/-! ## The choice of the adjoint does not matter -/

theorem timeMirror_timeMirror {l : ℕ+} (x : Site l) : timeMirror (timeMirror x) = x := by
  funext i
  by_cases h : i = timeAxis <;> simp [timeMirror, h]

/-- `TokenLaws` fixes the adjoint insertions, for all small spacings. -/
theorem TokenLaws.insertion_eq {s₁ s₂ : C.Token → C.Token} (h₁ : TokenLaws C s₁) (h₂ : TokenLaws C s₂) (v : C.Token) :
    ∀ᶠ N : ℕ in atTop, ∀ p x U, C.insertion N p (s₁ v) x U = C.insertion N p (s₂ v) x U := by
  filter_upwards [h₁.reflection v, h₂.reflection v] with N a b p x U
  have := (a p (timeMirror x) U).trans (b p (timeMirror x) U).symm
  rwa [timeMirror_timeMirror] at this

/-- So two adjoints give the same pair moments, for all small spacings. -/
theorem TokenLaws.smear_eq {s₁ s₂ : C.Token → C.Token} (h₁ : TokenLaws C s₁) (h₂ : TokenLaws C s₂) {n : ℕ} (v : Fin n → C.Token)
    (t : WilsonFamily.SeparatedTest (n + n)) :
    ∀ᶠ N : ℕ in atTop, ∀ p, C.smear N p (pairTokens s₁ v) t = C.smear N p (pairTokens s₂ v) t := by
  filter_upwards [eventually_all.2 fun i : Fin n => h₁.insertion_eq h₂ (v i)] with N h p
  unfold WilsonFamily.smear
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  unfold WilsonFamily.finiteMoment
  congr 1; funext U
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [pairTokens, Fin.append_left]; exact h _ p _ U
  · simp only [pairTokens, Fin.append_right]

/-! ## One limit -/

/-- **Every phase has the gap `m`**, not only the selected one. -/
def Hierarchy.PhasesGap (T : Hierarchy C) (m : ℝ) : Prop :=
  ∀ (χ : T.Character) (H : HilbertSpace) (A : WightmanTheory H T.labels) (W : T.Continuation), T.PhaseContinuation χ A W → A.EnergyGap m

theorem Hierarchy.PhasesGap.selected {T : Hierarchy C} (laws : T.ConstructionLaws) {m : ℝ} (h : T.PhasesGap m) : T.theory.EnergyGap m :=
  h _ _ _ _ laws.selected

section OneLimit
open Spectrum
variable {T : Hierarchy C} {star' : C.Token → C.Token}

/-- The mean over the phases of the connected correlation. -/
theorem mean_connected (R : T.Reconstructed) (hU : T.UniformPhases) {n : ℕ} (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n)
    (hf : PosTime f) (s : ℕ) : (Continuous fun χ : T.Character => T.connected star' χ v f s) ∧
      ∫ χ, T.connected star' χ v f s ∂T.phaseMeasure =
        (T.paired star' none v f s).re - ∫ χ, ‖T.single (some χ) v f‖ ^ 2 ∂T.phaseMeasure := by
  have := R.normalized
  let P : Option T.Character → ℂ := fun χ => smeared T χ (T.project ∘ pairTokens star' v) (pairTest f hf s)
  let Q : Option T.Character → ℂ := fun χ => smeared T χ (T.project ∘ v) f
  have cP : Continuous fun χ : T.Character => P (some χ) := continuous_smeared R hU _ _
  have cQ : Continuous fun χ : T.Character => Q (some χ) := continuous_smeared R hU _ _
  refine ⟨(Complex.continuous_re.comp cP).sub (cQ.norm.pow 2), ?_⟩
  have e1 : ∫ χ, (P (some χ)).re ∂T.phaseMeasure = (P none).re := by
    have h := integral_smeared R hU (T.project ∘ pairTokens star' v) (pairTest f hf s)
    change _ = (smeared T none _ _).re
    rw [← h]
    exact integral_re (Phases.integrable_of_continuous _ cP)
  change ∫ χ, ((P (some χ)).re - ‖Q (some χ)‖ ^ 2) ∂T.phaseMeasure = (P none).re - ∫ χ, ‖Q (some χ)‖ ^ 2 ∂T.phaseMeasure
  rw [← e1]
  exact integral_sub (Phases.integrable_of_continuous _ (Complex.continuous_re.comp cP)) (Phases.integrable_of_continuous _ (cQ.norm.pow 2))

/-- The pair moment of the mixture is real. -/
theorem paired_im (R : T.Reconstructed) (hU : T.UniformPhases)
    (forms : ∀ χ : T.Character, ∃ (H : HilbertSpace) (A : WightmanTheory H T.labels), A.Axioms ∧ T.HamiltonianForm star' χ A)
    {n : ℕ} (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n) (hf : PosTime f) {s : ℕ} (hs : 1 ≤ s) :
    (T.paired star' none v f s).im = 0 := by
  have := R.normalized
  have h := integral_smeared R hU (T.project ∘ pairTokens star' v) (pairTest f hf s)
  change (smeared T none (T.project ∘ pairTokens star' v) (pairTest f hf s)).im = 0
  rw [← h]
  have i := Phases.integrable_of_continuous T.phaseMeasure (continuous_smeared R hU (T.project ∘ pairTokens star' v) (pairTest f hf s))
  refine (integral_im i).symm.trans (integral_eq_zero_of_ae (Eventually.of_forall fun χ => ?_))
  obtain ⟨H, A, ax, h⟩ := forms χ
  obtain ⟨ψ, h1, -⟩ := h.creates v f hf
  change (T.paired star' (some χ) v f s).im = 0
  rw [h1 s hs, Complex.ofReal_im]

/-- **A gap in every phase gives settling, with an explicit constant.** The constant sees only the pair moment at distance `1`. -/
theorem settles_of_phases (R : T.Reconstructed) (hU : T.UniformPhases) {m : ℝ}
    (forms : ∀ χ : T.Character, ∃ (H : HilbertSpace) (A : WightmanTheory H T.labels),
      A.Axioms ∧ T.HamiltonianForm star' χ A ∧ A.EnergyGap m)
    {n : ℕ} (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n) (hf : PosTime f) {s s' : ℕ} (hs : 1 ≤ s) (hs' : s ≤ s') :
    ‖T.paired star' none v f s - T.paired star' none v f s'‖ ≤ Real.exp m * ‖T.paired star' none v f 1‖ * Real.exp (-(m * s)) := by
  have := R.normalized
  have forms' : ∀ χ : T.Character, ∃ (H : HilbertSpace) (A : WightmanTheory H T.labels), A.Axioms ∧ T.HamiltonianForm star' χ A :=
    fun χ => by obtain ⟨H, A, ax, h, -⟩ := forms χ; exact ⟨H, A, ax, h⟩
  let G : T.Character → ℕ → ℝ := fun χ s => T.connected star' χ v f s
  have mc := fun s => mean_connected (star' := star') R hU v f hf s
  have nn : ∀ χ s, 1 ≤ s → 0 ≤ G χ s := fun χ s hs => by
    obtain ⟨H, A, ax, h⟩ := forms' χ
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    exact ((connected_facts ax h v f hf).1 t).1
  have sharp : ∀ χ s, 1 ≤ s → G χ s ≤ Real.exp m * Real.exp (-(m * s)) * G χ 1 := fun χ s hs => by
    obtain ⟨H, A, ax, h, gap⟩ := forms χ
    obtain ⟨ψ, h1, h2⟩ := h.creates v f hf
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    set φ := ψ - ⟪A.fields.vacuum.1, ψ⟫_ℂ • A.fields.vacuum.1
    have dec : ∀ t : ℕ, G χ (t + 1) ≤ ‖φ‖ ^ 2 * Real.exp (-m) * Real.exp (-m) ^ t := fun t => by
      have k := gap.connected_decay ax.w0 ax.w1.domain.normalizedVacuum ax.w2.translation_vacuum ψ
        (t := ((t + 1 : ℕ) : ℝ)) (by positivity)
      have e : G χ (t + 1) = A.euclideanDecay ψ ((t + 1 : ℕ) : ℝ) - ‖⟪A.fields.vacuum.1, ψ⟫_ℂ‖ ^ 2 := by
        show T.connected star' χ v f (t + 1) = _
        rw [Hierarchy.connected, h1 (t + 1) (Nat.le_add_left 1 t), Complex.ofReal_re, h2]; rfl
      rw [e]
      refine k.trans_eq ?_
      rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2; push_cast; ring
    haveI : (Measure.dirac ()).IsOpenPosMeasure := ⟨fun U _ ⟨u, hu⟩ => by simp [show () ∈ U from hu]⟩
    have key := Clustering.phase_refinement (Measure.dirac ()) (G := fun (_ : Unit) t => G χ (t + 1)) (ρ := Real.exp (-m))
      (fun _ => continuous_const) (fun _ => integrable_const _) (fun _ => connected_convex ax h v f hf) (Real.exp_pos _).le
      (fun t => by simpa using dec t) () 0 t
    simp only [zero_add] at key
    refine key.trans_eq ?_
    congr 1
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have ic : ∀ s, Integrable (fun χ => G χ s) T.phaseMeasure := fun s => Phases.integrable_of_continuous _ (mc s).1
  have I0 : ∀ s, 1 ≤ s → 0 ≤ ∫ χ, G χ s ∂T.phaseMeasure := fun s hs => integral_nonneg fun χ => nn χ s hs
  have Q0 : 0 ≤ ∫ χ, ‖T.single (some χ) v f‖ ^ 2 ∂T.phaseMeasure := integral_nonneg fun _ => by positivity
  have E : ∀ s, 1 ≤ s → ∫ χ, G χ s ∂T.phaseMeasure ≤ Real.exp m * ‖T.paired star' none v f 1‖ * Real.exp (-(m * s)) := fun s hs => by
    have a : ∫ χ, G χ s ∂T.phaseMeasure ≤ Real.exp m * Real.exp (-(m * s)) * ∫ χ, G χ 1 ∂T.phaseMeasure := by
      rw [← integral_const_mul]
      exact integral_mono (ic s) ((ic 1).const_mul _) fun χ => sharp χ s hs
    have b : ∫ χ, G χ 1 ∂T.phaseMeasure ≤ ‖T.paired star' none v f 1‖ := by
      have := (mc 1).2
      have := Complex.re_le_norm (T.paired star' none v f 1)
      show ∫ χ, T.connected star' χ v f 1 ∂T.phaseMeasure ≤ _
      linarith
    calc _ ≤ _ := a
      _ ≤ Real.exp m * Real.exp (-(m * s)) * ‖T.paired star' none v f 1‖ := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by ring
  have mono : ∫ χ, G χ s' ∂T.phaseMeasure ≤ ∫ χ, G χ s ∂T.phaseMeasure := by
    refine integral_mono (ic s') (ic s) fun χ => ?_
    obtain ⟨H, A, ax, h, gap⟩ := forms χ
    obtain ⟨ψ, h1, h2⟩ := h.creates v f hf
    show T.connected star' χ v f s' ≤ T.connected star' χ v f s
    rw [Hierarchy.connected, Hierarchy.connected, h1 s hs, h1 s' (hs.trans hs'), Complex.ofReal_re, Complex.ofReal_re]
    refine sub_le_sub_right (integral_mono_ae (Clustering.integrable_heat ax.w0 ψ (by positivity))
      (Clustering.integrable_heat ax.w0 ψ (by positivity)) ?_) _
    filter_upwards [WightmanTheory.ae_time_nonneg ax.w0 ψ] with p hp
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast hs') hp))
  have re : (T.paired star' none v f s - T.paired star' none v f s') =
      ((∫ χ, G χ s ∂T.phaseMeasure - ∫ χ, G χ s' ∂T.phaseMeasure : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, Complex.sub_re]
      show _ = ∫ χ, T.connected star' χ v f s ∂T.phaseMeasure - ∫ χ, T.connected star' χ v f s' ∂T.phaseMeasure
      rw [(mc s).2, (mc s').2]; ring
    · rw [Complex.ofReal_im, Complex.sub_im, paired_im R hU forms' v f hf hs, paired_im R hU forms' v f hf (hs.trans hs'), sub_zero]
  rw [re, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 mono)]
  have := I0 s' (hs.trans hs')
  exact (sub_le_self _ this).trans (E s hs)

/-- `selected_of_settles` for **every** phase `χ`. Same proof. -/
theorem phase_of_settles (R : T.Reconstructed) (hU : T.UniformPhases)
    (forms : ∀ χ : T.Character, ∃ (H : HilbertSpace) (A : WightmanTheory H T.labels), A.Axioms ∧ T.HamiltonianForm star' χ A)
    {m : ℝ} (dec : T.Settles star' m) (χ : T.Character) {n : ℕ} (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n)
    (hf : PosTime f) (s : ℕ) (hs : 1 ≤ s) :
    T.connected star' χ v f s ≤ Real.exp (-(m * ((s : ℝ) - 1))) * T.connected star' χ v f 1 := by
  have := R.normalized
  have := R.fullSupport
  obtain ⟨K, clus⟩ := dec n v f hf
  have mc := fun s => mean_connected (star' := star') R hU v f hf s
  have facts : ∀ χ : T.Character, (∀ t : ℕ, 0 ≤ T.connected star' χ v f (t + 1) ∧
      T.connected star' χ v f (t + 1) ≤ T.connected star' χ v f 1) ∧
        Tendsto (fun t : ℕ => T.connected star' χ v f (t + 1)) atTop (𝓝 0) := fun χ => by
    obtain ⟨H, A, ax, h⟩ := forms χ
    exact connected_facts ax h v f hf
  have lim : Tendsto (fun t : ℕ => ∫ χ, T.connected star' χ v f (t + 1) ∂T.phaseMeasure) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := T.phaseMeasure)
      (F := fun (t : ℕ) (χ : T.Character) => T.connected star' χ v f (t + 1)) (f := fun _ => (0 : ℝ))
      (fun χ => T.connected star' χ v f 1) (fun t => (mc (t + 1)).1.aestronglyMeasurable)
      (Phases.integrable_of_continuous _ (mc 1).1)
      (fun t => ae_of_all _ fun χ => by rw [Real.norm_of_nonneg ((facts χ).1 t).1]; exact ((facts χ).1 t).2)
      (ae_of_all _ fun χ => (facts χ).2)
    simpa using h
  have key := Clustering.phase_refinement T.phaseMeasure
    (G := fun χ t => T.connected star' χ v f (t + 1)) (ρ := Real.exp (-m)) (C := K * Real.exp (-m)) (fun t => (mc (t + 1)).1)
    (fun t => Phases.integrable_of_continuous _ (mc (t + 1)).1) (fun χ => by
      obtain ⟨H, A, ax, h⟩ := forms χ
      exact connected_convex ax h v f hf) (Real.exp_pos _).le (fun t => ?_) χ 0 (s - 1)
  · obtain ⟨s, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel, zero_add] at key
    refine key.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 2; push_cast; ring
  · have e : K * Real.exp (-m) * Real.exp (-m) ^ t = K * Real.exp (-(m * ((t + 1 : ℕ) : ℝ))) := by
      rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring
    rw [e]
    have h1 := (tendsto_const_nhds (x := ∫ χ, T.connected star' χ v f (t + 1) ∂T.phaseMeasure)).sub lim
    rw [sub_zero] at h1
    refine le_of_tendsto h1 ((eventually_ge_atTop t).mono fun t' ht' => ?_)
    rw [(mc (t + 1)).2, (mc (t' + 1)).2, sub_sub_sub_cancel_right, ← Complex.sub_re]
    exact (Complex.re_le_norm _).trans (clus (t + 1) (t' + 1) (by omega) (by omega))

/-- **Settling is the same as a gap in every phase**, for one limit with the construction laws. -/
theorem settles_iff_phasesGap {order : ℕ → ℕ} (props : T.Properties order) (laws : T.ConstructionLaws) {m : ℝ} (hm : 0 < m) :
    T.Settles laws.star m ↔ T.PhasesGap m := by
  have M := Spectrum.euclideanToHamiltonian
  have R := props.reconstruction
  constructor
  · intro dec χ H A W hW
    have forms : ∀ χ, ∃ (H : HilbertSpace) (A : WightmanTheory H T.labels),
        A.Axioms ∧ T.HamiltonianForm laws.star χ A := fun χ => by
      obtain ⟨H, A, W, h⟩ := laws.phases χ
      exact ⟨H, A, h.axioms, M g C T laws.star R laws.adjoint χ H A W h⟩
    have sel := M g C T laws.star R laws.adjoint χ H A W hW
    refine decayToGap _ _ A hW.axioms m hm _ sel.total ?_
    rintro ψ ⟨n, v, f, hf, h1, h2⟩
    refine ⟨Real.exp m * T.connected laws.star χ v f 1, fun s hs => ?_⟩
    have h := phase_of_settles R laws.uniform forms dec χ v f hf s hs
    rw [exp_shift] at h
    have h3 : T.connected laws.star χ v f s =
        (∫ p, Real.exp (-((s : ℝ) * time p)) ∂A.energyMomentum.diagonal ψ) - ‖T.single (some χ) v f‖ ^ 2 := by
      rw [Hierarchy.connected, h1 s hs, Complex.ofReal_re]
    rw [h2, ← h3]
    exact h.trans_eq (by ring)
  · intro gap n v f hf
    refine ⟨Real.exp m * ‖T.paired laws.star none v f 1‖, fun s s' hs hs' => settles_of_phases R laws.uniform (fun χ => ?_) v f hf hs hs'⟩
    obtain ⟨H, A, W, h⟩ := laws.phases χ
    exact ⟨H, A, h.axioms, M g C T laws.star R laws.adjoint χ H A W h, gap χ H A W h⟩

/-- With one phase only, a gap in every phase is a gap of the selected theory. So then the clause asks nothing beyond one `m` for all limits. -/
theorem phasesGap_iff_of_one_phase [Subsingleton T.Character] {order : ℕ → ℕ} (props : T.Properties order) (laws : T.ConstructionLaws)
    {m : ℝ} (hm : 0 < m) : T.PhasesGap m ↔ T.theory.EnergyGap m := by
  refine ⟨fun h => h.selected laws, fun gap => (settles_iff_phasesGap props laws hm).1 fun n v f hf => ?_⟩
  refine ⟨Real.exp m * ‖T.paired laws.star none v f 1‖, fun s s' hs hs' =>
    settles_of_phases props.reconstruction laws.uniform (fun χ => ?_) v f hf hs hs'⟩
  obtain rfl := Subsingleton.elim T.selected χ
  exact ⟨_, T.theory, props.reconstruction.axioms,
    Spectrum.euclideanToHamiltonian g C T laws.star props.reconstruction laws.adjoint _ _ _ _ laws.selected, gap⟩

end OneLimit

/-! ## The family -/

/-- `PairDecay` for all large `N` instead of infinitely many. -/
def WilsonFamily.PairDecayUniform (C : WilsonFamily g) (m : ℝ) : Prop :=
  ∀ star' : C.Token → C.Token, TokenLaws C star' →
    ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n) (hf : PosTime f),
      ∃ K : ℝ, ∀ s s' : ℕ, 1 ≤ s → s ≤ s' → ∀ η : ℝ, 0 < η → ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        ‖C.smear N p (pairTokens star' v) (pairTest f hf s) - C.smear N p (pairTokens star' v) (pairTest f hf s')‖ ≤
          K * Real.exp (-(m * s)) + η

theorem WilsonFamily.PairDecayUniform.pairDecay {m : ℝ} (h : C.PairDecayUniform m) : C.PairDecay m := fun star' tok n v f hf => by
  obtain ⟨K, hK⟩ := h star' tok n v f hf
  exact ⟨K, fun s s' hs hs' η hη => (hK s s' hs hs' η hη).mono fun _ h => h.frequently⟩

/-- A relation that fails for infinitely many periods fails along a strictly increasing sequence of periods. -/
theorem exists_bad_periods {P : ℕ → ℕ → Prop} (h : ¬ ∀ᶠ p in atTop, ∀ᶠ N in atTop, P p N) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ k, ∃ᶠ N in atTop, ¬ P (p k) N := by
  rw [not_eventually] at h
  obtain ⟨p, hp, hP⟩ := extraction_of_frequently_atTop h
  exact ⟨p, hp, fun k => not_eventually.1 (hP k)⟩

namespace Strong
variable {B : Maxwell.Reference g} {P : Hierarchy C → Prop}

/-- **Moments of a published family are bounded**, for all large periods. This is the compactness that the constant `K` needs. -/
theorem RealizesWith.smear_bounded (h : RealizesWith B C P) {n : ℕ} (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n) :
    ∃ b : ℝ, ∀ᶠ p in atTop, ∀ᶠ N in atTop, ‖C.smear N p v t‖ ≤ b := by
  by_contra hn
  push Not at hn
  obtain ⟨p, hp, bad⟩ : ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ k : ℕ, ∃ᶠ N in atTop, (k : ℝ) < ‖C.smear N (p k) v t‖ :=
    extraction_forall_of_frequently fun k : ℕ => (hn (k : ℝ)).mono fun q hq => hq.mono fun _ h => h
  obtain ⟨-, lattice, values, -, limits⟩ := h
  obtain ⟨q, hq, T, S, L, -⟩ := limits p hp
  obtain ⟨row, a, b⟩ := L.properties.wilson.iterated v t
  have big : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ ‖row k‖ := a.mono fun k hk =>
    le_trans (by exact_mod_cast hq.id_le k) ((isClosed_Ici (a := ((q k : ℕ) : ℝ))).mem_of_frequently_of_tendsto
      ((bad (q k)).mono fun _ h => h.le) hk.norm)
  exact not_tendsto_atTop_of_tendsto_nhds b.norm (tendsto_atTop_mono' _ big tendsto_natCast_atTop_atTop)

/-- **The converse.** If every sequence of volumes has a refinement with a published limit whose phases all have the gap `m`, then `PairDecay m`
holds, and even for all large `N`. -/
theorem RealizesWith.pairDecayUniform {m : ℝ} (h : RealizesWith B C fun T => T.PhasesGap m) : C.PairDecayUniform m := by
  intro star' tok n v f hf
  obtain ⟨b, hb⟩ := h.smear_bounded (pairTokens star' v) (pairTest f hf 1)
  refine ⟨Real.exp m * b, fun s s' hs hs' η hη => ?_⟩
  by_contra hn
  obtain ⟨p, hp, bad⟩ := exists_bad_periods hn
  obtain ⟨-, lattice, values, -, limits⟩ := h
  obtain ⟨q, hq, T, S, L, gap⟩ := limits p hp
  have props := L.properties
  obtain ⟨laws⟩ := L.constructionLaws
  have R := props.reconstruction
  obtain ⟨r1, a1, b1⟩ := props.wilson.iterated (pairTokens star' v) (pairTest f hf s)
  obtain ⟨r2, a2, b2⟩ := props.wilson.iterated (pairTokens star' v) (pairTest f hf s')
  obtain ⟨r3, a3, b3⟩ := props.wilson.iterated (pairTokens star' v) (pairTest f hf 1)
  -- the two adjoints have the same limits
  have same : ∀ s : ℕ, T.paired star' none v f s = T.paired laws.star none v f s := fun s => by
    obtain ⟨r, a, b⟩ := props.wilson.iterated (pairTokens star' v) (pairTest f hf s)
    obtain ⟨r', a', b'⟩ := props.wilson.iterated (pairTokens laws.star v) (pairTest f hf s)
    refine tendsto_nhds_unique (b.congr' ?_) b'
    filter_upwards [a, a'] with k h h'
    exact tendsto_nhds_unique (h.congr' ((tok.smear_eq laws.tokens v (pairTest f hf s)).mono fun N e => e _)) h'
  have low : Real.exp m * b * Real.exp (-(m * s)) + η ≤ ‖T.paired star' none v f s - T.paired star' none v f s'‖ := by
    refine mem_of_iterated_limit (F := {z : ℂ × ℂ | Real.exp m * b * Real.exp (-(m * s)) + η ≤ ‖z.1 - z.2‖})
      (isClosed_le (by fun_prop) (by fun_prop))
      (a := fun k N => (C.smear N ((p ∘ q) k) (pairTokens star' v) (pairTest f hf s),
        C.smear N ((p ∘ q) k) (pairTokens star' v) (pairTest f hf s'))) (row := fun k => (r1 k, r2 k)) ?_ (b1.prodMk_nhds b2)
      (Eventually.of_forall fun k => (bad (q k)).mono fun N h => (not_le.1 h).le)
    filter_upwards [a1, a2] with k h1 h2
    exact h1.prodMk_nhds h2
  have one : ‖T.paired star' none v f 1‖ ≤ b := by
    refine mem_of_iterated_limit (F := {z : ℂ | ‖z‖ ≤ b}) (isClosed_le (by fun_prop) (by fun_prop)) a3 b3 ?_
    exact ((hp.comp hq).tendsto_atTop.eventually hb).mono fun _ h => h.frequently
  have M := Spectrum.euclideanToHamiltonian
  have up := settles_of_phases (star' := laws.star) R laws.uniform (m := m) (fun χ => by
    obtain ⟨H, A, W, h⟩ := laws.phases χ
    exact ⟨H, A, h.axioms, M g C T laws.star R laws.adjoint χ H A W h, gap χ H A W h⟩) v f hf hs hs'
  rw [← same, ← same, ← same] at up
  have : Real.exp m * ‖T.paired star' none v f 1‖ * Real.exp (-(m * s)) ≤ Real.exp m * b * Real.exp (-(m * s)) := by gcongr
  linarith

/-- Every published limit of a family with `PairDecay m` has the gap `m` in every phase. -/
theorem ContinuumLimit.phasesGap {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}
    {S : Upstream.StressData T} (L : ContinuumLimit lattice values volumes T S) (hv : StrictMono volumes) {m : ℝ} (hm : 0 < m)
    (dec : C.PairDecay m) : T.PhasesGap m := by
  obtain ⟨laws⟩ := L.constructionLaws
  exact (settles_iff_phasesGap L.properties laws hm).1 (dec.settles laws.tokens hv L.properties.wilson)

/-- **The clause is false as soon as one phase of one published limit has no gap `m`**, even if the selected phase has one. -/
theorem ContinuumLimit.not_pairDecay {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}
    {S : Upstream.StressData T} (L : ContinuumLimit lattice values volumes T S) (hv : StrictMono volumes) {m : ℝ} (hm : 0 < m)
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels} {W : T.Continuation} (hA : T.PhaseContinuation χ A W)
    (light : ¬ A.EnergyGap m) : ¬ C.PairDecay m := fun dec => light (L.phasesGap hv hm dec χ H A W hA)

/-- **What `PairDecay` says for a published family: the gap `m` in every phase of a limit along every sequence of volumes.** -/
theorem Realizes.pairDecay_iff (h : Realizes B C) {m : ℝ} (hm : 0 < m) :
    C.PairDecay m ↔ RealizesWith B C fun T => T.PhasesGap m := by
  refine ⟨fun dec => ?_, fun h => h.pairDecayUniform.pairDecay⟩
  obtain ⟨tr, lattice, values, fixed, limits⟩ := h
  refine ⟨tr, lattice, values, fixed, fun p hp => ?_⟩
  obtain ⟨q, hq, T, S, L, -⟩ := limits p hp
  exact ⟨q, hq, T, S, L, L.phasesGap (hp.comp hq) hm dec⟩

/-- For a published family, infinitely many `N` are as good as all large `N`. -/
theorem Realizes.pairDecay_iff_uniform (h : Realizes B C) {m : ℝ} (hm : 0 < m) : C.PairDecay m ↔ C.PairDecayUniform m :=
  ⟨fun dec => ((h.pairDecay_iff hm).1 dec).pairDecayUniform, fun h => h.pairDecay⟩

/-- **For a published family `LocalDecay` implies `PairDecay`**, with the same rate. -/
theorem Realizes.pairDecay_of_localDecay (h : Realizes B C) {m : ℝ} (hm : 0 < m) (dec : C.LocalDecay m) : C.PairDecay m := by
  refine (h.pairDecay_iff hm).2 ?_
  obtain ⟨tr, lattice, values, fixed, limits⟩ := h
  refine ⟨tr, lattice, values, fixed, fun p hp => ?_⟩
  obtain ⟨q, hq, T, S, L, -⟩ := limits p hp
  refine ⟨q, hq, T, S, L, ?_⟩
  obtain ⟨laws⟩ := L.constructionLaws
  refine (settles_iff_phasesGap L.properties laws hm).1 fun n v f hf => ?_
  obtain ⟨K, hK⟩ := dec.decays laws.tokens (hp.comp hq) L.properties.wilson n v f hf
  refine ⟨2 * K, fun s s' hs hs' => ?_⟩
  have h1 := hK s hs
  have h2 := hK s' (hs.trans hs')
  have K0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (Real.exp_pos _)
  have e : Real.exp (-(m * s')) ≤ Real.exp (-(m * s)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hs') hm.le))
  have h3 := mul_le_mul_of_nonneg_left e K0
  rw [norm_sub_rev] at h2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (star (T.single none v f) * T.single none v f) _).trans ?_
  linarith

/-- If `K` could depend on `s` and `s'`, the clause would hold for **every** published family and every `m`. -/
theorem Realizes.free_constant (h : Realizes B C) (m : ℝ) (star' : C.Token → C.Token) {n : ℕ} (v : Fin n → C.Token)
    (f : WilsonFamily.SeparatedTest n) (hf : PosTime f) (s s' : ℕ) : ∃ K : ℝ, ∀ η : ℝ, 0 < η → ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      ‖C.smear N p (pairTokens star' v) (pairTest f hf s) - C.smear N p (pairTokens star' v) (pairTest f hf s')‖ ≤
        K * Real.exp (-(m * s)) + η := by
  obtain ⟨b, hb⟩ := h.smear_bounded (pairTokens star' v) (pairTest f hf s)
  obtain ⟨b', hb'⟩ := h.smear_bounded (pairTokens star' v) (pairTest f hf s')
  refine ⟨(b + b') * Real.exp (m * s), fun η hη => ?_⟩
  filter_upwards [hb, hb'] with p h1 h2
  refine (h1.and h2).frequently.mono fun N h => ?_
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact (norm_sub_le _ _).trans (by linarith [h.1, h.2])

end Strong

/-! ## A weaker clause that still gives the goal -/

/-- **OPEN. A weaker clause.** Every sequence of volumes has a refinement along which the pair moments settle, at a rate that may depend on it. -/
def WilsonFamily.PairDecayAlong (C : WilsonFamily g) : Prop :=
  ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ m : ℝ, 0 < m ∧
    ∀ star' : C.Token → C.Token, TokenLaws C star' →
      ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n) (hf : PosTime f),
        ∃ K : ℝ, ∀ s s' : ℕ, 1 ≤ s → s ≤ s' → ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
          ‖C.smear N (p (q k)) (pairTokens star' v) (pairTest f hf s) - C.smear N (p (q k)) (pairTokens star' v) (pairTest f hf s')‖ ≤
            K * Real.exp (-(m * s)) + η

theorem WilsonFamily.PairDecay.along {m : ℝ} (hm : 0 < m) (h : C.PairDecay m) : C.PairDecayAlong := fun p hp =>
  ⟨id, strictMono_id, m, hm, fun star' tok n v f hf => by
    obtain ⟨K, hK⟩ := h star' tok n v f hf
    exact ⟨K, fun s s' hs hs' η hη => hp.tendsto_atTop.eventually (hK s s' hs hs' η hη)⟩⟩

/-- **The weaker clause says exactly: along every sequence of volumes some published limit has a gap in every phase.** -/
theorem Strong.Realizes.pairDecayAlong_iff {B : Strong.Maxwell.Reference g} (h : Strong.Realizes B C) :
    C.PairDecayAlong ↔ Strong.RealizesWith B C fun T => ∃ m : ℝ, 0 < m ∧ T.PhasesGap m := by
  constructor
  · intro dec
    obtain ⟨tr, lattice, values, fixed, limits⟩ := h
    refine ⟨tr, lattice, values, fixed, fun p hp => ?_⟩
    obtain ⟨q, hq, m, hm, dec⟩ := dec p hp
    obtain ⟨q', hq', T, S, L, -⟩ := limits (p ∘ q) (hp.comp hq)
    obtain ⟨laws⟩ := L.constructionLaws
    refine ⟨q ∘ q', hq.comp hq', T, S, L, m, hm, (settles_iff_phasesGap L.properties laws hm).1 fun n v f hf => ?_⟩
    obtain ⟨K, hK⟩ := dec laws.star laws.tokens n v f hf
    refine ⟨K, fun s s' hs hs' => le_of_forall_pos_le_add fun η hη => ?_⟩
    obtain ⟨r1, a1, b1⟩ := L.properties.wilson.iterated (pairTokens laws.star v) (pairTest f hf s)
    obtain ⟨r2, a2, b2⟩ := L.properties.wilson.iterated (pairTokens laws.star v) (pairTest f hf s')
    refine mem_of_iterated_limit (F := {z : ℂ × ℂ | ‖z.1 - z.2‖ ≤ K * Real.exp (-(m * s)) + η})
      (isClosed_le (by fun_prop) (by fun_prop)) (x := (T.paired laws.star none v f s, T.paired laws.star none v f s'))
      (a := fun k N => (C.smear N (((p ∘ q) ∘ q') k) (pairTokens laws.star v) (pairTest f hf s),
        C.smear N (((p ∘ q) ∘ q') k) (pairTokens laws.star v) (pairTest f hf s'))) (row := fun k => (r1 k, r2 k)) ?_
      (b1.prodMk_nhds b2) (hq'.tendsto_atTop.eventually (hK s s' hs hs' η hη))
    filter_upwards [a1, a2] with k h1 h2
    exact h1.prodMk_nhds h2
  · intro h p hp
    obtain ⟨tr, lattice, values, fixed, limits⟩ := h
    obtain ⟨q, hq, T, S, L, m, hm, gap⟩ := limits p hp
    obtain ⟨laws⟩ := L.constructionLaws
    refine ⟨q, hq, m, hm, fun star' tok n v f hf => ?_⟩
    obtain ⟨K, hK⟩ := (settles_iff_phasesGap L.properties laws hm).2 gap n v f hf
    refine ⟨K, fun s s' hs hs' η hη => ?_⟩
    obtain ⟨r1, a1, b1⟩ := L.properties.wilson.iterated (pairTokens laws.star v) (pairTest f hf s)
    obtain ⟨r2, a2, b2⟩ := L.properties.wilson.iterated (pairTokens laws.star v) (pairTest f hf s')
    have near := (b1.sub b2).norm.eventually_lt_const (lt_of_le_of_lt (hK s s' hs hs') (lt_add_of_pos_right _ hη))
    filter_upwards [a1, a2, near] with k h1 h2 h3
    refine Eventually.frequently ?_
    filter_upwards [(h1.sub h2).norm.eventually_lt_const h3, tok.smear_eq laws.tokens v (pairTest f hf s),
      tok.smear_eq laws.tokens v (pairTest f hf s')] with N h4 e1 e2
    rw [e1, e2]
    exact h4.le

/-- **The weaker clause gives the goal** for one published family. -/
theorem Strong.Realizes.withMassGap_of_pairDecayAlong {B : Strong.Maxwell.Reference g} (h : Strong.Realizes B C)
    (dec : C.PairDecayAlong) : Strong.RealizesWith B C fun T => T.theory.HasMassGap := by
  obtain ⟨tr, lattice, values, fixed, limits⟩ := h.pairDecayAlong_iff.1 dec
  refine ⟨tr, lattice, values, fixed, fun p hp => ?_⟩
  obtain ⟨q, hq, T, S, L, m, hm, gap⟩ := limits p hp
  obtain ⟨laws⟩ := L.constructionLaws
  obtain ⟨ψ, hψ⟩ := exists_excited_of_laws L.properties laws
  exact ⟨q, hq, T, S, L, ⟨m, hm, gap.selected laws⟩, WightmanTheory.bddAbove_energyGap L.properties.reconstruction.axioms.w0 hψ⟩

end YangMills

#print axioms YangMills.settles_iff_phasesGap
#print axioms YangMills.phasesGap_iff_of_one_phase
#print axioms YangMills.Strong.ContinuumLimit.not_pairDecay
#print axioms YangMills.Strong.Realizes.pairDecay_iff
#print axioms YangMills.Strong.Realizes.pairDecay_iff_uniform
#print axioms YangMills.Strong.Realizes.pairDecay_of_localDecay
#print axioms YangMills.Strong.Realizes.free_constant
#print axioms YangMills.Strong.Realizes.pairDecayAlong_iff
#print axioms YangMills.Strong.Realizes.withMassGap_of_pairDecayAlong
