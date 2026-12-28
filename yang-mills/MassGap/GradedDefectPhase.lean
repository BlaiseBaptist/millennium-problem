import MassGap.StrongAssembly

/-! # Several flux sectors do not disturb the gap of the selected phase

**The mass gap is not proved.** `LocalDecay` says that the pair moment of a word and its mirror image tends to the square of its mean.
With several flux sectors this needs equal means in all sectors. The goal does not need it: it speaks about the selected phase, and
every phase has only one vacuum. So it is enough that the pair moments **settle**: they come exponentially close to *some* limit.

* `WilsonFamily.PairDecay` (**open**): on the lattice, the pair moments at the distances `s ≤ s'` differ by `K exp (-m s)`, up to an
  error that vanishes with the period. No one-point function occurs;
* `selected_of_settles`: in the limit, `∫ connected` over the phases is the pair moment minus its limit, since the connected
  correlation of every phase tends to zero. So it decays, and `phase_refinement` gives the rate in every phase;
* `Strong.Realizes.withMassGap_of_pairDecay`: the strong goal for one group from `PairDecay`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

/-! ## One phase -/

section Phase
variable {H : HilbertSpace} {L : FieldLabels} {A : WightmanTheory H L}

theorem euclideanDecay_antitone (w : A.W0) (φ : H.carrier) (t : ℕ) :
    A.euclideanDecay φ ((t : ℝ) + 1) ≤ A.euclideanDecay φ 1 := by
  refine integral_mono_ae (Clustering.integrable_heat w φ (by positivity)) (Clustering.integrable_heat w φ zero_le_one) ?_
  filter_upwards [WightmanTheory.ae_time_nonneg w φ] with p hp
  refine Real.exp_le_exp.2 ?_
  have : 0 ≤ (t : ℝ) * time p := mul_nonneg (Nat.cast_nonneg t) hp
  linarith

/-- A state orthogonal to the vacuum decays to zero, with no rate: the vacuum is unique. -/
theorem euclideanDecay_tendsto (w : A.W0) {φ : H.carrier} (hφ : ⟪A.fields.vacuum.1, φ⟫_ℂ = 0) :
    Tendsto (fun t : ℕ => A.euclideanDecay φ ((t : ℝ) + 1)) atTop (𝓝 0) := by
  have h0 := measurableSet_singleton (0 : Spacetime)
  have a1 : ∀ᵐ p ∂(A.energyMomentum.diagonal φ), p ≠ 0 := by
    have : A.energyMomentum.diagonal φ {0} = 0 := by
      have h := A.energyMomentum.diagonalIdentity h0 φ
      rw [WightmanTheory.projection_singleton_zero w hφ, inner_zero_right] at h
      haveI := A.energyMomentum.finite φ
      exact (measureReal_eq_zero_iff).1 (Complex.ofReal_injective (h.trans Complex.ofReal_zero.symm))
    exact measure_eq_zero_iff_ae_notMem.1 this
  have a2 : ∀ᵐ p ∂(A.energyMomentum.diagonal φ), p ∈ forwardCone := by
    have h := A.energyMomentum.diagonal_eq_zero measurableSet_forwardCone.compl w.positiveEnergy φ
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with p hp
    exact not_not.1 hp
  have e : (0 : ℝ) = ∫ _p : Spacetime, (0 : ℝ) ∂(A.energyMomentum.diagonal φ) := by simp
  rw [e]
  refine tendsto_integral_of_dominated_convergence (fun p => Real.exp (-(1 * time p)))
    (fun t => (Clustering.integrable_heat w φ (s := (t : ℝ) + 1) (by positivity)).aestronglyMeasurable)
    (Clustering.integrable_heat w φ zero_le_one) (fun t => ?_) ?_
  · filter_upwards [WightmanTheory.ae_time_nonneg w φ] with p hp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ (t : ℝ) * time p := mul_nonneg (Nat.cast_nonneg t) hp
    linarith
  · filter_upwards [a1, a2] with p h1 h2
    have hp : 0 < time p := by
      by_contra hn; exact h1 (eq_zero_of_mem_forwardCone h2 hn)
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.atTop_mul_const hp ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- In each phase the connected correlation is nonnegative, at most its value at distance `1`, and tends to zero. -/
theorem connected_facts {star' : C.Token → C.Token} {χ : T.Character} {A : WightmanTheory H T.labels} (ax : A.Axioms)
    (h : T.HamiltonianForm star' χ A) {n : ℕ} (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n) (hf : PosTime f) :
    (∀ t : ℕ, 0 ≤ T.connected star' χ v f (t + 1) ∧ T.connected star' χ v f (t + 1) ≤ T.connected star' χ v f 1) ∧
      Tendsto (fun t : ℕ => T.connected star' χ v f (t + 1)) atTop (𝓝 0) := by
  obtain ⟨ψ, h1, h2⟩ := h.creates v f hf
  set φ := ψ - ⟪A.fields.vacuum.1, ψ⟫_ℂ • A.fields.vacuum.1 with hφ
  have e : ∀ t : ℕ, T.connected star' χ v f (t + 1) = A.euclideanDecay φ ((t : ℝ) + 1) := fun t => by
    have h3 := WightmanTheory.euclideanDecay_eq_add_vacuum ax.w0 ax.w1.domain.normalizedVacuum
      ax.w2.translation_vacuum ψ (t := (t : ℝ) + 1) (by positivity)
    have h4 : T.connected star' χ v f (t + 1) =
        A.euclideanDecay ψ ((t : ℝ) + 1) - ‖⟪A.fields.vacuum.1, ψ⟫_ℂ‖ ^ 2 := by
      rw [Hierarchy.connected, h1 (t + 1) (Nat.le_add_left 1 t), Complex.ofReal_re, h2]
      push_cast; rfl
    rw [h4, h3]; ring
  have o : ⟪A.fields.vacuum.1, φ⟫_ℂ = 0 := by
    rw [hφ, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ax.w1.domain.normalizedVacuum]; simp
  have e1 : T.connected star' χ v f 1 = A.euclideanDecay φ 1 := by simpa using e 0
  refine ⟨fun t => ⟨?_, ?_⟩, ?_⟩
  · rw [e]; exact integral_nonneg fun p => (Real.exp_pos _).le
  · rw [e, e1]; exact euclideanDecay_antitone ax.w0 φ t
  · simp_rw [e]; exact euclideanDecay_tendsto ax.w0 o

end Phase

/-! ## One limit -/

variable {g : GaugeGroup} {C : WilsonFamily g}

/-- The pair moments of a word come exponentially close to each other. -/
def Hierarchy.Settles (T : Hierarchy C) (star' : C.Token → C.Token) (m : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n), PosTime f →
    ∃ K : ℝ, ∀ s s' : ℕ, 1 ≤ s → s ≤ s' →
      ‖T.paired star' none v f s - T.paired star' none v f s'‖ ≤ K * Real.exp (-(m * s))

open Spectrum in
/-- **Settling of the mixture gives decay in every phase.** -/
theorem selected_of_settles {T : Hierarchy C} {star' : C.Token → C.Token} (R : T.Reconstructed) (hU : T.UniformPhases)
    (forms : ∀ χ : T.Character, ∃ (H : HilbertSpace) (A : WightmanTheory H T.labels), A.Axioms ∧ T.HamiltonianForm star' χ A)
    {m : ℝ} (dec : T.Settles star' m) {n : ℕ} (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n) (hf : PosTime f)
    (s : ℕ) (hs : 1 ≤ s) : T.connected star' T.selected v f s ≤
      Real.exp (-(m * ((s : ℝ) - 1))) * T.connected star' T.selected v f 1 := by
  have := R.normalized
  have := R.fullSupport
  obtain ⟨K, clus⟩ := dec n v f hf
  let P : ℕ → Option T.Character → ℂ := fun s χ => smeared T χ (T.project ∘ pairTokens star' v) (pairTest f hf s)
  let Q : Option T.Character → ℂ := fun χ => smeared T χ (T.project ∘ v) f
  have cP : ∀ s, Continuous fun χ : T.Character => P s (some χ) := fun s => continuous_smeared R hU _ _
  have cQ : Continuous fun χ : T.Character => Q (some χ) := continuous_smeared R hU _ _
  have hc : ∀ t : ℕ, Continuous fun χ : T.Character => T.connected star' χ v f (t + 1) :=
    fun t => (Complex.continuous_re.comp (cP (t + 1))).sub (cQ.norm.pow 2)
  have facts : ∀ χ : T.Character, (∀ t : ℕ, 0 ≤ T.connected star' χ v f (t + 1) ∧
      T.connected star' χ v f (t + 1) ≤ T.connected star' χ v f 1) ∧
        Tendsto (fun t : ℕ => T.connected star' χ v f (t + 1)) atTop (𝓝 0) := fun χ => by
    obtain ⟨H, A, ax, h⟩ := forms χ
    exact connected_facts ax h v f hf
  -- the mean over the phases tends to zero
  have lim : Tendsto (fun t : ℕ => ∫ χ, T.connected star' χ v f (t + 1) ∂T.phaseMeasure) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := T.phaseMeasure)
      (F := fun (t : ℕ) (χ : T.Character) => T.connected star' χ v f (t + 1)) (f := fun _ => (0 : ℝ))
      (fun χ => T.connected star' χ v f (0 + 1)) (fun t => (hc t).aestronglyMeasurable)
      (Phases.integrable_of_continuous _ (hc 0))
      (fun t => ae_of_all _ fun χ => by rw [Real.norm_of_nonneg ((facts χ).1 t).1]; exact ((facts χ).1 t).2)
      (ae_of_all _ fun χ => (facts χ).2)
    simpa using h
  -- differences of means are differences of pair moments
  have i1 : ∀ t : ℕ, Integrable (fun χ : T.Character => (P (t + 1) (some χ)).re) T.phaseMeasure := fun t =>
    Phases.integrable_of_continuous _ (Complex.continuous_re.comp (cP _))
  have i2 : Integrable (fun χ : T.Character => ‖Q (some χ)‖ ^ 2) T.phaseMeasure :=
    Phases.integrable_of_continuous _ (cQ.norm.pow 2)
  have mean : ∀ t : ℕ, ∫ χ, T.connected star' χ v f (t + 1) ∂T.phaseMeasure =
      (P (t + 1) none).re - ∫ χ, ‖Q (some χ)‖ ^ 2 ∂T.phaseMeasure := fun t => by
    have e1 : ∫ χ, (P (t + 1) (some χ)).re ∂T.phaseMeasure = (P (t + 1) none).re := by
      have h := integral_smeared R hU (T.project ∘ pairTokens star' v) (pairTest f hf (t + 1))
      change _ = (smeared T none _ _).re
      rw [← h]
      exact integral_re (Phases.integrable_of_continuous _ (cP (t + 1)))
    rw [← e1, ← integral_sub (i1 t) i2]; rfl
  have key := Clustering.phase_refinement T.phaseMeasure
    (G := fun χ t => T.connected star' χ v f (t + 1)) (ρ := Real.exp (-m)) (C := K * Real.exp (-m)) hc
    (fun t => Phases.integrable_of_continuous _ (hc t)) (fun χ => by
      obtain ⟨H, A, ax, h⟩ := forms χ
      exact connected_convex ax h v f hf) (Real.exp_pos _).le (fun t => ?_) T.selected 0 (s - 1)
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
    rw [mean, mean, sub_sub_sub_cancel_right, ← Complex.sub_re]
    exact (Complex.re_le_norm _).trans (clus (t + 1) (t' + 1) (by omega) (by omega))

/-- Settling of the lattice limit is a gap of the selected theory. -/
theorem energyGap_of_settles {T : Hierarchy C} {order : ℕ → ℕ} (props : T.Properties order) (laws : T.ConstructionLaws)
    {m : ℝ} (hm : 0 < m) (dec : T.Settles laws.star m) : T.theory.EnergyGap m := by
  have M := Spectrum.euclideanToHamiltonian
  have R := props.reconstruction
  have forms : ∀ χ, ∃ (H : HilbertSpace) (A : WightmanTheory H T.labels),
      A.Axioms ∧ T.HamiltonianForm laws.star χ A := fun χ => by
    obtain ⟨H, A, W, h⟩ := laws.phases χ
    exact ⟨H, A, h.axioms, M g C T laws.star R laws.adjoint χ H A W h⟩
  have sel := M g C T laws.star R laws.adjoint _ _ _ _ laws.selected
  refine decayToGap _ _ T.theory R.axioms m hm _ sel.total ?_
  rintro ψ ⟨n, v, f, hf, h1, h2⟩
  refine ⟨Real.exp m * T.connected laws.star T.selected v f 1, fun s hs => ?_⟩
  have h := selected_of_settles R laws.uniform forms dec v f hf s hs
  rw [exp_shift] at h
  have h3 : T.connected laws.star T.selected v f s =
      (∫ p, Real.exp (-((s : ℝ) * time p)) ∂T.theory.energyMomentum.diagonal ψ) -
        ‖T.single (some T.selected) v f‖ ^ 2 := by
    rw [Hierarchy.connected, h1 s hs, Complex.ofReal_re]
  rw [h2, ← h3]
  exact h.trans_eq (by ring)

/-! ## The lattice form -/

/-- **OPEN. The pair moments settle.** Unlike `LocalDecay` it does not say what the limit is. -/
def WilsonFamily.PairDecay (C : WilsonFamily g) (m : ℝ) : Prop :=
  ∀ star' : C.Token → C.Token, TokenLaws C star' →
    ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n) (hf : PosTime f),
      ∃ K : ℝ, ∀ s s' : ℕ, 1 ≤ s → s ≤ s' → ∀ η : ℝ, 0 < η → ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
        ‖C.smear N p (pairTokens star' v) (pairTest f hf s) - C.smear N p (pairTokens star' v) (pairTest f hf s')‖ ≤
          K * Real.exp (-(m * s)) + η

/-- The lattice form passes to every limit. -/
theorem WilsonFamily.PairDecay.settles {m : ℝ} (h : C.PairDecay m) {star' : C.Token → C.Token} (tok : TokenLaws C star')
    {order : ℕ → ℕ} (ho : StrictMono order) {T : Hierarchy C}
    (conv : C.Converges order fun v => T.correlation none (T.project ∘ v)) : T.Settles star' m := by
  intro n v f hf
  obtain ⟨K, hK⟩ := h star' tok n v f hf
  refine ⟨K, fun s s' hs hs' => le_of_forall_pos_le_add fun η hη => ?_⟩
  obtain ⟨r1, a1, b1⟩ := conv.iterated (pairTokens star' v) (pairTest f hf s)
  obtain ⟨r2, a2, b2⟩ := conv.iterated (pairTokens star' v) (pairTest f hf s')
  have hF : IsClosed {q : ℂ × ℂ | ‖q.1 - q.2‖ ≤ K * Real.exp (-(m * s)) + η} := isClosed_le (by fun_prop) (by fun_prop)
  refine mem_of_iterated_limit hF (x := (T.paired star' none v f s, T.paired star' none v f s'))
    (a := fun k N => (C.smear N (order k) (pairTokens star' v) (pairTest f hf s),
      C.smear N (order k) (pairTokens star' v) (pairTest f hf s'))) (row := fun k => (r1 k, r2 k)) ?_ (b1.prodMk_nhds b2)
    (ho.tendsto_atTop.eventually (hK s s' hs hs' η hη))
  filter_upwards [a1, a2] with k h1 h2
  exact h1.prodMk_nhds h2

/-- **The mass gap for every published limit of one family**, from `PairDecay`. -/
theorem Strong.Realizes.withMassGap_of_pairDecay {B : Strong.Maxwell.Reference g} (h : Strong.Realizes B C)
    (dec : ∃ m : ℝ, 0 < m ∧ C.PairDecay m) : Strong.RealizesWith B C fun T => T.theory.HasMassGap := by
  obtain ⟨m, hm, dec⟩ := dec
  obtain ⟨tr, lattice, values, fixed, limits⟩ := h
  refine ⟨tr, lattice, values, fixed, fun p hp => ?_⟩
  obtain ⟨q, hq, T, S, L, -⟩ := limits p hp
  have props := L.properties
  obtain ⟨laws⟩ := L.constructionLaws
  obtain ⟨ψ, hψ⟩ := exists_excited_of_laws props laws
  exact ⟨q, hq, T, S, L, ⟨m, hm, energyGap_of_settles props laws hm (dec.settles laws.tokens (hp.comp hq) props.wilson)⟩,
    WightmanTheory.bddAbove_energyGap props.reconstruction.axioms.w0 hψ⟩

end YangMills

#print axioms YangMills.selected_of_settles
#print axioms YangMills.Strong.Realizes.withMassGap_of_pairDecay
