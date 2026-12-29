import MassGap.AssemblyAll

/-! # The open hypothesis for all connected groups, repaired

`PhysicalGap` is about every eigenvalue of the transfer operator on a periodic spatial torus. For
groups that are not simply connected it is expected to be false because of magnetic flux sectors
(`OtherGroupsFlux.lean`). The chain down to the mass gap never uses it: it uses only decay of the
connected correlations of the insertions, after the limits.

* `Hierarchy.Decays`: that decay, for one limit, with any constant;
* `WilsonFamily.LocalDecay`: its lattice form, with an error that vanishes with the period;
* `yangMillsMassGap_of_localDecay`: the goal from `LocalDecay`, all connected simple groups;
* `LocalDecay.decays`, `localDecay_of_clusters`: it gives `Decays` for every limit, and follows
  from `Clusters` for every limit of a published family;
* `localDecay_of_physicalGap`: `PhysicalGap` implies it.

`LocalDecay` is **open** for every group. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open MeasureTheory Filter Function Set
open scoped Topology

/-! ## One limit theory -/

/-- The lattice limit decorrelates a word from its reflection at rate `m`, with some constant for
each word and test. No sharp constant and no uniformity in the word. -/
def Hierarchy.Decays {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (star' : C.Token → C.Token) (m : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n), PosTime f →
    ∃ K : ℝ, ∀ s : ℕ, 1 ≤ s →
      ‖T.paired star' none v f s - star (T.single none v f) * T.single none v f‖ ≤
        K * Real.exp (-(m * s))

theorem exp_shift (m s : ℝ) :
    Real.exp (-(m * (s - 1))) = Real.exp m * Real.exp (-(m * s)) := by
  rw [← Real.exp_add]; congr 1; ring

theorem Hierarchy.Clusters.decays {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {star' : C.Token → C.Token} {m : ℝ} (h : T.Clusters star' m) : T.Decays star' m :=
  fun n v f hf => ⟨Real.exp m * ‖T.paired star' none v f 1‖, fun s hs =>
    (h n v f hf s hs).trans_eq (by rw [exp_shift]; ring)⟩

open Spectrum in
/-- `Spectrum.mixtureToSelected` with an arbitrary constant in the hypothesis. The proof is the
same; positivity in every phase restores the sharp constant in the conclusion. -/
theorem selected_of_decays {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {star' : C.Token → C.Token} (R : T.Reconstructed) (hU : T.UniformPhases)
    (forms : ∀ χ : T.Character, ∃ (H : HilbertSpace) (A : WightmanTheory H T.labels),
      A.Axioms ∧ T.HamiltonianForm star' χ A) {m : ℝ} (dec : T.Decays star' m) {n : ℕ}
    (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n) (hf : PosTime f) (s : ℕ)
    (hs : 1 ≤ s) : T.connected star' T.selected v f s ≤
      Real.exp (-(m * ((s : ℝ) - 1))) * T.connected star' T.selected v f 1 := by
  have := R.normalized
  have := R.fullSupport
  obtain ⟨K, clus⟩ := dec n v f hf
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
    (C := K * Real.exp (-m)) hc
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
    have h3 := clus (t + 1) (Nat.le_add_left 1 t)
    rw [hP, hQ] at h3
    calc ∫ χ, T.connected star' χ v f (t + 1) ∂T.phaseMeasure
        = (P (t + 1) none).re - ∫ χ, ‖Q (some χ)‖ ^ 2 ∂T.phaseMeasure := by
          rw [← e1, ← integral_sub i1 i2]; rfl
      _ ≤ (P (t + 1) none).re - ‖Q none‖ ^ 2 := by linarith
      _ = (P (t + 1) none - star (Q none) * Q none).re := by
          rw [Complex.sub_re, Complex.star_def, Complex.conj_mul']; norm_cast
      _ ≤ _ := (Complex.re_le_norm _).trans h3
      _ = _ := by
          rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring

/-- Decay of the lattice limit is a gap of the selected theory. -/
theorem energyGap_of_decays {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {order : ℕ → ℕ} (props : T.Properties order) (laws : T.ConstructionLaws) {m : ℝ}
    (hm : 0 < m) (dec : T.Decays laws.star m) : T.theory.EnergyGap m := by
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
  have h := selected_of_decays R laws.uniform forms dec v f hf s hs
  rw [exp_shift] at h
  have h3 : T.connected laws.star T.selected v f s =
      (∫ p, Real.exp (-((s : ℝ) * time p)) ∂T.theory.energyMomentum.diagonal ψ) -
        ‖T.single (some T.selected) v f‖ ^ 2 := by
    rw [Hierarchy.connected, h1 s hs, Complex.ofReal_re]
  rw [h2, ← h3]
  exact h.trans_eq (by ring)

/-! ## The lattice form -/

/-- **OPEN for every group.** On the tori of the construction, a word of insertions and its
reflection decorrelate at the physical rate `m`, up to an error that vanishes as the period grows.
The constant depends on the word and the test, not on the torus. The period is chosen after the
time distance `s` and the error `η`, and only infinitely many spacings are asked for. Nothing is
said about states that insertions do not create from the torus state. -/
def WilsonFamily.LocalDecay {g : GaugeGroup} (C : WilsonFamily g) (m : ℝ) : Prop :=
  ∀ star' : C.Token → C.Token, TokenLaws C star' →
    ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n) (hf : PosTime f),
      ∃ K : ℝ, ∀ s : ℕ, 1 ≤ s → ∀ η : ℝ, 0 < η → ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
        ‖C.smear N p (pairTokens star' v) (pairTest f hf s) -
            star (C.smear N p v f) * C.smear N p v f‖ ≤ K * Real.exp (-(m * s)) + η

/-- The lattice form passes to every limit. -/
theorem WilsonFamily.LocalDecay.decays {g : GaugeGroup} {C : WilsonFamily g} {m : ℝ}
    (h : C.LocalDecay m) {star' : C.Token → C.Token} (tok : TokenLaws C star') {order : ℕ → ℕ}
    (ho : StrictMono order) {T : Hierarchy C}
    (conv : C.Converges order fun v => T.correlation none (T.project ∘ v)) :
    T.Decays star' m := by
  intro n v f hf
  obtain ⟨K, hK⟩ := h star' tok n v f hf
  refine ⟨K, fun s hs => le_of_forall_pos_le_add fun η hη => ?_⟩
  obtain ⟨r1, a1, b1⟩ := conv.iterated (pairTokens star' v) (pairTest f hf s)
  obtain ⟨r2, a2, b2⟩ := conv.iterated v f
  have hF : IsClosed {q : ℂ × ℂ | ‖q.1 - star q.2 * q.2‖ ≤ K * Real.exp (-(m * s)) + η} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine mem_of_iterated_limit hF (x := (T.paired star' none v f s, T.single none v f))
    (a := fun k N => (C.smear N (order k) (pairTokens star' v) (pairTest f hf s),
      C.smear N (order k) v f)) (row := fun k => (r1 k, r2 k)) ?_ (b1.prodMk_nhds b2)
    (ho.tendsto_atTop.eventually (hK s hs η hη))
  filter_upwards [a1, a2] with k h1 h2
  exact h1.prodMk_nhds h2

/-! ## The goal -/

/-- **One published family.** Local decay for it gives the goal for its group. -/
theorem massGapFor_of_localDecay {g : GaugeGroup} {C : WilsonFamily g}
    (h : Upstream.Realizes C) (dec : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m) :
    YangMillsMassGapFor g := by
  obtain ⟨m, hm, dec⟩ := dec
  refine ⟨C, h.construction.1, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, laws⟩ := h.construction.2 p hp
  obtain ⟨ψ, hψ⟩ := exists_excited_of_laws props laws.some
  exact ⟨q, hq, T, props, laws, ⟨m, hm, energyGap_of_decays props laws.some hm
      (dec.decays laws.some.tokens (hp.comp hq) props.wilson)⟩,
    WightmanTheory.bddAbove_energyGap props.reconstruction.axioms.w0 hψ⟩

/-- **The repaired reduction, all connected simple groups.** `published` is the published
existence theorem, not verified here. `openDecay` is open. -/
theorem yangMillsMassGap_of_localDecay (published : UpstreamExistence)
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ∀ C : WilsonFamily g,
      Upstream.Realizes C → ∃ m : ℝ, 0 < m ∧ C.LocalDecay m) : YangMillsMassGap := by
  intro g hg hc
  obtain ⟨C, hC⟩ := published g hg
  exact massGapFor_of_localDecay hC (openDecay g hg hc C hC)

/-! ## Comparison with the old hypothesis -/

/-- Smeared moments are bounded uniformly in the torus, by compactness: every sequence of volumes
has a convergent refinement. -/
theorem exists_uniform_smear_bound {g : GaugeGroup} {C : WilsonFamily g}
    (h : Upstream.Realizes C) {n : ℕ} (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n) :
    ∃ B : ℝ, ∀ᶠ p in atTop, ∀ᶠ N in atTop, ‖C.smear N p v t‖ ≤ B := by
  by_contra hB
  push Not at hB
  obtain ⟨φ, hφ, hbad⟩ := extraction_forall_of_frequently
    (P := fun j p => ∃ᶠ N in atTop, (j : ℝ) < ‖C.smear N p v t‖) fun j => by
      simpa only [not_eventually, not_le] using hB j
  obtain ⟨q, hq, T, props, -⟩ := h.construction.2 φ hφ
  obtain ⟨B, -, hb⟩ := Transfer.exists_smear_bound props.wilson v t
  obtain ⟨k, hk, hBk⟩ := (hb.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop B)).exists
  obtain ⟨N, h1, h2⟩ := ((hbad (q k)).and_eventually hk).exists
  have : (k : ℝ) ≤ q k := by exact_mod_cast hq.le_apply
  exact absurd (h1.trans_le h2) (not_lt.2 (hBk.trans this))

/-- **For a published family, clustering of all its limits gives `LocalDecay`**, at the same rate.
This is a partial converse of `LocalDecay.decays`. It uses compactness in the volume. -/
theorem localDecay_of_clusters {g : GaugeGroup} {C : WilsonFamily g} (h : Upstream.Realizes C)
    {m : ℝ} (clus : ∀ star' : C.Token → C.Token, TokenLaws C star' → ∀ (order : ℕ → ℕ)
      (T : Hierarchy C), StrictMono order → T.Properties order → T.Clusters star' m) :
    C.LocalDecay m := by
  intro star' tok n v f hf
  obtain ⟨B, hB⟩ := exists_uniform_smear_bound h (pairTokens star' v) (pairTest f hf 1)
  refine ⟨Real.exp m * B, fun s hs η hη => ?_⟩
  by_contra hbad
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hbad)
  obtain ⟨q, hq, T, props, -⟩ := h.construction.2 φ hφ
  have ho : StrictMono (φ ∘ q) := hφ.comp hq
  obtain ⟨r1, a1, b1⟩ := props.wilson.iterated (pairTokens star' v) (pairTest f hf s)
  obtain ⟨r2, a2, b2⟩ := props.wilson.iterated v f
  obtain ⟨r3, a3, b3⟩ := props.wilson.iterated (pairTokens star' v) (pairTest f hf 1)
  have hP : ‖T.paired star' none v f 1‖ ≤ B :=
    mem_of_iterated_limit (F := {z : ℂ | ‖z‖ ≤ B}) (isClosed_le continuous_norm continuous_const)
      a3 b3 ((ho.tendsto_atTop.eventually hB).mono fun k hk => hk.frequently)
  have hlim : ‖T.paired star' none v f s - star (T.single none v f) * T.single none v f‖ <
      Real.exp m * B * Real.exp (-(m * s)) + η := by
    refine lt_of_le_of_lt ((clus star' tok _ T ho props n v f hf s hs).trans ?_)
      (lt_add_of_pos_right _ hη)
    rw [exp_shift, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le)
      (Real.exp_pos _).le
  have c1 : Tendsto (fun k => ‖r1 k - star (r2 k) * r2 k‖) atTop (𝓝
      ‖T.paired star' none v f s - star (T.single none v f) * T.single none v f‖) :=
    (b1.sub (b2.star.mul b2)).norm
  obtain ⟨k, hk, h1, h2⟩ := ((c1.eventually_lt_const hlim).and (a1.and a2)).exists
  refine hbad (q k) ?_
  exact (((h1.sub (h2.star.mul h2)).norm.eventually_lt_const hk).mono fun N hN => hN.le).frequently

/-- **The old hypothesis implies the new one**, at the same rate. -/
theorem localDecay_of_physicalGap {g : GaugeGroup} {C : WilsonFamily g} (h : Upstream.Realizes C)
    {m : ℝ} (hm : 0 < m) (gap : PhysicalGap C m) : C.LocalDecay m :=
  localDecay_of_clusters h fun _ tok _ T ho props =>
    clusteringLimit Transfer.gapToClustering h.construction.1 tok hm gap ho T props.wilson

/-- The box test for simply connected groups, local decay for the others. This replaces
`yangMillsMassGap_of_seed`. -/
theorem yangMillsMassGap_of_seed_or_localDecay (published : UpstreamExistence)
    (openSeed : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image →
      ∀ C : WilsonFamily g, Upstream.Realizes C → C.SeedAlongCouplings)
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image →
      ∀ C : WilsonFamily g, Upstream.Realizes C → ∃ m : ℝ, 0 < m ∧ C.LocalDecay m) :
    YangMillsMassGap :=
  yangMillsMassGap_of_localDecay published fun g hg hc C hC => by
    by_cases hs : SimplyConnectedSpace g.image
    · obtain ⟨m, hm, gap⟩ := physicalGap_of_seedAlongCouplings hC.construction.1
        (openSeed g hg hs C hC)
      exact ⟨m, hm, localDecay_of_physicalGap hC hm gap⟩
    · exact openDecay g hg hc hs C hC

end YangMills
