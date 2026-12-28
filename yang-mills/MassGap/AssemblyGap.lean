import MassGap.Goal
import MassGap.TransferMain
import MassGap.Existence

/-! # From a physical lattice gap to the mass gap

The transfer uses the box test only to obtain `∃ m > 0, PhysicalGap C m`. Here that statement
replaces `BoxPasses`. `EuclideanToHamiltonian` is still an explicit hypothesis. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open Filter Function

/-- What `YangMillsMassGap` says about one gauge group. -/
def YangMillsMassGapFor (g : GaugeGroup) : Prop :=
  ∃ C : WilsonFamily g, WilsonRegularity C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ,
    StrictMono q ∧ ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ Nonempty T.ConstructionLaws ∧
      T.theory.HasMassGap

theorem yangMillsMassGap_iff_forall : YangMillsMassGap ↔
    ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → YangMillsMassGapFor g := Iff.rfl

/-- A lattice gap `m` in physical units is an energy gap `m` of every limit theory, whatever
the sequence of volumes. This is `uniformGap_of_pieces` without its first step. -/
theorem energyGap_of_physicalGap (M : EuclideanToHamiltonian) {g : GaugeGroup}
    {C : WilsonFamily g} (reg : WilsonRegularity C) {m : ℝ} (hm : 0 < m) (gap : PhysicalGap C m)
    {order : ℕ → ℕ} (ho : StrictMono order) {T : Hierarchy C} (props : T.Properties order)
    (laws : T.ConstructionLaws) : T.theory.EnergyGap m := by
  have rec' := props.reconstruction
  have clus := clusteringLimit Transfer.gapToClustering reg laws.tokens hm gap ho T props.wilson
  have forms : ∀ χ, ∃ (H : HilbertSpace) (A : WightmanTheory H T.labels),
      A.Axioms ∧ T.HamiltonianForm laws.star χ A := fun χ => by
    obtain ⟨H, A, W, h⟩ := laws.phases χ
    exact ⟨H, A, h.axioms, M g C T laws.star rec' laws.adjoint χ H A W h⟩
  have sel := M g C T laws.star rec' laws.adjoint _ _ _ _ laws.selected
  refine decayToGap _ _ T.theory rec'.axioms m hm _ sel.total ?_
  rintro ψ ⟨n, v, f, hf, h1, h2⟩
  refine ⟨Real.exp m * T.connected laws.star T.selected v f 1, fun s hs => ?_⟩
  have h := Spectrum.mixtureToSelected g C T laws.star rec' laws.uniform forms m hm clus n v f
    hf s hs
  have e : Real.exp (-(m * ((s : ℝ) - 1))) = Real.exp m * Real.exp (-(m * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2]
  have h3 : T.connected laws.star T.selected v f s =
      (∫ p, Real.exp (-((s : ℝ) * time p)) ∂T.theory.energyMomentum.diagonal ψ) -
        ‖T.single (some T.selected) v f‖ ^ 2 := by
    rw [Hierarchy.connected, h1 s hs, Complex.ofReal_re]
  rw [← h3]
  calc _ ≤ _ := h
    _ = _ := by rw [e]; ring

/-- **Goal 1.** `massGap_of_passing` with `∃ m > 0, PhysicalGap C m` in place of `BoxPasses`. -/
theorem massGap_of_physicalGap (M : EuclideanToHamiltonian) {g : GaugeGroup} {C : WilsonFamily g}
    (reg : WilsonRegularity C) (gap : ∃ m : ℝ, 0 < m ∧ PhysicalGap C m)
    (limits : ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ T : Hierarchy C,
      T.Properties (p ∘ q) ∧ Nonempty T.ConstructionLaws) : YangMillsMassGapFor g := by
  obtain ⟨m, hm, gap⟩ := gap
  refine ⟨C, reg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, props, laws⟩ := limits p hp
  obtain ⟨ψ, hψ⟩ := exists_excited_of_laws props laws.some
  exact ⟨q, hq, T, props, laws,
    ⟨m, hm, energyGap_of_physicalGap M reg hm gap (hp.comp hq) props laws.some⟩,
    WightmanTheory.bddAbove_energyGap props.reconstruction.axioms.w0 hψ⟩

/-- The same for a family with the published properties. -/
theorem massGap_of_realizes (M : EuclideanToHamiltonian) {g : GaugeGroup} {C : WilsonFamily g}
    (h : Upstream.Realizes C) (gap : ∃ m : ℝ, 0 < m ∧ PhysicalGap C m) :
    YangMillsMassGapFor g :=
  massGap_of_physicalGap M h.construction.1 gap h.construction.2

/-! ## The seed along the couplings of the construction -/

/-- **An open lattice statement, not a definition of convenience.** At the bare couplings
`C.beta N p` of the family, a box of side `L ≥ 256` passes the box test with physical side
`L / denominator N ≤ K`: at every large period, for infinitely many spacings, `K` fixed. -/
def WilsonFamily.SeedAlongCouplings {g : GaugeGroup} (C : WilsonFamily g) : Prop :=
  ∃ K : ℝ, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ L : ℕ+,
    256 ≤ (L : ℕ) ∧ BoxTest g C.haar (C.beta N p) L ∧ (L : ℝ) ≤ K * (C.denominator N : ℕ)

/-- **The recommended route.** No calibration and no two-loop length. -/
theorem physicalGap_of_seedAlongCouplings {g : GaugeGroup} {C : WilsonFamily g}
    (reg : WilsonRegularity C) (seed : C.SeedAlongCouplings) :
    ∃ m : ℝ, 0 < m ∧ PhysicalGap C m := by
  haveI := C.probability
  haveI := C.invariantHaar
  obtain ⟨K₀, seed⟩ := seed
  let K := max K₀ 1
  have hK : 0 < K := one_pos.trans_le (le_max_right _ _)
  refine ⟨1 / 100 / K, by positivity, ?_⟩
  have hper : ∀ᶠ p : ℕ in atTop, 2 * K ≤ (C.period p : ℕ) :=
    (tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop).eventually_ge_atTop _
  filter_upwards [seed, hper] with p hp hkp
  refine (hp.and_eventually (reg.tendsto_beta 0)).mono ?_
  rintro N ⟨⟨L, h256, hL, hLK⟩, hβ⟩
  have hd : (0 : ℝ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
  have hL0 : (0 : ℝ) < (L : ℕ) := by exact_mod_cast L.pos
  have hLd : ((L : ℕ) : ℝ) ≤ K * (C.denominator N : ℕ) :=
    hLK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)
  refine (latticeGap_of_boxTest (hβ p) h256 hL ?_).mono
    (Real.exp_pos _).le (Real.exp_le_exp.2 (neg_le_neg ?_))
  · have : (2 : ℝ) * (L : ℕ) ≤ (C.period p : ℕ) * (C.denominator N : ℕ) :=
      (mul_le_mul_of_nonneg_left hLd zero_le_two).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hkp hd.le)
    rw [PNat.mul_coe]; exact_mod_cast this
  · rw [WilsonFamily.mesh, ← div_eq_mul_inv, div_div (1 / 100 : ℝ)]
    exact div_le_div_of_nonneg_left (by norm_num) hL0 hLd

/-- It is weaker than a seed at all large couplings with calibration, for any length `ℓ`. -/
theorem seedAlongCouplings_of_scalingSeed {g : GaugeGroup} {C : WilsonFamily g} {ℓ : ℝ → ℝ}
    (reg : WilsonRegularity C) (seed : ScalingSeed g C.haar ℓ) (cal : C.Calibrated ℓ) :
    C.SeedAlongCouplings := by
  obtain ⟨K, β₀, hK, seed⟩ := seed
  obtain ⟨A, hA, cal⟩ := cal
  refine ⟨K * A, cal.mono fun p hp => (hp.and_eventually (reg.tendsto_beta β₀)).mono ?_⟩
  rintro N ⟨hN, hβ⟩
  obtain ⟨L, h256, hL, hLK⟩ := seed _ (hβ p)
  exact ⟨L, h256, hL, hLK.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hN hK.le)⟩

/-- It is weaker than `BoxPasses`, which asks for one physical size exactly. -/
theorem seedAlongCouplings_of_boxPasses {g : GaugeGroup} {C : WilsonFamily g}
    (pass : C.BoxPasses) : C.SeedAlongCouplings := by
  obtain ⟨R, hR⟩ := pass
  refine ⟨(R : ℕ), hR.mono fun p hp => (hp.and_eventually
    (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256)).mono ?_⟩
  rintro N ⟨hN, h256⟩
  refine ⟨R * C.denominator N, ?_, hN, by rw [PNat.mul_coe, Nat.cast_mul]⟩
  rw [PNat.mul_coe]
  exact h256.trans (Nat.le_mul_of_pos_left _ R.pos)

/-- Conversely, if every large coupling has some seed, then the seed along the couplings is a
scaling seed with calibration, for the length `ℓ` = the least passing side. So apart from seeds
at couplings that the construction never uses, nothing is lost or gained by the choice of `ℓ`. -/
theorem seedAlongCouplings_iff_exists_length {g : GaugeGroup} {C : WilsonFamily g}
    (reg : WilsonRegularity C) {β₀ : ℝ}
    (all : ∀ β, β₀ ≤ β → ∃ L : ℕ+, 256 ≤ (L : ℕ) ∧ BoxTest g C.haar β L) :
    C.SeedAlongCouplings ↔ ∃ ℓ : ℝ → ℝ, ScalingSeed g C.haar ℓ ∧ C.Calibrated ℓ := by
  classical
  constructor
  · rintro ⟨K, seed⟩
    let S (β : ℝ) : Set ℕ := {n | ∃ L : ℕ+, (L : ℕ) = n ∧ 256 ≤ (L : ℕ) ∧ BoxTest g C.haar β L}
    refine ⟨fun β => (sInf (S β) : ℕ), ⟨1, β₀, one_pos, fun β hβ => ?_⟩,
      max K 1, one_pos.trans_le (le_max_right _ _), ?_⟩
    · obtain ⟨L, h1, h2⟩ := all β hβ
      obtain ⟨L', e, h1', h2'⟩ := Nat.sInf_mem (s := S β) ⟨L, L, rfl, h1, h2⟩
      exact ⟨L', h1', h2', by rw [one_mul]; exact Nat.cast_le.2 e.le⟩
    · refine seed.mono fun p hp => hp.mono ?_
      rintro N ⟨L, h1, h2, h3⟩
      have : sInf (S (C.beta N p)) ≤ (L : ℕ) := Nat.sInf_le ⟨L, rfl, h1, h2⟩
      calc ((sInf (S (C.beta N p)) : ℕ) : ℝ) ≤ (L : ℕ) := by exact_mod_cast this
        _ ≤ K * (C.denominator N : ℕ) := h3
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  · rintro ⟨ℓ, h1, h2⟩
    exact seedAlongCouplings_of_scalingSeed reg h1 h2

end YangMills

#print axioms YangMills.energyGap_of_physicalGap
#print axioms YangMills.massGap_of_physicalGap
#print axioms YangMills.physicalGap_of_seedAlongCouplings
#print axioms YangMills.seedAlongCouplings_of_scalingSeed
#print axioms YangMills.seedAlongCouplings_of_boxPasses
#print axioms YangMills.seedAlongCouplings_iff_exists_length
