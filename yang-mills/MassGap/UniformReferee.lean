import MassGap.CoverSeedGap
import MassGap.ConversePair
import MassGap.FluxBridgeSigned
import MassGap.FluxRareMoreCore

/-! # The one-box clause with a trivial kernel is the box test

**The mass gap is not proved.** For a cover with trivial kernel (`g` covered by itself) there is one flux class. `classSeed_iff_seedAlongCouplings`: then `ClassSeed` holds **exactly if** the old box test
`SeedAlongCouplings` holds. So it is also equivalent to `OnePair` (`classSeed_iff_onePair`). The radius of a wrong plaquette, the bound on the length of the lines and the number `0.05` make no difference. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.CoverSeed.Uniform
open MeasureTheory Filter Finset
open YangMills.FluxBridge (Good badW)
open YangMills.FluxSeed (lineLength)

variable {g : GaugeGroup} (κ : YangMills.FiniteCover g)

theorem card_kernel [Subsingleton κ.Z] : wgt κ.Z = 1 := by
  haveI := Fintype.card_eq_one_iff.2 ⟨(0 : κ.Z), fun y => Subsingleton.elim _ _⟩
  rw [wgt, this]; norm_num

/-- One class: it has almost the whole weight of the torus. -/
theorem class_near_all [Subsingleton κ.Z] {C : WilsonFamily g} (reg : WilsonRegularity C) (p : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ s : Axis → ℕ, (∀ i, (C.denominator N : ℕ) ≤ s i ∧ s i ≤ (C.period p : ℕ) / 2 * C.denominator N) →
      (1 - η) * partitionFunction g C.haar (C.beta N p) (fun i => Nat.toPNat' (2 * s i)) ≤ famZ κ C N p 0 s ∧
        famZ κ C N p 0 s ≤ partitionFunction g C.haar (C.beta N p) (fun i => Nat.toPNat' (2 * s i)) := by
  haveI := C.probability; haveI := C.invariantHaar
  obtain ⟨ρ₁, ρ₂, ρ₃, ρ₅, h⟩ := FluxRare.good_rare_uniform reg (BridgeSigned.cut_pos κ)
  filter_upwards [h p 0 η hη, reg.eventually_beta_pos] with N h hβ s hs
  obtain ⟨f, w⟩ := h s hs
  rw [pow_zero, mul_one] at w
  obtain ⟨L, hL⟩ : ∃ L : Axis → ℕ+, L = fun i => Nat.toPNat' (2 * s i) := ⟨_, rfl⟩
  have Lv : ∀ i, (L i).val = 2 * s i := fun i => by
    have := (hs i).1; have := (C.denominator N).pos
    rw [hL]; show ((Nat.toPNat' (2 * s i) : ℕ+) : ℕ) = _
    rw [Nat.toPNat'_coe, if_pos (by omega)]
  unfold famZ classZ
  rw [← hL] at w ⊢
  have int := FluxRare.integrable_weight (L := L) C.haar (hβ p).le
  have mc := BridgeSigned.measurableSet_classSet (L := L) κ (lineLength C N) 0
  have ic := int.indicator mc
  have mg := FluxRare.measurable_good (g := g) (L := L) (BridgeSigned.cut κ) (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N)
  have ig : Integrable ({U : BoxConfiguration g L | ¬ Good (BridgeSigned.cut κ) (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) U}.indicator
    fun U => Real.exp (-C.beta N p * boxEnergy U)) (Measure.pi fun _ => C.haar) := int.indicator mg.compl
  constructor
  · have : partitionFunction g C.haar (C.beta N p) L ≤ (∫ U : BoxConfiguration g L, (classSet κ (lineLength C N) 0).indicator (fun U => Real.exp (-C.beta N p * boxEnergy U)) U
        ∂(Measure.pi fun _ => C.haar)) + badW C.haar (C.beta N p) (BridgeSigned.cut κ) (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) L := by
      unfold partitionFunction badW
      rw [← integral_add ic ig]
      refine integral_mono int (ic.add ig) fun U => ?_
      have e0 := (Real.exp_pos (-C.beta N p * boxEnergy U)).le
      by_cases hU : Good (BridgeSigned.cut κ) (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) U
      · obtain ⟨φ, hφ⟩ := (BridgeSigned.class_of_good κ L _ _ _ _ _ (fun i => by rw [Lv]; exact (f i).1) (fun i => by rw [Lv]; exact (f i).2.1)
          (fun i => by rw [Lv]; exact (f i).2.2.1) (fun i => by rw [Lv]; exact (f i).2.2.2) U hU).1
        rw [Subsingleton.elim φ 0] at hφ
        show _ ≤ Set.indicator _ _ U + Set.indicator _ _ U
        rw [Set.indicator_of_mem hφ]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) U)
      · show _ ≤ Set.indicator _ _ U + Set.indicator _ _ U
        rw [Set.indicator_of_mem (show U ∈ {U | ¬ Good _ _ _ _ _ _ U} from hU)]
        exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) U)
    linarith
  · exact integral_mono ic int fun U => Set.indicator_le_self' (fun _ _ => (Real.exp_pos _).le) U

/-- The two defects differ by little. -/
theorem defect_near [Subsingleton κ.Z] {C : WilsonFamily g} (reg : WilsonRegularity C) (p : ℕ) :
    ∀ᶠ N in atTop, ∀ L : ℕ+, (C.denominator N : ℕ) ≤ L → 2 * (L : ℕ) ≤ (C.period p : ℕ) / 2 * C.denominator N →
      |Syl.A4 (zeroClass (famZ κ C N p)) L (2 * L) (2 * L) (2 * L) - (2 * Real.log (partitionFunction g C.haar (C.beta N p) (slab (2 * L) (2 * (2 * L)))) -
        Real.log (partitionFunction g C.haar (C.beta N p) (slab (2 * (2 * L)) (2 * (2 * L)))))| ≤ 0.004 := by
  haveI := C.probability; haveI := C.invariantHaar
  filter_upwards [class_near_all κ reg p (show (0 : ℝ) < 0.001 by norm_num), reg.eventually_beta_pos] with N h hβ L l1 l2
  have key : ∀ t : ℕ+, (t = L ∨ t = 2 * L) → |Real.log (zeroClass (famZ κ C N p) t (2 * L) (2 * L) (2 * L)) -
      Real.log (partitionFunction g C.haar (C.beta N p) (slab (2 * t) (2 * (2 * L))))| ≤ 0.00101 := fun t ht => by
    have tv : (t : ℕ) = L ∨ (t : ℕ) = 2 * L := by rcases ht with h | h <;> rw [h] <;> simp
    obtain ⟨a, b⟩ := h ![(t : ℕ), 2 * L, 2 * L, 2 * L] fun i => by
      have : (![(t : ℕ), 2 * L, 2 * L, 2 * L] : Axis → ℕ) i = L ∨ (![(t : ℕ), 2 * L, 2 * L, 2 * L] : Axis → ℕ) i = 2 * L := by
        fin_cases i
        · exact tv
        all_goals exact Or.inr rfl
      rcases this with h | h <;> rw [h]
      · exact ⟨l1, by omega⟩
      · exact ⟨by omega, l2⟩
    have e : partitionFunction g C.haar (C.beta N p) (fun i => Nat.toPNat' (2 * (![(t : ℕ), 2 * L, 2 * L, 2 * L] : Axis → ℕ) i)) =
        partitionFunction g C.haar (C.beta N p) (slab (2 * t) (2 * (2 * L))) := by
      rw [← partitionFunction_perm g C.haar (C.beta N p) (slab (2 * t) (2 * (2 * L))) (Equiv.swap 0 3)]
      congr 1
      funext i
      apply PNat.eq
      have := t.pos; have := L.pos
      fin_cases i <;> simp [slab, timeAxis, Nat.toPNat'_coe, Fin.last, Equiv.swap_apply_def]
    rw [e] at a b
    have Z := FluxRare.partition_pos' (g := g) C.haar (hβ p).le (slab (2 * t) (2 * (2 * L)))
    rw [zeroClass, card_kernel, one_mul]
    have F : 0 < famZ κ C N p 0 ![(t : ℕ), 2 * L, 2 * L, 2 * L] := lt_of_lt_of_le (by nlinarith) a
    have u := Real.log_le_log F b
    have l := Real.log_le_log (by nlinarith) a
    rw [Real.log_mul (by norm_num) Z.ne'] at l
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - 0.001 by norm_num)
    norm_num at this l
    rw [abs_le]; constructor <;> norm_num <;> linarith
  have a := abs_le.1 (key L (Or.inl rfl))
  have b := abs_le.1 (key (2 * L) (Or.inr rfl))
  rw [PNat.mul_coe, show ((2 : ℕ+) : ℕ) = 2 from rfl] at b
  unfold Syl.A4 Syl.Af
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **For a trivial kernel the one-box clause is the box test**, in both directions. -/
theorem classSeed_iff_seedAlongCouplings [Subsingleton κ.Z] {C : WilsonFamily g} (reg : WilsonRegularity C) : ClassSeed κ C ↔ C.SeedAlongCouplings := by
  haveI := C.probability; haveI := C.invariantHaar
  have hper : ∀ K : ℕ, ∀ᶠ p in atTop, 4 * K + 4 ≤ (C.period p : ℕ) := fun K => C.periodStrict.tendsto_atTop.eventually_ge_atTop _
  have fits : ∀ {K p N L : ℕ}, 4 * K + 4 ≤ (C.period p : ℕ) → L ≤ K * C.denominator N → 2 * L ≤ (C.period p : ℕ) / 2 * C.denominator N := fun h l => by
    refine (Nat.mul_le_mul_left 2 l).trans ?_
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  constructor
  · rintro ⟨K, h⟩
    refine ⟨2 * K, ?_⟩
    filter_upwards [h, hper K] with p h hp
    refine (h.and_eventually (defect_near κ reg p)).mono ?_
    rintro N ⟨⟨L, l1, l2, l3, sd⟩, nr⟩
    have n := abs_le.1 (nr ⟨L, by omega⟩ l2 (fits hp l3))
    refine ⟨2 * ⟨L, by omega⟩, ?_, ?_, ?_⟩
    · rw [PNat.mul_coe]; show 256 ≤ 2 * L; omega
    · unfold BoxTest
      have : Syl.A4 (zeroClass (famZ κ C N p)) ((⟨L, by omega⟩ : ℕ+) : ℕ) (2 * L) (2 * L) (2 * L) ≤ 0.05 := sd
      norm_num at n this ⊢
      linarith [n.1]
    · rw [PNat.mul_coe]
      show ((2 * L : ℕ) : ℝ) ≤ _
      have : (L : ℝ) ≤ K * (C.denominator N : ℕ) := by exact_mod_cast l3
      push_cast; linarith
  · intro seed
    obtain ⟨Q, one⟩ := UltraSlab.oneSlab_of_seedAlongCouplings reg seed (show (0 : ℝ) < 0.01 by norm_num)
    refine ⟨Q, ?_⟩
    filter_upwards [one, hper Q] with p one hp
    refine (one.and_eventually ((defect_near κ reg p).and (reg.eventually_beta_pos.and (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256)))).mono ?_
    rintro N ⟨ind, nr, hβ, hd⟩
    have hd : 256 ≤ (C.denominator N : ℕ) := hd
    have q1 : (C.denominator N : ℕ) ≤ ((Q * C.denominator N : ℕ+) : ℕ) := by rw [PNat.mul_coe]; exact Nat.le_mul_of_pos_left _ Q.pos
    have q2 : ((Q * C.denominator N : ℕ+) : ℕ) ≤ Q * C.denominator N := le_of_eq (PNat.mul_coe _ _)
    have n := abs_le.1 (nr (Q * C.denominator N) q1 (fits hp q2))
    refine ⟨((Q * C.denominator N : ℕ+) : ℕ), hd.trans q1, q1, q2, ?_⟩
    have d := UltraSlab.defectAt_le_of_boxIndep C.haar (hβ p).le (by norm_num) ind
    have l := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 - 0.01) by norm_num)
    norm_num at l d
    unfold defectAt at d
    linarith [n.2]

/-- **For a trivial kernel the one-box clause is one pair.** -/
theorem classSeed_iff_onePair [Subsingleton κ.Z] {C : WilsonFamily g} (reg : WilsonRegularity C) : ClassSeed κ C ↔ ∃ Q : ℕ+, Converse.OnePair C Q 0.01 0.001 :=
  (classSeed_iff_seedAlongCouplings κ reg).trans (Converse.seedAlongCouplings_iff_onePair reg (by norm_num) (by norm_num) (by norm_num))

end YangMills.CoverSeed.Uniform

#print axioms YangMills.CoverSeed.Uniform.classSeed_iff_seedAlongCouplings
#print axioms YangMills.CoverSeed.Uniform.classSeed_iff_onePair
