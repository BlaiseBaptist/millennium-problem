import MassGap.NeutralCover
import MassGap.NeutralModel
import MassGap.UniformReferee

/-! # Second reading of the box test for a subgroup of the fluxes

**The mass gap is not proved.**

* `top_iff_boxTest`: for **every** finite cover the test with `B = A` is the old box test `SeedAlongCouplings`. So the clause follows from it (`classNeutral_of_boxTest`);
* `trivial_iff_boxTest`: for a trivial kernel, as for SU(2) covering itself, the clause **is** the old box test, which asks for confinement;
* `neutral_choice`: the subgroup may be fixed for each period. A choice that changes with the spacing gives nothing new;
* `alternating_neutral`, `alternating_fixed`: a function that passes with a subgroup that changes with the period, and with no fixed subgroup;
* `no_box_of_persistent`: a sector without flux whose defect does not tend to zero excludes every box and every subgroup. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.CoverSeed.NeutralReferee
open MeasureTheory Filter Finset
open YangMills.FluxBridge (Good badW)
open YangMills.FluxSeed (lineLength)
open YangMills.CoverSeed.Neutral

/-! ## The whole group of fluxes -/

section Cover
variable {g : GaugeGroup} (κ : YangMills.FiniteCover g)

/-- The sum of all classes is the whole partition function, up to a small error. -/
theorem sum_near_all {C : WilsonFamily g} (reg : WilsonRegularity C) (p : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ s : Axis → ℕ, (∀ i, (C.denominator N : ℕ) ≤ s i ∧ s i ≤ (C.period p : ℕ) / 2 * C.denominator N) →
      |∑ φ, famZ κ C N p φ s - partitionFunction g C.haar (C.beta N p) (fun i => Nat.toPNat' (2 * s i))| ≤
        η * partitionFunction g C.haar (C.beta N p) (fun i => Nat.toPNat' (2 * s i)) := by
  classical
  haveI := C.probability; haveI := C.invariantHaar
  obtain ⟨ρ₁, ρ₂, ρ₃, ρ₅, h⟩ := FluxRare.good_rare_uniform reg (BridgeSigned.cut_pos κ)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Fintype.card (Directions → κ.Z) := ⟨_, rfl⟩
  have c1 : 1 ≤ c := by rw [hc]; exact_mod_cast Fintype.card_pos
  filter_upwards [h p 0 (η / c) (by positivity), reg.eventually_beta_pos] with N h hβ s hs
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
  have ic := fun φ => int.indicator (BridgeSigned.measurableSet_classSet (L := L) κ (lineLength C N) φ)
  have mg := FluxRare.measurable_good (g := g) (L := L) (BridgeSigned.cut κ) (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N)
  have ig : Integrable ({U : BoxConfiguration g L | ¬ Good (BridgeSigned.cut κ) (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) U}.indicator
    fun U => Real.exp (-C.beta N p * boxEnergy U)) (Measure.pi fun _ => C.haar) := int.indicator mg.compl
  rw [← integral_finsetSum _ fun φ _ => ic φ]
  unfold partitionFunction at w ⊢
  rw [← integral_sub (integrable_finsetSum _ fun φ _ => ic φ) int]
  refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (ig.const_mul c) (Eventually.of_forall fun U => ?_)).trans ?_)
  · have e0 := (Real.exp_pos (-C.beta N p * boxEnergy U)).le
    dsimp only
    by_cases hU : Good (BridgeSigned.cut κ) (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) U
    · have n1 : ∀ i, 2 * ρ₁ N + 2 < (L i).val := fun i => by rw [Lv]; exact (f i).1
      have n3 : ∀ i, 2 * ρ₃ N + 2 < (L i).val := fun i => by rw [Lv]; exact (f i).2.1
      have nr : ∀ i, 2 * lineLength C N + 2 < (L i).val := fun i => by rw [Lv]; exact (f i).2.2.1
      have n5 : ∀ i, 2 * ρ₅ N + 2 < (L i).val := fun i => by rw [Lv]; exact (f i).2.2.2
      have key := BridgeOp.class_iff_splits κ n1 n3 nr n5 hU
      obtain ⟨φ, hφ⟩ := (BridgeSigned.class_of_good κ L _ _ _ _ _ n1 n3 nr n5 U hU).1
      rw [Finset.sum_eq_single φ (fun φ' _ ne => Set.indicator_of_notMem (fun h' => ne (((key 0 φ).1 hφ).unique ((key 0 φ').1 h'))) _) (fun h => absurd (mem_univ _) h),
        Set.indicator_of_mem hφ, sub_self, abs_zero]
      exact mul_nonneg (by linarith) (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) U)
    · rw [Set.indicator_of_mem (show U ∈ {U | ¬ Good _ _ _ _ _ _ U} from hU)]
      have a1 : 0 ≤ ∑ φ : Directions → κ.Z, (classSet κ (lineLength C N) φ).indicator (fun U => Real.exp (-C.beta N p * boxEnergy U)) U :=
        Finset.sum_nonneg fun φ _ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) U
      have a2 : ∑ φ : Directions → κ.Z, (classSet κ (lineLength C N) φ).indicator (fun U => Real.exp (-C.beta N p * boxEnergy U)) U ≤ c * Real.exp (-C.beta N p * boxEnergy U) := by
        refine (Finset.sum_le_sum fun φ _ => Set.indicator_le_self' (fun _ _ => (Real.exp_pos _).le) U).trans (le_of_eq ?_)
        rw [sum_const, card_univ, nsmul_eq_mul, hc]
      have a3 := le_mul_of_one_le_left e0 c1
      rw [abs_le]; constructor <;> linarith
  · rw [integral_const_mul]
    have := mul_le_mul_of_nonneg_left w (by linarith : 0 ≤ c)
    refine this.trans (le_of_eq ?_)
    rw [← mul_assoc, mul_div_cancel₀ _ (by linarith : c ≠ 0)]

/-- The clause with the whole group of fluxes. -/
def TopSeed (C : WilsonFamily g) : Prop :=
  ∃ K : ℕ, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ L : ℕ, 256 ≤ L ∧ (C.denominator N : ℕ) ≤ L ∧ L ≤ K * (C.denominator N : ℕ) ∧
    Syl.A4 (zeroClass (coarse (⊤ : AddSubgroup κ.Z) (famZ κ C N p))) L (2 * L) (2 * L) (2 * L) ≤ 0.05

/-- The two defects differ by little. -/
theorem defect_near {C : WilsonFamily g} (reg : WilsonRegularity C) (p : ℕ) :
    ∀ᶠ N in atTop, ∀ L : ℕ+, (C.denominator N : ℕ) ≤ L → 2 * (L : ℕ) ≤ (C.period p : ℕ) / 2 * C.denominator N →
      |Syl.A4 (zeroClass (coarse (⊤ : AddSubgroup κ.Z) (famZ κ C N p))) L (2 * L) (2 * L) (2 * L) - (2 * Real.log (partitionFunction g C.haar (C.beta N p) (slab (2 * L) (2 * (2 * L)))) -
        Real.log (partitionFunction g C.haar (C.beta N p) (slab (2 * (2 * L)) (2 * (2 * L)))))| ≤ 0.004 := by
  haveI := C.probability; haveI := C.invariantHaar
  filter_upwards [sum_near_all κ reg p (show (0 : ℝ) < 0.001 by norm_num), reg.eventually_beta_pos] with N h hβ L l1 l2
  have key : ∀ t : ℕ+, (t = L ∨ t = 2 * L) → |Real.log (zeroClass (coarse (⊤ : AddSubgroup κ.Z) (famZ κ C N p)) t (2 * L) (2 * L) (2 * L)) -
      Real.log (partitionFunction g C.haar (C.beta N p) (slab (2 * t) (2 * (2 * L))))| ≤ 0.00101 := fun t ht => by
    have tv : (t : ℕ) = L ∨ (t : ℕ) = 2 * L := by rcases ht with h | h <;> rw [h] <;> simp
    have a := h ![(t : ℕ), 2 * L, 2 * L, 2 * L] fun i => by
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
    rw [e] at a
    obtain ⟨a, b⟩ := abs_le.1 a
    have Z := FluxRare.partition_pos' (g := g) C.haar (hβ p).le (slab (2 * t) (2 * (2 * L)))
    rw [zeroClass_top]
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ φ, famZ κ C N p φ ![(t : ℕ), 2 * L, 2 * L, 2 * L] := ⟨_, rfl⟩
    rw [← hS] at a b ⊢
    obtain ⟨z, hz⟩ : ∃ z, z = partitionFunction g C.haar (C.beta N p) (slab (2 * t) (2 * (2 * L))) := ⟨_, rfl⟩
    rw [← hz] at a b Z ⊢
    have a : (1 - 0.001) * z ≤ S := by linarith
    have b : S ≤ (1 + 0.001) * z := by linarith
    have F : 0 < S := lt_of_lt_of_le (by nlinarith) a
    have u := Real.log_le_log F b
    have l := Real.log_le_log (by nlinarith) a
    rw [Real.log_mul (by norm_num) Z.ne'] at l u
    have v := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 0.001 by norm_num)
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - 0.001 by norm_num)
    norm_num at this l u v
    rw [abs_le]; constructor <;> norm_num <;> linarith
  have a := abs_le.1 (key L (Or.inl rfl))
  have b := abs_le.1 (key (2 * L) (Or.inr rfl))
  rw [PNat.mul_coe, show ((2 : ℕ+) : ℕ) = 2 from rfl] at b
  unfold Syl.A4 Syl.Af
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **For every finite cover the test with all fluxes is the old box test**, in both directions. -/
theorem top_iff_boxTest {C : WilsonFamily g} (reg : WilsonRegularity C) : TopSeed κ C ↔ C.SeedAlongCouplings := by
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
      have : Syl.A4 (zeroClass (coarse (⊤ : AddSubgroup κ.Z) (famZ κ C N p))) ((⟨L, by omega⟩ : ℕ+) : ℕ) (2 * L) (2 * L) (2 * L) ≤ 0.05 := sd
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

/-- **The old box test gives the clause**, for every finite cover. -/
theorem classNeutral_of_boxTest {C : WilsonFamily g} (reg : WilsonRegularity C) (h : C.SeedAlongCouplings) : ClassNeutralSeed κ C := by
  obtain ⟨K, h⟩ := (top_iff_boxTest κ reg).2 h
  exact ⟨K, h.mono fun p hp => hp.mono fun N ⟨L, h1, h2, h3, h4⟩ => ⟨⊤, L, h1, h2, h3, h4⟩⟩

/-- **For a trivial kernel the clause is the old box test.** So for a group that covers itself it still asks that the electric sectors of its centre are heavy. -/
theorem trivial_iff_boxTest [Subsingleton κ.Z] {C : WilsonFamily g} (reg : WilsonRegularity C) : ClassNeutralSeed κ C ↔ C.SeedAlongCouplings := by
  refine ⟨fun ⟨K, h⟩ => (top_iff_boxTest κ reg).1 ⟨K, h.mono fun p hp => hp.mono fun N ⟨B, L, h1, h2, h3, h4⟩ => ⟨L, h1, h2, h3, ?_⟩⟩, classNeutral_of_boxTest κ reg⟩
  have : B = ⊤ := by
    ext x; exact ⟨fun _ => AddSubgroup.mem_top x, fun _ => Subsingleton.elim 0 x ▸ B.zero_mem⟩
  rwa [this] at h4

end Cover

/-! ## The choice of the subgroup -/

section Choice
variable {g : GaugeGroup} {C : WilsonFamily g} {A : Type} [AddCommGroup A] [Fintype A]

/-- **One subgroup for each period is enough.** -/
theorem neutral_choice {Z : ℕ → ℕ → (Directions → A) → (Axis → ℕ) → ℝ} : NeutralSeed C Z ↔ ∃ K : ℕ, ∀ᶠ p : ℕ in atTop, ∃ B : AddSubgroup A, ∃ᶠ N : ℕ in atTop, ∃ L : ℕ,
    256 ≤ L ∧ (C.denominator N : ℕ) ≤ L ∧ L ≤ K * (C.denominator N : ℕ) ∧ Syl.A4 (zeroClass (coarse B (Z N p))) L (2 * L) (2 * L) (2 * L) ≤ 0.05 := by
  haveI : Finite (AddSubgroup A) := Finite.of_injective (fun B : AddSubgroup A => (B : Set A)) SetLike.coe_injective
  refine exists_congr fun K => eventually_congr (Eventually.of_forall fun p => ?_)
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact h ((eventually_all.2 hn).mono fun N hN ⟨B, L, h1, h2, h3, h4⟩ => absurd h4 (not_le.2 (hN B L h1 h2 h3)))
  · rintro ⟨B, h⟩
    exact h.mono fun N ⟨L, hL⟩ => ⟨B, L, hL⟩

/-- Equal electric states at even periods, equal magnetic states at odd periods. -/
def Zalt (_ p : ℕ) : (Directions → A) → (Axis → ℕ) → ℝ := if Even p then Referee.Zfree else fun _ _ => (wgt A)⁻¹

theorem coarse_free (B : AddSubgroup A) (s : Axis → ℕ) : coarse B (Referee.Zfree (A := A)) 0 s = 1 := by
  classical
  unfold coarse Referee.Zfree
  rw [Finset.sum_eq_single 0 (fun φ _ h => by simp [h]) (by simp), if_pos (show red B (0 : Directions → A) = 0 from rfl), if_pos rfl]

theorem const_value (B : AddSubgroup A) (s : Axis → ℕ) : wgt (A ⧸ B) * coarse B (fun _ _ => (wgt A)⁻¹) 0 s = Nat.card B ^ 3 := by
  classical
  have w := wgt_quot B 0
  have w0 := wgt_pos (A := A)
  have v0 := wgt_pos (A := A ⧸ B)
  rw [card_thr] at w
  have cs := coarse_split B 0 (fun (_ : Directions → A) (_ : Axis → ℕ) => (wgt A)⁻¹) (ψ := 0) (κ := 0) (fun _ _ => rfl) (fun _ _ => rfl) s
  have cc : (Fintype.card {φ : Directions → A // red B φ = 0} : ℝ) = (Nat.card B : ℝ) ^ 6 := by
    have e : {φ : Directions → A // red B φ = 0} ≃ (Directions → B) :=
      (Equiv.subtypeEquivRight fun φ => red_eq_zero).trans (Equiv.subtypePiEquivPi (p := fun _ (x : A) => x ∈ B))
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_fun, show Nat.card Directions = 6 by rw [Nat.card_eq_fintype_card]; decide]
    push_cast; rfl
  have : coarse B (fun (_ : Directions → A) (_ : Axis → ℕ) => (wgt A)⁻¹) 0 s = (Nat.card B : ℝ) ^ 6 * (wgt A)⁻¹ := by
    unfold coarse
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← cc, Fintype.card_subtype]
  rw [this]
  have b0 : (0 : ℝ) < Nat.card B := by exact_mod_cast Nat.card_pos
  push_cast at w
  rw [w]; field_simp

theorem alternating_neutral : NeutralSeed C (Zalt (A := A)) := by
  refine ⟨1, Eventually.of_forall fun p => Eventually.frequently ?_⟩
  filter_upwards [C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256] with N hN
  by_cases hp : Even p
  · refine ⟨⊤, C.denominator N, hN, le_rfl, by simp, ?_⟩
    simp only [Zalt, if_pos hp, Syl.A4, Syl.Af, zeroClass, coarse_free, wgt_top]; norm_num
  · refine ⟨⊥, C.denominator N, hN, le_rfl, by simp, ?_⟩
    simp only [Zalt, if_neg hp, Syl.A4, Syl.Af, zeroClass, const_value, AddSubgroup.card_bot]; norm_num

/-- **No fixed subgroup passes** for this function, if there is a flux at all. -/
theorem alternating_fixed [Nontrivial A] (B : AddSubgroup A) : ¬ ∃ K : ℕ, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ L : ℕ,
    256 ≤ L ∧ (C.denominator N : ℕ) ≤ L ∧ L ≤ K * (C.denominator N : ℕ) ∧ Syl.A4 (zeroClass (coarse B (Zalt (A := A) N p))) L (2 * L) (2 * L) (2 * L) ≤ 0.05 := by
  rintro ⟨K, h⟩
  obtain ⟨p₀, h⟩ := eventually_atTop.1 h
  obtain ⟨N, L, -, -, -, h1⟩ := (h (2 * p₀) (by omega)).exists
  obtain ⟨N', L', -, -, -, h2⟩ := (h (2 * p₀ + 1) (by omega)).exists
  simp only [Zalt, if_pos (even_two_mul p₀), Syl.A4, Syl.Af, zeroClass, coarse_free, mul_one] at h1
  simp only [Zalt, if_neg (Nat.not_even_two_mul_add_one p₀), Syl.A4, Syl.Af, zeroClass, const_value] at h2
  have w := wgt_quot B 0
  rw [card_thr] at w
  push_cast at w
  have b0 : (0 : ℝ) < Nat.card B := by exact_mod_cast Nat.card_pos
  have l := congrArg Real.log w
  rw [Real.log_mul (by positivity) wgt_pos.ne'] at l
  have c2 : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.one_lt_card (α := A)
  have l2 : 3 * Real.log 2 ≤ Real.log (wgt A) := by
    unfold wgt; rw [Real.log_pow]; push_cast
    have := Real.log_le_log two_pos c2
    linarith
  have := Real.log_two_gt_d9
  linarith

end Choice

/-! ## No gap -/

/-- **A sector without flux that stays away from one state excludes every box and every subgroup.** The only premises are the exact structure and the symmetry. -/
theorem no_box_of_persistent {A : Type} [AddCommGroup A] [Fintype A] {Z : (Directions → A) → (Axis → ℕ) → ℝ} {lo : ℕ} (h : ∀ hi, Twisted Z 0 lo hi) (l2 : 2 ≤ lo) (cov : Covariant Z)
    {c : ℝ} (c0 : 0 < c) (low : ∀ S₀ : ℕ, ∃ S, S₀ ≤ S ∧ c ≤ 2 * Real.log (neutral Z S (2 * S) (2 * S) (2 * S)) - Real.log (neutral Z (2 * S) (2 * S) (2 * S) (2 * S)))
    {L : ℕ} (hL : 256 ≤ L) (lL : lo ≤ L) (B : AddSubgroup A) : ¬ Syl.A4 (zeroClass (coarse B Z)) L (2 * L) (2 * L) (2 * L) ≤ 0.05 := by
  intro seed
  obtain ⟨c', hc'⟩ : ∃ c', c' = min c (Real.log 2) := ⟨_, rfl⟩
  have c'0 : 0 < c' := by rw [hc']; exact lt_min c0 (Real.log_pos one_lt_two)
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨n, hn⟩ := exists_nat_gt (100 * L * (2 / c'))
  obtain ⟨S, hS, low⟩ := low (max n L)
  have LS : L ≤ S := (le_max_right _ _).trans hS
  have S0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 2) (Real.exp (-((0.01 / L) * ((2 * S : ℕ) : ℝ) + 8)) / (120 * ((2 * S : ℕ) : ℝ) ^ 2)) := ⟨_, rfl⟩
  have q0 : (0 : ℝ) < 120 * ((2 * S : ℕ) : ℝ) ^ 2 := by push_cast; positivity
  have ε0 : 0 < ε := by rw [hε]; exact lt_min (by norm_num) (div_pos (Real.exp_pos _) q0)
  have tw := Twisted.coarse (h (2 * S)) le_rfl l2 B (ε' := ε) (by rw [mul_zero]; exact ε0) (cov.symm B)
  have sm : FluxSeed.Small (2 * ε) L (2 * S) := by
    unfold FluxSeed.Small
    have := (le_div_iff₀ q0).1 (hε ▸ min_le_right _ _ : ε ≤ _)
    linarith
  have r : lo ≤ 2 * S ∧ 2 * S ≤ 2 * S := ⟨by omega, le_rfl⟩
  have b := FluxSeed.defect_le (tw.near ε0.le (hε ▸ min_le_left _ _)) (by linarith) hL lL sm seed (S := S) (b := 2 * S) (c := 2 * S) (d := 2 * S) LS le_rfl (by omega) le_rfl (by omega)
    le_rfl (by omega) le_rfl
  have nl := neutral_le (h (2 * S)) l2 B (lL.trans LS) le_rfl r r r
  have nS : (n : ℝ) ≤ S := by exact_mod_cast (le_max_left _ _).trans hS
  have x : 2 / c' < (S : ℝ) / (100 * L) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have x0 : 0 < (S : ℝ) / (100 * L) := by positivity
  have e : Real.exp (-((S : ℝ) / (100 * L))) < c' / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    linarith [Real.add_one_le_exp ((S : ℝ) / (100 * L))]
  have : c' ≤ _ := hc' ▸ min_le_min_right (Real.log 2) low
  linarith [this.trans nl]

end YangMills.CoverSeed.NeutralReferee

#print axioms YangMills.CoverSeed.NeutralReferee.top_iff_boxTest
#print axioms YangMills.CoverSeed.NeutralReferee.classNeutral_of_boxTest
#print axioms YangMills.CoverSeed.NeutralReferee.trivial_iff_boxTest
#print axioms YangMills.CoverSeed.NeutralReferee.neutral_choice
#print axioms YangMills.CoverSeed.NeutralReferee.alternating_neutral
#print axioms YangMills.CoverSeed.NeutralReferee.alternating_fixed
#print axioms YangMills.CoverSeed.NeutralReferee.no_box_of_persistent
