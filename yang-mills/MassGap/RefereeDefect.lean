import MassGap.Ultra
import MassGap.StrongAssembly

/-! # Referee's report on the defect clause: one box instead of all periods

**The mass gap is not proved.**

* `defectAt_le_of_sliceDecay`: on one torus of side `2h`, decay `η` of slice observables at distance `h` and a bound `U` for the
  defect at the shorter time `h/2` give `defectAt h ≤ 4 exp (3U/2) √η`;
* `defectAt_le_of_long`: the same from two numbers made of partition functions only;
* `seedAlongCouplings_of_oneBox`: so one box of fixed physical size with `η exp (3U) ≤ 2 / 10 ^ 4` gives `SeedAlongCouplings`. No
  boundary links, no large period, infinitely many spacings only. The hypothesis is **open**, and stronger than its conclusion;
* `localDecay_of_halfDecay`: decay of word correlations at half the period gives `LocalDecay`, with no second clause.

`RefereeDefect.md` has the discussion. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.RefereeDefect
open MeasureTheory Filter Finset BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox YangMills.Ultra
open scoped InnerProductSpace ComplexConjugate Topology

variable {g : GaugeGroup}

/-- `2 log Z(t × w³) - log Z(2t × w³)`. -/
def slabDefect (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (t w : ℕ+) : ℝ :=
  2 * Real.log (partitionFunction g haar β (slab t w)) - Real.log (partitionFunction g haar β (slab (2 * t) w))

/-! ## Sums over the spectrum -/

section Spectrum
variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ} {w : ℕ+} {ι : Type} {μ : ι → ℝ} {j : ι}
  (h0 : ∀ i, 0 ≤ μ i) (top : ∀ i, μ i ≤ μ j) (hj : 0 < μ j)
  (hs : ∀ n : ℕ+, 2 ≤ (n : ℕ) → HasSum (fun i => μ i ^ (n : ℕ)) (partitionFunction g haar β (slab n w)))
include h0 top hj hs

/-- A bound for the defect bounds the partition function by the top state. -/
theorem partition_le (hβ : 0 ≤ β) {t : ℕ+} (ht : 2 ≤ (t : ℕ)) {U : ℝ} (hU : slabDefect g haar β t w ≤ U) :
    partitionFunction g haar β (slab t w) ≤ Real.exp U * μ j ^ (t : ℕ) := by
  have e2 : ((2 * t : ℕ+) : ℕ) = t + t := by rw [PNat.mul_coe]; exact two_mul _
  set Z := partitionFunction g haar β (slab t w) with hZ
  set Z' := partitionFunction g haar β (slab (2 * t) w) with hZ'
  have Z0 : 0 < Z := YangMills.partitionFunction_pos haar hβ _
  have Z0' : 0 < Z' := YangMills.partitionFunction_pos haar hβ _
  have dbl : Z' ≤ μ j ^ (t : ℕ) * Z := by
    refine hasSum_le (fun i => ?_) (hs (2 * t) (by omega)) ((hs t ht).mul_left (μ j ^ (t : ℕ)))
    rw [e2, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (top i) _) (pow_nonneg (h0 i) _)
  have h2 : Z ^ 2 ≤ Real.exp U * Z' := by
    rw [← Real.exp_log Z0', ← Real.exp_add]
    refine (Real.log_le_iff_le_exp (by positivity)).1 ?_
    unfold slabDefect at hU
    rw [Real.log_pow]; push_cast; linarith
  refine le_of_mul_le_mul_right ?_ Z0
  calc Z * Z = Z ^ 2 := by ring
    _ ≤ _ := h2.trans (mul_le_mul_of_nonneg_left dbl (Real.exp_pos U).le)
    _ = _ := by ring

/-- **A short defect and one eigenvalue ratio bound the defect at the double time.** -/
theorem slabDefect_double_le (hβ : 0 ≤ β) {q : ℕ+} (hq : 2 ≤ (q : ℕ)) {U ρ : ℝ} (hU : slabDefect g haar β q w ≤ U) (hρ : 0 ≤ ρ)
    (gap : ∀ i, i ≠ j → μ i ^ (q : ℕ) ≤ ρ * μ j ^ (q : ℕ)) : slabDefect g haar β (2 * q) w ≤ 2 * (ρ * Real.exp U) := by
  classical
  have e2 : ((2 * q : ℕ+) : ℕ) = q + q := by rw [PNat.mul_coe]; exact two_mul _
  have hZq := partition_le haar h0 top hj hs hβ hq hU
  set T := μ j ^ ((2 * q : ℕ+) : ℕ) with hT
  have T0 : 0 < T := pow_pos hj _
  have eT : T = μ j ^ (q : ℕ) * μ j ^ (q : ℕ) := by rw [hT, e2, pow_add]
  set Z := partitionFunction g haar β (slab (2 * q) w) with hZ
  have Z0 : 0 < Z := YangMills.partitionFunction_pos haar hβ _
  -- the excited states at time `2 q`
  have up : Z ≤ (1 + ρ * Real.exp U) * T := by
    have key : ∀ i, μ i ^ ((2 * q : ℕ+) : ℕ) ≤ (if i = j then T else 0) + ρ * μ j ^ (q : ℕ) * μ i ^ (q : ℕ) := fun i => by
      have p0 : 0 ≤ ρ * μ j ^ (q : ℕ) * μ i ^ (q : ℕ) :=
        mul_nonneg (mul_nonneg hρ (pow_nonneg hj.le _)) (pow_nonneg (h0 i) _)
      split_ifs with hi
      · subst hi; linarith
      · rw [zero_add, e2, pow_add]
        exact mul_le_mul_of_nonneg_right (gap i hi) (pow_nonneg (h0 i) _)
    refine (hasSum_le key (hs (2 * q) (by omega)) ((hasSum_ite_eq j T).add ((hs q hq).mul_left _))).trans ?_
    have := mul_le_mul_of_nonneg_left hZq (mul_nonneg hρ (pow_nonneg hj.le (q : ℕ)))
    calc _ ≤ T + ρ * μ j ^ (q : ℕ) * (Real.exp U * μ j ^ (q : ℕ)) := by linarith
      _ = _ := by rw [eT]; ring
  have low : T ^ 2 ≤ partitionFunction g haar β (slab (2 * (2 * q)) w) := by
    have h := le_hasSum (hs (2 * (2 * q)) (by rw [PNat.mul_coe]; have := (2 * q : ℕ+).pos; change 2 ≤ 2 * _; omega)) j
      fun i _ => pow_nonneg (h0 i) _
    refine le_trans (le_of_eq ?_) h
    rw [hT, ← pow_mul, PNat.mul_coe 2 (2 * q), mul_comm]; rfl
  have x0 : 0 ≤ ρ * Real.exp U := by positivity
  have l1 : Real.log Z ≤ ρ * Real.exp U + Real.log T := by
    refine (Real.log_le_log Z0 up).trans ?_
    rw [Real.log_mul (by positivity) T0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + ρ * Real.exp U by positivity)
    linarith
  have l2 := Real.log_le_log (by positivity) low
  rw [Real.log_pow] at l2
  push_cast at l2
  show 2 * Real.log Z - _ ≤ _
  linarith

end Spectrum

/-! ## One torus -/

/-- **One box.** Decay `η` of slice observables at half the side `h = 2q`, and a bound `U` for the defect at the quarter `q`, bound the
defect of the box test. All quantities belong to tori with cross-section `(2h)³`; no links are fixed. -/
theorem defectAt_le_of_sliceDecay (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β)
    {q : ℕ+} (hq : 2 ≤ (q : ℕ)) {η U : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 16)
    (dec : SliceDecay (g := g) (l := 2 * (2 * q)) haar β η (2 * q : ℕ+)) (hU : slabDefect g haar β q (2 * (2 * q)) ≤ U) :
    defectAt g haar β (2 * q) ≤ 4 * Real.exp (3 / 2 * U) * √η := by
  classical
  set l : ℕ+ := 2 * (2 * q) with hl
  have eh : ((2 * q : ℕ+) : ℕ) = q + q := by rw [PNat.mul_coe]; exact two_mul _
  have el : (l : ℕ) = 2 * ((2 * q : ℕ+) : ℕ) := PNat.mul_coe _ _
  obtain ⟨ι, b, μ, h0, hle, hb⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis
    (Tr g l hβ) (YangMillsMassGap.R5.transferOp_isCompactOperator hβ) (YangMillsMassGap.R5.transferOp_isPositive hβ)
  obtain ⟨hlam, e, he1, he, -, -⟩ := YangMillsMassGap.R5.transferOp_spectral_gap (G := toUGroup g) (S := Sl l) hβ
  have he0 : e ≠ 0 := by
    intro h; rw [h, norm_zero] at he1; exact zero_ne_one he1
  obtain ⟨j, hj⟩ := YangMillsMassGap.EigenBasis.exists_index_of_eigen _ (YangMillsMassGap.R5.transferOp_isSymmetric hβ)
    b μ hb he0 he
  have hj0 : 0 < μ j := hj ▸ hlam
  have top : ∀ i, μ i ≤ μ j := fun i => hj ▸ hle i
  have hs : ∀ n : ℕ+, 2 ≤ (n : ℕ) → HasSum (fun i => μ i ^ (n : ℕ)) (partitionFunction g haar β (slab n l)) := fun n hn => by
    refine Complex.hasSum_ofReal.1 ((hasSum_trace_pow haar hβ b n hn).congr_fun fun i => ?_)
    rw [YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have sh := hs (2 * q) (by omega)
  have sl := hs l (by omega)
  have hZq := partition_le haar h0 top hj0 hs hβ hq hU
  have hZh : partitionFunction g haar β (slab (2 * q) l) ≤ Real.exp U * μ j ^ ((2 * q : ℕ+) : ℕ) := by
    have h1 : partitionFunction g haar β (slab (2 * q) l) ≤ μ j ^ (q : ℕ) * partitionFunction g haar β (slab q l) := by
      refine hasSum_le (fun i => ?_) sh ((hs q hq).mul_left (μ j ^ (q : ℕ)))
      rw [eh, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (top i) _) (pow_nonneg (h0 i) _)
    refine h1.trans ((mul_le_mul_of_nonneg_left hZq (pow_nonneg hj0.le _)).trans (le_of_eq ?_))
    rw [eh, pow_add]; ring
  set ρ := √(4 * η * Real.exp U) with hρ
  have gap : ∀ i, i ≠ j → μ i ^ (q : ℕ) ≤ ρ * μ j ^ (q : ℕ) := fun i hi => by
    have sl' := sl
    rw [slab_self l] at sl'
    have h1 := eigen_le haar hβ b h0 hb (h := (2 * q : ℕ+)) (by omega) el hη hη' dec sh sl' hi top
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, hρ, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, show (q : ℕ) * 2 = ((2 * q : ℕ+) : ℕ) by omega]
    calc _ ≤ _ := h1.trans (mul_le_mul_of_nonneg_left hZh (by positivity))
      _ = _ := by ring
  refine (slabDefect_double_le haar h0 top hj0 hs hβ hq hU (Real.sqrt_nonneg _) gap).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    Real.sqrt_eq_rpow (Real.exp U), ← Real.exp_mul, show 3 / 2 * U = U * (1 / 2) + U by ring, Real.exp_add]
  ring

/-- **Partition functions only.** The infrared input is the defect of the long box, `2 log Z(2h; (2h)³) - log Z(4h; (2h)³) ≤ δ`. -/
theorem defectAt_le_of_long (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β)
    {q : ℕ+} (hq : 2 ≤ (q : ℕ)) {δ U ρ : ℝ} (hρ : 0 ≤ ρ) (hδ : slabDefect g haar β (2 * (2 * q)) (2 * (2 * q)) ≤ δ)
    (hρ' : Real.exp δ - 1 ≤ ρ ^ 4) (hU : slabDefect g haar β q (2 * (2 * q)) ≤ U) :
    defectAt g haar β (2 * q) ≤ 2 * (ρ * Real.exp U) := by
  classical
  obtain ⟨S⟩ := spectralRepresentation g haar ‹_› ‹_› β hβ (2 * (2 * q))
  have e4 : ((2 * (2 * q) : ℕ+) : ℕ) = q * 4 := by rw [PNat.mul_coe, PNat.mul_coe]; change 2 * (2 * (q : ℕ)) = _; ring
  have hl := partition_le haar S.nonneg S.le_top S.top_pos S.trace hβ (t := 2 * (2 * q)) (by omega) hδ
  refine slabDefect_double_le haar S.nonneg S.le_top S.top_pos S.trace hβ hq hU hρ fun i hi => ?_
  have h1 := sum_le_hasSum {i, S.top} (fun k _ => pow_nonneg (S.nonneg k) _) (S.trace (2 * (2 * q)) (by omega))
  rw [sum_pair hi] at h1
  have T0 : 0 ≤ S.eig S.top ^ ((2 * (2 * q) : ℕ+) : ℕ) := pow_nonneg S.top_pos.le _
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (mul_nonneg hρ (pow_nonneg S.top_pos.le _)) ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, ← e4]
  nlinarith

/-! ## One box of fixed physical size -/

/-- **OPEN. One box.** `Q` is a fixed physical length. At every large period, for infinitely many spacings, at the coupling of the
family: on the torus of physical side `4Q`, slice observables at distance `2Q` decorrelate with factor `η`, and the defect at
time `Q` is at most `U`. -/
def OneBox (C : WilsonFamily g) (Q : ℕ+) (η U : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    haveI := C.probability
    SliceDecay (g := g) (l := 2 * (2 * (Q * C.denominator N))) C.haar (C.beta N p) η (2 * (Q * C.denominator N) : ℕ+) ∧
      slabDefect g C.haar (C.beta N p) (Q * C.denominator N) (2 * (2 * (Q * C.denominator N))) ≤ U

/-- **One good box gives the box test along the couplings.** -/
theorem seedAlongCouplings_of_oneBox {C : WilsonFamily g} (reg : WilsonRegularity C) {Q : ℕ+} {η U : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 16) (small : η * Real.exp (3 * U) ≤ 2 / 10 ^ 4) (box : OneBox C Q η U) : C.SeedAlongCouplings := by
  haveI := C.probability; haveI := C.invariantHaar
  refine ⟨2 * (Q : ℕ), box.mono fun p hp => (hp.and_eventually (reg.eventually_beta_pos.and
    (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256))).mono ?_⟩
  rintro N ⟨⟨dec, hU⟩, hβ, hd⟩
  have hd : 256 ≤ (C.denominator N : ℕ) := hd
  have h1 : 256 ≤ ((Q * C.denominator N : ℕ+) : ℕ) := by
    rw [PNat.mul_coe]; exact hd.trans (Nat.le_mul_of_pos_left _ Q.pos)
  have e2 : ((2 * (Q * C.denominator N) : ℕ+) : ℕ) = 2 * (Q * C.denominator N : ℕ) := by rw [PNat.mul_coe, PNat.mul_coe]; rfl
  rw [PNat.mul_coe] at h1
  refine ⟨2 * (Q * C.denominator N), by omega, ?_, by rw [e2]; push_cast; linarith⟩
  rw [boxTest_iff_defectAt]
  refine (defectAt_le_of_sliceDecay C.haar (hβ p).le (by rw [PNat.mul_coe]; omega) hη hη' dec hU).trans ?_
  have h3 : (Real.exp (3 / 2 * U) * √η) ^ 2 ≤ 0.0145 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hη, ← Real.exp_nat_mul, mul_comm]
    refine le_trans (le_of_eq ?_) (small.trans (by norm_num))
    congr 2; push_cast; ring
  have h4 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) h3
  linarith

/-- **SU(2)** from the published theorem and one good box in each published family. The box is **open**. -/
theorem su2_massGapStrong_of_oneBox (published : UpstreamFullExistence)
    (openBox : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C →
      ∃ (Q : ℕ+) (η U : ℝ), 0 ≤ η ∧ η ≤ 1 / 16 ∧ η * Real.exp (3 * U) ≤ 2 / 10 ^ 4 ∧ OneBox C Q η U) :
    YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C hC => by
    obtain ⟨Q, η, U, h1, h2, h3, h4⟩ := openBox B C hC
    obtain ⟨m, hm, gap⟩ := physicalGap_of_seedAlongCouplings hC.upstream.construction.1
      (seedAlongCouplings_of_oneBox hC.upstream.construction.1 h1 h2 h3 h4)
    exact ⟨m, hm, localDecay_of_physicalGap hC.upstream hm gap⟩

/-! ## Words at half the period -/

/-- **OPEN. Decay of words at half the period.** For every word, at every large period and infinitely many spacings, the connected
correlation of the word and its mirror image at half the period is at most `exp (-m P)`. The large periods depend on the word.
Only expectations in the Wilson law of the torus occur. -/
def HalfDecay (C : WilsonFamily g) (m : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n), PosTime f →
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      ‖(wholeSector C N p).connected ((C.period p : ℕ) / 2) (word C N p v f)‖ ≤ Real.exp (-(m * (C.period p : ℕ)))

/-- **Decay at half the period is enough**, by reflection positivity. No defect and no given boundary links. -/
theorem localDecay_of_halfDecay {C : WilsonFamily g} (real : Upstream.Realizes C) {m : ℝ} (hm : 0 < m) (half : HalfDecay C m) :
    C.LocalDecay (2 * m) := by
  intro star' tok n v f hf
  have reg := real.construction.1
  obtain ⟨R₁, hR₁⟩ := exists_time_bound f
  have hin : Inside f R₁ := fun z hz => hR₁ z (subset_tsupport _ hz)
  obtain ⟨ε₁, hε₁, hε'⟩ := exists_time_pos hf
  obtain ⟨k₀, hk₀⟩ := exists_stencil reg v
  obtain ⟨b, hb⟩ := exists_uniform_smear_bound real (pairTokens star' v) (pairTest f hf 1)
  obtain ⟨b', hb'⟩ := exists_uniform_smear_bound real v f
  set B : ℝ := 1 + |b| + b' ^ 2 with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [abs_nonneg b, sq_nonneg b']
  refine ⟨B * Real.exp (2 * m), fun s hs η hη => ?_⟩
  have hden : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  filter_upwards [half n v f hf, hb, hb', C.periodStrict.tendsto_atTop.eventually_ge_atTop (4 * (R₁ + s) + 8)] with p half hb hb' hP
  have hP : 4 * (R₁ + s) + 8 ≤ (C.period p : ℕ) := hP
  refine (half.and_eventually (hb.and (hb'.and (reg.eventually_beta_pos.and
    ((eventually_all.2 fun i => tok.translate (v i)).and ((eventually_all.2 fun i => tok.reflection (v i)).and
      (((hden.const_mul_atTop hε₁).eventually_ge_atTop (k₀ : ℝ)).and (hden.eventually_ge_atTop (k₀ : ℝ))))))))).mono ?_
  rintro N ⟨far, hb, hb', hβ, ht, hr, k1, k2⟩
  have lv : ∀ i, LawsAt C star' N p (v i) := fun i => ⟨ht i p, hr i p⟩
  set P : ℕ := (C.period p : ℕ) with hPdef
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, P / 2 = n₁ + 1 := ⟨P / 2 - 1, by omega⟩
  have hfar : ‖(wholeSector C N p).connected (n₁ + 1) (word C N p v f)‖ ≤ B * Real.exp (-(2 * m)) ^ n₁ := by
    rw [← hn₁]
    refine far.trans (le_trans ?_ (le_mul_of_one_le_left (by positivity) hB1))
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have : (2 : ℝ) * n₁ ≤ P := by exact_mod_cast (by omega : 2 * n₁ ≤ P)
    nlinarith
  have hnear : ‖(wholeSector C N p).connected 1 (word C N p v f)‖ ≤ B := by
    rw [← connected_eq_smear reg (hβ p).le lv hf hin (s := 1) (by omega)]
    calc _ ≤ ‖C.smear N p (pairTokens star' v) (pairTest f hf 1)‖ + ‖star (C.smear N p v f) * C.smear N p v f‖ :=
          norm_sub_le _ _
      _ ≤ |b| + b' ^ 2 := by
          refine add_le_add (hb.trans (le_abs_self _)) ?_
          rw [norm_mul, norm_star, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) hb' 2
      _ ≤ B := by rw [hB]; linarith
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
  rw [connected_eq_smear reg (hβ p).le lv hf hin (s := j + 1) (by omega)]
  refine (connected_geom reg (hβ p).le hin (fun i => hk₀ i N p) (fun z hz => hε' z (subset_tsupport _ hz)) k1
    (by exact_mod_cast k2) (n := n₁) (by omega) (by linarith) (Real.exp_pos _) hnear hfar j (by omega)).trans ?_
  have : Real.exp (-(2 * m)) ^ j = Real.exp (2 * m) * Real.exp (-(2 * m * ((j + 1 : ℕ) : ℝ))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [this, ← mul_assoc]
  linarith

end YangMills.RefereeDefect

#print axioms YangMills.RefereeDefect.defectAt_le_of_sliceDecay
#print axioms YangMills.RefereeDefect.defectAt_le_of_long
#print axioms YangMills.RefereeDefect.seedAlongCouplings_of_oneBox
#print axioms YangMills.RefereeDefect.su2_massGapStrong_of_oneBox
#print axioms YangMills.RefereeDefect.localDecay_of_halfDecay
