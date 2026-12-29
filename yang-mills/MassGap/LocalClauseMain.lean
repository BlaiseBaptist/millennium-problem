import MassGap.LocalClauseSettle
import MassGap.NeutralReferee

/-! # The strong goal from a box test that allows light centre fluxes

**The mass gap is not proved.** `TwistSeed` is **open**, and it is the infrared problem.

`Z` is a finite abelian group in the centre of the gauge group. The test is made on one box of bounded physical size, for the average of the partition function over the twists by some subgroup `B`:

* `B = 0` is the periodic partition function, the old box test. It asks for a gap and for confinement;
* `B = A` is the normalized sum over all twists. It asks for a gap, one vacuum in the neutral sector and heavy magnetic flux. The electric fluxes may be light.

`pairDecay_of_twist`: the test for some `B`, which may change with the period and the spacing, gives `PairDecay`. No smoothness, no cover and no rare event is used.
`yangMillsMassGapStrong_of_twist_or_neutral`: the strong goal, if each group passes this test or the test for the fluxes of a cover. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalClause
open MeasureTheory Filter Finset BoxBridge
open YangMills.Transfer YangMills.LocalBox YangMills.Ultra YangMills.Defect Clustering
open YangMills.BridgeOp (sidesOf)
open YangMills.CoverSeed (wgt wgt_pos zeroClass)
open YangMills.CoverSeed.Neutral (coarse zeroClass_top ClassNeutralSeed pairDecay_of_classNeutral)
open scoped Topology

variable {g : GaugeGroup} {A : Type} [AddCommGroup A] [Fintype A]

/-! ## The clause -/

/-- **The normalized sum over all twists**: `|A|⁻³` times the sum of the partition functions with a twist by the centre. -/
def twSum (Z : Centre A g.image) (haar : Measure g.image) (β : ℝ) (L : Axis → ℕ+) : ℝ := (wgt A)⁻¹ * ∑ φ : Directions → A, twPart Z haar β φ L

/-- The defect `2 log X(2 L; (4 L)³) - log X((4 L)⁴)` of a function `X` of four sides. -/
def boxDefect (X : (Axis → ℕ+) → ℝ) (L : ℕ) : ℝ := 2 * Real.log (X (sidesOf ![L, 2 * L, 2 * L, 2 * L])) - Real.log (X (sidesOf ![2 * L, 2 * L, 2 * L, 2 * L]))

/-- **OPEN. One good box for the twists by some subgroup of the centre.** For large periods and infinitely many spacings there are one box `2 L × (4 L)³`, with `2 L` between two and `2 K` units of the family, and a
subgroup `B`, such that the normalized sum of the partition functions over the twists by `B` is close to one state. This is the infrared problem: a gap in the neutral sector at one fixed physical size. -/
def TwistSeed (Z : Centre A g.image) (C : WilsonFamily g) : Prop :=
  ∃ K : ℕ, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ (B : AddSubgroup A) (_ : Fintype B) (L : ℕ), 256 ≤ L ∧ (C.denominator N : ℕ) ≤ L ∧ L ≤ K * (C.denominator N : ℕ) ∧
    boxDefect (twSum (Z.restrict B) C.haar (C.beta N p)) L ≤ 0.05

/-- **OPEN. The clause with two alternatives.** On one box, the periodic partition function **or** the normalized sum over all twists by the centre is close to one state. -/
def TwoSeed (Z : Centre A g.image) (C : WilsonFamily g) : Prop :=
  ∃ K : ℕ, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ L : ℕ, 256 ≤ L ∧ (C.denominator N : ℕ) ≤ L ∧ L ≤ K * (C.denominator N : ℕ) ∧
    (boxDefect (partitionFunction g C.haar (C.beta N p)) L ≤ 0.05 ∨ boxDefect (twSum Z C.haar (C.beta N p)) L ≤ 0.05)

theorem twSum_bot (Z : Centre A g.image) (haar : Measure g.image) (β : ℝ) [Fintype (⊥ : AddSubgroup A)] : twSum (Z.restrict ⊥) haar β = partitionFunction g haar β := funext fun L => by
  have c : (Fintype.card (⊥ : AddSubgroup A) : ℝ) = 1 := by exact_mod_cast Fintype.card_eq_one_iff_nonempty_unique.2 ⟨inferInstance⟩
  have w : wgt (⊥ : AddSubgroup A) = 1 := by unfold wgt; rw [c, one_pow]
  unfold twSum
  rw [w, inv_one, one_mul, Fintype.sum_eq_single (0 : Directions → (⊥ : AddSubgroup A)) fun φ h => absurd (Subsingleton.elim φ 0) h, twPart_zero]

theorem twSum_top (Z : Centre A g.image) (haar : Measure g.image) (β : ℝ) [Fintype (⊤ : AddSubgroup A)] : twSum (Z.restrict ⊤) haar β = twSum Z haar β := funext fun L => by
  have e : Fintype.card (⊤ : AddSubgroup A) = Fintype.card A := Fintype.card_congr AddSubgroup.topEquiv.toEquiv
  have w : wgt (⊤ : AddSubgroup A) = wgt A := by unfold wgt; rw [e]
  unfold twSum
  rw [w]
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) AddSubgroup.topEquiv.toEquiv) _ _ fun φ => ?_
  have s : ∀ {L : Axis → ℕ+} (p : BoxSite L × Directions), ((CoverSeed.sheet φ p : (⊤ : AddSubgroup A)) : A) = CoverSeed.sheet (fun q => ((φ q : (⊤ : AddSubgroup A)) : A)) p := fun p => by
    unfold CoverSeed.sheet; split_ifs <;> rfl
  show twPart _ haar β φ L = twPart Z haar β (fun q => ((φ q : (⊤ : AddSubgroup A)) : A)) L
  unfold twPart twEnergy twTerm
  simp only [Centre.restrict, s]

/-- **The clause with two alternatives is the case of the two extreme subgroups.** -/
theorem TwoSeed.twistSeed {Z : Centre A g.image} {C : WilsonFamily g} (h : TwoSeed Z C) : TwistSeed Z C := by
  obtain ⟨K, h⟩ := h
  refine ⟨K, h.mono fun p hp => hp.mono fun N ⟨L, h1, h2, h3, h4⟩ => ?_⟩
  rcases h4 with h4 | h4
  · exact ⟨⊥, Fintype.ofFinite _, L, h1, h2, h3, by rw [twSum_bot]; exact h4⟩
  · exact ⟨⊤, Fintype.ofFinite _, L, h1, h2, h3, by rw [twSum_top]; exact h4⟩

/-- The defect of the clause is the one of the descent. -/
theorem defect_eq (Z : Centre A g.image) (haar : Measure g.image) (β : ℝ) (L : ℕ) :
    Syl.A4 (zeroClass (coarse (⊤ : AddSubgroup A) (twZ Z haar β))) L (2 * L) (2 * L) (2 * L) = boxDefect (twSum Z haar β) L := by
  have e : ∀ t b c d, zeroClass (coarse (⊤ : AddSubgroup A) (twZ Z haar β)) t b c d = twSum Z haar β (sidesOf ![t, b, c, d]) := fun t b c d => by
    rw [zeroClass_top]
    unfold twZ twSum
    rw [mul_sum]
  unfold Syl.A4 Syl.Af boxDefect
  simp only [e]

/-! ## `PairDecay` -/

set_option maxHeartbeats 1000000 in
/-- **`PairDecay` from one good box for the twists by some subgroup of the centre.** `seed` is **open**. -/
theorem pairDecay_of_twist {C : WilsonFamily g} (real : Upstream.Realizes C) (Z : Centre A g.image) (seed : TwistSeed Z C) : ∃ r : ℝ, 0 < r ∧ C.PairDecay r := by
  haveI := C.probability; haveI := C.invariantHaar
  obtain ⟨K, seed⟩ := seed
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (K : ℝ) + 1 := ⟨_, rfl⟩
  have k1 : 1 ≤ k := by rw [hk]; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (800 * k) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  refine ⟨r, r0, ?_⟩
  intro star' tok n v f hf
  have reg := real.construction.1
  have four : ∀ p, 4 ∣ (C.period p : ℕ) := by
    obtain ⟨_, tr, _⟩ := real
    exact tr.periodFour
  obtain ⟨B₁, b₁⟩ := exists_uniform_smear_bound real (pairTokens star' v) (pairTest f hf 1)
  refine ⟨2 * Real.exp r * |B₁|, fun s s' hs hss η hη => ?_⟩
  obtain ⟨R₁, hR₁⟩ := exists_time_bound f
  obtain ⟨R₂, hR₂⟩ := exists_time_bound (pairTest f hf s)
  obtain ⟨R₂', hR₂'⟩ := exists_time_bound (pairTest f hf s')
  obtain ⟨ε, hε, hε'⟩ := exists_time_pos hf
  have hg : PosTime (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ)) := posTime_late hf s hR₁ (Nat.le_succ _)
  have hg' : PosTime (lateTest (pairTest f hf s') ((R₁ + 1 : ℕ) : ℝ)) := posTime_late hf s' hR₁ (Nat.le_succ _)
  obtain ⟨R₃, hR₃⟩ := exists_time_bound (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ))
  obtain ⟨R₃', hR₃'⟩ := exists_time_bound (lateTest (pairTest f hf s') ((R₁ + 1 : ℕ) : ℝ))
  obtain ⟨k₀, hk₀⟩ := exists_stencil reg v
  obtain ⟨R₀, hR₀⟩ := exists_turn Z reg v
  have ins : ∀ {n : ℕ} {t : WilsonFamily.SeparatedTest n} {R : ℕ},
      (∀ z ∈ tsupport t, ∀ i, |time (z i)| < R) → Inside t R := fun h z hz => h z (subset_tsupport _ hz)
  obtain ⟨B₂, b₂⟩ := exists_uniform_smear_bound real (pairTokens star' (pairTokens star' v))
    (pairTest (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ)) hg 1)
  obtain ⟨B₃, b₃⟩ := exists_uniform_smear_bound real (pairTokens star' (pairTokens star' v))
    (pairTest (lateTest (pairTest f hf s') ((R₁ + 1 : ℕ) : ℝ)) hg' 1)
  have hper : Tendsto (fun p => (C.period p : ℕ)) atTop atTop := C.periodStrict.tendsto_atTop
  have hperR : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hper
  let θ : ℕ → ℝ := fun p => Real.exp (-(r * (C.period p : ℕ)))
  have hθ0 : Tendsto θ atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop r0 hperR)
  have hθ : Tendsto (fun p => √(θ p)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hθ0
    rwa [Real.sqrt_zero] at h
  set Y := 8 * |B₁| + Fintype.card (Fin 3 → A) * (√|B₂| + √|B₃|) with hY
  have herr : Tendsto (fun p => √(θ p) * Y) atTop (𝓝 0) := by simpa using hθ.mul_const Y
  have hlaws : ∀ w : C.Token, ∀ᶠ N in atTop, ∀ p, LawsAt C star' N p w := fun w => by
    filter_upwards [tok.translate w, tok.reflection w] with N h1 h2 p
    exact ⟨h1 p, h2 p⟩
  have hden : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  filter_upwards [seed, b₁, b₂, b₃, herr.eventually_le_const hη, hθ0.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num),
    hper.eventually_ge_atTop (2 * (R₁ + s') + 2 * (R₂ + (R₁ + 1)) + 2 * (R₃ + 1) + 2 * (R₂' + (R₁ + 1)) + 2 * (R₃' + 1) +
      (2 * (R₁ + 1) + 2 * s' + 2 * R₁ + 5) + (8 * K + 4) + (2 * R₀ + 3))] with p seed c1 c2 c3 hη' θs hP
  refine (seed.and_eventually (c1.and (c2.and (c3.and (reg.eventually_beta_pos.and
    ((eventually_all.2 fun i => hlaws (v i)).and ((eventually_all.2 fun i => hlaws (pairTokens star' v i)).and
      (((hden.const_mul_atTop hε).eventually_ge_atTop (k₀ : ℝ)).and (hden.eventually_ge_atTop (k₀ : ℝ)))))))))).mono ?_
  rintro N ⟨⟨B, fB, L, L256, DL, LK, sd⟩, d1, d2, d3, hβ, lv, lq, k1, k2⟩
  have x0 : 0 < θ p := Real.exp_pos _
  obtain ⟨P', hP'⟩ := four p
  obtain ⟨D, hD⟩ : ∃ D, D = (C.denominator N : ℕ) := ⟨_, rfl⟩
  have D0 : 0 < D := hD ▸ (C.denominator N).pos
  rw [← hD] at DL LK
  obtain ⟨m, hm⟩ : ∃ m, m = P' * D := ⟨_, rfl⟩
  have hl : (side C N p).val = 4 * m := by
    show ((side C N p : ℕ+) : ℕ) = _
    rw [PNat.mul_coe, hP', ← hD, hm]; ring
  have Ln : 2 * L ≤ m := by
    have : 2 * K ≤ P' := by omega
    calc 2 * L ≤ 2 * (K * D) := by omega
      _ = 2 * K * D := by ring
      _ ≤ m := by rw [hm]; exact Nat.mul_le_mul_right _ this
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have P0 : (0 : ℝ) < (C.period p : ℕ) := by exact_mod_cast (C.period p).pos
  have nP : (m : ℝ) = (C.period p : ℕ) * D / 4 := by rw [hm, hP']; push_cast; ring
  have rate : Real.exp (-((m : ℝ) / (100 * L))) ≤ θ p * θ p := by
    show _ ≤ Real.exp _ * Real.exp _
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have Lk : (L : ℝ) ≤ k * D := by
      have : (L : ℝ) ≤ K * D := by exact_mod_cast LK
      have : (0 : ℝ) < D := by exact_mod_cast D0
      rw [hk]; nlinarith
    have : 2 * (r * (C.period p : ℕ)) ≤ (m : ℝ) / (100 * L) := by
      rw [hr, nP, le_div_iff₀ (by positivity), div_mul_eq_mul_div, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left Lk P0.le]
    linarith
  have pr : ((C.period p : ℕ) : ℝ) * C.mesh N * (C.denominator N : ℕ) = (C.period p : ℕ) := by
    have := mesh_mul (C := C) (N := N) 1
    push_cast at this
    linear_combination ((C.period p : ℕ) : ℝ) * this
  have rl : Real.exp (-(r * C.mesh N)) ^ (side C N p).val = θ p := by
    rw [← Real.exp_nat_mul, show ((side C N p).val : ℝ) = (C.period p : ℕ) * (C.denominator N : ℕ) by
      rw [← Nat.cast_mul]; exact congrArg _ (PNat.mul_coe _ _)]
    show _ = Real.exp _
    congr 1
    linear_combination (-r) * pr
  have wide : 2 * R₀ + 2 < (side C N p).val := by
    have : (C.period p : ℕ) ≤ (side C N p).val := by
      show _ ≤ ((side C N p : ℕ+) : ℕ)
      rw [PNat.mul_coe]; exact Nat.le_mul_of_pos_right _ (C.denominator N).pos
    omega
  have main := smear_settle_twist (N := N) (p := p) (Z.restrict B) reg (hβ p).le r0 (fun {ι} b {μ χ} m0 hb hχ i => by
      obtain ⟨j, h1, h2, h3⟩ := light_of_box (Z.restrict B) C.haar (hβ p).le L256 (by rw [defect_eq]; exact sd) Ln (by nlinarith) hl b m0 hb hχ i
      refine ⟨j, h1, h2, h3.trans ?_⟩
      rw [rl]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg (m0 j) _))
    (fun i x k U => hR₀ N p wide i x (fun a => (k a : A)) U)
    (fun i => lv i p) (fun i => lq i p) hf (s := s) (s' := s') (c := R₁ + 1) hs hss hg hg' (ins hR₁) (ins hR₂) (ins hR₃) (ins hR₂') (ins hR₃')
    le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun i => hk₀ i N p)
    (fun z hz => hε' z (subset_tsupport _ hz)) k1 (by exact_mod_cast k2)
  refine main.trans ?_
  have g1 : ‖C.smear N p (pairTokens star' v) (pairTest f hf 1)‖ ≤ |B₁| := d1.trans (le_abs_self _)
  have g2 := Real.sqrt_le_sqrt (d2.trans (le_abs_self _))
  have g3 := Real.sqrt_le_sqrt (d3.trans (le_abs_self _))
  have cq : (Fintype.card (AddChar (Fin 3 → B) ℂ) : ℝ) ≤ Fintype.card (Fin 3 → A) := by
    rw [AddChar.card_eq]
    exact_mod_cast Fintype.card_le_of_injective (fun (k : Fin 3 → B) a => (k a : A)) fun a b h => funext fun i => Subtype.ext (congrFun h i)
  have ex : Real.exp (-(r * ((s : ℝ) - 1))) = Real.exp r * Real.exp (-(r * s)) := by rw [← Real.exp_add]; congr 1; ring
  rw [ex]
  have st : 0 ≤ √(θ p) := Real.sqrt_nonneg _
  have f1 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ 2 * (Real.exp r * Real.exp (-(r * s))) + 8 * √(θ p) by positivity)
  have f2 := mul_le_mul_of_nonneg_left (mul_le_mul cq (add_le_add g2 g3) (by positivity) (by positivity)) st
  have hη'' : √(θ p) * Y ≤ η := hη'
  rw [hY] at hη''
  refine (add_le_add f1 f2).trans ?_
  linarith

/-! ## The strong goal -/

/-- **The strong goal for one group** from a published family that passes the test with two alternatives. `PowerInsertions` is not needed. `seed` is **open**. -/
theorem massGapStrongFor_of_two {B : Strong.Maxwell.Reference g} {C : WilsonFamily g} (real : Strong.Realizes B C) (Z : Centre A g.image) (seed : TwoSeed Z C) : YangMillsMassGapStrongFor g :=
  ⟨B, C, real.withMassGap_of_pairDecay (pairDecay_of_twist real.upstream Z seed.twistSeed)⟩

/-- **The strong goal for all connected simple groups.** `published` is the published theorem. `seed` is **open**: each group passes, on one box of bounded physical size, the test for the twists by some subgroup of its
own centre, or the test for the fluxes of some finite cover. The old box test implies either of them. -/
theorem yangMillsMassGapStrong_of_twist_or_neutral (published : GradedAll.PublishedWithPowers)
    (seed : ∀ (g : GaugeGroup) (_ : g.IsSimple) (_ : g.IsConnected) (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C → PowerInsertions C →
      (∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (Z : Centre A g.image), TwistSeed Z C) ∨ ∃ κ : FiniteCover g, ClassNeutralSeed κ C) : YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, C, real, ins⟩ := published g hg
  rcases seed g hg hc B C real ins with ⟨A, _, _, Z, h⟩ | ⟨κ, h⟩
  · exact ⟨B, C, real.withMassGap_of_pairDecay (pairDecay_of_twist real.upstream Z h)⟩
  · exact ⟨B, C, real.withMassGap_of_pairDecay (pairDecay_of_classNeutral real.upstream ins κ h)⟩

/-- `-1` as a unitary matrix. -/
def negU : UnitaryRepresentation 1 := ⟨-1, Matrix.mem_unitaryGroup_iff.2 (by simp)⟩

/-- `-1` in SU(2). -/
def negSU2 : Sanity.SU2.image := ⟨negU, (Sanity.mem_SU2_iff _).2 (by
  show (-1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1
  simp [Matrix.det_fin_two])⟩

theorem negSU2_sq : negSU2 * negSU2 = 1 := Subtype.ext (Subtype.ext (by
  show (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
  rw [neg_mul_neg, one_mul]))

theorem negSU2_comm (x : Sanity.SU2.image) : negSU2 * x = x * negSU2 := by
  have key : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, -1 * M = M * -1 := fun M => by rw [neg_one_mul, mul_neg_one]
  exact Subtype.ext (Subtype.ext (key x.1.1))

theorem negSU2_ne : negSU2 ≠ 1 := by
  intro h
  have e : (-1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := congrArg (fun x : Sanity.SU2.image => (x.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) h
  have := congrArg Complex.re (congrFun (congrFun e 0) 0)
  norm_num at this

/-- The centre `{1, -1}` of SU(2). -/
def centreSU2 : Centre (ZMod 2) Sanity.SU2.image where
  z a := if a = 0 then 1 else negSU2
  zero := if_pos rfl
  add := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact (one_mul _).symm
    · exact (one_mul _).symm
    · exact (mul_one _).symm
    · exact negSU2_sq.symm
  comm a x := by
    split_ifs
    · rw [one_mul, mul_one]
    · exact negSU2_comm x

/-- **SU(2).** The strong goal from a published family for which, on one box of bounded physical size, the periodic partition function **or** one eighth of the sum of the 64 partition functions with centre twists
is close to one state. `seed` is **open**. -/
theorem SU2_massGapStrong_of_two {B : Strong.Maxwell.Reference Sanity.SU2} {C : WilsonFamily Sanity.SU2} (real : Strong.Realizes B C) (seed : TwoSeed centreSU2 C) :
    YangMillsMassGapStrongFor Sanity.SU2 := massGapStrongFor_of_two real centreSU2 seed

end YangMills.LocalClause

#print axioms YangMills.LocalClause.pairDecay_of_twist
#print axioms YangMills.LocalClause.massGapStrongFor_of_two
#print axioms YangMills.LocalClause.yangMillsMassGapStrong_of_twist_or_neutral
#print axioms YangMills.LocalClause.SU2_massGapStrong_of_two
