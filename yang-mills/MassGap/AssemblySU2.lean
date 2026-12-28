import MassGap.AssemblyGap
import MassGap.Sanity
import MassGap.SpectrumM
import YangMillsMassGap.E8_Machine

/-! # SU(2): the lattice target, calibration and the final theorem

Nothing here proves the mass gap. `su2_massGap` lists what is still assumed. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open Filter Function MeasureTheory
open Sanity (SU2)

/-! ## The lattice target of the main project

`defect`, `SeedAt`, `twoLoopLength` and `SU2ScalingSeed` are copied from `YangMills/Target.lean`
of the main project (lines 26, 30, 44, 48 there). `R5` and `E8` are the same vendored files. -/

/-- `2 log Z(L × (2L)³) − log Z((2L)⁴)`. -/
def defect {d : ℕ} (G : G5A.UGroup d) (β : ℝ) (L : ℕ) : ℝ :=
  E8.seed0 (R5.FwG G β) L

/-- The seed at coupling `β` and scale `L`. -/
def SeedAt {d : ℕ} (G : G5A.UGroup d) (β : ℝ) (L : ℕ) : Prop :=
  256 ≤ L ∧ defect G β L ≤ 0.058

/-- The two-loop length for SU(2), in lattice units, `β = 4/g²`:
`(6π²β/11)^(−51/121) · exp(3π²β/11)`. -/
def twoLoopLength (β : ℝ) : ℝ :=
  (6 * Real.pi ^ 2 * β / 11) ^ (-(51 / 121 : ℝ)) * Real.exp (3 * Real.pi ^ 2 * β / 11)

/-- **Open.** The seed at a scale bounded in physical units as `β → ∞`. -/
def SU2ScalingSeed : Prop :=
  ∃ K β₀ : ℝ, 0 < K ∧ 0 < β₀ ∧ ∀ β, β₀ ≤ β →
    ∃ L : ℕ, SeedAt G5A.UGroup.su2 β L ∧ (L : ℝ) ≤ K * twoLoopLength β

/-! ## Translation -/

/-- The box test is `defect ≤ 0.058`, for every group. Both sides use
`exp (-β ∑ₚ (1 - Re tr Uₚ / d))` with probability Haar measure and the same `β`
(`partitionFunction_eq_ZqG`). Time is the last axis here and the first there. -/
theorem boxTest_iff_defect (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] (β : ℝ) (n : ℕ+) :
    BoxTest g haar β n ↔ defect (BoxBridge.toUGroup g) β n ≤ 0.058 := by
  have key (t : ℕ+) : partitionFunction g haar β (slab t (2 * n)) =
      R5.ZqG (BoxBridge.toUGroup g) β ![(t : ℕ), 2 * n, 2 * n, 2 * n] := by
    rw [BoxBridge.partitionFunction_eq_ZqG,
      ← R5.Zq_perm β ![(t : ℕ), 2 * n, 2 * n, 2 * n] (Equiv.swap 0 3)]
    congr 1
    funext i; fin_cases i <;> rfl
  unfold BoxTest
  rw [key, key]
  rfl

/-- The SU(2) of `Sanity.lean` is the SU(2) of the lattice target. -/
theorem toUGroup_SU2 : BoxBridge.toUGroup SU2 = G5A.UGroup.su2 := by
  have h : (BoxBridge.toUGroup SU2).carrier = G5A.UGroup.su2.carrier := by
    ext A
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact Matrix.mem_specialUnitaryGroup_iff.2 ⟨u.2, (Sanity.mem_SU2_iff u).1 hu⟩
    · intro hA
      obtain ⟨h1, h2⟩ := Matrix.mem_specialUnitaryGroup_iff.1 hA
      exact ⟨⟨A, h1⟩, (Sanity.mem_SU2_iff ⟨A, h1⟩).2 h2, rfl⟩
  cases h1 : BoxBridge.toUGroup SU2
  cases h2 : G5A.UGroup.su2
  rw [h1, h2] at h
  cases h
  rfl

theorem boxTest_SU2_iff (haar : Measure SU2.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] (β : ℝ) (n : ℕ+) :
    BoxTest SU2 haar β n ↔ defect G5A.UGroup.su2 β n ≤ 0.058 := by
  rw [boxTest_iff_defect]
  exact iff_of_eq (congrArg (fun G : G5A.UGroup 2 => defect G β n ≤ 0.058) toUGroup_SU2)

/-- **Goal 2.** The lattice target is the seed hypothesis of `Existence.lean`. -/
theorem scalingSeed_of_su2ScalingSeed (h : SU2ScalingSeed) (haar : Measure SU2.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] : ScalingSeed SU2 haar twoLoopLength := by
  obtain ⟨K, β₀, hK, -, h⟩ := h
  refine ⟨K, β₀, hK, fun β hβ => ?_⟩
  obtain ⟨L, ⟨h256, hL⟩, hLK⟩ := h β hβ
  exact ⟨⟨L, by omega⟩, h256, (boxTest_SU2_iff haar β ⟨L, by omega⟩).2 hL, hLK⟩

/-! ## The slope

The exponent of `twoLoopLength` is `β / s` with `s = 11 / (3π²)`. This is the slope
`2 * oneLoop` that the published statement gives to the couplings of SU(2). With another
normalization of `β` the two would differ and calibration would be false or empty. -/

/-- A traceless skew-Hermitian matrix. -/
def pauli (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨0, a⟩, ⟨b, c⟩; ⟨-b, c⟩, ⟨0, -a⟩]

theorem mem_lieAlgebra_SU2 (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X ∈ SU2.lieAlgebra ↔ X = pauli (X 0 0).im (X 0 1).re (X 0 1).im := by
  change ((X 1 1 = star (X 0 0) ∧ X 1 0 = -star (X 0 1)) ∧ star X = -X) ↔ _
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 := congrArg Complex.re (congrFun (congrFun h3 0) 0)
    simp only [Matrix.star_apply, Matrix.neg_apply, RCLike.star_def, Complex.conj_re,
      Complex.neg_re] at h4
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [pauli, h1, h2] <;> linarith
  · intro h
    rw [h]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply Complex.ext <;> simp [pauli]
    · apply Complex.ext <;> simp [pauli]
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [pauli, Matrix.star_apply]

theorem trace_pauli (a b c a' b' c' : ℝ) :
    -((pauli a b c * pauli a' b' c').trace).re = 2 * (a * a' + b * b' + c * c') := by
  simp [pauli, Matrix.trace_fin_two]
  ring

theorem trace_bracket_pauli (a b c a' b' c' : ℝ) :
    -(((pauli a b c * pauli a' b' c' - pauli a' b' c' * pauli a b c) *
      (pauli a b c * pauli a' b' c' - pauli a' b' c' * pauli a b c)).trace).re = 8 * ((a * a + b * b + c * c) * (a' * a' + b' * b' + c' * c') -
      (a * a' + b * b' + c * c') ^ 2) := by
  simp [pauli, Matrix.trace_fin_two]
  ring

/-- The one-loop coefficient of the published statement for SU(2), in any color frame. -/
theorem oneLoop_SU2 (B : Upstream.ColorFrame SU2) :
    2 * Upstream.oneLoop B = 11 / (3 * Real.pi ^ 2) := by
  let M : EuclideanSpace ℝ (Fin B.m) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ := B.matrix
  let v (c : EuclideanSpace ℝ (Fin B.m)) : Fin 3 → ℝ :=
    ![(M c 0 0).im, (M c 0 1).re, (M c 0 1).im]
  have hM (c) : M c = pauli (v c 0) (v c 1) (v c 2) :=
    (mem_lieAlgebra_SU2 (M c)).1 (B.colors ▸ LinearMap.mem_range_self B.matrix c)
  have hv (c e) : v c 0 * v e 0 + v c 1 * v e 1 + v c 2 * v e 2 = inner ℝ c e := by
    have h : -((M c * M e).trace).re = ((1 + 1 : ℕ) : ℝ) * inner ℝ c e := B.traceForm c e
    rw [hM c, hM e, trace_pauli] at h
    push_cast at h
    linarith
  have hm : B.m = 3 := by
    let V : EuclideanSpace ℝ (Fin B.m) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := v
        map_add' := fun x y => by
          funext i; fin_cases i <;> simp [v, map_add, Matrix.add_apply]
        map_smul' := fun r x => by
          funext i; fin_cases i <;> simp [v, map_smul, Matrix.smul_apply] }
    have hinj : Injective V := by
      refine (injective_iff_map_eq_zero V).2 fun c hc => ?_
      have h0 (i) : v c i = 0 := congrFun hc i
      have := hv c c
      rw [h0, h0, h0, real_inner_self_eq_norm_sq] at this
      simpa using this.symm
    have hsurj : Surjective V := fun w => by
      have : pauli (w 0) (w 1) (w 2) ∈ SU2.lieAlgebra := by
        rw [mem_lieAlgebra_SU2]; simp [pauli]
      rw [← B.colors] at this
      obtain ⟨c, hc⟩ := this
      have hc' : M c = pauli (w 0) (w 1) (w 2) := hc
      refine ⟨c, ?_⟩
      funext i
      change v c i = w i
      fin_cases i <;> simp [v, hc', pauli]
    have := (LinearEquiv.ofBijective V ⟨hinj, hsurj⟩).finrank_eq
    simpa using this
  let E (i : Fin B.m) := M (EuclideanSpace.single i 1)
  have hbr (i j : Fin B.m) : -(((E i * E j - E j * E i) * (E i * E j - E j * E i)).trace).re =
      if i = j then 0 else 8 := by
    have h := trace_bracket_pauli (v (EuclideanSpace.single i 1) 0)
      (v (EuclideanSpace.single i 1) 1) (v (EuclideanSpace.single i 1) 2)
      (v (EuclideanSpace.single j 1) 0) (v (EuclideanSpace.single j 1) 1)
      (v (EuclideanSpace.single j 1) 2)
    simp only [← hM, hv] at h
    refine h.trans ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [EuclideanSpace.inner_single_left, hij]
  have hsum : (∑ i : Fin B.m, ∑ j : Fin B.m,
      -(((E i * E j - E j * E i) * (E i * E j - E j * E i)).trace).re) = 48 := by
    simp only [hbr]
    rw [hm]
    simp [Fin.sum_univ_three]
    norm_num
  have e : Upstream.oneLoop B = 11 * ((∑ i : Fin B.m, ∑ j : Fin B.m,
      -(((E i * E j - E j * E i) * (E i * E j - E j * E i)).trace).re) /
        (((1 + 1 : ℕ) : ℝ) * (B.m : ℝ))) / (48 * Real.pi ^ 2) := rfl
  have hp := Real.pi_pos
  rw [e, hsum, hm]
  push_cast
  field_simp

/-! ## Calibration -/

/-- For SU(2), calibration is a one-sided two-loop bound on the bare couplings with a bounded
error: `β ≤ s (log (1/a) + κ log β + B)`, `s = 11/(3π²)`, `κ = 51/121`. The published statement
gives only `β = s log (1/a) + o(log (1/a))`. -/
theorem calibrated_twoLoop_iff {C : WilsonFamily SU2} (reg : WilsonRegularity C) :
    C.Calibrated twoLoopLength ↔ ∃ B : ℝ, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      C.beta N p ≤ 11 / (3 * Real.pi ^ 2) *
        (Real.log (C.denominator N : ℕ) + 51 / 121 * Real.log (C.beta N p) + B) := by
  have hp := Real.pi_pos
  set c : ℝ := Real.log (6 * Real.pi ^ 2 / 11)
  have key (β A D : ℝ) (hβ : 0 < β) (hA : 0 < A) (hD : 0 < D) : twoLoopLength β ≤ A * D ↔
      β ≤ 11 / (3 * Real.pi ^ 2) * (Real.log D + 51 / 121 * Real.log β +
        (Real.log A + 51 / 121 * c)) := by
    have hx : 0 < 6 * Real.pi ^ 2 * β / 11 := by positivity
    have hl : Real.log (twoLoopLength β) =
        -(51 / 121) * (c + Real.log β) + 3 * Real.pi ^ 2 * β / 11 := by
      rw [twoLoopLength, Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_rpow hx,
        show 6 * Real.pi ^ 2 * β / 11 = 6 * Real.pi ^ 2 / 11 * β by ring,
        Real.log_mul (by positivity) hβ.ne']
    have hpos : 0 < twoLoopLength β := mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
    rw [← Real.log_le_log_iff hpos (by positivity), hl, Real.log_mul hA.ne' hD.ne',
      ← div_le_iff₀' (by positivity : (0 : ℝ) < 11 / (3 * Real.pi ^ 2)),
      show β / (11 / (3 * Real.pi ^ 2)) = 3 * Real.pi ^ 2 * β / 11 by field_simp]
    constructor <;> intro h <;> linarith
  have hd (N) : (0 : ℝ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
  constructor
  · rintro ⟨A, hA, h⟩
    refine ⟨Real.log A + 51 / 121 * c, h.mono fun p hp =>
      (hp.and_eventually reg.eventually_beta_pos).mono ?_⟩
    rintro N ⟨h1, h2⟩
    exact (key _ A _ (h2 p) hA (hd N)).1 h1
  · rintro ⟨B, h⟩
    refine ⟨Real.exp (B - 51 / 121 * c), Real.exp_pos _, h.mono fun p hp =>
      (hp.and_eventually reg.eventually_beta_pos).mono ?_⟩
    rintro N ⟨h1, h2⟩
    refine (key _ _ _ (h2 p) (Real.exp_pos _) (hd N)).2 ?_
    rw [Real.log_exp, sub_add_cancel]
    exact h1

/-- What would have to be extracted from the construction. `b N p m` is its coupling at level
`m`, equal to `bar` at unit scale. If each step obeys the two-loop recursion from above up to
errors `e m` with bounded sum, the bare couplings are calibrated. The source gives step errors
that tend to zero, without a bounded sum; see `Assembly.md`. -/
theorem calibrated_of_steps {C : WilsonFamily SU2} (reg : WilsonRegularity C)
    (b : ℕ → ℕ → ℕ → ℝ) (bar E : ℝ) (e : ℕ → ℝ)
    (bare : ∀ N p, b N p N = C.beta N p) (tuned : ∀ N p, b N p 0 = bar)
    (step : ∀ N p m, m < N → b N p (m + 1) - b N p m ≤ 11 / (3 * Real.pi ^ 2) *
      (Real.log (C.denominator (m + 1) : ℕ) - Real.log (C.denominator m : ℕ) +
        51 / 121 * (Real.log (b N p (m + 1)) - Real.log (b N p m))) + e m)
    (summable : ∀ N, ∑ m ∈ Finset.range N, e m ≤ E) : C.Calibrated twoLoopLength := by
  have hp := Real.pi_pos
  set s : ℝ := 11 / (3 * Real.pi ^ 2)
  have hs : 0 < s := by positivity
  refine (calibrated_twoLoop_iff reg).2 ⟨(bar + E) / s - 51 / 121 * Real.log bar,
    Eventually.of_forall fun p => Frequently.of_forall fun N => ?_⟩
  have h (n : ℕ) (hn : n ≤ N) : b N p n ≤ bar + s * (Real.log (C.denominator n : ℕ) -
      Real.log (C.denominator 0 : ℕ) + 51 / 121 * (Real.log (b N p n) - Real.log bar)) +
        ∑ m ∈ Finset.range n, e m := by
    induction n with
    | zero => simp [tuned]
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := step N p n hn
      rw [Finset.sum_range_succ]
      linarith
  have h1 := h N le_rfl
  have h0 : 0 ≤ Real.log (C.denominator 0 : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (C.denominator 0).pos)
  have h2 := mul_nonneg hs.le h0
  have h3 : s * ((bar + E) / s) = bar + E := mul_div_cancel₀ _ hs.ne'
  rw [bare] at h1
  have h4 := summable N
  calc C.beta N p ≤ _ := h1
    _ ≤ s * (Real.log (C.denominator N : ℕ) + 51 / 121 * Real.log (C.beta N p) -
          51 / 121 * Real.log bar) + s * ((bar + E) / s) := by rw [h3]; linarith
    _ = _ := by ring

/-! ## SU(2) -/

/-- **The final theorem for SU(2).** Two hypotheses, neither proved here:

* `published`: the published existence theorem, not verified by us;
* `openSeed`: **the open lattice problem.** For a published family, boxes of bounded physical
  size pass the box test at the family's own bare couplings.

`EuclideanToHamiltonian` is no longer assumed: it is proved in `SpectrumM.lean`. -/
theorem su2_massGap (published : UpstreamExistence)
    (openSeed : ∀ C : WilsonFamily SU2, Upstream.Realizes C → C.SeedAlongCouplings) :
    YangMillsMassGapFor SU2 := by
  obtain ⟨C, hC⟩ := published SU2 Sanity.SU2_isSimple
  exact massGap_of_realizes Spectrum.euclideanToHamiltonian hC
    (physicalGap_of_seedAlongCouplings hC.construction.1 (openSeed C hC))

/-- The weakest form: one published family with a seed along its couplings is enough. -/
theorem su2_massGap_of_family {C : WilsonFamily SU2} (published : Upstream.Realizes C)
    (openSeed : C.SeedAlongCouplings) :
    YangMillsMassGapFor SU2 :=
  massGap_of_realizes Spectrum.euclideanToHamiltonian published
    (physicalGap_of_seedAlongCouplings published.construction.1 openSeed)

/-- The same from the lattice target of the main project. It needs a third hypothesis,
`calibration`, which the published statement does not give. -/
theorem su2_massGap_of_su2ScalingSeed (published : UpstreamExistence)
    (openSeed : SU2ScalingSeed)
    (calibration : ∀ C : WilsonFamily SU2, Upstream.Realizes C → C.Calibrated twoLoopLength) :
    YangMillsMassGapFor SU2 := by
  refine su2_massGap published (fun C hC => ?_)
  haveI := C.probability
  haveI := C.invariantHaar
  exact seedAlongCouplings_of_scalingSeed hC.construction.1
    (scalingSeed_of_su2ScalingSeed openSeed C.haar) (calibration C hC)

end YangMills

#print axioms YangMills.boxTest_SU2_iff
#print axioms YangMills.scalingSeed_of_su2ScalingSeed
#print axioms YangMills.oneLoop_SU2
#print axioms YangMills.calibrated_twoLoop_iff
#print axioms YangMills.calibrated_of_steps
#print axioms YangMills.su2_massGap
#print axioms YangMills.su2_massGap_of_family
#print axioms YangMills.su2_massGap_of_su2ScalingSeed
