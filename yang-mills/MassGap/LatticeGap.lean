import MassGap.BoxTest
import MassGap.Target
import MassGap.Purity.SylInd

/-! From the box test to a volume-uniform lattice gap in physical units.

* `Lattice.TransferFacts`: what is assumed of an abstract four-side function `Z`.
* `Lattice.gap_of_box`: if `2 log Z(n;(2n)³) - log Z(2n;(2n)³) ≤ 0.058` and `n ≥ 256`,
  every torus of side `s ≥ 2n` has `μᵢ/μ₀ ≤ exp(-(1/100)/n)` for all `i` but the top one.
* `WilsonFamily.physicalGap_of_boxPasses`: the gap per unit of physical length is at
  least `1/(100 R)`, for all large `p`, frequently in `N`.
* `WilsonFamily.Converges.limit_mem`: `frequently in N` is enough to pass a closed
  condition on smeared correlations to the continuum and infinite-volume limits.

The purity induction is vendored, see `Purity/PROVENANCE.md`. The transfer facts for
Wilson partition functions are a hypothesis here, not a theorem. -/

noncomputable section
namespace YangMills
open MeasureTheory Filter
open scoped Topology

namespace Lattice

/-- `μ` is a nonnegative spectrum with top entry `μ j0 > 0` and `f t = ∑ᵢ μᵢᵗ`, `t ≥ 2`.
The index `i` counts multiplicity, so a bound for all `i ≠ j0` says the top is simple. -/
structure IsSpectrum {ι : Type*} (f : ℕ → ℝ) (μ : ι → ℝ) (j0 : ι) : Prop where
  nonneg : ∀ i, 0 ≤ μ i
  le_top : ∀ i, μ i ≤ μ j0
  top_pos : 0 < μ j0
  hasSum : ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (f t)

/-- HYPOTHESIS on `Z`: positive, symmetric in its four sides (adjacent swaps generate
all permutations), and a trace `∑ᵢ μᵢᵗ` of a nonnegative spectrum in the first side.
By symmetry the last clause holds for each side. -/
structure TransferFacts (Z : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  pos : ∀ a b c d, 2 ≤ a → 2 ≤ b → 2 ≤ c → 2 ≤ d → 0 < Z a b c d
  swap01 : ∀ a b c d, Z a b c d = Z b a c d
  swap12 : ∀ a b c d, Z a b c d = Z a c b d
  swap23 : ∀ a b c d, Z a b c d = Z a b d c
  trace : ∀ b c d, 2 ≤ b → 2 ≤ c → 2 ≤ d → ∃ (ι : Type) (μ : ι → ℝ),
    (∀ i, 0 ≤ μ i) ∧ ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (Z t b c d)

/-- A nonnegative trace that is positive has a largest eigenvalue. -/
theorem exists_isSpectrum {ι : Type*} {f : ℕ → ℝ} {μ : ι → ℝ} (h0 : ∀ i, 0 ≤ μ i)
    (hs : ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (f t)) (hf : 0 < f 2) :
    ∃ j0, IsSpectrum f μ j0 := by
  obtain ⟨k, hk⟩ : ∃ k, 0 < μ k := by
    by_contra hn
    push Not at hn
    have hz : (fun i => μ i ^ 2) = fun _ => (0 : ℝ) := by
      funext i
      rw [le_antisymm (hn i) (h0 i)]
      norm_num
    have h := hs 2 le_rfl
    rw [hz] at h
    exact hf.ne' (h.unique hasSum_zero)
  have hfin : {i | μ k ^ 2 ≤ μ i ^ 2}.Finite := by
    have h := (hs 2 le_rfl).summable.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (pow_pos hk 2))
    simpa [Filter.eventually_cofinite, not_lt] using h
  obtain ⟨j0, hj0, hmax⟩ := Set.exists_max_image _ μ hfin ⟨k, le_refl (μ k ^ 2)⟩
  have hkj : μ k ≤ μ j0 := hmax k (le_refl (μ k ^ 2))
  refine ⟨j0, h0, fun i => ?_, hk.trans_le hkj, hs⟩
  by_cases hi : μ k ^ 2 ≤ μ i ^ 2
  · exact hmax i hi
  · exact (lt_of_pow_lt_pow_left₀ 2 hk.le (not_le.1 hi)).le.trans hkj

namespace TransferFacts
variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ}

theorem exists_spectrum (hZ : TransferFacts Z) {b c d : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hd : 2 ≤ d) : ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), IsSpectrum (fun t => Z t b c d) μ j0 := by
  obtain ⟨ι, μ, h0, hs⟩ := hZ.trace b c d hb hc hd
  exact ⟨ι, μ, exists_isSpectrum h0 hs (hZ.pos 2 b c d le_rfl hb hc hd)⟩

theorem symSpec (hZ : TransferFacts Z) : Syl.SymSpec Z where
  s01 := hZ.swap01
  s12 := hZ.swap12
  s23 := hZ.swap23
  spec b c d hb hc hd := by
    obtain ⟨ι, μ, j0, h⟩ := hZ.exists_spectrum hb hc hd
    exact ⟨ι, μ, j0, h.nonneg, h.le_top, h.top_pos, h.hasSum⟩

end TransferFacts

/-- The part of the trace outside the top eigenvalue is at most `ρ(P(S))`. -/
theorem IsSpectrum.tail_le_rho {ι : Type*} {f : ℕ → ℝ} {μ : ι → ℝ} {j0 : ι}
    (h : IsSpectrum f μ j0) {S : ℕ} (hS : 2 ≤ S) (hP : 1 / 2 < Syl.Pf f S) :
    f S / μ j0 ^ S - 1 ≤ Syl.rho (Syl.Pf f S) ∧
      ∀ i, i ≠ j0 → (μ i / μ j0) ^ S ≤ f S / μ j0 ^ S - 1 := by
  classical
  have hp := h.top_pos
  let q : ι → ℝ := fun j => μ j / μ j0
  have hq0 : ∀ j, 0 ≤ q j := fun j => div_nonneg (h.nonneg j) hp.le
  have hq1 : ∀ j, q j ≤ 1 := fun j => (div_le_one hp).2 (h.le_top j)
  have hqj0 : q j0 = 1 := div_self hp.ne'
  have hqs : ∀ k, 2 ≤ k → HasSum (fun j => q j ^ k) (f k / μ j0 ^ k) := by
    intro k hk
    simpa [q, div_pow] using (h.hasSum k hk).div_const (μ j0 ^ k)
  let x : ι → ℝ := Function.update (fun j => q j ^ S) j0 0
  have hx0 : ∀ j, 0 ≤ x j := by
    intro j
    by_cases hj : j = j0
    · simp [x, hj]
    · simp only [x, Function.update_of_ne hj]; exact pow_nonneg (hq0 j) S
  have hx1 : ∀ j, x j ≤ 1 := by
    intro j
    by_cases hj : j = j0
    · simp [x, hj]
    · simp only [x, Function.update_of_ne hj]; exact pow_le_one₀ (hq0 j) (hq1 j)
  have hX1 : HasSum x (f S / μ j0 ^ S - 1) := by
    have := (hqs S hS).update j0 0
    simp only [hqj0, one_pow] at this
    rw [show f S / μ j0 ^ S - 1 = 0 - 1 + f S / μ j0 ^ S by ring]
    exact this
  have hX2 : HasSum (fun j => x j ^ 2) (f (2 * S) / μ j0 ^ (2 * S) - 1) := by
    have := (hqs (2 * S) (by omega)).update j0 0
    simp only [hqj0, one_pow] at this
    have e : (fun j => x j ^ 2) = Function.update (fun j => q j ^ (2 * S)) j0 0 := by
      funext j
      by_cases hj : j = j0
      · simp [x, hj]
      · simp only [x, Function.update_of_ne hj]; rw [← pow_mul, mul_comm]
    rw [e, show f (2 * S) / μ j0 ^ (2 * S) - 1 = 0 - 1 + f (2 * S) / μ j0 ^ (2 * S) by ring]
    exact this
  have hX1n : 0 ≤ f S / μ j0 ^ S - 1 := hasSum_le hx0 hasSum_zero hX1
  have hX2n : 0 ≤ f (2 * S) / μ j0 ^ (2 * S) - 1 :=
    hasSum_le (fun j => sq_nonneg (x j)) hasSum_zero hX2
  have h21 : f (2 * S) / μ j0 ^ (2 * S) - 1 ≤ f S / μ j0 ^ S - 1 :=
    hasSum_le (fun j => by nlinarith [hx0 j, hx1 j]) hX2 hX1
  have h2sq : f (2 * S) / μ j0 ^ (2 * S) - 1 ≤ (f S / μ j0 ^ S - 1) ^ 2 := by
    refine hasSum_le_of_sum_le hX2 fun s => ?_
    have hs0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i _ => hx0 i
    have hs1 : ∑ i ∈ s, x i ≤ f S / μ j0 ^ S - 1 := sum_le_hasSum s (fun i _ => hx0 i) hX1
    exact (SylLoss.sumsq_le_sq_sum s x hx0).trans (pow_le_pow_left₀ hs0 hs1 2)
  have hμ : 0 < μ j0 ^ S := pow_pos hp S
  have hPeq : Syl.Pf f S = (1 + (f (2 * S) / μ j0 ^ (2 * S) - 1)) /
      (1 + (f S / μ j0 ^ S - 1)) ^ 2 := by
    unfold Syl.Pf
    rw [pow_mul', add_sub_cancel, add_sub_cancel, div_pow]
    field_simp
  refine ⟨Syl.tail_le_rho hX2n hX1n h21 h2sq hPeq hP, fun i hi => ?_⟩
  have := le_hasSum hX1 i (fun j _ => hx0 j)
  simpa only [x, Function.update_of_ne hi] using this

theorem Bs_le {n S : ℕ} (hn : 1 ≤ n) (hS : n ≤ S) :
    Syl.Bs n S ≤ 1 / 4 ∧ Syl.Bs n S ≤ Real.exp (-((S : ℝ) / (100 * n))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hn.trans hS
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hS
  have e : (0.01 / (n : ℝ)) * S = S / (100 * n) := by field_simp; norm_num
  have hc := div_pos Syl.cc_pos hS0
  have h1 : (0.01 : ℝ) ≤ S / (100 * n) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  constructor
  · refine le_trans ?_ Syl.bb_le_quarter
    unfold Syl.Bs Syl.bb
    rw [e]
    exact Real.exp_le_exp.2 (by linarith)
  · unfold Syl.Bs
    rw [e]
    exact Real.exp_le_exp.2 (by linarith [Syl.cc_pos])

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- The vendored induction, from the box to every time `S ≥ n`. -/
theorem inv_of_box (hZ : TransferFacts Z) {n : ℕ} (hn : 256 ≤ n)
    (hbox : 2 * Real.log (Z n (2 * n) (2 * n) (2 * n))
      - Real.log (Z (2 * n) (2 * n) (2 * n) (2 * n)) ≤ 0.058) {S : ℕ} (hS : n ≤ S) :
    Syl.Inv Z n S := by
  induction S, hS using Nat.le_induction with
  | base => exact Syl.inv_base hZ.symSpec hn hbox
  | succ k hk ih => exact Syl.inv_step hZ.symSpec (by omega) hk (by omega) ih

/-- One passing box controls the whole trace on every wider torus: for transverse side
`s ≥ 2n` and time `S ≥ max(n, s/2)`, everything but the top eigenvalue contributes at
most the fraction `exp(-S/(100 n))`. -/
theorem trace_tail_of_box (hZ : TransferFacts Z) {n : ℕ} (hn : 256 ≤ n)
    (hbox : 2 * Real.log (Z n (2 * n) (2 * n) (2 * n))
      - Real.log (Z (2 * n) (2 * n) (2 * n) (2 * n)) ≤ 0.058)
    {s S : ℕ} (hs : 2 * n ≤ s) (hS : n ≤ S) (hsS : s ≤ 2 * S)
    {ι : Type*} {μ : ι → ℝ} {j0 : ι} (h : IsSpectrum (fun t => Z t s s s) μ j0) :
    Z S s s s / μ j0 ^ S - 1 ≤ Real.exp (-((S : ℝ) / (100 * n))) ∧
      ∀ i, i ≠ j0 → (μ i / μ j0) ^ S ≤ Z S s s s / μ j0 ^ S - 1 := by
  have hsym := hZ.symSpec
  have hInv := inv_of_box hZ hn hbox hS
  have hA := hInv s s s hs hsS hs hsS hs hsS
  obtain ⟨h4, hexp⟩ := Bs_le (by omega : 1 ≤ n) hS
  have hspec := hsym.spec s s s (by omega) (by omega) (by omega)
  obtain ⟨hhalf, hrho⟩ := hspec.of_A_le (by omega : 2 ≤ S) (Syl.Bs_pos n S).le h4 hA
  obtain ⟨t1, t2⟩ := h.tail_le_rho (by omega : 2 ≤ S) hhalf
  exact ⟨t1.trans (hrho.trans hexp), t2⟩

/-- **Volume-uniform lattice gap.** One passing box of side `n ≥ 256` gives, on every
cubic torus of side `s ≥ 2n`, `μᵢ/μ₀ ≤ exp(-c/n)` with `c = 1/100`, for every eigenvalue
other than the top one. -/
theorem gap_of_box (hZ : TransferFacts Z) {n : ℕ} (hn : 256 ≤ n)
    (hbox : 2 * Real.log (Z n (2 * n) (2 * n) (2 * n))
      - Real.log (Z (2 * n) (2 * n) (2 * n) (2 * n)) ≤ 0.058)
    {s : ℕ} (hs : 2 * n ≤ s) {ι : Type*} {μ : ι → ℝ} {j0 : ι}
    (h : IsSpectrum (fun t => Z t s s s) μ j0) :
    ∀ i, i ≠ j0 → μ i / μ j0 ≤ Real.exp (-((1 / 100) / n)) := by
  intro i hi
  obtain ⟨t1, t2⟩ := trace_tail_of_box hZ hn hbox hs (by omega : n ≤ s) (by omega) h
  have hpow : (μ i / μ j0) ^ s ≤ Real.exp (-((1 / 100) / n)) ^ s := by
    refine ((t2 i hi).trans t1).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  exact (pow_le_pow_iff_left₀ (div_nonneg (h.nonneg i) h.top_pos.le) (Real.exp_pos _).le
    (by omega)).1 hpow

end Lattice

/-! ## Wilson partition functions -/

/-- The partition function with natural-number sides, time side first. Side `0` is read
as `1`; only sides `≥ 2` matter. -/
def boxZ (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (a b c d : ℕ) : ℝ :=
  partitionFunction g haar β ![b.toPNat', c.toPNat', d.toPNat', a.toPNat']

theorem boxZ_slab (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (n w : ℕ+) :
    boxZ g haar β n w w w = partitionFunction g haar β (slab n w) := by
  unfold boxZ
  congr 1
  funext i
  fin_cases i <;> simp [slab, timeAxis, Fin.last, Fin.ext_iff]

theorem boxTest_iff (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (n : ℕ+) :
    BoxTest g haar β n ↔
      2 * Real.log (boxZ g haar β n (2 * n : ℕ) (2 * n : ℕ) (2 * n : ℕ))
        - Real.log (boxZ g haar β (2 * n : ℕ) (2 * n : ℕ) (2 * n : ℕ) (2 * n : ℕ)) ≤ 0.058 := by
  have e : (2 * (n : ℕ)) = ((2 * n : ℕ+) : ℕ) := by simp
  rw [e, boxZ_slab, boxZ_slab]
  rfl

open scoped Matrix.Norms.Frobenius in
theorem compactSpace_image (g : GaugeGroup) : CompactSpace g.image := by
  haveI : CompactSpace (UnitaryRepresentation g.n) := by
    refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
    · have e : ((Matrix.unitaryGroup (Fin (g.n + 1)) ℂ : Submonoid _) :
          Set (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)) = {A | A * star A = 1} := by
        ext A
        exact Matrix.mem_unitaryGroup_iff
      rw [e]
      exact isClosed_eq (by fun_prop) continuous_const
    · refine isBounded_iff_forall_norm_le.2
        ⟨(∑ _i : Fin (g.n + 1), ∑ _j : Fin (g.n + 1), (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ),
          fun A hA => ?_⟩
      rw [Matrix.frobenius_norm_def]
      gcongr with i _ j _
      exact entry_norm_bound_of_unitary hA i j
  exact isCompact_iff_compactSpace.1 g.imageClosed.isCompact

/-- The partition function is positive. -/
theorem partitionFunction_pos_real (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] (β : ℝ) (L : Axis → ℕ+) :
    0 < partitionFunction g haar β L := by
  haveI := compactSpace_image g
  haveI : SecondCountableTopology (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n + 1) → Fin (g.n + 1) → ℂ))
  haveI : SecondCountableTopology (UnitaryRepresentation g.n) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  haveI : SecondCountableTopology g.image :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  haveI : BorelSpace (BoxConfiguration g L) := Pi.borelSpace
  have hc : Continuous fun U : BoxConfiguration g L => Real.exp (-β * boxEnergy U) := by
    unfold boxEnergy boxPlaquette
    fun_prop
  exact integral_exp_pos (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- HYPOTHESIS, for a separate proof: the two facts about Wilson partition functions at
coupling `β`. Permuting the sides changes nothing, and in the time direction the
partition function is a trace of powers of a nonnegative spectrum. -/
structure WilsonTransferFacts (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) : Prop where
  symm : ∀ (σ : Equiv.Perm Axis) (L : Axis → ℕ+),
    partitionFunction g haar β (L ∘ σ) = partitionFunction g haar β L
  trace : ∀ L : Axis → ℕ+, (∀ i, 2 ≤ L i) → ∃ (ι : Type) (μ : ι → ℝ), (∀ i, 0 ≤ μ i) ∧
    ∀ t : ℕ+, 2 ≤ t → HasSum (fun i => μ i ^ (t : ℕ))
      (partitionFunction g haar β (Function.update L timeAxis t))

theorem WilsonTransferFacts.transferFacts {g : GaugeGroup} {haar : Measure g.image}
    [IsProbabilityMeasure haar] {β : ℝ} (h : WilsonTransferFacts g haar β) :
    Lattice.TransferFacts (boxZ g haar β) where
  pos a b c d _ _ _ _ := partitionFunction_pos_real g haar β _
  swap01 a b c d := by
    unfold boxZ
    rw [← h.symm (Equiv.swap 0 3)]
    congr 1; funext i; fin_cases i <;> rfl
  swap12 a b c d := by
    unfold boxZ
    rw [← h.symm (Equiv.swap 0 1)]
    congr 1; funext i; fin_cases i <;> rfl
  swap23 a b c d := by
    unfold boxZ
    rw [← h.symm (Equiv.swap 1 2)]
    congr 1; funext i; fin_cases i <;> rfl
  trace b c d hb hc hd := by
    have two : ∀ {k : ℕ}, 2 ≤ k → (2 : ℕ+) ≤ k.toPNat' := fun {k} hk => by
      rw [← PNat.coe_le_coe, PNat.toPNat'_coe (by omega)]; exact hk
    obtain ⟨ι, μ, h0, hs⟩ := h.trace ![b.toPNat', c.toPNat', d.toPNat', 2] (by
      intro i; fin_cases i
      exacts [two hb, two hc, two hd, le_rfl])
    refine ⟨ι, μ, h0, fun t ht => ?_⟩
    have := hs t.toPNat' (two ht)
    rw [PNat.toPNat'_coe (by omega)] at this
    convert this using 1
    unfold boxZ
    congr 1; funext i; fin_cases i <;> rfl

namespace WilsonFamily
variable {g : GaugeGroup} (C : WilsonFamily g)

/-- The transfer matrix of the cubic torus with period `p` and spacing `mesh N` has a
spectrum, and in every such spectrum all eigenvalues but the top one satisfy
`μᵢ/μ₀ ≤ exp(-m · mesh N)`: the energy gap per unit of physical length is at least `m`. -/
def PhysicalGap (m : ℝ) (N p : ℕ) : Prop :=
  let f := fun t : ℕ => partitionFunction g C.haar (C.beta N p)
    (slab t.toPNat' (C.period p * C.denominator N))
  (∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), Lattice.IsSpectrum f μ j0) ∧
  ∀ (ι : Type) (μ : ι → ℝ) (j0 : ι), Lattice.IsSpectrum f μ j0 →
    ∀ i, i ≠ j0 → μ i / μ j0 ≤ Real.exp (-(m * C.mesh N))

theorem mesh_pos (N : ℕ) : 0 < C.mesh N := by
  unfold mesh
  have : (0 : ℝ) < ((C.denominator N).val : ℝ) := by exact_mod_cast (C.denominator N).pos
  positivity

/-- The same bound as an energy: `-log(μᵢ/μ₀) / mesh ≥ m` for each nonzero eigenvalue. -/
theorem PhysicalGap.energy {C : WilsonFamily g} {m : ℝ} {N p : ℕ} (h : C.PhysicalGap m N p)
    {ι : Type} {μ : ι → ℝ} {j0 : ι}
    (hμ : Lattice.IsSpectrum (fun t : ℕ => partitionFunction g C.haar (C.beta N p)
      (slab t.toPNat' (C.period p * C.denominator N))) μ j0)
    {i : ι} (hi : i ≠ j0) (h0 : 0 < μ i) : m ≤ -Real.log (μ i / μ j0) / C.mesh N := by
  have h1 := h.2 ι μ j0 hμ i hi
  rw [← Real.log_le_iff_le_exp (div_pos h0 hμ.top_pos)] at h1
  rw [le_div_iff₀ (C.mesh_pos N)]
  linarith

theorem le_denominator (N : ℕ) : N ≤ (C.denominator N).val := C.denominatorStrict.le_apply
theorem le_period (p : ℕ) : p ≤ (C.period p).val := C.periodStrict.le_apply

/-- `running` makes the coupling positive for all large `N`, uniformly in `p`. -/
theorem beta_pos {C : WilsonFamily g} (reg : WilsonRegularity C) :
    ∀ᶠ N : ℕ in atTop, ∀ p, 0 < C.beta N p := by
  obtain ⟨slope, hs, h⟩ := reg.running
  filter_upwards [h slope hs, eventually_ge_atTop 2] with N hN h2 p
  have hd : (1 : ℝ) < (C.mesh N)⁻¹ := by
    unfold mesh
    rw [inv_inv]
    exact_mod_cast lt_of_lt_of_le (by omega : 1 < N) (C.le_denominator N)
  have hq : 0 < C.beta N p / Real.log (C.mesh N)⁻¹ := by
    have := (abs_lt.1 (hN p)).1
    linarith
  exact (div_pos_iff_of_pos_right (Real.log_pos hd)).1 hq

/-- `n = R * denominator N ≥ 256` is automatic for large `N`. -/
theorem eventually_box_ge (R : ℕ+) :
    ∀ᶠ N : ℕ in atTop, 256 ≤ ((R * C.denominator N : ℕ+) : ℕ) := by
  filter_upwards [eventually_ge_atTop 256] with N hN
  rw [PNat.mul_coe]
  have h1 : N ≤ (C.denominator N : ℕ) := C.le_denominator N
  have h2 : 1 ≤ (R : ℕ) := R.pos
  nlinarith

/-- **One spacing, one period.** There is a threshold in `N`, independent of `p` and
depending only on `C` and `R`, past which a passing box of physical size `R` gives the
physical gap `1/(100 R)` in every period `≥ 2R`. -/
theorem physicalGap_of_boxTest {C : WilsonFamily g} (reg : WilsonRegularity C)
    (facts : ∀ β : ℝ, 0 ≤ β → WilsonTransferFacts g C.haar β) (R : ℕ+) :
    ∀ᶠ N : ℕ in atTop, ∀ p, 2 * (R : ℕ) ≤ C.period p →
      BoxTest g C.haar (C.beta N p) (R * C.denominator N) →
        C.PhysicalGap (1 / (100 * (R : ℝ))) N p := by
  haveI := C.probability
  filter_upwards [beta_pos reg, C.eventually_box_ge R] with N hβ h256 p hp hbox
  have hZ := (facts _ (hβ p).le).transferFacts
  have hbox' := (boxTest_iff g C.haar (C.beta N p) _).1 hbox
  set s : ℕ+ := C.period p * C.denominator N with hs
  have hside : 2 * ((R * C.denominator N : ℕ+) : ℕ) ≤ (s : ℕ) := by
    rw [hs, PNat.mul_coe, PNat.mul_coe, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hp
  have hs2 : 2 ≤ (s : ℕ) := by omega
  have hf : ∀ t : ℕ, 2 ≤ t → partitionFunction g C.haar (C.beta N p) (slab t.toPNat' s) =
      boxZ g C.haar (C.beta N p) t s s s := by
    intro t ht
    rw [← boxZ_slab, PNat.toPNat'_coe (by omega)]
  refine ⟨?_, fun ι μ j0 h i hi => ?_⟩
  · obtain ⟨ι, μ, j0, h⟩ := hZ.exists_spectrum hs2 hs2 hs2
    exact ⟨ι, μ, j0, h.nonneg, h.le_top, h.top_pos, fun t ht => by
      rw [hf t ht]; exact h.hasSum t ht⟩
  · have h' : Lattice.IsSpectrum (fun t => boxZ g C.haar (C.beta N p) t s s s) μ j0 :=
      ⟨h.nonneg, h.le_top, h.top_pos, fun t ht => by rw [← hf t ht]; exact h.hasSum t ht⟩
    refine (Lattice.gap_of_box hZ h256 hbox' hside h' i hi).trans_eq ?_
    congr 1
    have hR : ((R : ℕ) : ℝ) ≠ 0 := by exact_mod_cast R.ne_zero
    have hD : ((C.denominator N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (C.denominator N).ne_zero
    unfold mesh
    rw [PNat.mul_coe]
    push_cast
    field_simp

/-- **Lattice gap in physical units.** If boxes pass, there is one `R` such that for all
large `p`, frequently in `N`, the gap per unit of physical length is at least `1/(100 R)`.
The set of good `N` may depend on `p`; `R` does not. -/
theorem physicalGap_of_boxPasses {C : WilsonFamily g} (reg : WilsonRegularity C)
    (facts : ∀ β : ℝ, 0 ≤ β → WilsonTransferFacts g C.haar β) (pass : C.BoxPasses) :
    ∃ R : ℕ+, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      C.PhysicalGap (1 / (100 * (R : ℝ))) N p := by
  obtain ⟨R, hR⟩ := pass
  refine ⟨R, ?_⟩
  filter_upwards [hR, eventually_ge_atTop (2 * (R : ℕ))] with p hp hpR
  exact (hp.and_eventually (physicalGap_of_boxTest reg facts R)).mono fun N h =>
    h.2 p (hpR.trans (C.le_period p)) h.1

/-- **`Frequently` is enough for the limit.** `Converges` is a full limit in `N`, so any
closed condition on a family of smeared correlations that holds for all large `p`,
frequently in `N`, holds for the limiting correlations. All correlations in the family
are taken at the same `N`. -/
theorem Converges.limit_mem {C : WilsonFamily g} {order : ℕ → ℕ} (ho : Tendsto order atTop atTop)
    {unselected : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ}
    (h : C.Converges order unselected) {J : Type*} (deg : J → ℕ)
    (v : ∀ j, Fin (deg j) → C.Token) (t : ∀ j, SeparatedTest (deg j)) [Finite J]
    {K : Set (J → ℂ)} (hK : IsClosed K)
    (hf : ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, (fun j => C.smear N p (v j) (t j)) ∈ K) :
    (fun j => ∫ x, t j x * unselected (v j) x) ∈ K := by
  choose hsuit row hrow hlim using fun j => h (deg j) (v j) (t j)
  refine hK.mem_of_tendsto (b := atTop) (f := fun k j => row j (order k))
    (tendsto_pi_nhds.2 hlim) ?_
  filter_upwards [eventually_all.2 hsuit, ho.eventually hf] with k hk hfk
  exact hK.mem_of_frequently_of_tendsto hfk
    (tendsto_pi_nhds.2 fun j => hrow j (order k) (hk j))

end WilsonFamily
end YangMills

#print axioms YangMills.Lattice.trace_tail_of_box
#print axioms YangMills.Lattice.gap_of_box
#print axioms YangMills.partitionFunction_pos_real
#print axioms YangMills.WilsonFamily.physicalGap_of_boxTest
#print axioms YangMills.WilsonFamily.physicalGap_of_boxPasses
#print axioms YangMills.WilsonFamily.Converges.limit_mem
