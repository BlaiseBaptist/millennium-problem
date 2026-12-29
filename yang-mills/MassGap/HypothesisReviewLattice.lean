import MassGap.Existence
import MassGap.Sanity

/-! # Review of the hypothesis `UpstreamExistence`: consistency of its finite-lattice half

For every group with simple Lie algebra, connected or not and in any representation:

* a color frame exists (`exists_colorFrame`), and its one-loop coefficient is positive in every
  frame (`oneLoop_pos`), so these clauses exclude no group;
* the clauses about periods, spacings, couplings and insertions are satisfiable together
  (`exists_lattice_half`).

So `UpstreamExistence` cannot fail because of `Trajectory` or `LatticeData` alone. The
insertion used here is constant. Nothing is said about `ContinuumLimit`, the hard part. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.HypothesisReview
open MeasureTheory Filter Set Function
open scoped Topology

variable {g : GaugeGroup}

theorem skew_of_mem {X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ} (hX : X ∈ g.lieAlgebra) :
    star X = -X := by
  have h := (g.generates X).1 hX
  have hU : ∀ t : ℝ, star (NormedSpace.exp (t • X)) * NormedSpace.exp (t • X) = 1 :=
    fun t => by obtain ⟨u, hu⟩ := h t; rw [← hu]; exact Matrix.mem_unitaryGroup_iff'.mp u.1.2
  open scoped Matrix.Norms.Frobenius in
  have hd := Sanity.hasDerivAt_exp_smul X
  open scoped Matrix.Norms.Frobenius in
  have h2 := hd.star.mul hd
  open scoped Matrix.Norms.Frobenius in
  have h3 : HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ))
      (star X * NormedSpace.exp ((0:ℝ) • X) + star (NormedSpace.exp ((0:ℝ) • X)) * X) 0 :=
    h2.congr_of_eventuallyEq (Eventually.of_forall fun t => (hU t).symm)
  open scoped Matrix.Norms.Frobenius in
  have h4 := h3.unique (hasDerivAt_const _ _)
  simp only [zero_smul, NormedSpace.exp_zero, mul_one, star_one, one_mul] at h4
  exact eq_neg_of_add_eq_zero_left h4

theorem trace_skew {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : star X = -X) :
    -((X * X).trace).re = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  have e (i j) : X j i = -star (X i j) := by
    have := congrFun (congrFun hX j) i
    simp only [Matrix.star_apply, Matrix.neg_apply] at this
    rw [this, neg_neg]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [e i j, mul_neg, Complex.neg_re, neg_neg, RCLike.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem trace_skew_nonneg {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : star X = -X) :
    0 ≤ -((X * X).trace).re := by
  rw [trace_skew hX]; positivity

theorem eq_zero_of_trace {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : star X = -X)
    (h : -((X * X).trace).re = 0) : X = 0 := by
  rw [trace_skew hX] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 h1 j (Finset.mem_univ _)
  simpa using h2

/-- The normalized trace form on the Lie algebra. -/
@[implicit_reducible] def traceCore (g : GaugeGroup) : InnerProductSpace.Core ℝ g.lieAlgebra where
  inner X Y := -((X.1 * Y.1).trace).re / ((g.n + 1 : ℕ) : ℝ)
  conj_inner_symm X Y := by
    simp only [conj_trivial]
    rw [Matrix.trace_mul_comm]
  re_inner_nonneg X := div_nonneg (trace_skew_nonneg (skew_of_mem X.2)) (Nat.cast_nonneg _)
  add_left X Y Z := by
    simp only [Submodule.coe_add, add_mul, Matrix.trace_add, Complex.add_re]; ring
  smul_left X Y r := by
    simp only [Submodule.coe_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
      Complex.re_ofReal_mul, conj_trivial]; ring
  definite X h := by
    have h0 : ((g.n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact Subtype.ext (eq_zero_of_trace (skew_of_mem X.2) ((div_eq_zero_iff.1 h).resolve_right h0))

/-- Every gauge group has a color frame. -/
theorem exists_colorFrame (g : GaugeGroup) : Nonempty (Upstream.ColorFrame g) := by
  letI : NormedAddCommGroup g.lieAlgebra := (traceCore g).toNormedAddCommGroup
  letI : InnerProductSpace ℝ g.lieAlgebra := InnerProductSpace.ofCore (traceCore g).toCore
  let b := stdOrthonormalBasis ℝ g.lieAlgebra
  have h0 : ((g.n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨⟨_, g.lieAlgebra.subtype ∘ₗ b.repr.symm.toLinearEquiv.toLinearMap, ?_, fun c e => ?_⟩⟩
  · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  · rw [← b.repr.symm.inner_map_map c e]
    exact (mul_div_cancel₀ _ h0).symm

/-- The one-loop coefficient is positive for every simple group, in every color frame. -/
theorem oneLoop_pos (hg : g.IsSimple) (B : Upstream.ColorFrame g) : 0 < Upstream.oneLoop B := by
  let E (i : Fin B.m) := B.matrix (EuclideanSpace.single i 1)
  let F (i j : Fin B.m) := -(((E i * E j - E j * E i) * (E i * E j - E j * E i)).trace).re
  have hE (i) : star (E i) = -E i := skew_of_mem (by
    rw [← B.colors]; exact LinearMap.mem_range_self B.matrix _)
  have hbr (i j) : star (E i * E j - E j * E i) = -(E i * E j - E j * E i) := by
    rw [star_sub, star_mul, star_mul, hE, hE]; noncomm_ring
  have hF (i j) : 0 ≤ F i j := trace_skew_nonneg (hbr i j)
  have hS : 0 ≤ ∑ i, ∑ j, F i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hF i j
  have hexp (c) : B.matrix c = ∑ i, c i • E i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin B.m) ℝ).sum_repr c]
    simp [E, map_sum]
  obtain ⟨X, hX, Y, hY, hXY⟩ := hg.1
  rw [← B.colors] at hX hY
  obtain ⟨x, rfl⟩ := hX
  obtain ⟨y, rfl⟩ := hY
  have hne : ∑ i, ∑ j, F i j ≠ 0 := by
    intro h
    refine hXY (sub_eq_zero.2 ?_)
    have comm (i j) : Commute (E i) (E j) := by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => hF i j).1 h i (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hF i j).1 h1 j (Finset.mem_univ _)
      exact sub_eq_zero.1 (eq_zero_of_trace (hbr i j) h2)
    rw [hexp x, hexp y]
    exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
      ((comm i j).smul_left _).smul_right _
  have hm : 0 < B.m := by
    refine Nat.pos_of_ne_zero fun h => hne ?_
    haveI : IsEmpty (Fin B.m) := by rw [h]; infer_instance
    simp
  have hm' : (0 : ℝ) < B.m := by exact_mod_cast hm
  have hS' : 0 < ∑ i, ∑ j, F i j := lt_of_le_of_ne hS hne.symm
  change 0 < 11 * ((∑ i, ∑ j, F i j) / (((g.n + 1 : ℕ) : ℝ) * (B.m : ℝ))) / (48 * Real.pi ^ 2)
  exact div_pos (mul_pos (by norm_num) (div_pos hS' (by positivity))) (by positivity)

/-- Spacings `3⁻ᴺ`, periods `4 (p + 1)`, couplings on the one-loop line, a constant insertion. -/
def lineFamily (B : Upstream.ColorFrame g) : WilsonFamily g where
  period p := 4 * p.succPNat
  denominator N := 3 ^ N
  periodStrict a b h := by simp only [PNat.val_ofNat, PNat.mul_coe, Nat.succPNat_coe]; omega
  denominatorStrict a b h := by
    simp only [PNat.pow_coe, PNat.val_ofNat]; exact Nat.pow_lt_pow_right (by norm_num) h
  beta N _ := 1 + (2 * Upstream.oneLoop B) * Real.log ((3 ^ N : ℕ+) : ℕ)
  haar := Measure.haarMeasure ⊤
  probability := ⟨by
    simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts g.image))⟩
  invariantHaar := inferInstance
  Token := Unit
  insertion _ _ _ _ _ := 1

theorem log_den (N : ℕ) : Real.log (((3 ^ N : ℕ+) : ℕ) : ℝ) = N * Real.log 3 := by
  simp [PNat.pow_coe]

theorem block_line (B : Upstream.ColorFrame g) (m : ℕ) : Upstream.block (lineFamily B) m = 3 := by
  show ((3 ^ (m + 1) : ℕ+) : ℕ) / ((3 ^ m : ℕ+) : ℕ) = 3
  simp only [PNat.pow_coe, PNat.val_ofNat, pow_succ]
  exact Nat.mul_div_cancel_left _ (pow_pos (PNat.pos 3) m)

/-- **The finite-lattice half of `Realizes` is satisfiable for every simple group.** -/
theorem exists_lattice_half (hg : g.IsSimple) : ∃ (C : WilsonFamily g)
    (B : Upstream.ColorFrame g), Upstream.Trajectory B C ∧ Nonempty (Upstream.LatticeData B C) := by
  obtain ⟨B⟩ := exists_colorFrame g
  have hs := oneLoop_pos hg B
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have run (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ p,
      |(lineFamily B).beta N p / Real.log ((lineFamily B).mesh N)⁻¹ - 2 * Upstream.oneLoop B| < ε := by
    have hlim : Tendsto (fun N : ℕ => ((N : ℝ) * Real.log 3)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const h3).inv_tendsto_atTop
    filter_upwards [(tendsto_order.1 hlim).2 ε hε, eventually_ge_atTop 1] with N hN h1 p
    have hN0 : (0 : ℝ) < N * Real.log 3 := mul_pos (by exact_mod_cast h1) h3
    have e : Real.log ((lineFamily B).mesh N)⁻¹ = N * Real.log 3 := by
      rw [WilsonFamily.mesh, inv_inv]; exact log_den N
    have e2 : (lineFamily B).beta N p = 1 + 2 * Upstream.oneLoop B * (N * Real.log 3) := by
      show 1 + _ * Real.log _ = _; rw [log_den]
    rw [e, e2, add_div, mul_div_cancel_right₀ _ hN0.ne', add_sub_cancel_right, one_div,
      abs_of_pos (inv_pos.2 hN0)]
    exact hN
  refine ⟨lineFamily B, B, ?_, ⟨?_⟩⟩
  · exact {
      denominatorZero := rfl
      divides := fun m => by
        show ((3 ^ m : ℕ+) : ℕ) ∣ ((3 ^ (m + 1) : ℕ+) : ℕ)
        simp only [PNat.pow_coe]; exact pow_dvd_pow _ (Nat.le_succ m)
      blockOdd := fun m => by rw [block_line]; decide
      blockLarge := fun m => (block_line B m).ge
      periodFour := fun p => ⟨p.succPNat, PNat.mul_coe _ _⟩
      gentle := by
        have hlim : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_natCast_atTop_atTop.inv_tendsto_atTop
        refine hlim.congr fun N => ?_
        rw [Upstream.logStep, block_line]
        show _ = Real.log ((3 : ℕ) : ℝ) / Real.log (((3 ^ N : ℕ+) : ℕ) : ℝ)
        rw [log_den, Nat.cast_ofNat, div_mul_cancel_right₀ h3.ne']
      bare := by
        refine ⟨1, one_pos, fun p => ?_, fun N p => ?_⟩
        · show 1 + _ * Real.log _ = _; rw [log_den]; simp
        · have : 0 ≤ Upstream.bareCenter B (lineFamily B) 1 N :=
            add_nonneg zero_le_one (mul_nonneg (by positivity)
              (Real.log_nonneg (by exact_mod_cast ((lineFamily B).denominator N).pos)))
          show Upstream.bareCenter B (lineFamily B) 1 N ∈ _
          constructor <;> linarith }
  · exact {
      regular := ⟨⟨_, by positivity, run⟩, fun _ _ _ _ => continuous_const,
        fun _ _ _ _ _ _ => rfl, fun _ => ⟨∅, fun _ _ _ _ _ _ => rfl⟩⟩
      positive := hs
      running := run
      translate := fun _ _ _ _ _ _ => rfl
      conjugate := id
      conjugate_involutive := fun _ => rfl
      starToken := id
      star_involutive := fun _ => rfl
      reality := fun _ => Eventually.of_forall fun _ _ _ _ => (star_one ℂ).symm
      reflection := fun _ => Eventually.of_forall fun _ _ _ _ => (star_one ℂ).symm }

end YangMills.HypothesisReview
