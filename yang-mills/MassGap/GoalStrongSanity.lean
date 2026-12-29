import MassGap.GoalStrong
import MassGap.GoalSanity
import MassGap.ReviewTrivial

/-! # Checks of the proposed stronger goal

A PROPOSAL; see `GoalStrong.lean` and `GoalStrong.md`. Everything in this file is proved, and
none of it proves or refutes the goal.

Against the findings of `Review.md`:

* finding 1: `ContinuumLimit.finrank_field`, the fields of dimension at most `d` have the
  dimension of the space of gauge-invariant polynomials of weight at most `d`;
* finding 3: `WilsonData.slope_eq`, the slope of the coupling is the one-loop value and no
  other; `drift_passes`, a bounded drift that depends on the volume still passes every clause
  about the couplings;
* finding 5: `stress_scale_unique`, the translation Ward identity fixes the scale of the stress
  tensor, so the constant in `TraceTest.shortDistance` can no longer be absorbed.

Against the two known degenerate theories: `trivial_not_strong`, `decoupled_not_strong`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Strong
open Filter Set Function MeasureTheory Sanity
open scoped Topology

variable {g : GaugeGroup}

/-! ## The degenerate theories -/

/-- The one-dimensional theory of `ReviewTrivial.lean` is not a continuum limit in the strong
sense, whatever lattice data, point values, volumes and stress tensor are offered. The clause
that fails is `TraceTest`, as for the approved goal. -/
theorem trivial_not_strong (g : GaugeGroup) {B : Maxwell.Reference g}
    (lattice : WilsonData B (Review.family g)) (values : PeriodPointTable (Review.family g))
    (volumes : ℕ → ℕ) (S : Upstream.StressData (Review.hierarchy g)) :
    ¬ ContinuumLimit lattice values volumes (Review.hierarchy g) S := fun L =>
  L.trace.excludes [] (.of_forall fun r => by
    change ∏ _i : Fin 2, (0 : ℂ) = _
    simp [Hierarchy.wickProfile])

/-- The decoupled theory of `Sanity.lean` is not a continuum limit in the strong sense: it
violates `ConstructionLaws`, which the strong limit implies. -/
theorem decoupled_not_strong {C₀ : WilsonFamily g} (T : Hierarchy C₀) (C₁ : WilsonFamily g)
    (hz : ZeroTagsVanish T) {B : Maxwell.Reference g}
    (lattice : WilsonData B (decoupledFamily T C₁))
    (values : PeriodPointTable (decoupledFamily T C₁)) (volumes : ℕ → ℕ)
    (S : Upstream.StressData (decoupled T C₁)) :
    ¬ ContinuumLimit lattice values volumes (decoupled T C₁) S := fun L =>
  decoupled_not_laws T C₁ hz L.constructionLaws

/-! ## Finding 1: the number of fields -/

/-- The fields of dimension at most `d` are as many as the gauge-invariant polynomials of weight
at most `d` in the free curvature and its derivatives, modulo the free field equations and the
Bianchi identity. -/
theorem ContinuumLimit.finrank_field {B : Maxwell.Reference g} {C : WilsonFamily g}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    {T : Hierarchy C} {S : Upstream.StressData T}
    (L : ContinuumLimit lattice values volumes T S) (d : ℕ) :
    Module.finrank ℂ (T.Field d) = Module.finrank ℂ (B.sector d) := by
  obtain ⟨X, -⟩ := L.ultraviolet
  exact (X.frame 0 d).finrank_eq.symm

/-! ## Finding 3: the couplings -/

/-- **The slope is fixed.** With the lattice data of the strong goal, the only slope that
`WilsonRegularity.running` can have is twice the one-loop coefficient. Compare
`Review.regularity_any_slope`. -/
theorem WilsonData.slope_eq {B : Maxwell.Reference g} {C : WilsonFamily g} (D : WilsonData B C)
    {slope : ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ p,
      |C.beta N p / Real.log (C.mesh N)⁻¹ - slope| < ε) :
    slope = 2 * Upstream.oneLoop B.frame := by
  by_contra hne
  have hpos : 0 < |slope - 2 * Upstream.oneLoop B.frame| / 2 :=
    half_pos (abs_pos.2 (sub_ne_zero.2 hne))
  obtain ⟨N, h1, h2⟩ := ((h _ hpos).and (D.running _ hpos)).exists
  have h3 := abs_sub_le slope (C.beta N 0 / Real.log (C.mesh N)⁻¹)
    (2 * Upstream.oneLoop B.frame)
  have h4 := h1 0
  rw [abs_sub_comm] at h4
  linarith [h2 0]

/-- A family whose coupling runs with another slope has no lattice data. -/
theorem isEmpty_wilsonData_of_slope {B : Maxwell.Reference g} {C : WilsonFamily g} {slope : ℝ}
    (hs : slope ≠ 2 * Upstream.oneLoop B.frame)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ p,
      |C.beta N p / Real.log (C.mesh N)⁻¹ - slope| < ε) : IsEmpty (WilsonData B C) :=
  ⟨fun D => hs (D.slope_eq h)⟩

/-- **A drift that depends on the volume still passes.** Changing only `beta`, every clause
about the couplings (`Trajectory` and `LatticeData`) holds for the one-loop line plus any drift
`d N p` with `0 ≤ d N p ≤ ρ` and `d 0 p = 0`. The continuum limit at the new couplings is not
claimed, so this does not show that the goal has a solution with such a drift; it shows that no
clause about the couplings excludes it. -/
theorem drift_passes {C : WilsonFamily g} {B : Upstream.ColorFrame g}
    (tr : Upstream.Trajectory B C) (D : Upstream.LatticeData B C) {ρ : ℝ} (hρ : 0 < ρ)
    (d : ℕ → ℕ → ℝ) (h0 : ∀ p, d 0 p = 0) (hd : ∀ N p, 0 ≤ d N p ∧ d N p ≤ ρ) :
    ∃ b : ℕ → ℕ → ℝ, (∀ N p, b N p = ρ + 2 * Upstream.oneLoop B *
        Real.log ((C.denominator N).val : ℝ) + d N p) ∧
      Upstream.Trajectory B { C with beta := b } ∧
      Nonempty (Upstream.LatticeData B { C with beta := b }) := by
  set s := 2 * Upstream.oneLoop B with hsdef
  have hs : 0 < s := by have := D.positive; positivity
  let X : ℕ → ℝ := fun N => Real.log ((C.denominator N).val : ℝ)
  have hX0 (N) : 0 ≤ X N := Real.log_nonneg (by exact_mod_cast (C.denominator N).pos)
  have hX : Tendsto X atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)
  let b : ℕ → ℕ → ℝ := fun N p => ρ + s * X N + d N p
  have hrun (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
      |b N p / Real.log (C.mesh N)⁻¹ - s| < ε := by
    filter_upwards [hX.eventually_gt_atTop (2 * ρ / ε), hX.eventually_gt_atTop 0] with N hN h0' p
    have e : Real.log (C.mesh N)⁻¹ = X N := by simp only [WilsonFamily.mesh, inv_inv]; rfl
    have e2 : b N p / X N - s = (ρ + d N p) / X N := by
      show (ρ + s * X N + d N p) / X N - s = _
      field_simp
      ring
    rw [e, e2, abs_of_nonneg (div_nonneg (by linarith [(hd N p).1]) h0'.le), div_lt_iff₀ h0']
    rw [div_lt_iff₀ hε] at hN
    linarith [(hd N p).2]
  refine ⟨b, fun N p => rfl, ?_, ⟨?_⟩⟩
  · exact {
      denominatorZero := tr.denominatorZero
      divides := tr.divides
      blockOdd := tr.blockOdd
      blockLarge := tr.blockLarge
      periodFour := tr.periodFour
      gentle := tr.gentle
      bare := by
        refine ⟨ρ, hρ, fun p => ?_, fun N p => ?_⟩
        · have : X 0 = 0 := by simp only [X, tr.denominatorZero, Nat.cast_one, Real.log_one]
          show ρ + s * X 0 + d 0 p = ρ
          rw [this, h0]; simp
        · have hc : Upstream.bareCenter B { C with beta := b } ρ N = ρ + s * X N := rfl
          have h4 := mul_nonneg hs.le (hX0 N)
          rw [hc]
          constructor
          · show _ ≤ ρ + s * X N + d N p; linarith [(hd N p).1]
          · show ρ + s * X N + d N p ≤ _; linarith [(hd N p).2] }
  · exact {
      regular := ⟨⟨s, hs, hrun⟩, D.regular.continuous, D.regular.invariant, D.regular.localSupport⟩
      positive := D.positive
      running := hrun
      translate := D.translate
      conjugate := D.conjugate
      conjugate_involutive := D.conjugate_involutive
      starToken := D.starToken
      star_involutive := D.star_involutive
      reality := D.reality
      reflection := D.reflection }

/-! ## Finding 5: the normalization of the stress tensor -/

/-- The derivative of the cutoff vanishes at every insertion point. -/
theorem Ward.Window.partialD_eq_zero {n : ℕ} {x : Points (n + 1)} {χ : Spacetime → ℝ}
    (w : Ward.Window x χ) (a : Axis) (i : Fin (n + 1)) : Maxwell.partialD a χ (x i) = 0 := by
  obtain ⟨-, -, h1, h2⟩ := w
  have key : fderiv ℝ χ (x i) = 0 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [h1.fderiv_eq]; simp
    · rw [((notMem_tsupport_iff_eventuallyEq).1 (h2 j)).fderiv_eq]; simp
  simp [Maxwell.partialD, key]

/-- **The Ward identity fixes the scale of the stress tensor.** If the stress tensor and a
multiple `c` of it both satisfy the translation Ward identity, and some correlation is not
constant in its first point, then `c = 1`. `lin` is `UnitLaws.linearInsertion`. So rescaling
the trace field, which `Review.md` (finding 5) used to change the constant `3 dim G / π⁴` at
will, is no longer possible. -/
theorem stress_scale_unique {C : WilsonFamily g} {T : Hierarchy C} {S S' : Upstream.StressData T}
    {c : ℂ} (hS : ∀ a b, S'.stress a b = c • S.stress a b)
    (lin : ∀ (s : Option T.Character) {n : ℕ} (x : Points (n+1)),
      x ∈ WilsonFamily.separated (n+1) → ∀ v : Fin n → T.Tag,
        ∃ L : T.Field 4 →ₗ[ℂ] ℂ, ∀ a, L a = T.correlation s (Fin.cons ⟨4, a⟩ v) x)
    (W : StressWardLaws S) (W' : StressWardLaws S') (s : Option T.Character) {n d : ℕ}
    (x : Points (n + 1)) (hx : x ∈ WilsonFamily.separated (n + 1)) (v : T.Field d)
    (q : Fin n → T.Tag) (χ : Spacetime → ℝ) (window : Ward.Window x χ) (b : Axis)
    (moves : Ward.firstDerivative b (T.correlation s (Fin.cons ⟨d, v⟩ q)) x ≠ 0) : c = 1 := by
  have key (a : Axis) (y : Spacetime) :
      ((Maxwell.partialD a χ y : ℝ) : ℂ) * shellCorrelation S' s x v q a b y =
        c * (((Maxwell.partialD a χ y : ℝ) : ℂ) * shellCorrelation S s x v q a b y) := by
    by_cases hy : Ward.prepend y x ∈ WilsonFamily.separated (n + 1 + 1)
    · obtain ⟨L, hL⟩ := lin s (Ward.prepend y x) hy (Fin.cons ⟨d, v⟩ q)
      have e1 : shellCorrelation S' s x v q a b y = L (S'.stress a b) := (hL _).symm
      have e2 : shellCorrelation S s x v q a b y = L (S.stress a b) := (hL _).symm
      rw [e1, e2, hS, map_smul, smul_eq_mul]
      ring
    · have hin : ¬ Injective (Fin.cons y x.ofLp : Fin (n + 1 + 1) → Spacetime) := hy
      rw [Fin.cons_injective_iff] at hin
      have hmem : y ∈ range x.ofLp := by
        by_contra h
        exact hin ⟨h, hx⟩
      obtain ⟨i, rfl⟩ := hmem
      have h0 : Maxwell.partialD a χ (x i) = 0 := window.partialD_eq_zero a i
      change ((Maxwell.partialD a χ (x i) : ℝ) : ℂ) * _ = c * (((Maxwell.partialD a χ (x i) : ℝ) : ℂ) * _)
      rw [h0]
      simp
  have flux : translationFlux S' s x v q χ b = c * translationFlux S s x v q χ b := by
    unfold translationFlux
    simp only [key, integral_const_mul]
    rw [← Finset.mul_sum, mul_neg]
  have h1 := W'.translation s x hx v q χ window b
  have h2 := W.translation s x hx v q χ window b
  rw [flux, h2] at h1
  exact mul_right_cancel₀ moves (h1.trans (one_mul _).symm)

/-! ## Finding 1, continued: the reference has more than the unit at dimension four -/

namespace Maxwell.Reference
variable (B : Maxwell.Reference g)

theorem one_mem_sector (d : ℕ) : (1 : B.toCoordinates.Pol) ∈ B.sector d := by
  rw [B.sector_iff]
  refine ⟨?_, fun u A => by simp⟩
  have h : (1 : B.toCoordinates.Pol) = MvPolynomial.monomial 0 1 := rfl
  rw [h, MvPolynomial.monomial_mem_restrictSupport]
  left
  simp

/-- A nonabelian Lie algebra has a color. -/
theorem m_pos (hg : g.IsSimple) : 0 < B.m := by
  obtain ⟨⟨X, hX, Y, -, hXY⟩, -⟩ := hg
  rw [← B.colors] at hX
  obtain ⟨c, rfl⟩ := hX
  by_contra h0
  have hm : B.m = 0 := by omega
  have : IsEmpty (Fin B.m) := by rw [hm]; infer_instance
  have hc : c = 0 := Subsingleton.elim _ _
  exact hXY (by rw [hc]; simp)

theorem stressValue_zero (a b : Axis) : B.toCoordinates.stressValue 0 a b = 0 := by
  simp [Maxwell.Coordinates.stressValue]

/-- A constant curvature with one nonzero component has nonzero stress. -/
theorem exists_stressValue_ne (h : 0 < B.m) :
    ∃ A : B.toCoordinates.Tower, B.toCoordinates.stressValue A 0 0 ≠ 0 := by
  let e : Maxwell.Color B.m := EuclideanSpace.single ⟨0, h⟩ 1
  let f : Axis → Axis → Maxwell.Color B.m := fun a b =>
    if a = 0 ∧ b = 1 then e else if a = 1 ∧ b = 0 then -e else 0
  let F : Maxwell.TwoJet B.m 0 := fun a b => ContinuousMultilinearMap.constOfIsEmpty ℝ _ (f a b)
  have hdiag (a b : Axis) : Maxwell.diagonal (F a b) = fun _ => f a b := by
    funext x; simp [Maxwell.diagonal, F]
  have hF : Maxwell.OnShell F := by
    refine ⟨fun a b v σ => by simp [F], fun a b => ?_, fun a b c x => ?_, fun b x => ?_⟩
    · ext v : 1
      simp only [F, ContinuousMultilinearMap.constOfIsEmpty_apply, neg_apply]
      fin_cases a <;> fin_cases b <;> simp [f]
    · simp [Maxwell.partialD, hdiag]
    · simp [Maxwell.partialD, hdiag]
  let A : B.toCoordinates.Tower := fun j => match j with
    | 0 => ⟨F, (B.shell_iff 0 F).2 hF⟩
    | _ + 1 => 0
  refine ⟨A, ?_⟩
  have hval : B.toCoordinates.stressValue A 0 0 = -(1 / 2 : ℂ) := by
    simp [Maxwell.Coordinates.stressValue, A, F, f, e, Fin.sum_univ_four]
    norm_num
  rw [hval]
  norm_num

/-- The unit does not span the reference fields of weight at most four: the stress tensor is
not a multiple of it. -/
theorem not_spanned (hg : g.IsSimple) :
    ¬ ∃ v : B.sector 4, ∀ w : B.sector 4, ∃ c : ℂ, c • v = w := by
  rintro ⟨v, hv⟩
  obtain ⟨c1, h1⟩ := hv ⟨1, B.one_mem_sector 4⟩
  obtain ⟨c2, h2⟩ := hv (B.stress 0 0)
  obtain ⟨A, hA⟩ := B.exists_stressValue_ne (B.m_pos hg)
  have ev (A : B.toCoordinates.Tower) : c1 * B.toCoordinates.eval A v.val = 1 := by
    have := congrArg (fun w : B.sector 4 => B.toCoordinates.eval A w.val) h1
    simpa using this
  have ev2 (A : B.toCoordinates.Tower) :
      c2 * B.toCoordinates.eval A v.val = B.toCoordinates.stressValue A 0 0 := by
    have := congrArg (fun w : B.sector 4 => B.toCoordinates.eval A w.val) h2
    simpa [B.stress_eval] using this
  have hc2 : c2 = 0 := by
    have a := ev 0
    have b := ev2 0
    rw [B.stressValue_zero] at b
    rcases mul_eq_zero.1 b with h | h
    · exact h
    · rw [h, mul_zero] at a
      exact absurd a zero_ne_one
  exact hA (by rw [← ev2 A, hc2, zero_mul])

end Maxwell.Reference

/-- For a simple group, a continuum limit in the strong sense has at least two independent
fields of dimension at most four. -/
theorem ContinuumLimit.one_lt_finrank_four {B : Maxwell.Reference g} {C : WilsonFamily g}
    {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ}
    {T : Hierarchy C} {S : Upstream.StressData T} (hg : g.IsSimple)
    (L : ContinuumLimit lattice values volumes T S) : 1 < Module.finrank ℂ (T.Field 4) := by
  by_contra h
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 (not_lt.1 h)
  obtain ⟨X, -⟩ := L.ultraviolet
  refine B.not_spanned hg ⟨(X.frame 0 4).symm v, fun w => ?_⟩
  obtain ⟨c, hc⟩ := hv (X.frame 0 4 w)
  exact ⟨c, by rw [← map_smul, hc, LinearEquiv.symm_apply_apply]⟩

/-- **The trivial theory fails a second clause.** For a simple group it also fails the
short-distance clause, independently of `TraceTest`: it has one field of each dimension, and
the reference has at least the unit and the stress tensor at dimension four. -/
theorem trivial_not_ultraviolet (hg : g.IsSimple) (B : Maxwell.Reference g)
    (S : Upstream.StressData (Review.hierarchy g)) :
    ¬ ∃ X : ShortDistance.Coordinates B (Review.hierarchy g), ShortDistance.MaxwellLimit B S X := by
  rintro ⟨X, -⟩
  have h1 : Module.finrank ℂ ((Review.hierarchy g).Field 4) = 1 := Module.finrank_self ℂ
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 (h1.le)
  refine B.not_spanned hg ⟨(X.frame 0 4).symm v, fun w => ?_⟩
  obtain ⟨c, hc⟩ := hv (X.frame 0 4 w)
  exact ⟨c, by rw [← map_smul, hc, LinearEquiv.symm_apply_apply]⟩

end YangMills.Strong

#print axioms YangMills.Strong.trivial_not_strong
#print axioms YangMills.Strong.decoupled_not_strong
#print axioms YangMills.Strong.ContinuumLimit.finrank_field
#print axioms YangMills.Strong.WilsonData.slope_eq
#print axioms YangMills.Strong.drift_passes
#print axioms YangMills.Strong.stress_scale_unique
#print axioms YangMills.Strong.ContinuumLimit.one_lt_finrank_four
#print axioms YangMills.Strong.trivial_not_ultraviolet
