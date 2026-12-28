import YangMills.TrackBJ.Defs
import YangMills.TrackCA.Seed
import YangMills.TrackA.Gap

/-!
# Track BJ, part 1: the vendored definitions agree with the independent ones

The transport argument follows `PublicBridge.lean` of José Cláudio da Silva Junior's repository
(MIT), which does the same for the public Wilson lattice.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B

namespace YangMills.TrackBJ

/-! ## Transport of a partition function -/

/-- A periodic lattice `X` with shifts `sh`, a group `H` with a measurable multiplicative
equivalence onto the gauge group, and a measure on `H` going to Haar measure: the integral of the
Wilson weight written on `X` and `H` is the vendored partition function. -/
theorem transport {d : ℕ} (G : UGroup d) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {X H : Type} [Fintype X] [Group H] [MeasurableSpace H] (e : X ≃ R5.QTorus N)
    (φ : H ≃ᵐ G.carrier) (hmul : ∀ a b, φ (a * b) = φ a * φ b) (hinv : ∀ a, φ a⁻¹ = (φ a)⁻¹)
    (ν : Measure H) [SigmaFinite ν] (hν : MeasurePreserving φ ν (haarG G))
    (sh : X → Fin 4 → X) (hsh : ∀ x i, e (sh x i) = R5.qshift (e x) i) (β : ℝ) :
    ∫ U : X × Fin 4 → H, Real.exp (-(β * ∑ x : X, ∑ q : {q : Fin 4 × Fin 4 // q.1 < q.2},
      (1 - (Matrix.trace ((φ (U (x, q.1.1) * U (sh x q.1.1, q.1.2) * (U (sh x q.1.2, q.1.1))⁻¹ *
        (U (x, q.1.2))⁻¹) : G.carrier) : Matrix (Fin d) (Fin d) ℂ)).re / d)))
      ∂(Measure.pi fun _ => ν) = R5.ZqG G β N := by
  let ε : X × Fin 4 ≃ Link (R5.QTorus N) :=
    (Equiv.prodCongr e (Equiv.refl _)).trans (linkEquiv (R5.QTorus N)).symm
  let T : (X × Fin 4 → H) ≃ᵐ GaugeConfig G (R5.QTorus N) := MeasurableEquiv.arrowCongr' ε φ
  have hT : ∀ U x i, T U ⟨e x, i⟩ = φ (U (x, i)) := by
    intro U x i
    have h1 : ε.symm ⟨e x, i⟩ = (x, i) := ε.symm_apply_apply (x, i)
    exact congrArg (fun z => φ (U z)) h1
  have hmp : MeasurePreserving T (Measure.pi fun _ => ν) (haarConfigG G (Site := R5.QTorus N)) :=
    measurePreserving_arrowCongr' (fun _ : X × Fin 4 => ν)
      (fun _ : Link (R5.QTorus N) => haarG G) ε φ (fun _ => hν)
  rw [R5.Zq_eq, partitionG, ← hmp.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show _ = boltz β (T U)
  rw [boltz, wilsonAction]
  refine congrArg (fun s : ℝ => Real.exp (-(β * s))) ?_
  rw [← (plaqEquiv (R5.QTorus N)).symm.sum_comp (fun p => plaqTerm (T U) p),
    Fintype.sum_prod_type, ← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨⟨i, j⟩, hij⟩ := q
  have hhol : plaquetteHolonomy (T U) ((plaqEquiv (R5.QTorus N)).symm (e x, ⟨(i, j), hij⟩)) =
      φ (U (x, i) * U (sh x i, j) * (U (sh x j, i))⁻¹ * (U (x, j))⁻¹) := by
    simp only [plaquetteHolonomy, plaqEquiv, Equiv.coe_fn_symm_mk, R5.shift_qtorus, ← hsh, hT,
      hmul, hinv]
  unfold plaqTerm
  rw [hhol]

/-! ## The SU(2) case -/

/-- The identity map from Mathlib's SU(2) to the vendored carrier. -/
def idE : SU2 ≃ᵐ UGroup.su2.carrier := MeasurableEquiv.refl SU2

instance haar_isHaar : Measure.IsHaarMeasure haar := by unfold haar; infer_instance

instance haar_prob : IsProbabilityMeasure haar := ⟨by
  have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts SU2))
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩

theorem idE_haar : MeasurePreserving idE haar (haarG UGroup.su2) := ⟨idE.measurable, Measure.map_id⟩

/-- Sites as a product against sites as a dependent function. -/
def siteE (a b c d : ℕ) : Site a b c d ≃ R5.QTorus ![a, b, c, d] where
  toFun x := Fin.cons (α := fun μ => ZMod (![a, b, c, d] μ)) x.1 (Fin.cons x.2.1
    (Fin.cons x.2.2.1 (Fin.cons x.2.2.2 fun i => i.elim0)))
  invFun q := (q 0, q 1, q 2, q 3)
  left_inv _ := rfl
  right_inv q := by funext μ; fin_cases μ <;> rfl

/-- **Fidelity.** The independent partition function is the vendored one. -/
theorem Z_eq (β : ℝ) (a b c d : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero d] :
    Z β a b c d = R5.ZqG UGroup.su2 β ![a, b, c, d] := by
  haveI : ∀ μ, NeZero (![a, b, c, d] μ) := fun μ => by fin_cases μ <;> assumption
  rw [← transport UGroup.su2 (siteE a b c d) idE (fun _ _ => rfl) (fun _ => rfl) haar idE_haar
    (fun x i => x + unit i) (fun x i => ?_) β]
  · unfold Z action
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only
    congr 3
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => ?_
    rw [one_div, inv_mul_eq_div]
    rfl
  · funext μ
    fin_cases i <;> fin_cases μ <;> simp [siteE, unit, R5.qshift] <;>
      first | rfl | exact (add_zero _).symm

theorem boxDefect_eq (β : ℝ) (L : ℕ) [NeZero L] : boxDefect β L = defect UGroup.su2 β L := by
  unfold boxDefect
  rw [Z_eq, Z_eq]; rfl

/-! ## Track CA's range in independent terms -/

/-- **Unconditional.** For every `0 ≤ β < 1/3` some `L ≥ 256` has box defect at most `0.058`. -/
theorem seed_su2_independent {β : ℝ} (hβ : 0 ≤ β) (h : β < 1 / 3) :
    ∃ (L : ℕ) (_ : NeZero L), 256 ≤ L ∧ boxDefect β L ≤ 0.058 := by
  obtain ⟨L, hL, hd⟩ := TrackCA.seedUpTo_su2_third β h β hβ le_rfl
  haveI : NeZero L := ⟨by omega⟩
  exact ⟨L, inferInstance, hL, by rwa [boxDefect_eq]⟩

/-! ## The transfer operator in independent terms -/

theorem haar_eq : haar = haarG UGroup.su2 := by
  have h : Measure.map (id : SU2 → SU2) haar = haarG UGroup.su2 := idE_haar.map_eq
  exact (Measure.map_id (μ := haar)).symm.trans h

theorem sliceHaar_eq (n : ℕ) [NeZero n] :
    sliceHaar n = R5.sHaarG UGroup.su2 (S := fun _ => n) := by
  unfold sliceHaar R5.sHaarG
  rw [haar_eq]; rfl

theorem K_eq {n : ℕ} [NeZero n] (β : ℝ) (V V' : Slice n) :
    K β V V' = R5.kernel (G := UGroup.su2) (S := fun _ => n) β V V' := by
  have hs : ∀ V : Slice n, spatial V = R5.sActionG UGroup.su2 (S := fun _ => n) V := by
    intro V
    unfold spatial R5.sActionG
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun q _ => ?_
    rw [one_div, inv_mul_eq_div]; rfl
  have ht : ∀ W, temporal V V' W = R5.tAction (G := UGroup.su2) (S := fun _ => n) V V' W := by
    intro W
    unfold temporal R5.tAction
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
    rw [one_div, inv_mul_eq_div]; rfl
  unfold K R5.kernel
  rw [hs, hs]
  congr 1
  unfold R5.tHaarG
  rw [← haar_eq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun W => by simp only [ht])

/-- Track A's `HasGap` for the vendored operator gives `TransferGap` for the kernel written here. -/
theorem transferGap_of_hasGap {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} [NeZero n] {m : ℝ}
    (h : TrackA.HasGap UGroup.su2 hβ n m) : TransferGap β n m := by
  obtain ⟨h0, e, he1, hpos, heig, hgap⟩ := h
  have happ : ∀ (g : R5.SliceHilbertG UGroup.su2 (fun _ => n)) (f : Slice n → ℂ),
      g =ᵐ[R5.sHaarG UGroup.su2 (S := fun _ => n)] f →
      R5.transferOpG UGroup.su2 hβ g =ᵐ[R5.sHaarG UGroup.su2 (S := fun _ => n)]
        fun V => ∫ V', (K β V V' : ℂ) * f V' ∂sliceHaar n := by
    intro g f hf
    refine (R5.coeFn_transferOp hβ g).trans (Filter.Eventually.of_forall fun V => ?_)
    simp only [R5.applyFunG, K_eq, sliceHaar_eq]
    exact integral_congr_ae (hf.mono fun V' h => by simp only [h])
  refine ⟨_, e, h0, ?_, ?_, ?_, ?_, fun f hf horth => ?_⟩
  · rw [sliceHaar_eq]; exact Lp.memLp e
  · rw [sliceHaar_eq]
    refine (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top e)).symm.trans ?_
    rw [← Lp.norm_def, he1, ENNReal.ofReal_one]
  · rw [sliceHaar_eq]; exact hpos
  · have h1 := happ e e (Filter.EventuallyEq.refl _ _)
    rw [heig] at h1
    rw [sliceHaar_eq] at h1 ⊢
    filter_upwards [h1, Lp.coeFn_smul (‖R5.transferOpG UGroup.su2 (S := fun _ => n) hβ‖ : ℂ) e]
      with V h2 h3
    rw [← h2, h3]; rfl
  · rw [sliceHaar_eq] at hf horth ⊢
    have hfe := hf.coeFn_toLp
    have h1 := happ (hf.toLp f) f hfe
    have h2 := hgap (hf.toLp f) (by
      rw [L2.inner_def, ← horth]
      refine integral_congr_ae (hfe.mono fun V h => ?_)
      refine (RCLike.inner_apply _ _).trans ((mul_comm _ _).trans ?_)
      exact congrArg (fun z => (starRingEnd ℂ) (e V) * z) h)
    rw [sliceHaar_eq] at h1
    refine (eLpNorm_congr_ae h1.symm).trans_le ?_
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def]
    refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), Lp.norm_toLp]
    exact congrArg _ (ENNReal.ofReal_toReal hf.2.ne)

/-- **The kernel `K` is the transfer matrix of `Z`:** `Z(m+2, n, n, n) = tr T^(m+2)`, the trace
being the integral of the iterated kernel on the diagonal. -/
theorem Z_eq_trace {β : ℝ} (hβ : 0 ≤ β) (m n : ℕ) [NeZero n] :
    Z β (m + 2) n n n = ∫ V, Kpow β (m + 1) V V ∂sliceHaar n := by
  have hk : ∀ (j : ℕ) (V V' : Slice n), Kpow β j V V' =
      R5.kpowG UGroup.su2 (S := fun _ => n) β j (V, V') := by
    intro j
    induction j with
    | zero => intro V V'; exact K_eq β V V'
    | succ j ih =>
      intro V V'
      simp only [Kpow, K_eq, ih, sliceHaar_eq]
      rfl
  have e1 : (![m + 2, n, n, n] : Fin 4 → ℕ) = Fin.cons (m + 2) (fun _ => n) := by
    funext i; fin_cases i <;> rfl
  rw [Z_eq, e1, ← R5.partition_rtorus_eq_Zq, R5.partition_eq_trace (n := m + 1) hβ, sliceHaar_eq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun V => (hk (m + 1) V V).symm)

/-- **SU(2) lattice gauge theory in four dimensions has a mass gap at strong coupling, uniformly in
the spatial volume.** For the Wilson action `β Σ_p (1 - ½ Re tr U_p)` with `0 ≤ β < 1/3` there is one
`m > 0`, depending on `β` only, such that on every periodic slice `(ℤ/n)³` the transfer operator has
a strictly positive vacuum and every state orthogonal to it decays by at least `exp(-m)` per unit
of lattice time relative to the vacuum.

This is at fixed lattice spacing and strong coupling. It says nothing about `β ≥ 1/3`, about the
infinite-volume state, or about the continuum limit `β → ∞`. No value of `m` is given. -/
theorem su2_uniform_gap {β : ℝ} (hβ : 0 ≤ β) (h : β < 1 / 3) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) [NeZero n], TransferGap β n m := by
  obtain ⟨L, hL⟩ := TrackCA.seedUpTo_su2_third β h β hβ le_rfl
  obtain ⟨m, hm, H⟩ := TrackA.uniform_gap_of_seed hβ hL
  exact ⟨m, hm, fun n _ => transferGap_of_hasGap hβ (H n)⟩

/-- **Track A's meaning of the gap.** A box defect at most `0.058` at one `L ≥ 256` gives the gap
`1/(200 L)` on every slice of side at least `2200 L`. -/
theorem gap_of_boxDefect {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} [NeZero L] (hL : 256 ≤ L)
    (h : boxDefect β L ≤ 0.058) {n : ℕ} [NeZero n] (hn : 2200 * L ≤ n) :
    TransferGap β n (1 / (200 * L)) :=
  transferGap_of_hasGap hβ (TrackA.gap_of_seed hβ ⟨hL, by rwa [← boxDefect_eq]⟩ hn)

/-! ## Normalizations -/

/-- With `β = 4/g²`, `twoLoopLength` of `Target.lean` is the two-loop inverse lattice spacing for
SU(2), with the coefficients of `Defs.lean`. -/
theorem twoLoopLength_eq {β : ℝ} (hβ : 0 < β) : twoLoopLength β = invSpacing 2 (4 / β) := by
  have hp := Real.pi_pos
  have e1 : b0 2 * (4 / β) = (6 * Real.pi ^ 2 * β / 11)⁻¹ := by
    unfold b0; field_simp; norm_num
  have e2 : b1 2 / (2 * b0 2 ^ 2) = 51 / 121 := by
    unfold b0 b1; field_simp; norm_num
  have e3 : 1 / (2 * b0 2 * (4 / β)) = 3 * Real.pi ^ 2 * β / 11 := by
    unfold b0; field_simp; norm_num
  unfold twoLoopLength invSpacing
  rw [e1, e2, e3, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

theorem b0_su2 : b0 2 = 11 / (24 * Real.pi ^ 2) := by
  have hp := Real.pi_pos
  unfold b0; field_simp; norm_num

theorem b1_su2 : b1 2 / (2 * b0 2 ^ 2) = 51 / 121 := by
  have hp := Real.pi_pos
  unfold b0 b1; field_simp; norm_num

/-- A rotation by `θ`. For a plaquette of side `ε` in a field with `|F| = (Σ_a (F^a)²)^(1/2)` and
generators `σ_a/2`, `θ = g ε² |F| / 2`. -/
def rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (θ * Complex.I), 0; 0, Complex.exp (-(θ * Complex.I))]

theorem plaquette_rot (θ : ℝ) : 1 - 1 / 2 * (rot θ).trace.re = 1 - Real.cos θ := by
  simp [rot, Matrix.trace_fin_two, Complex.exp_re]
  ring

/-- **`β = 4/g²`.** The plaquette energy at `θ = g ε² F / 2` over the cell volume `ε⁴` tends to
`F²/2`, the Yang–Mills density `½ Σ_a (F^a)²` of one plane `i < j`. -/
theorem classical_limit {g : ℝ} (hg : g ≠ 0) (F : ℝ) :
    Filter.Tendsto (fun ε : ℝ => 4 / g ^ 2 * (1 - 1 / 2 * (rot (g * ε ^ 2 * F / 2)).trace.re) / ε ^ 4)
      (nhdsWithin 0 {0}ᶜ) (nhds (F ^ 2 / 2)) := by
  have key : ∀ x : ℝ, |1 - Real.cos x - x ^ 2 / 2| ≤ |x| ^ 4 * (5 / 96) + |x| ^ 4 := by
    intro x
    rcases le_or_gt |x| 1 with h | h
    · have := Real.cos_bound h
      rw [show 1 - Real.cos x - x ^ 2 / 2 = -(Real.cos x - (1 - x ^ 2 / 2)) by ring, abs_neg]
      have : 0 ≤ |x| ^ 4 := by positivity
      linarith
    · have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
      have h2 := Real.cos_le_one x
      have h3 : x ^ 2 ≤ |x| ^ 4 := by
        rw [← sq_abs]; exact pow_le_pow_right₀ h.le (by norm_num)
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Filter.Tendsto (fun ε : ℝ => |4 / g ^ 2| * (|g * F / 2| ^ 4 * (101 / 96)) * ε ^ 4)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have : Continuous fun ε : ℝ => |4 / g ^ 2| * (|g * F / 2| ^ 4 * (101 / 96)) * ε ^ 4 := by
      fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : ε ≠ 0 := hε
  rw [plaquette_rot, Real.norm_eq_abs]
  set x := g * ε ^ 2 * F / 2 with hx
  have e : 4 / g ^ 2 * (1 - Real.cos x) / ε ^ 4 - F ^ 2 / 2 =
      4 / g ^ 2 * (1 - Real.cos x - x ^ 2 / 2) / ε ^ 4 := by
    rw [hx]; field_simp; ring
  have e2 : |x| ^ 4 = |g * F / 2| ^ 4 * ε ^ 8 := by
    rw [hx, show g * ε ^ 2 * F / 2 = g * F / 2 * ε ^ 2 by ring, abs_mul, mul_pow,
      abs_of_nonneg (sq_nonneg ε)]; ring
  have hε4 : 0 < ε ^ 4 := by positivity
  rw [e, abs_div, abs_mul, abs_of_pos hε4, div_le_iff₀ hε4]
  have := mul_le_mul_of_nonneg_left (key x) (abs_nonneg (4 / g ^ 2))
  refine this.trans (le_of_eq ?_)
  rw [e2]; ring

end YangMills.TrackBJ

#print axioms YangMills.TrackBJ.Z_eq
#print axioms YangMills.TrackBJ.Z_eq_trace
#print axioms YangMills.TrackBJ.seed_su2_independent
#print axioms YangMills.TrackBJ.su2_uniform_gap
#print axioms YangMills.TrackBJ.gap_of_boxDefect
#print axioms YangMills.TrackBJ.twoLoopLength_eq
#print axioms YangMills.TrackBJ.classical_limit
