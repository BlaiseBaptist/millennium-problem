import MassGap.AssemblySU2

/-! # The ultraviolet bound along the couplings, and what turns it into the seed

`defectAt g haar β n = 2 log Z(n × (2n)³) - log Z((2n)⁴)`; the box test is `defectAt ≤ 0.058`.
Nothing here proves a mass gap.

* `defectAt_le_cube`: the box `n × (2n)³` can be traded for `n⁴`, and `(2n)⁴` for any larger
  hypercube. So hypercubic tori, the only ones in the published construction, are enough.
* `UVAlong`: the open UV statement. `DescentAlong`: the second half, not treated here.
* `seedAlongCouplings_iff_descentAlong`: given UV, the descent is exactly what is missing. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open Filter MeasureTheory

/-- `2 log Z(n × (2n)³) - log Z((2n)⁴)`. -/
def defectAt (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (n : ℕ+) : ℝ :=
  2 * Real.log (partitionFunction g haar β (slab n (2 * n)))
    - Real.log (partitionFunction g haar β (slab (2 * n) (2 * n)))

theorem boxTest_iff_defectAt (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (n : ℕ+) :
    BoxTest g haar β n ↔ defectAt g haar β n ≤ 0.058 := Iff.rfl

/-- `log Z` of the hypercubic torus of side `n`. -/
def cubeLogZ (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (n : ℕ+) : ℝ :=
  Real.log (partitionFunction g haar β fun _ => n)

section Boxes
variable (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
  [haar.IsHaarMeasure]

theorem cubeLogZ_eq (β : ℝ) (n : ℕ+) :
    cubeLogZ g haar β n = R5.FwG (BoxBridge.toUGroup g) β n n n n := by
  rw [cubeLogZ, BoxBridge.partitionFunction_eq_ZqG]
  unfold R5.FwG
  congr 2
  funext i; fin_cases i <;> rfl

theorem defectAt_eq (β : ℝ) (n : ℕ+) :
    defectAt g haar β n = defect (BoxBridge.toUGroup g) β n := by
  have key (t : ℕ+) : partitionFunction g haar β (slab t (2 * n)) =
      R5.ZqG (BoxBridge.toUGroup g) β ![(t : ℕ), 2 * n, 2 * n, 2 * n] := by
    rw [BoxBridge.partitionFunction_eq_ZqG,
      ← R5.Zq_perm β ![(t : ℕ), 2 * n, 2 * n, 2 * n] (Equiv.swap 0 3)]
    congr 1
    funext i; fin_cases i <;> rfl
  unfold defectAt
  rw [key, key]
  rfl

/-- **Only hypercubic tori are needed.** By reflection positivity in all four directions, for
`2 ≤ n` and any `m ≥ 2n`: `D(n) ≤ (2n)⁴ (log Z(n⁴)/n⁴ - log Z(m⁴)/m⁴)`. The bulk term of `log Z`
cancels if both tori have the same free energy per site. -/
theorem defectAt_le_cube {β : ℝ} (hβ : 0 ≤ β) {n m : ℕ+} (hn : 2 ≤ (n : ℕ))
    (hm : 2 * (n : ℕ) ≤ m) : defectAt g haar β n ≤ (2 * (n : ℝ)) ^ 4 *
      (cubeLogZ g haar β n / (n : ℝ) ^ 4 - cubeLogZ g haar β m / (m : ℝ) ^ 4) := by
  rw [defectAt_eq, cubeLogZ_eq, cubeLogZ_eq]
  set F := R5.FwG (BoxBridge.toUGroup g) β
  set a : ℕ := (n : ℕ)
  set b : ℕ := (m : ℕ)
  have spec : RPrime.OrdSpectralRep F := R5.ordSpectralRep_wilson hβ
  have H := RPrime.hyp_of_ordSpectral spec
  have M := RPrime.monoSite_of_spectral spec.toSpectralRep
  have h2 : 2 ≤ 2 * a := by omega
  have hb : 2 ≤ b := h2.trans hm
  have e1 := H.sub1 a a (2 * a) (2 * a) hn hn h2 h2
  have e2 := H.sub2 a a a (2 * a) hn hn hn h2
  have e3 := H.sub3 a a a a hn hn hn hn
  have e4 : F b b b b / ((b : ℝ) * b * b * b) ≤ F (2 * a) (2 * a) (2 * a) (2 * a) /
      (((2 * a : ℕ) : ℝ) * (2 * a : ℕ) * (2 * a : ℕ) * (2 * a : ℕ)) :=
    (M.m0 (2 * a) b b b b h2 hm hb hb hb).trans <|
      (M.m1 (2 * a) (2 * a) b b b h2 h2 hm hb hb).trans <|
        (M.m2 (2 * a) (2 * a) (2 * a) b b h2 h2 h2 hm hb).trans
          (M.m3 (2 * a) (2 * a) (2 * a) (2 * a) b h2 h2 h2 h2 hm)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have e5 : (2 * (a : ℝ)) ^ 4 * (F b b b b / (b : ℝ) ^ 4) ≤ F (2 * a) (2 * a) (2 * a) (2 * a) := by
    rw [show (b : ℝ) * b * b * b = (b : ℝ) ^ 4 by ring,
      show ((2 * a : ℕ) : ℝ) * (2 * a : ℕ) * (2 * a : ℕ) * (2 * a : ℕ) = (2 * (a : ℝ)) ^ 4 by
        push_cast; ring] at e4
    have := mul_le_mul_of_nonneg_left e4 (by positivity : (0 : ℝ) ≤ (2 * (a : ℝ)) ^ 4)
    rwa [mul_div_cancel₀ _ (by positivity : (2 * (a : ℝ)) ^ 4 ≠ 0)] at this
  have e6 : (2 * (a : ℝ)) ^ 4 * (F a a a a / (a : ℝ) ^ 4) = 16 * F a a a a := by
    field_simp; ring
  have e7 : defect (BoxBridge.toUGroup g) β a =
      2 * F a (2 * a) (2 * a) (2 * a) - F (2 * a) (2 * a) (2 * a) (2 * a) := rfl
  rw [e7, mul_sub, e6]
  linarith

end Boxes

/-! ## The two halves of the seed -/

namespace WilsonFamily
variable {g : GaugeGroup} (C : WilsonFamily g)

/-- The UV bound at physical side `R`: at the bare couplings of the family the box of side
`R · denominator N` has defect at most `U`, for all large `p` and `N`. -/
def UVAt (R : ℕ+) (U : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    defectAt g C.haar (C.beta N p) (R * C.denominator N) ≤ U

/-- **Open.** The UV bound along the couplings: some box with `256 ≤ L ≤ K · denominator N` has
defect at most `U`, with `U`, `K` independent of `N` and `p`. -/
def UVAlong : Prop :=
  ∃ U K : ℝ, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ L : ℕ+,
    256 ≤ (L : ℕ) ∧ defectAt g C.haar (C.beta N p) L ≤ U ∧ (L : ℝ) ≤ K * (C.denominator N : ℕ)

/-- **Open, not treated here.** The descent at physical side `R`: if the box of side
`R · denominator N` has defect at most `U`, some box of bounded physical size passes the test.
It is asked for infinitely many `N` only. -/
def DescentAt (R : ℕ+) (U : ℝ) : Prop :=
  ∃ M : ℝ, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    defectAt g C.haar (C.beta N p) (R * C.denominator N) ≤ U →
      ∃ L : ℕ+, 256 ≤ (L : ℕ) ∧ BoxTest g C.haar (C.beta N p) L ∧
        (L : ℝ) ≤ M * (C.denominator N : ℕ)

/-- **Open, not treated here.** A descent from every box in the window: from defect at most `U`
at some `L ≤ K · denominator N`, a box at most `M` times larger passes. -/
def DescentAlong (U K : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ L : ℕ+, 256 ≤ (L : ℕ) →
    (L : ℝ) ≤ K * (C.denominator N : ℕ) → defectAt g C.haar (C.beta N p) L ≤ U →
      ∃ L' : ℕ+, 256 ≤ (L' : ℕ) ∧ BoxTest g C.haar (C.beta N p) L' ∧ (L' : ℝ) ≤ M * L

variable {C}

theorem UVAt.uvAlong {R : ℕ+} {U : ℝ} (h : C.UVAt R U) : C.UVAlong := by
  refine ⟨U, (R : ℕ), h.mono fun p hp => (hp.and
    (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256)).frequently.mono ?_⟩
  rintro N ⟨h1, h2⟩
  refine ⟨R * C.denominator N, ?_, h1, by rw [PNat.mul_coe, Nat.cast_mul]⟩
  rw [PNat.mul_coe]
  exact h2.trans (Nat.le_mul_of_pos_left _ R.pos)

/-- **The reduction.** UV and a descent, both along the couplings, give the seed. -/
theorem seedAlongCouplings_of_uv_descent (uv : C.UVAlong)
    (descent : ∀ U K : ℝ, C.DescentAlong U K) : C.SeedAlongCouplings := by
  obtain ⟨U, K, uv⟩ := uv
  obtain ⟨M, hM, descent⟩ := descent U K
  refine ⟨M * K, (uv.and descent).mono fun p hp => (hp.1.and_eventually hp.2).mono ?_⟩
  rintro N ⟨⟨L, h1, h2, h3⟩, h4⟩
  obtain ⟨L', h5, h6, h7⟩ := h4 L h1 h3 h2
  exact ⟨L', h5, h6, h7.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hM)⟩

/-- **The weakest descent.** Given the UV bound at side `R`, the seed is equivalent to the
descent from that one box. -/
theorem seedAlongCouplings_iff_descentAt {R : ℕ+} {U : ℝ} (uv : C.UVAt R U) :
    C.SeedAlongCouplings ↔ C.DescentAt R U := by
  constructor
  · rintro ⟨K, h⟩
    exact ⟨K, h.mono fun p hp => hp.mono fun N hN _ => hN⟩
  · rintro ⟨M, h⟩
    refine ⟨M, (uv.and h).mono fun p hp => (hp.2.and_eventually hp.1).mono ?_⟩
    rintro N ⟨h1, h2⟩
    exact h1 h2

/-- The seed is a UV bound with `U = 0.058`, so UV is necessary. -/
theorem uvAlong_of_seedAlongCouplings (h : C.SeedAlongCouplings) : C.UVAlong := by
  obtain ⟨K, h⟩ := h
  exact ⟨0.058, K, h.mono fun p hp => hp.mono fun N ⟨L, h1, h2, h3⟩ => ⟨L, h1, h2, h3⟩⟩

/-- `Descent` of Track BH (at most `M` doublings, at all large couplings and sizes) gives the
descent at every physical side. -/
theorem descentAt_of_doublings (reg : WilsonRegularity C) {U b : ℝ} {M L₀ : ℕ}
    (h : ∀ β, b ≤ β → 0 ≤ β → ∀ L : ℕ+, L₀ ≤ (L : ℕ) → defectAt g C.haar β L ≤ U →
      ∃ j ≤ M, BoxTest g C.haar β (2 ^ j * L)) (R : ℕ+) : C.DescentAt R U := by
  refine ⟨2 ^ M * (R : ℕ), Eventually.of_forall fun p => Eventually.frequently ?_⟩
  filter_upwards [reg.tendsto_beta b, reg.tendsto_beta 0,
    C.denominatorStrict.tendsto_atTop.eventually_ge_atTop (max 256 L₀)] with N hb h0 hN hU
  have hR : (C.denominator N : ℕ) ≤ (R * C.denominator N : ℕ+) := by
    rw [PNat.mul_coe]; exact Nat.le_mul_of_pos_left _ R.pos
  obtain ⟨j, hj, hL⟩ := h _ (hb p) (h0 p) (R * C.denominator N)
    ((le_max_right _ _).trans (hN.trans hR)) hU
  refine ⟨2 ^ j * (R * C.denominator N), ?_, hL, ?_⟩
  · rw [PNat.mul_coe]
    exact ((le_max_left _ _).trans (hN.trans hR)).trans (Nat.le_mul_of_pos_left _ (2 ^ j : ℕ+).pos)
  · have : (2 : ℝ) ^ j ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hj
    push_cast
    rw [← mul_assoc]
    gcongr

end WilsonFamily
end YangMills

#print axioms YangMills.defectAt_le_cube
#print axioms YangMills.WilsonFamily.seedAlongCouplings_of_uv_descent
#print axioms YangMills.WilsonFamily.seedAlongCouplings_iff_descentAt
#print axioms YangMills.WilsonFamily.descentAt_of_doublings
