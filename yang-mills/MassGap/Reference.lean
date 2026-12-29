import MassGap.UVAlong

/-! # One reference box for all spacings

Nothing here proves a mass gap. The seed along the couplings asks for a passing box at infinitely
many spacings and at every large period. Here it is reduced to boxes at **one** spacing `M`:

* `cubeDefect β n = 16 log Z(n⁴) - log Z((2n)⁴)` bounds the box test and uses only hypercubic tori,
  the only ones in the published construction;
* a comparison carries its value from spacing `M` to finer spacings at the same physical size, up to
  an error `e`. **Open**: the published source has no such statement;
* the reference condition is `cubeDefect + e ≤ 0.058` at spacing `M`. **Open.**

Contents: `seedAlong_of_reference` (the reduction), `cubeDefect_near` and `le_of_grid` (finitely many
couplings suffice, so "all large periods" becomes finite), `seedAlong_iff_reference` (given a comparison
whose error vanishes at each fixed size, the reduction loses nothing), `compare_of_steps` and
`summable_running` (which errors per step are allowed). -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open Filter MeasureTheory Topology

/-! ## The box test on hypercubic tori -/

/-- `16 log Z(n⁴) - log Z((2n)⁴)`. The bulk term of `log Z` cancels. -/
def cubeDefect (g : GaugeGroup) (haar : Measure g.image) (β : ℝ) (n : ℕ+) : ℝ :=
  16 * cubeLogZ g haar β n - cubeLogZ g haar β (2 * n)

section Boxes
variable (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]

theorem defectAt_le_cubeDefect [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β) {n : ℕ+}
    (hn : 2 ≤ (n : ℕ)) : defectAt g haar β n ≤ cubeDefect g haar β n := by
  refine (defectAt_le_cube g haar hβ hn (m := 2 * n) (by rw [PNat.mul_coe]; rfl)).trans_eq ?_
  have h : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  unfold cubeDefect
  rw [PNat.mul_coe]
  push_cast
  field_simp
  ring

/-! ### Dependence on the coupling -/

theorem card_plaquettes (L : Axis → ℕ+) :
    Fintype.card (BoxSite L × Directions) = 6 * ∏ i, (L i : ℕ) := by
  have h : Fintype.card Directions = 6 := by decide
  rw [Fintype.card_prod, h, Fintype.card_pi, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => ZMod.card _

theorem logZ_anti {β β' : ℝ} (h0 : 0 ≤ β) (h : β ≤ β') (L : Axis → ℕ+) :
    Real.log (partitionFunction g haar β' L) ≤ Real.log (partitionFunction g haar β L) := by
  refine Real.log_le_log (partitionFunction_pos haar (h0.trans h) L) ?_
  refine integral_mono (integrable_boxWeight haar (h0.trans h)) (integrable_boxWeight haar h0)
    fun U => Real.exp_le_exp.2 ?_
  nlinarith [boxEnergy_nonneg U]

/-- The energy is at most twice the number of plaquettes, so `log Z` is Lipschitz in `β`. -/
theorem logZ_le_near {β β' : ℝ} (h0 : 0 ≤ β) (h : β ≤ β') (L : Axis → ℕ+) :
    Real.log (partitionFunction g haar β L) ≤ Real.log (partitionFunction g haar β' L) +
      12 * (∏ i, ((L i : ℕ) : ℝ)) * (β' - β) := by
  have hc : ((Fintype.card (BoxSite L × Directions) : ℕ) : ℝ) = 6 * ∏ i, ((L i : ℕ) : ℝ) := by
    rw [card_plaquettes]; push_cast; rfl
  have h' := h0.trans h
  have key : partitionFunction g haar β L ≤
      Real.exp (12 * (∏ i, ((L i : ℕ) : ℝ)) * (β' - β)) * partitionFunction g haar β' L := by
    unfold partitionFunction
    rw [← integral_const_mul]
    refine integral_mono (integrable_boxWeight haar h0)
      ((integrable_boxWeight haar h').const_mul _) fun U => ?_
    simp only
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := boxEnergy_le U
    rw [hc] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h)]
  have := Real.log_le_log (partitionFunction_pos haar h0 L) key
  rwa [Real.log_mul (Real.exp_pos _).ne' (partitionFunction_pos haar h' L).ne', Real.log_exp,
    add_comm] at this

theorem cubeLogZ_near {β β' : ℝ} (h0 : 0 ≤ β) (h : β ≤ β') (n : ℕ+) :
    cubeLogZ g haar β' n ≤ cubeLogZ g haar β n ∧
      cubeLogZ g haar β n ≤ cubeLogZ g haar β' n + 12 * ((n : ℕ) : ℝ) ^ 4 * (β' - β) := by
  refine ⟨logZ_anti g haar h0 h _, (logZ_le_near g haar h0 h _).trans_eq ?_⟩
  rw [Finset.prod_const]
  rfl

/-- **The box on hypercubic tori is Lipschitz in the coupling**, with constant `192 n⁴`. -/
theorem cubeDefect_near {β β' : ℝ} (h0 : 0 ≤ β) (h0' : 0 ≤ β') (n : ℕ+) :
    cubeDefect g haar β' n ≤ cubeDefect g haar β n + 192 * ((n : ℕ) : ℝ) ^ 4 * |β' - β| := by
  unfold cubeDefect
  have e : (((2 * n : ℕ+) : ℕ) : ℝ) ^ 4 = 16 * ((n : ℕ) : ℝ) ^ 4 := by
    rw [PNat.mul_coe]; push_cast; ring
  rcases le_total β β' with h | h
  · obtain ⟨a1, -⟩ := cubeLogZ_near g haar h0 h n
    obtain ⟨-, a2⟩ := cubeLogZ_near g haar h0 h (2 * n)
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    rw [e] at a2
    linarith
  · obtain ⟨-, a1⟩ := cubeLogZ_near g haar h0' h n
    obtain ⟨a2, -⟩ := cubeLogZ_near g haar h0' h (2 * n)
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    linarith

/-- **A window of couplings is a finite check.** If `Φ` is Lipschitz with constant `Λ`, the bound
`Φ ≤ t - Λ δ` at the grid points `lo + i δ` gives `Φ ≤ t` on `[lo, hi]`. -/
theorem le_of_grid {Φ : ℝ → ℝ} {Λ lo hi δ t : ℝ} (hΛ : 0 ≤ Λ) (hlo : 0 ≤ lo) (hδ : 0 < δ)
    (lip : ∀ x y, 0 ≤ x → 0 ≤ y → Φ y ≤ Φ x + Λ * |y - x|)
    (grid : ∀ i : ℕ, i ≤ ⌊(hi - lo) / δ⌋₊ → Φ (lo + i * δ) + Λ * δ ≤ t) :
    ∀ x ∈ Set.Icc lo hi, Φ x ≤ t := by
  rintro x ⟨h1, h2⟩
  have hx : 0 ≤ (x - lo) / δ := div_nonneg (sub_nonneg.2 h1) hδ.le
  have a1 := Nat.floor_le hx
  have a2 := (Nat.lt_floor_add_one ((x - lo) / δ)).le
  rw [le_div_iff₀ hδ] at a1
  rw [div_le_iff₀ hδ] at a2
  have h3 := grid ⌊(x - lo) / δ⌋₊ (Nat.floor_mono (by gcongr))
  have h4 := lip (lo + ⌊(x - lo) / δ⌋₊ * δ) x (by positivity) (hlo.trans h1)
  have h5 : |x - (lo + ⌊(x - lo) / δ⌋₊ * δ)| ≤ δ := by rw [abs_le]; constructor <;> linarith
  linarith [mul_le_mul_of_nonneg_left h5 hΛ]

/-! ### Decay from a passing box -/

omit [IsProbabilityMeasure haar] in
theorem cubeLogZ_boxZ (β : ℝ) (n : ℕ+) :
    cubeLogZ g haar β n = Real.log (boxZ g haar β n n n n) := by
  rw [boxZ_slab, cubeLogZ]
  congr 2
  funext i
  simp [YangMills.slab]

/-- A box of side `L` that passes makes `cubeDefect` exponentially small at sides `n ≥ 2 L`. -/
theorem cubeDefect_decay [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β) {L n : ℕ+}
    (hL : 256 ≤ (L : ℕ)) (pass : BoxTest g haar β L) (hn : 2 * (L : ℕ) ≤ n) :
    cubeDefect g haar β n ≤ 30 * Real.exp (-(((n : ℕ) : ℝ) / (100 * (L : ℕ)))) := by
  have hZ := (wilsonTransferFacts g haar hβ).transferFacts
  have hLn : (L : ℕ) ≤ n := by omega
  have inv := Lattice.inv_of_box hZ hL ((boxTest_iff g haar β L).1 pass) hLn
  have key (b c d : ℕ) (hb : (n : ℕ) ≤ b) (hb' : b ≤ 2 * n) (hc : (n : ℕ) ≤ c) (hc' : c ≤ 2 * n)
      (hd : (n : ℕ) ≤ d) (hd' : d ≤ 2 * n) : 2 * Real.log (boxZ g haar β n b c d) -
        Real.log (boxZ g haar β (2 * n : ℕ) b c d) ≤
          2 * Real.exp (-(((n : ℕ) : ℝ) / (100 * (L : ℕ)))) :=
    (inv b c d (hn.trans hb) hb' (hn.trans hc) hc' (hn.trans hd) hd').trans
      ((Syl.phi_le_two_mul (Syl.Bs_pos _ _).le).trans (mul_le_mul_of_nonneg_left
        (Lattice.Bs_le L.pos hLn).2 zero_le_two))
  have n2 : (n : ℕ) ≤ 2 * n := by omega
  have e1 := key n n n le_rfl n2 le_rfl n2 le_rfl n2
  have e2 := key (2 * n) n n n2 le_rfl le_rfl n2 le_rfl n2
  have e3 := key (2 * n) (2 * n) n n2 le_rfl n2 le_rfl le_rfl n2
  have e4 := key (2 * n) (2 * n) (2 * n) n2 le_rfl n2 le_rfl n2 le_rfl
  rw [hZ.swap01 n (2 * n) n n] at e2
  rw [hZ.swap01 n (2 * n) (2 * n) n, hZ.swap12 (2 * n) n (2 * n) n] at e3
  rw [hZ.swap01 n (2 * n) (2 * n) (2 * n), hZ.swap12 (2 * n) n (2 * n) (2 * n),
    hZ.swap23 (2 * n) (2 * n) n (2 * n)] at e4
  have e5 : cubeLogZ g haar β (2 * n) = Real.log (boxZ g haar β (2 * n : ℕ) (2 * n : ℕ)
      (2 * n : ℕ) (2 * n : ℕ)) := by
    rw [cubeLogZ_boxZ, PNat.mul_coe]; rfl
  unfold cubeDefect
  rw [e5, cubeLogZ_boxZ]
  linarith

end Boxes

/-! ## The reduction -/

namespace WilsonFamily
variable {g : GaugeGroup} (C : WilsonFamily g)

/-- `cubeDefect` at spacing `N`, at the bare coupling of period `p`, at physical side `R`. -/
def cubeValue (R : ℕ+) (N p : ℕ) : ℝ :=
  cubeDefect g C.haar (C.beta N p) (R * C.denominator N)

/-- **Open; not in the source.** The value at spacing `M` controls infinitely many finer spacings,
at every large period, up to `e`. One-sided. It does not say that any box passes, and it is
expected for theories without a gap too. -/
def Carries (R : ℕ+) (M : ℕ) (e : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, C.cubeValue R N p ≤ C.cubeValue R M p + e

/-- **Open.** The reference box: one spacing, one physical side, all large periods. -/
def ReferenceBox (R : ℕ+) (M : ℕ) (e : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, C.cubeValue R M p + e ≤ 0.058

variable {C}

/-- The side of the target boxes tends to infinity, so the reference box itself may have any side
and needs only the threshold `0.058`. -/
theorem seedAlong_of_cubeValue (reg : WilsonRegularity C) {R : ℕ+}
    (h : ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, C.cubeValue R N p ≤ 0.058) :
    C.SeedAlongCouplings := by
  haveI := C.probability
  haveI := C.invariantHaar
  refine ⟨(R : ℕ), h.mono fun p hp => (hp.and_eventually ((reg.tendsto_beta 0).and
    (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256))).mono ?_⟩
  rintro N ⟨h1, h2, h3⟩
  have h4 : 256 ≤ ((R * C.denominator N : ℕ+) : ℕ) := by
    rw [PNat.mul_coe]; exact h3.trans (Nat.le_mul_of_pos_left _ R.pos)
  exact ⟨R * C.denominator N, h4,
    (defectAt_le_cubeDefect g C.haar (h2 p) (by omega)).trans h1, by rw [PNat.mul_coe, Nat.cast_mul]⟩

/-- **The reduction.** One reference box and a comparison give the seed. -/
theorem seedAlong_of_reference (reg : WilsonRegularity C) {R : ℕ+} {M : ℕ} {e : ℝ}
    (carries : C.Carries R M e) (box : C.ReferenceBox R M e) : C.SeedAlongCouplings :=
  seedAlong_of_cubeValue reg <| (carries.and box).mono fun _ h => h.1.mono fun _ hN => hN.trans h.2

/-- Under a comparison, a theory without a seed fails at the reference box, at every spacing and
size where the comparison holds. This is how the controls must fail. -/
theorem not_referenceBox_of_no_seed (reg : WilsonRegularity C) (no : ¬ C.SeedAlongCouplings)
    {R : ℕ+} {M : ℕ} {e : ℝ} (carries : C.Carries R M e) : ¬ C.ReferenceBox R M e :=
  fun box => no (seedAlong_of_reference reg carries box)

/-! ### All large periods as a finite check -/

/-- If the couplings of all large periods lie in `[lo, hi]`, finitely many couplings are enough. -/
theorem referenceBox_of_grid {R : ℕ+} {M : ℕ} {e lo hi δ : ℝ} (hlo : 0 ≤ lo) (hδ : 0 < δ)
    (window : ∀ᶠ p : ℕ in atTop, C.beta M p ∈ Set.Icc lo hi)
    (grid : ∀ i : ℕ, i ≤ ⌊(hi - lo) / δ⌋₊ →
      cubeDefect g C.haar (lo + i * δ) (R * C.denominator M) + e +
        192 * (((R * C.denominator M : ℕ+) : ℕ) : ℝ) ^ 4 * δ ≤ 0.058) : C.ReferenceBox R M e := by
  haveI := C.probability
  have h := le_of_grid (Φ := fun β => cubeDefect g C.haar β (R * C.denominator M) + e)
    (by positivity) hlo hδ
    (fun x y hx hy => by have := cubeDefect_near g C.haar hx hy (R * C.denominator M); linarith) grid
  exact window.mono fun p hp => h _ hp

/-- The published clauses give such a window at every spacing, but a wide one: a factor 4. -/
theorem window_of_trajectory {B : Upstream.ColorFrame g} (T : Upstream.Trajectory B C) :
    ∃ r : ℝ, 0 < r ∧ (∀ p, C.beta 0 p = r) ∧ ∀ M p,
      C.beta M p ∈ Set.Icc (Upstream.bareCenter B C r M / 2) (2 * Upstream.bareCenter B C r M) :=
  T.bare

/-- A narrower window. The source bounds each step of the coupling by a shift `α` that does not
depend on the period, up to `c m` (`modeFee`, `YM/MatchingLedger/Compass/Sail.lean:31`, with
`c m = hatBeta (m+1) ^ (-0.08)`; not exported by the public theorem). -/
theorem window_of_steps (b : ℕ → ℕ → ℝ) (α c : ℕ → ℝ) (r : ℝ) (M : ℕ) (start : ∀ p, b p 0 = r)
    (step : ∀ p, ∀ m < M, |b p (m + 1) - b p m - α m| ≤ c m) (p : ℕ) :
    b p M ∈ Set.Icc (r + ∑ m ∈ Finset.range M, α m - ∑ m ∈ Finset.range M, c m)
      (r + ∑ m ∈ Finset.range M, α m + ∑ m ∈ Finset.range M, c m) := by
  induction M with
  | zero => simp [start]
  | succ M ih =>
    have h1 := ih fun p m hm => step p m (by omega)
    have h2 := abs_le.1 (step p M (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **At unit spacing the period drops out**: the published theorem gives one coupling for all
periods, so the reference condition is a single inequality between two integrals. -/
theorem referenceBox_zero {B : Upstream.ColorFrame g} (T : Upstream.Trajectory B C) {R : ℕ+} {e r : ℝ}
    (hr : ∀ p, C.beta 0 p = r) (box : cubeDefect g C.haar r R + e ≤ 0.058) : C.ReferenceBox R 0 e := by
  have h : C.denominator 0 = 1 := PNat.coe_injective T.denominatorZero
  refine Eventually.of_forall fun p => ?_
  unfold cubeValue
  rwa [hr, h, mul_one]

/-! ### The reduction loses nothing -/

/-- **Which error suffices.** Let the comparison hold with an error `err R M` that tends to zero as
`M → ∞` at each fixed physical side `R`, however fast or slow and however it grows with `R`. Then the
seed is *equivalent* to one passing reference box. -/
theorem seedAlong_iff_reference (reg : WilsonRegularity C) {err : ℕ+ → ℕ → ℝ}
    (compare : ∀ R M, ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      |C.cubeValue R N p - C.cubeValue R M p| ≤ err R M)
    (small : ∀ R, Tendsto (err R) atTop (𝓝 0)) :
    C.SeedAlongCouplings ↔ ∃ R M, C.ReferenceBox R M (err R M) := by
  haveI := C.probability
  haveI := C.invariantHaar
  constructor
  · rintro ⟨K₀, seed⟩
    set K := max K₀ 1
    have hK : 0 < K := one_pos.trans_le (le_max_right _ _)
    obtain ⟨R₀, hR₀⟩ := exists_nat_ge (max (2 * K) (100 * K * 12))
    let R : ℕ+ := R₀.succPNat
    have hR : max (2 * K) (100 * K * 12) ≤ (R : ℕ) := hR₀.trans (by simp [R])
    have hR1 : 2 * K ≤ (R : ℕ) := (le_max_left _ _).trans hR
    have hR2 : 100 * K * 12 ≤ (R : ℕ) := (le_max_right _ _).trans hR
    obtain ⟨M, hM⟩ := ((small R).eventually_le_const (show (0 : ℝ) < 0.01 by norm_num)).exists
    refine ⟨R, M, (seed.and (compare R M)).mono fun p hp => ?_⟩
    obtain ⟨N, ⟨L, h256, hL, hLK⟩, hN, hβ⟩ :=
      (hp.1.and_eventually (hp.2.and (reg.tendsto_beta 0))).exists
    have hd : (0 : ℝ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
    have hL0 : (0 : ℝ) < (L : ℕ) := by exact_mod_cast L.pos
    have hLd : ((L : ℕ) : ℝ) ≤ K * (C.denominator N : ℕ) :=
      hLK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)
    have hn : (((R * C.denominator N : ℕ+) : ℕ) : ℝ) = (R : ℕ) * (C.denominator N : ℕ) := by
      rw [PNat.mul_coe, Nat.cast_mul]
    have h2 : 2 * (L : ℕ) ≤ ((R * C.denominator N : ℕ+) : ℕ) := by
      have : (2 : ℝ) * (L : ℕ) ≤ (((R * C.denominator N : ℕ+) : ℕ) : ℝ) := by
        rw [hn]; nlinarith
      exact_mod_cast this
    have h9 : (12 : ℝ) ≤ (((R * C.denominator N : ℕ+) : ℕ) : ℝ) / (100 * (L : ℕ)) := by
      rw [le_div_iff₀ (by positivity), hn]
      nlinarith
    have dec := cubeDefect_decay g C.haar (hβ p) h256 hL h2
    have e9 : Real.exp (-(((((R * C.denominator N : ℕ+) : ℕ) : ℝ)) / (100 * (L : ℕ)))) ≤ 1 / 2 ^ 12 := by
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc (2 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 12
        _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ _ := Real.exp_le_exp.2 h9
    have a1 := (abs_le.1 hN).1
    have a2 : C.cubeValue R N p ≤ 30 * (1 / 2 ^ 12) :=
      dec.trans (mul_le_mul_of_nonneg_left e9 (by norm_num))
    norm_num at a2 hM ⊢
    linarith
  · rintro ⟨R, M, box⟩
    refine seedAlong_of_reference reg (R := R) (M := M) (e := err R M) ?_ box
    exact (compare R M).mono fun p hp => (hp.mono fun N hN => by linarith [(abs_le.1 hN).2]).frequently

/-- Errors per step with a finite sum give a comparison, with the tail of the sum as its error. -/
theorem compare_of_steps {R : ℕ+} {a : ℕ → ℝ} (ha : Summable a)
    (step : ∀ᶠ p : ℕ in atTop, ∀ m, |C.cubeValue R (m + 1) p - C.cubeValue R m p| ≤ a m) :
    (∀ M, ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      |C.cubeValue R N p - C.cubeValue R M p| ≤ ∑' i, a (i + M)) ∧
    Tendsto (fun M => ∑' i, a (i + M)) atTop (𝓝 0) := by
  refine ⟨fun M => step.mono fun p hp => (eventually_ge_atTop M).mono fun N hN => ?_,
    tendsto_sum_nat_add a⟩
  have h0 (m) : 0 ≤ a m := (abs_nonneg _).trans (hp m)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have h1 : |C.cubeValue R (M + k) p - C.cubeValue R M p| ≤ ∑ i ∈ Finset.range k, a (i + M) := by
    clear hN
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_comm k M]
      refine (abs_sub_le _ (C.cubeValue R (M + k) p) _).trans ?_
      rw [add_comm]
      exact add_le_add ih (hp (M + k))
  exact h1.trans (((summable_nat_add_iff M).2 ha).sum_le_tsum _ fun i _ => h0 _)

/-- **A power of the running coupling is enough, if the power exceeds one.** The coupling at level `m`
is about `r + s log (denominator m)`, and `denominator m ≥ 3 ^ m`. The constant `A` may depend on the
physical side in any way. For powers below one the sum over levels need not be finite. -/
theorem summable_running {B : Upstream.ColorFrame g} (T : Upstream.Trajectory B C)
    (hs : 0 < Upstream.oneLoop B) {r κ : ℝ} (hr : 0 ≤ r) (hκ : 1 < κ) (A : ℝ) :
    Summable fun m => A * Upstream.bareCenter B C r m ^ (-κ) := by
  have den (m : ℕ) : 3 ^ m ≤ (C.denominator m : ℕ) := by
    induction m with
    | zero => rw [pow_zero]; exact (C.denominator 0).pos
    | succ m ih =>
      obtain ⟨k, hk⟩ := T.divides m
      have h3 := T.blockLarge m
      unfold Upstream.block at h3
      rw [hk, Nat.mul_div_cancel_left _ (C.denominator m).pos] at h3
      rw [hk, pow_succ]
      exact Nat.mul_le_mul ih h3
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc : 0 < 2 * Upstream.oneLoop B * Real.log 3 := by positivity
  have low (m : ℕ) : 2 * Upstream.oneLoop B * Real.log 3 * m ≤ Upstream.bareCenter B C r m := by
    have h1 : (m : ℝ) * Real.log 3 ≤ Real.log (C.denominator m : ℕ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast den m)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Upstream.oneLoop B)
    unfold Upstream.bareCenter
    linarith
  refine Summable.mul_left A ?_
  rw [← summable_nat_add_iff 1]
  have base : Summable fun m : ℕ =>
      (2 * Upstream.oneLoop B * Real.log 3) ^ (-κ) * ((m + 1 : ℕ) : ℝ) ^ (-κ) :=
    ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))).mul_left _
  refine base.of_nonneg_of_le (fun m => ?_) fun m => ?_
  · exact Real.rpow_nonneg ((by positivity : (0 : ℝ) ≤ _).trans (low (m + 1))) _
  · rw [← Real.mul_rpow hc.le (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (low (m + 1)) (by linarith)

end WilsonFamily
end YangMills

#print axioms YangMills.WilsonFamily.seedAlong_of_reference
#print axioms YangMills.WilsonFamily.referenceBox_of_grid
#print axioms YangMills.WilsonFamily.seedAlong_iff_reference
#print axioms YangMills.WilsonFamily.compare_of_steps
#print axioms YangMills.WilsonFamily.summable_running
