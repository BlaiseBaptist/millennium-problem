import CostRun

/-! # A run whose constants grow slowly

`own_run`: the source's selection of a run accepts requests on the coupling at which a stage may start. We request that
the constants of `cost_local` are small against that coupling (`Priced`), and keep every property of the published
choice (`YM/Independent/ConstructionRun.lean`).
`priced_cost`: for such a run the error is `e q / den m ^ P` with `e q → 0`, for every `P`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open Finset
open YM Function Filter YM.Lattice YM.RG YM.Pressure
open YM.Precision RG.Supply Pressure.Testing YM.Input RG.Shoot
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Legato YM.Integration
open YM.PhysicalNext.Repeat.Daisy.Charity.RG12
open scoped Classical Topology

/-! ## Real numbers -/

/-- A constant below `1 + log log h`, times the size of a native ball, is below a multiple of `√d`. -/
lemma slow_growth {h bar σ d Z : ℝ} (hh : 1 < h) (hb : 0 < bar) (hσ : 0 < σ) (hd : 1 ≤ d)
    (e : h = bar + σ * Real.log d) (hZ : Z ≤ 1 + Real.log (Real.log h)) :
    Z * (4 * (⌈(Real.log h) ^ 2⌉₊ : ℝ) + 2) ≤ 36 * Real.exp 1 * (bar + 2 * σ) * √d := by
  have hl : 0 < Real.log h := Real.log_pos hh
  have h1 : Z ≤ 1 + Real.log h := hZ.trans (by linarith [Real.log_le_self hl.le])
  have h2 : (⌈(Real.log h) ^ 2⌉₊ : ℝ) ≤ (Real.log h) ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have h3 : 4 * (⌈(Real.log h) ^ 2⌉₊ : ℝ) + 2 ≤ 6 * (1 + Real.log h) ^ 2 := by nlinarith
  have h4 : (1 + Real.log h) ^ 3 ≤ 6 * (Real.exp 1 * h) := by
    have h5 := Real.pow_div_factorial_le_exp (1 + Real.log h) (by linarith) 3
    rw [Real.exp_add, Real.exp_log (by linarith)] at h5
    norm_num [Nat.factorial] at h5
    linarith
  have hs : 1 ≤ √d := Real.one_le_sqrt.2 hd
  have h6 : Real.log d ≤ 2 * √d := by
    have h7 := Real.log_le_self (Real.sqrt_nonneg d)
    rw [Real.log_sqrt (by linarith)] at h7
    linarith
  have h8 : h ≤ (bar + 2 * σ) * √d := by rw [e]; nlinarith
  calc _ ≤ (1 + Real.log h) * (6 * (1 + Real.log h) ^ 2) := mul_le_mul h1 h3 (by positivity) (by linarith)
    _ = 6 * (1 + Real.log h) ^ 3 := by ring
    _ ≤ 36 * (Real.exp 1 * h) := by linarith
    _ ≤ 36 * (Real.exp 1 * ((bar + 2 * σ) * √d)) := by gcongr
    _ = _ := by ring

/-! ## The request -/

section request
variable {G : Gauge}

/-- The number that must be small: it bounds the start, the factor and the inverse rate of a book. -/
def Book.price {K : Teller G} {L : Side} (b : Book K L) : ℝ := max b.start (max b.size b.rate⁻¹)

lemma Book.price_nonneg {K : Teller G} {L : Side} (b : Book K L) : 0 ≤ b.price :=
  b.size_pos.le.trans ((le_max_left _ _).trans (le_max_right _ _))

abbrev tellerOf (s : Sheet G) (T : MapPrices) (j i : ℕ) : Teller G :=
  Pressure.Testing.query s (YM.PhysicalNext.ThroughLaunch.raging s T) j i

/-- Block lengths from which on books exist. -/
def room (s : Sheet G) (T : MapPrices) (j : ℕ) : ℕ :=
  max (book_exists (tellerOf s T j j)).choose (book_exists (tellerOf s T j (j - 1))).choose

/-- The price of a chosen book, if there is one. -/
def tab (s : Sheet G) (T : MapPrices) (L : ℕ → ℕ) (j i : ℕ) : ℝ :=
  if h : ∃ hL : 0 < L j, Nonempty (Book (tellerOf s T j i) ⟨L j, hL⟩) then (Classical.choice h.choose_spec).price else 0

def bill (s : Sheet G) (T : MapPrices) (L : ℕ → ℕ) (j : ℕ) : ℝ := max (tab s T L j j) (tab s T L j (j - 1))

lemma book_of_room (s : Sheet G) (T : MapPrices) (L : ℕ → ℕ) {j i : ℕ} (hi : i ≤ j) (hj : j ≤ i + 1) {l : Side}
    (hl : L j = l.val) (h : room s T j ≤ L j) : ∃ b : Book (tellerOf s T j i) l, b.price ≤ bill s T L j := by
  have key : ∀ i', (book_exists (tellerOf s T j i')).choose ≤ L j → tab s T L j i' ≤ bill s T L j →
      ∃ b : Book (tellerOf s T j i') l, b.price ≤ bill s T L j := by
    intro i' h1 h2
    have hL : 0 < L j := hl ▸ l.pos
    have e : l = ⟨L j, hL⟩ := Subtype.ext hl.symm
    subst e
    have h3 : ∃ hL : 0 < L j, Nonempty (Book (tellerOf s T j i') ⟨L j, hL⟩) :=
      ⟨hL, (book_exists (tellerOf s T j i')).choose_spec _ h1⟩
    unfold tab at h2
    rw [dif_pos h3] at h2
    exact ⟨_, h2⟩
  obtain rfl | rfl : i = j ∨ i = j - 1 := by omega
  · exact key _ ((le_max_left _ _).trans h) (le_max_left _ _)
  · exact key _ ((le_max_right _ _).trans h) (le_max_right _ _)

/-- **The constants of the run grow slowly.** At every level there is a book that is already valid, whose factor is at
most `A₀ den m` and whose rate, per unit of side, is at least `s / √(den m)`. -/
def Priced (R : Run G) : Prop :=
  ∃ A₀ s : ℝ, 0 ≤ A₀ ∧ 0 < s ∧ ∀ m, ∃ b : Book (Pressure.Testing.query R.metals.p R.metals.K
      (R.alloy.B.a.clock.J (m + 1)) (R.alloy.B.a.clock.J m)) (R.rolls.L (R.alloy.B.a.clock.J (m + 1))),
    b.start ≤ R.alloy.B.a.clock.hatBeta m ∧ b.size ≤ A₀ * ((R.alloy.B.a.S.denominator m).val : ℝ) ^ 1 ∧
      s * √((R.alloy.B.a.S.denominator m).val : ℝ) ≤
        b.rate / (4 * radiusB (R.alloy.B.a.clock.hatBeta m) + 2) * (R.alloy.B.a.S.denominator m).val

/-- Books with small prices at every level give `Priced`. -/
theorem priced_of_books (hG : G.Simple) (R : Run G) (Z : ℕ → ℝ)
    (hZ : ∀ m, Z m ≤ R.alloy.B.a.clock.hatBeta m) (first : ℕ)
    (hf : ∀ m, first ≤ m → Z m ≤ 1 + Real.log (Real.log (R.alloy.B.a.clock.hatBeta m)))
    (hB : ∀ m, ∃ b : Book (Pressure.Testing.query R.metals.p R.metals.K (R.alloy.B.a.clock.J (m + 1))
      (R.alloy.B.a.clock.J m)) (R.rolls.L (R.alloy.B.a.clock.J (m + 1))), b.price ≤ Z m) : Priced R := by
  choose b hb using hB
  let a := R.alloy.B.a
  have hσ := Gauge.slopeConstant_pos hG
  have hbar := a.clock.bar_pos
  set c₀ := 36 * Real.exp 1 * (a.clock.bar + 2 * G.slopeConstant) with hc₀
  have hc₀p : 0 < c₀ := by positivity
  let w : ℕ → ℝ := fun m => (4 * radiusB (a.clock.hatBeta m) + 2 : ℝ)
  have hw : ∀ m, 2 ≤ w m := fun m => le_add_of_nonneg_left (by positivity)
  have hd : ∀ m, (1 : ℝ) ≤ ((a.S.denominator m).val : ℝ) := fun m => by exact_mod_cast (a.S.denominator m).pos
  have big : ∀ m, first ≤ m → (b m).price * w m ≤ c₀ * √((a.S.denominator m).val : ℝ) := fun m hm =>
    slow_growth (a.fits.delayed m) hbar hσ (hd m) (by
      change a.clock.bar + G.slopeConstant * a.S.scale m = _
      rw [Schedule.scale, Schedule.a, inv_inv]) ((hb m).trans (hf m hm))
  set S : ℝ := c₀ + ∑ m ∈ range first, (b m).price * w m with hS
  have hterm : ∀ m, 0 ≤ (b m).price * w m := fun m => mul_nonneg (b m).price_nonneg (by linarith [hw m])
  have hSp : 0 < S := add_pos_of_pos_of_nonneg hc₀p (sum_nonneg fun m _ => hterm m)
  have all : ∀ m, (b m).price * w m ≤ S * √((a.S.denominator m).val : ℝ) := by
    intro m
    have hs : 1 ≤ √((a.S.denominator m).val : ℝ) := Real.one_le_sqrt.2 (hd m)
    by_cases hm : first ≤ m
    · exact (big m hm).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (sum_nonneg fun m _ => hterm m)) (by linarith))
    · have h1 : (b m).price * w m ≤ S := (single_le_sum (f := fun m => (b m).price * w m) (fun m _ => hterm m)
        (mem_range.2 (not_le.1 hm))).trans (le_add_of_nonneg_left hc₀p.le)
      exact h1.trans (le_mul_of_one_le_right hSp.le hs)
  refine ⟨S, S⁻¹, hSp.le, inv_pos.2 hSp, fun m => ⟨b m, ?_, ?_, ?_⟩⟩
  · exact (le_max_left _ _).trans ((hb m).trans (hZ m))
  · have h1 : (b m).size ≤ (b m).price := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : √((a.S.denominator m).val : ℝ) ≤ ((a.S.denominator m).val : ℝ) := by
      nlinarith [Real.mul_self_sqrt (zero_le_one.trans (hd m)), Real.one_le_sqrt.2 (hd m)]
    have h3 := all m
    have h4 := (b m).price_nonneg
    have h5 := mul_le_mul_of_nonneg_left h2 hSp.le
    rw [pow_one]
    nlinarith [hw m]
  · have h1 : (b m).rate⁻¹ ≤ (b m).price := (le_max_right _ _).trans (le_max_right _ _)
    have hr := (b m).rate_pos
    have h0 : 0 < w m := by linarith [hw m]
    have h2 : w m ≤ S * √((a.S.denominator m).val : ℝ) * (b m).rate := by
      have h3 := (mul_le_mul_of_nonneg_right h1 h0.le).trans (all m)
      calc w m = (b m).rate⁻¹ * w m * (b m).rate := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 hr.le
    have hq := Real.mul_self_sqrt (zero_le_one.trans (hd m))
    change S⁻¹ * √((a.S.denominator m).val : ℝ) ≤ (b m).rate / w m * ((a.S.denominator m).val : ℝ)
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_div_iff₀ hSp h0]
    calc √((a.S.denominator m).val : ℝ) * w m
        ≤ √((a.S.denominator m).val : ℝ) * (S * √((a.S.denominator m).val : ℝ) * (b m).rate) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = (b m).rate * (√((a.S.denominator m).val : ℝ) * √((a.S.denominator m).val : ℝ)) * S := by ring
      _ = _ := by rw [hq]

/-- **A run of our own choice.** It has every property of the run chosen in `YM/Independent/ConstructionRun.lean`, and
its constants grow slowly. -/
theorem own_run (hG : G.Simple) {β : ℝ} (hβ : 0 < β) :
    ∃ (R : Run G) (T : Campaign R) (_ : Campaign.Pillars R T), R.family.path.levels.clock.kernel.penalty = β ∧
      R2I.Funded (garment10 G) R T ∧ ActualRunNativeComponentRecipe.Attached R ∧ Priced R := by
  let native := fun (s : Sheet G) (T : MapPrices) (C : NativeComponentRecipe.Choice s) (L : ℕ → ℕ) =>
    NativeComponentRecipe.post s T C L
  obtain ⟨R, T, hpen, ⟨s, q, C, n, h1, h2, h3, h4, h5, h6, h7⟩, -, -, -, -, ⟨W⟩, hf, -⟩ :=
    R2I.RG05Joint.selectRunWithTreasuryPeriod_preselected_quote_orders_postnumeric
      (RiderResourceDynamics.defaultDynamics G).cultivate (CustodyR.minted G) (garment10 G) β hβ hG
      (Λ := fun _ => True) (fun _ _ _ V => ⟨V, Push.PriceCompiler.DelayLe.refl _, by intros; trivial⟩)
      (fun s (_ : MapPrices) => NativeComponentRecipe.Choice s) (fun s _ => NativeComponentRecipe.available hG s)
      (fun s q C j => max (NativeComponentRecipe.floor s q C j) (room s q j)) NativeComponentRecipe.numeric
      (fun s q C L _ j => max |native s q C L j| (bill s q L j))
  have e1 : ∀ j, native s q C (fun i => (R.family.path.levels.clock.factor i).val) j ≤
      max |native s q C (fun i => (R.family.path.levels.clock.factor i).val) j|
        (bill s q (fun i => (R.family.path.levels.clock.factor i).val) j) := fun j =>
    (le_abs_self _).trans (le_max_left _ _)
  have e2 : ∀ j, |native s q C (fun i => (R.family.path.levels.clock.factor i).val) j| ≤
      |max |native s q C (fun i => (R.family.path.levels.clock.factor i).val) j|
        (bill s q (fun i => (R.family.path.levels.clock.factor i).val) j)| := fun j =>
    (le_max_left _ _).trans (le_abs_self _)
  refine ⟨R, T, W, hpen, hf, ActualRunNativeComponentRecipe.of_preselection R
    ⟨s, q, C, n, h1, fun j => (le_max_left _ _).trans (h2 j), h3, h4, h5, ⟨h6.1, fun k => ?_⟩, fun m => ?_⟩, ?_⟩
  · obtain ⟨first, hk⟩ := h6.2 k
    exact ⟨first, fun m hm i hi => (e2 i).trans (hk m hm i hi)⟩
  · exact (e1 _).trans (h7 m)
  obtain ⟨first, hk⟩ := h6.2 0
  refine priced_of_books hG R (fun m => bill s q (fun i => (R.family.path.levels.clock.factor i).val)
    (R.alloy.B.a.clock.J (m + 1))) (fun m => (le_max_right _ _).trans (h7 m)) first
    (fun m hm => (le_max_right _ _).trans ((le_abs_self _).trans (hk m hm _ le_rfl))) fun m => ?_
  have hst := YM.Push.PriceCompiler.step_paid R.alloy.B.a m
  have hlen : R.alloy.B.a.clock.factor = R.rolls.L := R.alloy.B.valid.lengths
  have hroom : room s q (R.alloy.B.a.clock.J (m + 1)) ≤ (R.alloy.B.a.clock.factor (R.alloy.B.a.clock.J (m + 1))).val := by
    have h8 : ∀ j, R.metals.p.floorL j = n j := fun j => by rw [h3]
    rw [hlen]
    exact ((le_max_right _ _).trans (h2 _)).trans ((h8 _).symm.le.trans (R.rolls.large _).need)
  have hq : ∀ j i, Pressure.Testing.query R.metals.p R.metals.K j i = tellerOf s q j i := fun j i => by
    rw [h3, h4]; rfl
  rw [hq]
  exact book_of_room s q (fun i => (R.family.path.levels.clock.factor i).val) hst.1 hst.2
    (congrArg (fun F : ℕ → Side => (F (R.alloy.B.a.clock.J (m + 1))).val) hlen) hroom

/-- **`cost_local` in the form of `Winding`, for a run with slow constants.** For every power `P` there is an error `e`
that tends to zero with the period, such that the vacuum constants per site of a live input and of its transplant differ by
at most `e q / den m ^ P`, at every level and for all periods `q ≤ t`. -/
theorem priced_cost (R : Run G) (h : Priced R) (P : ℕ) : ∃ e : ℕ → ℝ, (∀ q, 0 ≤ e q) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ {N m q t : ℕ}, m < N → q ≤ t → ∀ {X : RG.Rep G (R.alloy.B.a.S.side (m + 1) q)},
      Lives R.alloy.B.bake N (m + 1) q X → X.beta ∈ band R.alloy.B.a (m + 1) →
        costGap R.alloy.B X t ≤ e q / ((R.alloy.B.a.S.denominator m).val : ℝ) ^ P := by
  obtain ⟨A₀, s, hA, hs, H⟩ := h
  refine ⟨fun q => A₀ * ((2 * (1 + P)).factorial / (s * (R.alloy.B.a.S.period q).val) ^ (2 * (1 + P))),
    fun q => by positivity, ?_, ?_⟩
  · have h1 : Tendsto (fun q => s * ((R.alloy.B.a.S.period q).val : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp R.alloy.B.a.S.period_strict.tendsto_atTop).const_mul_atTop hs
    have h2 := (tendsto_pow_atTop (n := 2 * (1 + P)) (by omega)).comp h1
    have h3 := (h2.const_div_atTop ((2 * (1 + P)).factorial : ℝ)).const_mul A₀
    rw [mul_zero] at h3
    exact h3
  intro N m q t hm hqt X hX hx
  obtain ⟨b, hb, h1, h2⟩ := H m
  exact (level_cost_local R.alloy.B R.kit.pledging.conducts.full R.kit.floor hm hqt b hb hX hx).trans
    (power_form hA (by exact_mod_cast (R.alloy.B.a.S.denominator m).pos)
      (by exact_mod_cast (R.alloy.B.a.S.period q).pos) hs h1 h2)

end request
end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.own_run
#print axioms YangMills.Locality.Source.priced_cost
