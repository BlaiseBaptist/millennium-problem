import MassGap.FluxSectors

/-! # Referee: the finite-box condition

**The mass gap is not proved or refuted here.**

* `not_blockContracts_of_influence`: a lower bound for the influences refutes `BlockContracts`.
* `not_boxCondition_of_faceOrder`: if, for one choice of the links around a cube, each cell just outside a face
  influences each cell just inside it by at least `1/2` (`FaceOrder`), then `BoxCondition C (whole C)` is false, for every
  `R` and `δ`. `FaceOrder` is a **hypothesis**. `RefereeBox.md` gives the reasons to expect it for `SU(2)`.
* `boxCondition_of_tiny`: `BoxCondition C (whole C)` holds if the couplings are tiny for the size of a cell.
* `GapCondition`: a weaker clause in mean square, implied by `BoxCondition` (`gapCondition_of_boxCondition`), that gives
  the same conclusion (`localDecay_of_gapCondition`). It is a statement about the whole torus, not one box. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset Function
open YangMills.Transfer
open scoped ComplexConjugate InnerProductSpace Topology

/-! ## Lower bounds for the influences -/

section Lower
variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [MeasurableSpace X]

/-- A change of the cell `y` moves the heat bath in `D` of some function of the cell `z`, with values in a set of
diameter `1`, by at least `c`. -/
def Influence (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (D : Finset Q) (y z : Q) (c : ℝ) : Prop :=
  ∃ f ∈ bounded T X, (∀ U V : T → X, (∀ e, cell e = z → U e = V e) → f U = f V) ∧
    (∀ U V, ‖f U - f V‖ ≤ 1) ∧ ∃ U V : T → X, 0 < w U ∧ 0 < w V ∧ (∀ e, cell e ≠ y → U e = V e) ∧
      c ≤ ‖heat μ cell w D f U - heat μ cell w D f V‖

/-- **How to refute the finite-box condition.** `S` is a set of pairs (block, cell). -/
theorem not_blockContracts_of_influence {μ : Measure X} {cell : T → Q} {w : (T → X) → ℝ} {Λ : ι → Finset Q}
    {δ c : ℝ} (hδ : 0 < δ) (z : Q) (S : Finset (ι × Q))
    (hS : ∀ q ∈ S, z ∈ Λ q.1 ∧ q.2 ≠ z ∧ Influence μ cell w (Λ q.1) q.2 z c)
    (big : (#{i | z ∈ Λ i} : ℝ) ≤ c * #S) : ¬ BlockContracts μ cell w Λ δ := by
  classical
  rintro ⟨k, k0, k1, k2⟩
  have low : ∀ q ∈ S, c ≤ k q.1 q.2 z := fun q hq => by
    obtain ⟨hz, hy, f, hf, hloc, hone, U, V, hU, hV, hUV, hc⟩ := hS q hq
    have osc : Osc cell w f fun x => if x = z then 1 else 0 := fun x U V _ _ h => by
      by_cases hx : x = z
      · simpa [hx] using hone U V
      · have : f U = f V := hloc U V fun e he => h e fun h' => hx (h'.symm.trans he)
        simp [hx, this]
    have h := k1 q.1 f hf _ (fun x => by split_ifs <;> norm_num) osc q.2 U V hU hV hUV
    simp only [hy, if_false, ite_self, zero_add, mul_ite, mul_one, mul_zero, sum_ite_eq', hz,
      if_true] at h
    exact hc.trans h
  have h1 : c * #S ≤ ∑ q ∈ S, k q.1 q.2 z := by
    rw [mul_comm, ← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ low
  have h2 : ∑ q ∈ S, k q.1 q.2 z ≤ ∑ i with z ∈ Λ i, ∑ y, k i y z := by
    rw [← sum_product']
    exact sum_le_sum_of_subset_of_nonneg (fun q hq => mem_product.2
      ⟨mem_filter.2 ⟨mem_univ _, (hS q hq).1⟩, mem_univ _⟩) fun q _ _ => k0 _ _ _
  linarith [k2 z]

end Lower

/-! ## Long-range order along a face refutes `BoxCondition` -/

variable {g : GaugeGroup}

/-- **HYPOTHESIS, not proved.** At weak coupling, for every box size, there are links around the cube that make the
layer behind one face ordered: the links of any one cell `y` just outside the face select the state of any
cell `z` just inside it. -/
def FaceOrder (C : WilsonFamily g) : Prop :=
  ∀ R : ℕ, ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ (i y z : Site (C.period p)) (a : Axis),
    y a = i a - (R + 1) → z a = i a - R → (∀ b, b ≠ a → cdist (y b) (i b) ≤ R ∧ cdist (z b) (i b) ≤ R) →
      Influence C.haar (linkCell (C.period p) (C.denominator N)) (wholeSector C N p).density (ball i R) y z (1 / 2)

theorem cdist_shift {P : ℕ+} {R : ℕ} (x : ZMod P.val) (t : Fin (2 * R + 1)) :
    cdist (x + (((t : ℕ) : ZMod P.val) - (R : ZMod P.val))) x ≤ R := by
  refine (cdist_le_of_eq (m := (t : ℕ) - (R : ℤ)) (by push_cast; ring)).trans ?_
  have := t.2; omega

theorem cdist_self (P : ℕ+) (x : ZMod P.val) : cdist x x = 0 := by simp [cdist]

/-- **`BoxCondition` for one sector is false if a face can be ordered.** -/
theorem not_boxCondition_of_faceOrder {C : WilsonFamily g} (h : FaceOrder C) :
    ¬ BoxCondition C (whole C) := by
  classical
  rintro ⟨R, δ, hδ, box⟩
  obtain ⟨p, box, h, hp⟩ := (box.and ((h R).and
    (C.periodStrict.tendsto_atTop.eventually_ge_atTop (2 * R + 4)))).exists
  obtain ⟨N, box, h⟩ := (box.and_eventually h).exists
  have hP : 2 * R + 4 ≤ (C.period p : ℕ) := hp
  haveI : Fact (1 < (C.period p).val) := ⟨by omega⟩
  have box := box ()
  let z : Site (C.period p) := 0
  have cardz : (#{i : Site (C.period p) | z ∈ ball i R} : ℝ) ≤ (2 * R + 1) ^ 4 := by
    have e : ({i | z ∈ ball i R} : Finset (Site (C.period p))) = ball z R := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_ball]
      exact forall_congr' fun a => by rw [cdist_comm]
    rw [e]; exact_mod_cast card_ball z R
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · -- one cell: two faces
    refine not_blockContracts_of_influence (c := 1 / 2) hδ z
      ({(z, Pi.single 0 (-1)), (z, Pi.single 1 (-1))} : Finset (Site (C.period p) × Site (C.period p))) ?_ ?_ box
    · intro q hq
      have key : ∀ a : Axis, z ∈ ball z 0 ∧ (Pi.single a (-1) : Site (C.period p)) ≠ z ∧
          Influence C.haar (linkCell (C.period p) (C.denominator N)) (wholeSector C N p).density (ball z 0)
            (Pi.single a (-1)) z (1 / 2) := fun a => by
        refine ⟨mem_ball.2 fun b => by rw [cdist_self], fun h0 => ?_, h z _ z a ?_ ?_ fun b hb => ?_⟩
        · have := congrFun h0 a
          simp [z] at this
        · simp [z]
        · simp [z]
        · simp [z, Pi.single_eq_of_ne hb, cdist_self]
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      exacts [key 0, key 1]
    · have hne : (Pi.single 0 (-1) : Site (C.period p)) ≠ Pi.single 1 (-1) := fun h0 => by
        have := congrFun h0 0
        simp at this
      rw [card_pair (by simpa using hne)]
      refine cardz.trans (by norm_num)
  · -- one face, all positions of the box along it
    let Y := (Fin 3 → Fin (2 * R + 1)) × (Fin 3 → Fin (2 * R + 1))
    let P := (C.period p).val
    let cen : (Fin 3 → Fin (2 * R + 1)) → Site (C.period p) := fun t =>
      Fin.cons (R : ZMod P) fun b => (0 : ZMod P) + (((t b : ℕ) : ZMod P) - (R : ZMod P))
    let nb : Y → Site (C.period p) := fun q =>
      Fin.cons (-1 : ZMod P) fun b => cen q.1 b.succ + (((q.2 b : ℕ) : ZMod P) - (R : ZMod P))
    have inj1 : ∀ s t : Fin (2 * R + 1), ((s : ℕ) : ZMod P) = ((t : ℕ) : ZMod P) → s = t := fun s t hst => by
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hst
      rw [Nat.mod_eq_of_lt (show (s : ℕ) < P by have := s.2; omega),
        Nat.mod_eq_of_lt (show (t : ℕ) < P by have := t.2; omega)] at this
      exact Fin.ext this
    have inj : Injective fun q : Y => (cen q.1, nb q) := by
      rintro ⟨t, u⟩ ⟨t', u'⟩ hq
      simp only [Prod.mk.injEq] at hq
      have h1 : t = t' := funext fun b => inj1 _ _ (by
        have := congrFun hq.1 b.succ
        simpa [cen] using this)
      subst h1
      refine Prod.ext rfl (funext fun b => inj1 _ _ ?_)
      have := congrFun hq.2 b.succ
      simpa [nb] using this
    refine not_blockContracts_of_influence (c := 1 / 2) hδ z (univ.map ⟨_, inj⟩) ?_ ?_ box
    · intro q hq
      obtain ⟨⟨t, u⟩, -, rfl⟩ := mem_map.1 hq
      have zc : ∀ b : Fin 3, cdist (z b.succ) (cen t b.succ) ≤ R := fun b => by
        rw [cdist_comm]; exact cdist_shift (0 : ZMod P) (t b)
      refine ⟨mem_ball.2 fun b => ?_, fun h0 => ?_, h (cen t) (nb (t, u)) z 0 ?_ ?_ fun b hb => ?_⟩
      · refine Fin.cases ?_ zc b
        rw [cdist_comm]
        exact (cdist_le_of_eq (m := (R : ℤ)) (by simp [cen, z])).trans (by simp)
      · have : (-1 : ZMod P) = 0 := congrFun h0 0
        simp at this
      · show (-1 : ZMod P) = (R : ZMod P) - ((R : ZMod P) + 1)
        ring
      · show (0 : ZMod P) = (R : ZMod P) - (R : ZMod P)
        ring
      · obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 hb
        exact ⟨cdist_shift _ (u c), zc c⟩
    · refine cardz.trans ?_
      rw [card_map, card_univ]
      have : Fintype.card Y = (2 * R + 1) ^ 3 * (2 * R + 1) ^ 3 := by simp [Y]
      rw [this]; push_cast
      have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
      have : (0 : ℝ) ≤ (2 * R + 1) ^ 4 := by positivity
      nlinarith [sq_nonneg ((R : ℝ) - 1)]

/-! ## Tiny coupling: the condition holds -/

section Tiny
variable {T X Q : Type*} [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {cell : T → Q} {w : (T → X) → ℝ} {D D' : Finset Q}

/-- If the inner factor is nearly constant, the heat bath is near the free mean. -/
theorem bath_close (s : Split cell w D D') {κ : ℝ} (h1 : ∀ U, Real.exp (-κ) ≤ s.inner U)
    (h2 : ∀ U, s.inner U ≤ Real.exp κ) {f : (T → X) → ℂ} (hf : f ∈ bounded T X) (U : T → X) {A : ℝ}
    (hA : ∀ V V', ‖f (glue cell D U V) - f (glue cell D U V')‖ ≤ A) :
    0 < s.Z μ U ∧ ‖s.bath μ f U - ∫ V, f (glue cell D U V) ∂(Measure.pi fun _ : T => μ)‖ ≤
      (Real.exp (2 * κ) - 1) * A := by
  classical
  let ν := Measure.pi fun _ : T => μ
  set m : ℂ := ∫ V, f (glue cell D U V) ∂ν with hm
  have intf : Integrable (fun V => f (glue cell D U V)) ν := by
    obtain ⟨hm, C, hC⟩ := hf
    exact Integrable.of_bound (hm.comp (Split.meas_glue U)).aestronglyMeasurable C (Eventually.of_forall fun V => hC _)
  have Z1 : Real.exp (-κ) ≤ s.Z μ U := by
    have := integral_mono (μ := ν) (integrable_const (Real.exp (-κ))) (s.integrable_inner U) fun V => h1 _
    unfold Split.Z; simpa [ν] using this
  have Z2 : s.Z μ U ≤ Real.exp κ := by
    have := integral_mono (μ := ν) (s.integrable_inner U) (integrable_const (Real.exp κ)) fun V => h2 _
    unfold Split.Z; simpa [ν] using this
  have Z0 : 0 < s.Z μ U := (Real.exp_pos _).trans_le Z1
  have near : ∀ V, ‖f (glue cell D U V) - m‖ ≤ A := fun V => by
    have e : f (glue cell D U V) - m = ∫ V', (f (glue cell D U V) - f (glue cell D U V')) ∂ν := by
      rw [integral_sub (integrable_const _) intf]; simp [hm]
    rw [e]
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun V' => hA V V')).trans (by simp)
  have E1 : Real.exp κ = Real.exp (2 * κ) * Real.exp (-κ) := by rw [← Real.exp_add]; ring_nf
  have E2 : 1 ≤ Real.exp (2 * κ) := by
    have := (h1 U).trans (h2 U)
    exact Real.one_le_exp (by linarith [Real.exp_le_exp.1 this])
  have dens : ∀ V, |s.inner (glue cell D U V) - s.Z μ U| ≤ (Real.exp (2 * κ) - 1) * s.Z μ U := fun V => by
    have a := h1 (glue cell D U V)
    have b := h2 (glue cell D U V)
    have c := mul_le_mul_of_nonneg_left Z1 (zero_le_one.trans E2)
    have d := mul_le_mul_of_nonneg_left (h1 (glue cell D U V)) (zero_le_one.trans E2)
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  refine ⟨Z0, ?_⟩
  have e : s.num μ f U - m * (s.Z μ U : ℂ) =
      ∫ V, (f (glue cell D U V) - m) * ((s.inner (glue cell D U V) - s.Z μ U : ℝ) : ℂ) ∂ν := by
    have i1 := s.integrable_num (μ := μ) hf U
    have i2 := (s.integrable_inner (μ := μ) U).ofReal (𝕜 := ℂ)
    have e1 : ∀ V, (f (glue cell D U V) - m) * ((s.inner (glue cell D U V) - s.Z μ U : ℝ) : ℂ) =
        (f (glue cell D U V) * (s.inner (glue cell D U V) : ℂ) - m * (s.inner (glue cell D U V) : ℂ)) -
          (f (glue cell D U V) * (s.Z μ U : ℂ) - m * (s.Z μ U : ℂ)) := fun V => by push_cast; ring
    simp_rw [e1]
    have a1 : ∫ V, (s.inner (glue cell D U V) : ℂ) ∂ν = (s.Z μ U : ℂ) := integral_complex_ofReal
    have a2 : ∫ V, (f (glue cell D U V) * (s.inner (glue cell D U V) : ℂ) - m * (s.inner (glue cell D U V) : ℂ)) ∂ν =
        s.num μ f U - m * (s.Z μ U : ℂ) := by
      rw [← a1, ← integral_const_mul]; exact integral_sub i1 (i2.const_mul m)
    have a3 : ∫ V, (f (glue cell D U V) * (s.Z μ U : ℂ) - m * (s.Z μ U : ℂ)) ∂ν = 0 := by
      refine (integral_sub (intf.mul_const _) (integrable_const _)).trans ?_
      rw [integral_mul_const, ← hm]; simp
    refine Eq.symm ((integral_sub (i1.sub (i2.const_mul m)) ((intf.mul_const _).sub (integrable_const _))).trans ?_)
    refine (congrArg₂ (· - ·) a2 a3).trans (sub_zero _)
  have b : s.bath μ f U - m = (s.num μ f U - m * (s.Z μ U : ℂ)) / (s.Z μ U : ℂ) := by
    unfold Split.bath
    rw [if_neg Z0.ne', sub_div, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 Z0.ne')]
  rw [b, norm_div, Complex.norm_real, Real.norm_of_nonneg Z0.le, div_le_iff₀ Z0, e]
  refine (norm_integral_le_of_norm_le_const (C := A * ((Real.exp (2 * κ) - 1) * s.Z μ U))
    (Eventually.of_forall fun V => ?_)).trans (le_of_eq (by simp; ring))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (near V) (dens V) (abs_nonneg _) ((norm_nonneg _).trans (near V))

/-- Blocks of one cell, weak interaction. -/
theorem blockContracts_of_close {Λ Λ' : Q → Finset Q} (hΛ : ∀ i, Λ i = {i}) (hw : ∀ U, 0 < w U)
    (s : ∀ i, Split cell w (Λ i) (Λ' i)) {κ M : ℝ} (hκ : 0 ≤ κ)
    (h1 : ∀ i U, Real.exp (-κ) ≤ (s i).inner U) (h2 : ∀ i U, (s i).inner U ≤ Real.exp κ)
    (hM : ∀ i, (#(Λ' i) : ℝ) ≤ M) (small : M * (2 * (Real.exp (2 * κ) - 1)) ≤ 1 / 2) :
    BlockContracts μ cell w Λ (1 / 2) := by
  classical
  have E : 0 ≤ Real.exp (2 * κ) - 1 := by linarith [Real.one_le_exp (show 0 ≤ 2 * κ by linarith)]
  refine ⟨fun i y _ => if y ∈ Λ' i then 2 * (Real.exp (2 * κ) - 1) else 0, fun i y z => by
    dsimp only; split_ifs <;> linarith, fun i f hf a ha osc y U V _ _ hUV => ?_, fun z => ?_⟩
  · have oz : ∀ W V V', ‖f (glue cell (Λ i) W V) - f (glue cell (Λ i) W V')‖ ≤ a i := fun W V V' =>
      osc i _ _ (hw _) (hw _) fun e he => by simp [glue, hΛ, he]
    obtain ⟨ZU, bU⟩ := bath_close (μ := μ) (s i) (h1 i) (h2 i) hf U (oz U)
    obtain ⟨ZV, bV⟩ := bath_close (μ := μ) (s i) (h1 i) (h2 i) hf V (oz V)
    rw [(s i).heat_eq f (hw U), (s i).heat_eq f (hw V)]
    by_cases hy : y ∈ Λ i
    · have e : ∀ W, glue cell (Λ i) U W = glue cell (Λ i) V W := fun W => by
        funext e
        by_cases he : cell e ∈ Λ i
        · simp [glue, he]
        · simp only [glue, if_neg he]; exact hUV e fun h => he (h ▸ hy)
      have : (s i).bath μ f U = (s i).bath μ f V := by
        unfold Split.bath
        rw [if_neg ZU.ne', if_neg ZV.ne']
        unfold Split.num Split.Z
        simp_rw [e]
      rw [this, sub_self, norm_zero]
      refine add_nonneg (by simp [hy]) (sum_nonneg fun z _ => mul_nonneg ?_ (ha z))
      dsimp only; split_ifs <;> linarith
    · have oy : ∀ W, ‖f (glue cell (Λ i) U W) - f (glue cell (Λ i) V W)‖ ≤ a y := fun W =>
        osc y _ _ (hw _) (hw _) fun e he => by
          by_cases h : cell e ∈ Λ i <;> simp [glue, h, hUV e he]
      dsimp only
      have es : ∀ K : ℝ, ∑ z ∈ Λ i, K * a z = K * a i := fun K => by rw [hΛ i, sum_singleton]
      rw [if_neg hy, es]
      by_cases hy' : y ∈ Λ' i
      · rw [if_pos hy']
        have int : ∀ W, Integrable (fun V => f (glue cell (Λ i) W V)) (Measure.pi fun _ : T => μ) := fun W => by
          obtain ⟨hm, C, hC⟩ := hf
          exact Integrable.of_bound (hm.comp (Split.meas_glue W)).aestronglyMeasurable C
            (Eventually.of_forall fun V => hC _)
        have mid : ‖(∫ W, f (glue cell (Λ i) U W) ∂(Measure.pi fun _ : T => μ)) -
            ∫ W, f (glue cell (Λ i) V W) ∂(Measure.pi fun _ : T => μ)‖ ≤ a y := by
          rw [← integral_sub (int U) (int V)]
          exact (norm_integral_le_of_norm_le_const (Eventually.of_forall oy)).trans (by simp)
        have t : ∀ a b c d : ℂ, ‖a - b‖ ≤ ‖a - c‖ + ‖c - d‖ + ‖b - d‖ := fun a b c d => by
          calc ‖a - b‖ = ‖(a - c) + (c - d) - (b - d)‖ := by congr 1; ring
            _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        refine (t _ _ _ _).trans ((add_le_add (add_le_add bU mid) bV).trans (le_of_eq (by ring)))
      · rw [if_neg hy', zero_mul, add_zero]
        have ei : ∀ W, (s i).inner (glue cell (Λ i) U W) = (s i).inner (glue cell (Λ i) V W) := fun W =>
          (s i).inner_local _ _ fun e he => by
            by_cases h : cell e ∈ Λ i
            · simp [glue, h]
            · simp only [glue, if_neg h]; exact hUV e fun h' => hy' (h' ▸ he)
        have eZ : (s i).Z μ U = (s i).Z μ V := by unfold Split.Z; simp_rw [ei]
        unfold Split.bath
        rw [if_neg ZU.ne', if_neg ZV.ne', eZ, ← sub_div, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ZV.le, div_le_iff₀ ZV]
        unfold Split.num
        rw [← integral_sub ((s i).integrable_num hf U) ((s i).integrable_num hf V)]
        unfold Split.Z
        rw [← integral_const_mul]
        refine norm_integral_le_of_norm_le (((s i).integrable_inner V).const_mul _)
          (Eventually.of_forall fun W => ?_)
        rw [ei, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ((s i).inner_nonneg _)]
        exact mul_le_mul_of_nonneg_right (oy W) ((s i).inner_nonneg _)
  · have e : ({i | z ∈ Λ i} : Finset Q) = {z} := by ext i; simp [hΛ, eq_comm]
    rw [e, sum_singleton, card_singleton, ← sum_filter, sum_const, nsmul_eq_mul]
    have : (#{y | y ∈ Λ' z} : ℝ) ≤ M := by simpa using hM z
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ 2 * (Real.exp (2 * κ) - 1) by linarith)
    push_cast; linarith

end Tiny

section TinyWilson
variable {P D : ℕ+}

theorem ball_zero (c : Site P) : ball c 0 = {c} := by
  ext z
  rw [mem_ball, mem_singleton]
  constructor
  · intro h; funext a
    have := h a
    unfold cdist at this
    exact sub_eq_zero.1 ((ZMod.valMinAbs_eq_zero _).1 (Int.natAbs_eq_zero.1 (Nat.le_zero.1 this)))
  · rintro rfl a; rw [cdist_self]

/-- A cell has at most `D⁴` sites. -/
theorem card_cell (z : Site P) : #{x : Site (P * D) | cellOf P D x = z} ≤ (D : ℕ) ^ 4 := by
  have h : #{x : Site (P * D) | cellOf P D x = z} ≤ (Fintype.piFinset fun _ : Axis => range (D : ℕ)).card := by
    refine card_le_card_of_injOn (fun x a => (x a).val % (D : ℕ)) (fun x _ => ?_) ?_
    · exact Fintype.mem_piFinset.2 fun a => mem_range.2 (Nat.mod_lt _ D.pos)
    · intro x hx y hy hxy
      have hx : cellOf P D x = z := by simpa using hx
      have hy : cellOf P D y = z := by simpa using hy
      funext a
      have h1 := congrFun (hx.trans hy.symm) a
      have h2 := congrFun hxy a
      have lt : ∀ x : Site (P * D), (x a).val / (D : ℕ) < P.val := fun x =>
        Nat.div_lt_of_lt_mul ((ZMod.val_lt (x a)).trans_eq ((PNat.mul_coe P D).trans (mul_comm _ _)))
      have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
      rw [Nat.mod_eq_of_lt (lt x), Nat.mod_eq_of_lt (lt y)] at h3
      refine ZMod.val_injective _ ?_
      rw [← Nat.div_add_mod (x a).val D, ← Nat.div_add_mod (y a).val D, h3]
      exact congrArg _ h2
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]; simp

/-- A bound for the number of plaquettes that meet a cell. -/
def plaqs (D : ℕ+) : ℕ := 5 * ((D : ℕ) ^ 4 * Fintype.card Directions)

theorem card_touching (z : Site P) :
    #{p : Site (P * D) × Directions | ∃ x ∈ corners p, cellOf P D x = z} ≤ plaqs D := by
  classical
  let sh : Option Axis → Site (P * D) := fun o => o.elim 0 fun a => Pi.single a 1
  have sub : ({p : Site (P * D) × Directions | ∃ x ∈ corners p, cellOf P D x = z} : Finset _) ⊆
      univ.biUnion fun o => (({x : Site (P * D) | cellOf P D x = z} : Finset _) ×ˢ
        (univ : Finset Directions)).image fun q => (q.1 - sh o, q.2) := fun p hp => by
    obtain ⟨x, hx, hz⟩ := (mem_filter.1 hp).2
    simp only [corners, mem_insert, mem_singleton] at hx
    have key : ∃ o, x = p.1 + sh o := by
      rcases hx with rfl | rfl | rfl
      · exact ⟨none, by simp [sh]⟩
      · exact ⟨some _, rfl⟩
      · exact ⟨some _, rfl⟩
    obtain ⟨o, ho⟩ := key
    refine mem_biUnion.2 ⟨o, mem_univ _, mem_image.2 ⟨(x, p.2), by simp [hz], ?_⟩⟩
    rw [ho, add_sub_cancel_right]
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum fun o _ => card_image_le).trans ?_))
  rw [sum_const, card_univ, card_product, card_univ]
  have : Fintype.card (Option Axis) = 5 := by simp
  rw [this, smul_eq_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_cell z))

theorem plaqTerm_bounds {l : ℕ+} (p : Site l × Directions) (U : Configuration g l) :
    |plaqTerm p U| ≤ 2 := by
  have h := abs_le.1 (abs_re_trace_div_le_one (plaquette U p.1 p.2.val.1 p.2.val.2))
  unfold plaqTerm
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- **The condition at strong coupling**, for boxes of one cell, uniformly in the period. -/
theorem blockContracts_wilson {β : ℝ} (hβ : |β| * (3200 * (plaqs D : ℝ)) ≤ 1) (ν : Measure g.image)
    [IsProbabilityMeasure ν] : BlockContracts ν (linkCell P D) (boltzmann (g := g) (l := P * D) β)
      (fun i : Site P => ball i 0) (1 / 2) := by
  classical
  set κ : ℝ := |β| * (2 * plaqs D) with hκ
  have k0 : 0 ≤ κ := by positivity
  have en : ∀ (i : Site P) (U : Configuration g (P * D)),
      |-β * ∑ p, ({p | ∃ x ∈ corners p, cellOf P D x ∈ ball i 0} : Set (Site (P * D) × Directions)).indicator
        (fun p => plaqTerm p U) p| ≤ κ := fun i U => by
    rw [abs_mul, abs_neg, hκ]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    have t : ∀ p, |({p | ∃ x ∈ corners p, cellOf P D x ∈ ball i 0} : Set (Site (P * D) × Directions)).indicator
        (fun p => plaqTerm p U) p| ≤ if ∃ x ∈ corners p, cellOf P D x = i then 2 else 0 := fun p => by
      by_cases hp : ∃ x ∈ corners p, cellOf P D x = i
      · rw [if_pos hp, Set.indicator_of_mem (by simpa [ball_zero] using hp)]; exact plaqTerm_bounds p U
      · rw [if_neg hp, Set.indicator_of_notMem (by simpa [ball_zero] using hp), abs_zero]
    refine (sum_le_sum fun p _ => t p).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_touching i) (by norm_num)
  refine blockContracts_of_close (Λ' := fun i => thick (ball i 0)) (κ := κ) (M := 81) ball_zero (fun U => Real.exp_pos _)
    (fun i => splitWilson P D β (ball i 0)) k0 (fun i U => Real.exp_le_exp.2 (abs_le.1 (en i U)).1)
    (fun i U => Real.exp_le_exp.2 (abs_le.1 (en i U)).2) (fun i => ?_) ?_
  · have := (card_le_card (thick_ball i 0)).trans (card_ball i (0 + 1))
    exact_mod_cast this
  · have h2 : 2 * κ ≤ 1 / 800 := by rw [hκ]; linarith
    have h3 := Real.abs_exp_sub_one_le (x := 2 * κ) (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [abs_of_nonneg (show 0 ≤ 2 * κ by linarith)] at h3
    linarith [(abs_le.1 h3).2]

/-- **Sanity: `BoxCondition` is not too strong to hold.** It holds for one sector if the coupling is tiny for the
number of sites of a cell. This is not the continuum regime. -/
theorem boxCondition_of_tiny (C : WilsonFamily g)
    (h : ∀ᶠ N : ℕ in atTop, ∀ p, |C.beta N p| * (3200 * (plaqs (C.denominator N) : ℝ)) ≤ 1) :
    BoxCondition C (whole C) := by
  haveI := C.probability
  refine ⟨0, 1 / 2, by norm_num, Eventually.of_forall fun p => (h.mono fun N hN => ?_).frequently⟩
  intro j
  have e : ((whole C N p).sector j).density = boltzmann (C.beta N p) := by
    funext U; exact one_mul _
  rw [e]
  exact blockContracts_wilson (hN p) C.haar

end TinyWilson

/-! ## A repair: relaxation in mean square -/

section Repair
variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q}

/-- The mean of the block heat baths brings every bounded observable to its mean, in mean square, at rate `δ` per
sweep. The constant may depend on everything. -/
def Relaxes (w : Weight T μ) {Λ Λ' : ι → Finset Q} (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (δ : ℝ) : Prop :=
  ∀ f : Obs w, ∃ K : ℝ, ∀ m : ℕ, ‖(avg (fun i => (s i).map w) ^ m) (f - ⟪Obs.one w, f⟫_ℂ • Obs.one w)‖ ≤
    K * Real.exp (-(δ / Fintype.card ι)) ^ m

theorem torus_mixing_of_relaxes {P : ℕ+} {cell : T → Site P} {w : Weight T μ} {R : ℕ}
    (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R))) {δ : ℝ} (hδ : 0 < δ)
    (h : Relaxes w s δ) {A B : Obs w} {r t : ℕ} (ht : 2 * t ≤ (P : ℕ))
    (hA : A ∈ reads cell w (ball 0 r)) (hB : B ∈ reads cell w (ball (timeCell P t) r)) :
    ‖(w.mean fun U => conj (A U) * B U) - conj (w.mean A) * w.mean B‖ ≤
      2 * ‖A‖ * ‖B‖ * ((Real.exp δ + (2 * r + 1) ^ 4 * Real.exp (2 * r)) *
        Real.exp (-(boxRate R δ * t))) := by
  have h1 : ∀ z ∈ ball (0 : Site P) r, 1 ≤ ψnear r z := fun z hz => Real.one_le_exp (by
    have h' : (cdist (z timeAxis) 0 : ℝ) ≤ r := by exact_mod_cast mem_ball.1 hz timeAxis
    linarith)
  have hψ : ∀ z : Site P, 0 ≤ ψnear r z := fun z => (Real.exp_pos _).le
  have hn : (0 : ℝ) < Fintype.card (Site P) := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card (Site P) : ℝ) with hndef
  set m := sweeps R t with hm
  have key := abstract_mixing (local_bath cell w _ _ (fun i => subset_thick _) s) (Obs.norm_one w)
    (bath_one s fun i => subset_thick _) (Real.exp_pos _) h hψ (growth_pos R).le
    (step_of_slow hψ (ψnear_slow r)) hA hB h1 (Fintype.card (Site P) * m)
  rw [Obs.inner_one, Obs.one_inner, Obs.inner_eq] at key
  obtain ⟨b1, b2⟩ := sweeps_bounds R t hδ
  have e1 : Real.exp (-(δ / n)) ^ (Fintype.card (Site P) * m) = Real.exp (-(δ * m)) := by
    rw [← Real.exp_nat_mul]; congr 1; rw [Nat.cast_mul, ← hndef]; field_simp
  have e2 : (1 + growth R / n) ^ (Fintype.card (Site P) * m) ≤ Real.exp (growth R * m) := by
    calc _ ≤ Real.exp (growth R / n) ^ (Fintype.card (Site P) * m) := by
          refine pow_le_pow_left₀ (by have := growth_pos R; positivity) ?_ _
          linarith [Real.add_one_le_exp (growth R / n)]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; rw [Nat.cast_mul, ← hndef]; field_simp
  have e3 : (∑ z ∈ ball (timeCell P t) r, ψnear r z) * (1 + growth R / n) ^ (Fintype.card (Site P) * m) ≤
      (2 * r + 1) ^ 4 * Real.exp (2 * r) * Real.exp (-(boxRate R δ * t)) := by
    calc _ ≤ (2 * r + 1) ^ 4 * Real.exp (2 * r) * Real.exp (-t) * Real.exp (growth R * m) :=
          mul_le_mul (ψnear_sum r t ht) e2 (by have := growth_pos R; positivity) (by positivity)
      _ = (2 * r + 1) ^ 4 * Real.exp (2 * r) * (Real.exp (-t) * Real.exp (growth R * m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by positivity)
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [e1, add_mul]
  exact add_le_add b1 e3

end Repair

/-- Relaxation in one sector, for blocks of `2R + 1` cells. -/
def Sector.Relaxing {C : WilsonFamily g} {N p : ℕ} (S : Sector C N p) (R : ℕ) (δ : ℝ) : Prop :=
  haveI := C.probability
  ∀ h : 2 * R + 4 ≤ (C.period p : ℕ), Relaxes S.weight (fun i => S.splits i h) δ

/-- **OPEN. The repaired clause.** As `BoxCondition`, but only the relaxation of the block heat baths on the torus in
mean square is asked. Exceptional boundary conditions count by their probability. **Not a finite-box statement.** -/
def GapCondition (C : WilsonFamily g) (S : ∀ N p, Sectors C N p) : Prop :=
  ∃ (R : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    ∀ j, ((S N p).sector j).Relaxing R δ

/-- The repaired clause is weaker. -/
theorem gapCondition_of_boxCondition {C : WilsonFamily g} {S : ∀ N p, Sectors C N p}
    (h : BoxCondition C S) : GapCondition C S := by
  haveI := C.probability
  obtain ⟨R, δ, hδ, h⟩ := h
  refine ⟨R, δ, hδ, h.mono fun p hp => hp.mono fun N hN j hR => ?_⟩
  exact relax (w := ((S N p).sector j).weight) (fun i => subset_thick _) (fun i => ((S N p).sector j).splits i hR)
    (hN j) ((S N p).sector j).joined

section RepairSector
variable {C : WilsonFamily g} {N p : ℕ}

/-- `connected_le` from relaxation. The proof is that of `connected_le`; only the call of the mixing theorem differs. -/
theorem connected_le_of_relaxes (S : Sector C N p) {R : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hR : 2 * R + 4 ≤ (C.period p : ℕ)) (h : S.Relaxing R δ)
    {W : Configuration g (side C N p) → ℂ} (hW : W ∈ bounded _ g.image) {r s : ℕ}
    (hs : 2 * r + 1 < s) (hp : 2 * s ≤ (C.period p : ℕ))
    (hA : ReadsCells (C.period p) (C.denominator N) (ball 0 r) (early C N p W))
    (hB : ReadsCells (C.period p) (C.denominator N) (ball (timeCell _ s) r) (late C N p s W)) :
    ‖S.connected s W‖ ≤
      (meanSq C.haar S.density (S.average (ball 0 r) (early C N p W)) +
        meanSq C.haar S.density (S.average (ball (timeCell _ s) r) (late C N p s W))) *
      ((Real.exp δ + (2 * (r + 1 : ℕ) + 1) ^ 4 * Real.exp (2 * (r + 1 : ℕ))) *
        Real.exp (-(boxRate R δ * s))) := by
  haveI := C.probability
  let w := S.weight
  let A : Obs w := ⟨early C N p W, early_mem hW⟩
  let B : Obs w := ⟨late C N p s W, late_mem hW s⟩
  have hr : 2 * r + 4 ≤ (C.period p : ℕ) := by omega
  let Λ : Bool → Finset (Site (C.period p)) := fun b => ball (if b then timeCell _ s else 0) r
  have loc := local_bath (linkCell (C.period p) (C.denominator N)) w Λ (fun b => thick (Λ b))
    (fun b => subset_thick _) fun b => S.splits _ hr
  let κ : Bool → Obs w →ₗ[ℂ] Obs w := fun b => (S.splits (if b then timeCell _ s else 0) hr).map w
  have mono : ∀ {Y Y' : Finset (Site (C.period p))} {F : Obs w}, Y ⊆ Y' →
      F ∈ reads (linkCell (C.period p) (C.denominator N)) w Y →
      F ∈ reads (linkCell (C.period p) (C.denominator N)) w Y' :=
    fun hY hF U V hUV => hF U V fun e he => hUV e (hY he)
  have dis := ball_disjoint hs hp
  have rA : A ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball 0 r) := hA
  have rB : B ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball (timeCell _ s) r) := hB
  have rA' : κ false A ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball 0 (r + 1)) :=
    mono (union_subset (ball_mono (Nat.le_succ r)) (thick_ball _ _)) (loc.grow false _ _ rA)
  have rB' : κ true B ∈ reads (linkCell (C.period p) (C.denominator N)) w
      (ball (timeCell _ s) (r + 1)) :=
    mono (union_subset (ball_mono (Nat.le_succ r)) (thick_ball _ _)) (loc.grow true _ _ rB)
  have f1 : κ false B = B := loc.fix false _ _ rB
    (disjoint_of_subset_left (ball_mono (Nat.le_succ r)) dis).symm
  have f2 : κ true (κ false A) = κ false A := loc.fix true _ _ rA' dis
  have pair : ⟪A, B⟫_ℂ = ⟪κ false A, κ true B⟫_ℂ := by
    calc ⟪A, B⟫_ℂ = ⟪A, κ false B⟫_ℂ := by rw [f1]
      _ = ⟪κ false A, B⟫_ℂ := (loc.sym false A B).symm
      _ = ⟪κ true (κ false A), B⟫_ℂ := by rw [f2]
      _ = _ := loc.sym true _ _
  have one : ∀ b, κ b (Obs.one w) = Obs.one w := fun b =>
    loc.fix b ∅ _ (fun _ _ _ => rfl) (disjoint_empty_left _)
  have mean : ∀ b (F : Obs w), w.mean (κ b F) = w.mean F := fun b F => by
    rw [← Obs.one_inner, ← Obs.one_inner]
    calc ⟪Obs.one w, κ b F⟫_ℂ = ⟪κ b (Obs.one w), F⟫_ℂ := (loc.sym b _ _).symm
      _ = _ := by rw [one]
  have key := torus_mixing_of_relaxes (w := w) (fun i => S.splits i hR) hδ (h hR) hp rA' rB'
  have e : S.connected s W = (w.mean fun U => conj (κ false A U) * κ true B U) -
      conj (w.mean (κ false A)) * w.mean (κ true B) := by
    rw [mean, mean, ← Obs.inner_eq, ← pair]; rfl
  rw [e]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show meanSq C.haar S.density (S.average (ball 0 r) (early C N p W)) = ‖κ false A‖ ^ 2 from
      (norm_sq_average S _ A).symm,
    show meanSq C.haar S.density (S.average (ball (timeCell _ s) r) (late C N p s W)) =
      ‖κ true B‖ ^ 2 from (norm_sq_average S _ B).symm]
  nlinarith [sq_nonneg (‖κ false A‖ - ‖κ true B‖)]

end RepairSector

/-- **The repaired criterion gives `LocalDecay`.** The proof is that of `localDecay_of_clauses`. -/
theorem localDecay_of_gapCondition {C : WilsonFamily g} (real : Upstream.Realizes C)
    {S : ∀ N p, Sectors C N p} (box : GapCondition C S) (smooth : SmoothInBoxes C S)
    (blind : SectorsInvisible C S) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨R, δ, hδ, box⟩ := box
  have hm := boxRate_pos R hδ
  set m := boxRate R δ with hmdef
  refine ⟨m, hm, fun star' tok n v f hf => ?_⟩
  have reg := real.construction.1
  obtain ⟨r₁, hr₁⟩ := word_reads reg v f
  obtain ⟨r, hr, B, hB⟩ := smooth n v f hf (r₁ + 2)
  choose b hb using fun s => exists_uniform_smear_bound real (pairTokens star' v) (pairTest f hf s)
  obtain ⟨b', hb'⟩ := exists_uniform_smear_bound real v f
  set G : ℝ := Real.exp δ + (2 * (r + 1 : ℕ) + 1) ^ 4 * Real.exp (2 * (r + 1 : ℕ)) with hG
  have hG0 : 0 ≤ G := by positivity
  set K₁ : ℝ := 2 * |B| * G with hK₁
  set K₂ : ℝ := ∑ s ∈ range (2 * r + 2), (|b s| + b' ^ 2) * Real.exp (m * s) with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := sum_nonneg fun s _ => by positivity
  refine ⟨K₁ + K₂, fun s _ η hη => ?_⟩
  by_cases hsr : s < 2 * r + 2
  · -- short times: the moments are bounded
    filter_upwards [hb s, hb'] with p h1 h2
    refine Eventually.frequently ?_
    filter_upwards [h1, h2] with N h1 h2
    have h3 : (|b s| + b' ^ 2) * Real.exp (m * s) ≤ K₂ :=
      single_le_sum (f := fun s : ℕ => (|b s| + b' ^ 2) * Real.exp (m * s))
        (fun s _ => by positivity) (mem_range.2 hsr)
    have h4 : |b s| + b' ^ 2 ≤ K₂ * Real.exp (-(m * s)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; exact h3
    have h5 : 0 ≤ K₁ * Real.exp (-(m * s)) := by positivity
    calc _ ≤ ‖C.smear N p (pairTokens star' v) (pairTest f hf s)‖ +
          ‖star (C.smear N p v f) * C.smear N p v f‖ := norm_sub_le _ _
      _ ≤ |b s| + b' ^ 2 := by
          refine add_le_add (h1.trans (le_abs_self _)) ?_
          rw [norm_mul, norm_star, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ _ := by rw [add_mul]; linarith
  · -- long times: the box condition
    have hper : ∀ᶠ p : ℕ in atTop, 2 * s + (2 * R + 4) ≤ (C.period p : ℕ) :=
      C.periodStrict.tendsto_atTop.eventually_ge_atTop _
    filter_upwards [box, hB s, blind star' tok n v f hf s η hη, hper] with p hbox hsm hbl hp
    refine (hbox.and_eventually (hsm.and (hbl.and hr₁))).mono ?_
    rintro N ⟨hbox, ⟨s1, s2⟩, hbl, hrd⟩
    have hW : word C N p v f ∈ bounded _ g.image :=
      mem_bounded_of_continuous (continuous_word reg v f)
    have rdA : ReadsCells (C.period p) (C.denominator N) (ball 0 r)
        (early C N p (word C N p v f)) := fun U V hUV =>
      reads_mirror (hrd p) U V fun e he => hUV e (ball_mono hr he)
    have rdB : ReadsCells (C.period p) (C.denominator N) (ball (timeCell _ s) r)
        (late C N p s (word C N p v f)) := fun U V hUV =>
      reads_translate (hrd p) s U V fun e he => hUV e (ball_mono (by omega) he)
    have hsum : ‖∑ j, (((S N p).sector j).share : ℂ) *
        ((S N p).sector j).connected s (word C N p v f)‖ ≤ K₁ * Real.exp (-(m * s)) := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ j, ‖(((S N p).sector j).share : ℂ) *
          ((S N p).sector j).connected s (word C N p v f)‖ ≤
          (((S N p).sector j).share * meanSq C.haar ((S N p).sector j).density
            (((S N p).sector j).average (ball 0 r) (early C N p (word C N p v f))) +
          ((S N p).sector j).share * meanSq C.haar ((S N p).sector j).density
            (((S N p).sector j).average (ball (timeCell _ s) r)
              (late C N p s (word C N p v f)))) * (G * Real.exp (-(m * s))) := fun j => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Sector.share_nonneg _), ← mul_add,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (connected_le_of_relaxes _ hδ (by omega) (hbox j) hW (by omega) (by omega) rdA rdB) (Sector.share_nonneg _)
      refine (sum_le_sum fun j _ => h1 j).trans ?_
      rw [← sum_mul, sum_add_distrib]
      calc _ ≤ (|B| + |B|) * (G * Real.exp (-(m * s))) :=
            mul_le_mul_of_nonneg_right (add_le_add (s1.trans (le_abs_self _))
              (s2.trans (le_abs_self _))) (by positivity)
        _ = _ := by rw [hK₁]; ring
    have h6 : 0 ≤ K₂ * Real.exp (-(m * s)) := by positivity
    have h7 := norm_le_norm_add_norm_sub' (C.smear N p (pairTokens star' v) (pairTest f hf s) -
      star (C.smear N p v f) * C.smear N p v f) (∑ j, (((S N p).sector j).share : ℂ) *
        ((S N p).sector j).connected s (word C N p v f))
    rw [add_mul]
    linarith

/-- **For one sector.** -/
theorem localDecay_of_gap {C : WilsonFamily g} (real : Upstream.Realizes C)
    (gap : GapCondition C (whole C)) (smooth : SmoothInBoxes C (whole C)) :
    ∃ m : ℝ, 0 < m ∧ C.LocalDecay m :=
  localDecay_of_gapCondition real gap smooth (sectorsInvisible_whole real.construction.1)

end YangMills.LocalBox

#print axioms YangMills.LocalBox.not_blockContracts_of_influence
#print axioms YangMills.LocalBox.not_boxCondition_of_faceOrder
#print axioms YangMills.LocalBox.blockContracts_wilson
#print axioms YangMills.LocalBox.boxCondition_of_tiny
#print axioms YangMills.LocalBox.gapCondition_of_boxCondition
#print axioms YangMills.LocalBox.localDecay_of_gapCondition
#print axioms YangMills.LocalBox.localDecay_of_gap
