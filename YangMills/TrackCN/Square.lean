import YangMills.TrackCN.Osc
import YangMills.TrackTD.Main

/-!
# Track CN, part 2: an even number of convolution factors gives nonnegative coefficients

* `nn_convPow_odd`: for a continuous class function `g`, `convPow g j` with `j` odd (`j + 1` factors) is `Nn`.
* `orbit_nn`: every weight of Track TD's tuned orbit (real powers) is `Nn`, from the Wilson weight on.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B Filter Topology
open Polynomial (Chebyshev.U Chebyshev.T)
open scoped NNReal

noncomputable section

namespace YangMills.TrackCN

open YangMills.TrackF YangMills.TrackBE YangMills.TrackTD

theorem int_chi_mul {m n : ℕ} (h : m ≠ n) : ∫ u, chi m u * chi n u ∂hS = 0 := by
  wlog hmn : m < n generalizing m n
  · simp only [mul_comm (chi m _)]; exact this h.symm (by omega)
  have e : ∀ u, chi m u * chi n u = ∑ k ∈ Finset.range (m + 1), chi (n - m + 2 * k) u := by
    intro u
    simp only [chi]
    rw [← Polynomial.eval_mul, U_mul, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast [Nat.cast_sub hmn.le]; rfl
  simp only [e]
  rw [integral_finsetSum _ fun k _ => integrable_of_cont _ (cont_chi _)]
  exact Finset.sum_eq_zero fun k _ => integral_chi (by omega)

theorem conv_chi (m n : ℕ) (z : S2) :
    conv hS (chi m) (chi n) z = (∫ u, chi m u * chi n u ∂hS) / (n + 1) * chi n z := by
  show ∫ x, chi m x * chi n (x⁻¹ * z) ∂hS = _
  rw [← integral_inv_eq_self (fun x => chi m x * chi n (x⁻¹ * z)) hS]
  have h1 : ∀ x : S2, chi m x⁻¹ * chi n (x⁻¹⁻¹ * z) = chi m x * chi n (z * x) := fun x => by
    rw [chi_inv, inv_inv]; simp only [chi, ht_mul_comm x z]
  simp only [h1]
  rw [int_chi_shift (cont_chi m) (chi_conj m)]
  ring

/-- A finite real combination of characters. -/
def comb (s : Finset ℕ) (a : ℕ → ℝ) (x : S2) : ℝ := ∑ i ∈ s, a i * chi i x

theorem cont_comb (s : Finset ℕ) (a : ℕ → ℝ) : Continuous (comb s a) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (cont_chi i)

/-- The norm of a character, over its dimension. -/
def nu (i : ℕ) : ℝ := (∫ u, chi i u * chi i u ∂hS) / (i + 1)

theorem nu_nonneg (i : ℕ) : 0 ≤ nu i :=
  div_nonneg (integral_nonneg fun u => mul_self_nonneg _) (by positivity)

theorem conv_comb (s : Finset ℕ) (a b : ℕ → ℝ) :
    conv hS (comb s a) (comb s b) = comb s fun i => a i * b i * nu i := by
  funext z
  have e : ∀ x, comb s a x * comb s b (x⁻¹ * z) =
      ∑ i ∈ s, ∑ j ∈ s, a i * b j * (chi i x * chi j (x⁻¹ * z)) := fun x => by
    unfold comb; rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hc : ∀ i j, Continuous fun x : S2 => a i * b j * (chi i x * chi j (x⁻¹ * z)) := fun i j =>
    continuous_const.mul ((cont_chi i).mul ((cont_chi j).comp (by fun_prop)))
  show ∫ x, comb s a x * comb s b (x⁻¹ * z) ∂hS = _
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_of_cont _
    (continuous_finsetSum _ fun j _ => hc i j)]
  unfold comb
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => integrable_of_cont _ (hc i j),
    Finset.sum_eq_single i]
  · rw [integral_const_mul]
    have := conv_chi i i z
    unfold conv at this
    rw [this]; unfold nu; ring
  · intro j _ hj
    rw [integral_const_mul]
    have := conv_chi i j z
    unfold conv at this
    rw [this, int_chi_mul hj.symm]; ring
  · intro h; exact absurd hi h

theorem convPow_comb (s : Finset ℕ) (a : ℕ → ℝ) (j : ℕ) :
    convPow hS (comb s a) j = comb s fun i => a i ^ (j + 1) * nu i ^ j := by
  induction j with
  | zero => simp [convPow]
  | succ j ih =>
    rw [convPow, ih, conv_comb]
    congr 1; funext i; ring

theorem comb_mem {s : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) : comb s a ∈ cone := by
  have e : comb s a = ∑ i ∈ s, (⟨a i, ha i⟩ : ℝ≥0) • chi i := by
    funext x; rw [Finset.sum_apply]; rfl
  rw [e]
  exact Submodule.sum_mem _ fun i _ => cone.smul_mem _ (chi_mem i)

/-! ## Polynomials in the trace are combinations of characters -/

theorem ht_mul_chi (n : ℕ) (x : S2) : ht x * chi (n + 1) x = (chi (n + 2) x + chi n x) / 2 := by
  have := congrArg (Polynomial.eval (ht x)) (Polynomial.Chebyshev.U_add_two ℝ (n : ℤ))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at this
  unfold chi
  push_cast
  rw [this]; ring

theorem ht_mul_mem {g : S2 → ℝ} (hg : g ∈ Submodule.span ℝ (Set.range chi)) :
    (fun x => ht x * g x) ∈ Submodule.span ℝ (Set.range chi) := by
  have hm : ∀ n, chi n ∈ Submodule.span ℝ (Set.range chi) := fun n => Submodule.subset_span ⟨n, rfl⟩
  induction hg using Submodule.span_induction with
  | mem f h =>
    obtain ⟨n, rfl⟩ := h
    cases n with
    | zero =>
      have e : (fun x => ht x * chi 0 x) = (1 / 2 : ℝ) • chi 1 := by
        funext x
        show ht x * chi 0 x = 1 / 2 * chi 1 x
        rw [chi_zero, chi_one_eq]; ring
      rw [e]; exact Submodule.smul_mem _ _ (hm 1)
    | succ n =>
      have e : (fun x => ht x * chi (n + 1) x) = (1 / 2 : ℝ) • (chi (n + 2) + chi n) := by
        funext x
        show ht x * chi (n + 1) x = 1 / 2 * (chi (n + 2) x + chi n x)
        rw [ht_mul_chi]; ring
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hm _) (hm _))
  | zero => simp only [Pi.zero_apply, mul_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    simp only [Pi.add_apply, mul_add]; exact Submodule.add_mem _ hf hg
  | smul a f _ hf =>
    have e : (fun x => ht x * (a • f) x) = a • fun x => ht x * f x := by
      funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ _ hf

theorem poly_mem (p : Polynomial ℝ) :
    (fun x : S2 => p.eval (ht x)) ∈ Submodule.span ℝ (Set.range chi) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Submodule.add_mem _ hp hq
  | monomial n a =>
    have h : ∀ n : ℕ, (fun x : S2 => ht x ^ n) ∈ Submodule.span ℝ (Set.range chi) := by
      intro n
      induction n with
      | zero =>
        have e : (fun x : S2 => ht x ^ 0) = chi 0 := by funext x; rw [chi_zero, pow_zero]
        rw [e]; exact Submodule.subset_span ⟨0, rfl⟩
      | succ n ih => simp only [pow_succ']; exact ht_mul_mem ih
    simp only [Polynomial.eval_monomial]
    exact Submodule.smul_mem _ a (h n)

theorem exists_comb {g : S2 → ℝ} (hg : Continuous g) (cg : IsClass g) {ε : ℝ} (hε : 0 < ε) :
    ∃ s a, ∀ x, |g x - comb s a x| ≤ ε := by
  have hγ : Continuous fun t : ℝ => g (γsu2 (Real.arccos t)) :=
    hg.comp (cont_γ.comp Real.continuous_arccos)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _ hγ.continuousOn ε hε
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (poly_mem p)
  refine ⟨c.support, c, fun x => ?_⟩
  have e : comb c.support c x = p.eval (ht x) := by
    have := congrFun hc x
    rw [← this]
    simp [comb, Finsupp.sum, Finset.sum_apply]
  rw [e, class_arccos cg x, abs_sub_comm]
  exact (hp (ht x) ⟨(abs_le.1 (abs_ht_le x)).1, (abs_le.1 (abs_ht_le x)).2⟩).le

/-! ## Even convolution powers -/

theorem conv_close {φ φ' g g' : S2 → ℝ} (h1 : Continuous φ) (h2 : Continuous φ') (h3 : Continuous g)
    (h4 : Continuous g') {A B a b : ℝ} (hA : ∀ x, |φ x| ≤ A) (hB : ∀ x, |g' x| ≤ B)
    (ha : ∀ x, |φ x - φ' x| ≤ a) (hb : ∀ x, |g x - g' x| ≤ b) (z : S2) :
    |conv hS φ g z - conv hS φ' g' z| ≤ A * b + a * B := by
  have e : conv hS φ g z - conv hS φ' g' z =
      ∫ x, (φ x * g (x⁻¹ * z) - φ' x * g' (x⁻¹ * z)) ∂hS :=
    (integral_sub (integrable_of_cont _ (by fun_prop)) (integrable_of_cont _ (by fun_prop))).symm
  rw [e]
  have := norm_integral_le_of_norm_le_const (μ := hS)
    (f := fun x => φ x * g (x⁻¹ * z) - φ' x * g' (x⁻¹ * z)) (C := A * b + a * B)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, show φ x * g (x⁻¹ * z) - φ' x * g' (x⁻¹ * z) =
        φ x * (g (x⁻¹ * z) - g' (x⁻¹ * z)) + (φ x - φ' x) * g' (x⁻¹ * z) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (hA x) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hA x)))
        (mul_le_mul (ha x) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (ha x))))
  simpa using this

theorem convPow_close {g p : S2 → ℝ} (hg : Continuous g) (hp : Continuous p) {D δ : ℝ}
    (h1 : ∀ x, |g x| ≤ D) (h2 : ∀ x, |p x| ≤ D) (h : ∀ x, |g x - p x| ≤ δ) (j : ℕ) :
    (Continuous (convPow hS g j) ∧ Continuous (convPow hS p j)) ∧
    (∀ x, |convPow hS g j x| ≤ D ^ (j + 1)) ∧
    ∀ x, |convPow hS g j x - convPow hS p j x| ≤ (j + 1) * D ^ j * δ := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (h1 1)
  induction j with
  | zero => exact ⟨⟨hg, hp⟩, fun x => by simpa only [zero_add, pow_one, convPow] using h1 x, fun x => by
      simpa only [Nat.cast_zero, zero_add, pow_zero, one_mul, convPow] using h x⟩
  | succ j ih =>
    obtain ⟨⟨c1, c2⟩, i1, i2⟩ := ih
    refine ⟨⟨continuous_conv hS c1 hg, continuous_conv hS c2 hp⟩, fun z => ?_, fun z => ?_⟩
    · have := conv_close (φ := convPow hS g j) (φ' := fun _ => 0) (g := g) (g' := fun _ => 0)
        c1 continuous_const hg continuous_const i1 (B := 0) (by simp) (by simpa using i1) (by simpa using h1) z
      simpa [conv, convPow, pow_succ] using this
    · refine (conv_close c1 c2 hg hp i1 h2 i2 h z).trans (le_of_eq ?_)
      push_cast; ring

/-- **An even number of factors**: nonnegative coefficients, for every continuous class function. -/
theorem nn_convPow_odd {g : S2 → ℝ} (hg : Continuous g) (cg : IsClass g) {j : ℕ} (hj : Odd j) :
    Nn (convPow hS g j) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hC' : ∀ x, |g x| ≤ C := fun x => hC x trivial
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC' 1)
  set D := C + 1 with hD
  have hD0 : 0 < D := by linarith
  refine ⟨(convPow_close hg hg hC' hC' (δ := 0) (by simp) j).1.1, fun ε hε => ?_⟩
  have hK : 0 < (j + 1) * D ^ j := by positivity
  set δ := min 1 (ε / ((j + 1) * D ^ j)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨s, a, h⟩ := exists_comb hg cg hδ0
  have hp : ∀ x, |comb s a x| ≤ D := fun x => by
    have h1 := abs_sub_abs_le_abs_sub (comb s a x) (g x)
    rw [abs_sub_comm] at h1
    linarith [h x, hC' x, min_le_left 1 (ε / ((j + 1) * D ^ j))]
  refine ⟨convPow hS (comb s a) j, ?_, fun x => ?_⟩
  · rw [convPow_comb]
    exact comb_mem fun i => mul_nonneg (hj.add_one.pow_nonneg _) (pow_nonneg (nu_nonneg i) _)
  · refine ((convPow_close hg (cont_comb s a) (fun x => (hC' x).trans (by linarith)) hp h j).2.2 x).trans ?_
    have := (le_div_iff₀ hK).1 (min_le_right 1 (ε / ((j + 1) * D ^ j)))
    linarith

/-- One step with a real power: the output has nonnegative coefficients. -/
theorem nn_rstep {f : S2 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (cf : IsClass f) (ζ : ℝ) :
    Nn (rstep hS ζ f) := by
  have h := nn_convPow_odd (cont_rpow hf hf0 ζ) (fun k u => by simp only [cf k u]) (j := 3) (by decide)
  have h2 := h.smul (inv_pos.2 (norm_pos hS hf hf0 ζ)).le
  have e : (fun x => ((∫ y, f y ^ ζ ∂hS) ^ 4)⁻¹ * convPow hS (fun y => f y ^ ζ) 3 x) = rstep hS ζ f := by
    funext x; unfold rstep; rw [div_eq_inv_mul]
  rwa [e] at h2

/-- **Every weight of the tuned orbit has nonnegative coefficients.** -/
theorem orbit_nn {k₀ : ℕ} {M β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : Nn (orbit UGroup.su2 torusSU2 k₀ M β n) := by
  cases n with
  | zero => exact Nn.wilson hβ
  | succ n =>
    have h := orbit_cont_pos (G := UGroup.su2) (T := torusSU2) (k₀ := k₀) (M := M) (β := β) n
    exact nn_rstep h.1 h.2 (orbit_class n) _

end YangMills.TrackCN

#print axioms YangMills.TrackCN.orbit_nn
