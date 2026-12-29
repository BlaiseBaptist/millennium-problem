import MassGap.CoverSeedTwist
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-! # A scale invariant function with all the properties that the box test uses

**The mass gap is not proved.** This file is about real functions of four sides.

`W a b c d` is the product over all momenta of a free field on a torus with the sides `2 a, 2 b, 2 c, 2 d`, antiperiodic in all four directions. Only momenta with four positive
components are used. This makes the multiplicities as small as possible. The product is finite, so everything here is exact.

* `cheb_prod`: the product over the momenta of one direction is `2 cosh`;
* `W_spec`: in each direction `W` is a sum of powers of finitely many positive numbers, each with the weight one;
* `near_W`: `FluxSeed.Near` holds without error;
* `twisted_W`: `Twisted` holds without error, for every group of fluxes;
* `defect_eq`: the defect is a sum over the modes. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Threshold
open Real Finset Syl Polynomial Function
open CoverSeed (Twisted wgt wgt_pos zeroClass)

/-- One minus the cosine of a momentum. -/
def gapc (n k : ℕ) : ℝ := 1 - cos ((2 * k + 1) * π / (2 * n))

theorem gapc_nonneg (n k : ℕ) : 0 ≤ gapc n k := by unfold gapc; linarith [cos_le_one ((2 * k + 1) * π / (2 * n))]

/-- **The product over the momenta of one direction.** -/
theorem cheb_prod {n : ℕ} (hn : n ≠ 0) (e : ℝ) : ∏ k ∈ range n, 2 * (cosh e - cos ((2 * k + 1) * π / (2 * n))) = 2 * cosh (n * e) := by
  have inj : Set.InjOn (fun k : ℕ => cos ((2 * k + 1) * π / (2 * n))) (range n) := (range n).nodup_map_iff_injOn.mp (Chebyshev.roots_T_real_nodup n)
  have card : Multiset.card (Chebyshev.T ℝ n).roots = (Chebyshev.T ℝ n).natDegree := by
    rw [Chebyshev.roots_T_real, card_val, card_image_of_injOn inj, card_range, Chebyshev.natDegree_T, Int.natAbs_natCast]
  have h := congrArg (Polynomial.eval (cosh e)) (C_leadingCoeff_mul_prod_multiset_X_sub_C card)
  rw [Chebyshev.roots_T_real, image_val_of_injOn inj, Multiset.map_map, Chebyshev.leadingCoeff_T, Chebyshev.T_real_cosh, eval_mul, eval_C, eval_multiset_prod,
    Multiset.map_map, Int.natAbs_natCast, Int.cast_natCast] at h
  rw [prod_mul_distrib, prod_const, card_range, ← h]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [Function.comp_def, eval_sub, eval_X, eval_C, Nat.succ_sub_one, Nat.succ_eq_add_one]
  rw [pow_succ]
  simp only [Finset.prod]
  ring

/-- **The model.** -/
def W (a b c d : ℕ) : ℝ := ∏ i ∈ range a, ∏ j ∈ range b, ∏ k ∈ range c, ∏ l ∈ range d, 2 * (gapc a i + gapc b j + gapc c k + gapc d l)

theorem W_01 (a b c d : ℕ) : W a b c d = W b a c d := by
  unfold W; rw [prod_comm]
  exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => by ring

theorem W_12 (a b c d : ℕ) : W a b c d = W a c b d := by
  unfold W; refine prod_congr rfl fun _ _ => ?_
  rw [prod_comm]
  exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => by ring

theorem W_23 (a b c d : ℕ) : W a b c d = W a b d c := by
  unfold W; refine prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => ?_
  rw [prod_comm]
  exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => by ring

/-- The spatial modes. -/
def modes (b c d : ℕ) : Finset (ℕ × ℕ × ℕ) := range b ×ˢ range c ×ˢ range d

/-- The energy of a mode. -/
def en (b c d : ℕ) (x : ℕ × ℕ × ℕ) : ℝ := arcosh (1 + (gapc b x.1 + gapc c x.2.1 + gapc d x.2.2))

theorem en_nonneg (b c d : ℕ) (x : ℕ × ℕ × ℕ) : 0 ≤ en b c d x :=
  arcosh_nonneg (by linarith [gapc_nonneg b x.1, gapc_nonneg c x.2.1, gapc_nonneg d x.2.2])

theorem cosh_en (b c d : ℕ) (x : ℕ × ℕ × ℕ) : cosh (en b c d x) = 1 + (gapc b x.1 + gapc c x.2.1 + gapc d x.2.2) :=
  cosh_arcosh (by linarith [gapc_nonneg b x.1, gapc_nonneg c x.2.1, gapc_nonneg d x.2.2])

theorem W_modes {t : ℕ} (ht : t ≠ 0) (b c d : ℕ) : W t b c d = ∏ x ∈ modes b c d, 2 * cosh (t * en b c d x) := by
  have e : W t b c d = ∏ i ∈ range t, ∏ x ∈ modes b c d, 2 * (gapc t i + gapc b x.1 + gapc c x.2.1 + gapc d x.2.2) := by
    unfold W modes; simp_rw [prod_product]
  rw [e, prod_comm]
  refine prod_congr rfl fun x _ => ?_
  rw [← cheb_prod ht, cosh_en]
  exact prod_congr rfl fun i _ => by unfold gapc; ring

theorem W_pos {t : ℕ} (ht : t ≠ 0) (b c d : ℕ) : 0 < W t b c d := by
  rw [W_modes ht]; exact prod_pos fun x _ => by have := cosh_pos (t * en b c d x); positivity

/-- **A spectrum with weights one.** The states are the sets of occupied modes. -/
theorem W_spec (b c d : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
    ∀ t, t ≠ 0 → W t b c d = ∑ i, μ i ^ t := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J, J = modes b c d := ⟨_, rfl⟩
  refine ⟨↥J.powerset, inferInstance, fun s => (∏ x ∈ s.1, exp (en b c d x)) * ∏ x ∈ J \ s.1, exp (-en b c d x), ⟨J, mem_powerset_self J⟩, fun s => by positivity, fun s => ?_,
    by positivity, fun t ht => ?_⟩
  · have hs := mem_powerset.1 s.2
    simp only [Finset.sdiff_self, prod_empty, mul_one]
    rw [← prod_sdiff hs, mul_comm]
    refine mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => (exp_pos _).le) fun x _ => exp_le_exp.2 ?_) (by positivity)
    linarith [en_nonneg b c d x]
  · rw [W_modes ht, ← hJ, Finset.sum_coe_sort J.powerset (fun s => ((∏ x ∈ s, exp (en b c d x)) * ∏ x ∈ J \ s, exp (-en b c d x)) ^ t)]
    have e : ∀ x, 2 * cosh (t * en b c d x) = exp (en b c d x) ^ t + exp (-en b c d x) ^ t := fun x => by
      rw [cosh_eq, ← exp_nat_mul, ← exp_nat_mul]; ring_nf
    simp_rw [e, prod_add, mul_pow, prod_pow]

/-- **`Near` without error.** This is all that the descent uses. -/
theorem near_W (lo hi : ℕ) : FluxSeed.Near W 0 lo hi where
  s01 := W_01
  s12 := W_12
  s23 := W_23
  spec b c d _ _ _ _ _ _ := by
    obtain ⟨ι, _, μ, j0, m0, top, mp, h⟩ := W_spec b c d
    exact ⟨fun t => W t b c d, ⟨ι, μ, j0, m0, top, mp, fun t ht => by dsimp only; rw [h t (by omega)]; exact hasSum_fintype _⟩, fun t _ _ => by simp⟩

/-! ## The flux classes -/

variable {A : Type} [AddCommGroup A] [Fintype A]

variable (A) in
/-- The model as a function of a flux. All classes are equal. -/
def Zm (_ : Directions → A) (s : Axis → ℕ) : ℝ := (wgt A)⁻¹ * W (s 0) (s 1) (s 2) (s 3)

theorem zeroClass_Zm : zeroClass (Zm A) = W := by
  funext a b c d
  show wgt A * ((wgt A)⁻¹ * W a b c d) = _
  rw [mul_inv_cancel_left₀ wgt_pos.ne']

theorem W_perm (τ : Equiv.Perm Axis) : ∀ s : Axis → ℕ, W ((s ∘ τ) 0) ((s ∘ τ) 1) ((s ∘ τ) 2) ((s ∘ τ) 3) = W (s 0) (s 1) (s 2) (s 3) := by
  have h : τ ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro s
    fin_cases i
    · exact W_01 _ _ _ _
    · exact W_12 _ _ _ _
    · exact W_23 _ _ _ _
  | one => intro s; rfl
  | mul x y _ _ hx hy => intro s; exact (hy (s ∘ x)).trans (hx s)

/-- **`Twisted` without error**, for every finite abelian group of fluxes. -/
theorem twisted_W {lo hi : ℕ} (hlo : 1 ≤ lo) : Twisted (Zm A) 0 lo hi where
  nonneg _ s := by
    refine mul_nonneg (inv_nonneg.2 wgt_pos.le) (prod_nonneg fun i _ => prod_nonneg fun j _ => prod_nonneg fun k _ => prod_nonneg fun l _ => ?_)
    have := gapc_nonneg (s 0) i; have := gapc_nonneg (s 1) j; have := gapc_nonneg (s 2) k; have := gapc_nonneg (s 3) l
    positivity
  pos s hs := mul_pos (inv_pos.2 wgt_pos) (W_pos (by have := (hs 0).1; omega) _ _ _)
  symm τ s := by unfold Zm; rw [W_perm]
  spec a φ s _ _ := by
    obtain ⟨ι, _, μ, j0, m0, top, mp, h⟩ := W_spec (s (Equiv.swap 0 a 1)) (s (Equiv.swap 0 a 2)) (s (Equiv.swap 0 a 3))
    refine ⟨ι, μ, j0, fun _ => 1, m0, top, mp, fun t _ => (hasSum_fintype _).summable, fun k _ t t1 _ => ?_⟩
    have e : wgt A * Zm A (φ + k) (update s a t) = ∑ i, μ i ^ t := by
      rw [← h t (by omega)]
      show wgt A * ((wgt A)⁻¹ * _) = _
      rw [mul_inv_cancel_left₀ wgt_pos.ne', ← W_perm (Equiv.swap 0 a)]
      fin_cases a <;> rfl
    rw [e, tsum_fintype]
    simp

/-! ## The defect -/

theorem phi_cosh (y : ℝ) : 2 * log (2 * cosh y) - log (2 * cosh (2 * y)) = phi (exp (-(2 * y))) := by
  have e : ∀ z : ℝ, log (2 * cosh z) = z + log (1 + exp (-(2 * z))) := fun z => by
    rw [show 2 * cosh z = exp z * (1 + exp (-(2 * z))) by rw [cosh_eq, mul_add, ← exp_add]; ring_nf, log_mul (exp_pos _).ne' (by positivity), log_exp]
  rw [e, e, phi, ← exp_nat_mul]
  push_cast; ring_nf

/-- **The defect is a sum over the modes.** -/
theorem defect_eq {t : ℕ} (ht : t ≠ 0) (b c d : ℕ) : A4 W t b c d = ∑ x ∈ modes b c d, phi (exp (-(2 * (t * en b c d x)))) := by
  have l : ∀ s : ℕ, s ≠ 0 → log (W s b c d) = ∑ x ∈ modes b c d, log (2 * cosh (s * en b c d x)) := fun s hs => by
    rw [W_modes hs, log_prod fun x _ => by have := cosh_pos (s * en b c d x); positivity]
  simp only [A4, Af]
  rw [l t ht, l (2 * t) (by omega), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← phi_cosh]; push_cast; ring_nf

end YangMills.Threshold

#print axioms YangMills.Threshold.near_W
#print axioms YangMills.Threshold.twisted_W
#print axioms YangMills.Threshold.defect_eq
