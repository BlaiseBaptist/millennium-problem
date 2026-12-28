import MassGap.LocalClauseTrace

/-! # Slices twisted by the centre

**The mass gap is not proved.** `Centre A H` is a finite abelian group with a homomorphism to the centre of `H`.

* `shift Z k`: multiplies the links in direction `i` that start on `y i = 0` by `Z (k i)`. It is a unitary symmetry of the transfer kernel, also with a magnetic twist `φ` in the slices;
* `hasSum_twisted`: the trace of a power of the transfer operator times a shift is the integral over the torus with the twist after the first step;
* `exists_family`: for an even number of steps the traces are sums of powers of nonnegative numbers with characters. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalClause
open MeasureTheory Finset YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 YangMills.Transfer.Slab YangMills.FluxBridge
open scoped InnerProductSpace ComplexConjugate

/-- **A group in the centre.** -/
structure Centre (A H : Type*) [AddCommGroup A] [Group H] where
  z : A → H
  zero : z 0 = 1
  add : ∀ a b, z (a + b) = z a * z b
  comm : ∀ a x, z a * x = x * z a

namespace Centre
variable {A H H' : Type*} [AddCommGroup A] [Group H] [Group H']

theorem neg (Z : Centre A H) (a : A) : Z.z (-a) = (Z.z a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← Z.add, neg_add_cancel, Z.zero]

def map (Z : Centre A H) (e : H ≃* H') : Centre A H' where
  z a := e (Z.z a)
  zero := by rw [Z.zero, map_one]
  add a b := by rw [Z.add, map_mul]
  comm a x := by obtain ⟨y, rfl⟩ := e.surjective x; rw [← map_mul, Z.comm, map_mul]

def restrict (Z : Centre A H) (B : AddSubgroup A) : Centre B H where
  z a := Z.z a
  zero := Z.zero
  add a b := Z.add a b
  comm a x := Z.comm a x

/-- Central factors on opposite links of a plaquette cancel. -/
theorem cancel (Z : Centre A H) (a b : A) (p q r s : H) : Z.z a * p * (Z.z b * q) * (Z.z a * r)⁻¹ * (Z.z b * s)⁻¹ = p * q * r⁻¹ * s⁻¹ := by
  have c : ∀ x, Z.z (a + b) * x * (Z.z (a + b))⁻¹ = x := fun x => by rw [Z.comm, mul_inv_cancel_right]
  have i : ∀ x, (Z.z a)⁻¹ * x = x * (Z.z a)⁻¹ := fun x => by rw [← Z.neg]; exact Z.comm _ x
  calc _ = Z.z a * (p * Z.z b) * q * r⁻¹ * ((Z.z a)⁻¹ * s⁻¹) * (Z.z b)⁻¹ := by simp only [mul_inv_rev, mul_assoc]
    _ = Z.z a * (Z.z b * p) * q * r⁻¹ * (s⁻¹ * (Z.z a)⁻¹) * (Z.z b)⁻¹ := by rw [Z.comm b p, i]
    _ = Z.z (a + b) * (p * q * r⁻¹ * s⁻¹) * (Z.z (b + a))⁻¹ := by rw [Z.add a b, Z.add b a]; simp only [mul_inv_rev, mul_assoc]
    _ = _ := by rw [add_comm b a]; exact c _

end Centre

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {A : Type} [AddCommGroup A]

local notation "SC" => YangMillsMassGap.R5.SConfigG G S
local notation "TC" => YangMillsMassGap.R5.TConfigG G S
local notation "sH" => YangMillsMassGap.R5.sHaarG G (S := S)
local notation "tH" => YangMillsMassGap.R5.tHaarG G (S := S)

variable (Z : Centre A G.carrier)

/-! ## The shift -/

open Classical in
/-- The central factor of a link. -/
def fac (k : Fin 3 → A) (e : SLink S) : A := if e.1 e.2 = 0 then k e.2 else 0

/-- The links in direction `i` that start on `y i = 0` get the factor `k i`. -/
def shift (k : Fin 3 → A) (x : SC) : SC := fun e => Z.z (fac k e) * x e

omit [∀ k, NeZero (S k)] in
theorem shift_zero (x : SC) : shift Z 0 x = x := funext fun e => by
  have : fac (0 : Fin 3 → A) e = 0 := by unfold fac; split_ifs <;> rfl
  rw [shift, this, Z.zero, one_mul]

omit [∀ k, NeZero (S k)] in
theorem shift_add (k l : Fin 3 → A) (x : SC) : shift Z (k + l) x = shift Z k (shift Z l x) := funext fun e => by
  have : fac (k + l) e = fac k e + fac l e := by unfold fac; split_ifs <;> simp
  simp only [shift]
  rw [this, Z.add, mul_assoc]

omit [∀ k, NeZero (S k)] in
theorem shift_neg (k : Fin 3 → A) (x : SC) : shift Z k (shift Z (-k) x) = x := by rw [← shift_add, add_neg_cancel, shift_zero]
omit [∀ k, NeZero (S k)] in
theorem shift_neg' (k : Fin 3 → A) (x : SC) : shift Z (-k) (shift Z k x) = x := by rw [← shift_add, neg_add_cancel, shift_zero]

theorem mp_shift (k : Fin 3 → A) : MeasurePreserving (shift Z k) sH sH := by
  unfold sHaarG shift
  exact measurePreserving_pi (fun _ => haarG G) (fun _ => haarG G) fun e => measurePreserving_mul_left (haarG G) (Z.z (fac k e))

/-- The shift on `L²`. The sign makes `k ↦ shiftC Z k` match the twist `k` of the torus. -/
def shiftC (k : Fin 3 → A) : SliceHilbertG G S →L[ℂ] SliceHilbertG G S := shiftOp (mp_shift Z (-k))

theorem rep_shiftC : Rep (shiftC (S := S) Z) where
  zero := ContinuousLinearMap.ext fun f => Lp.ext (by
    refine (coeFn_shiftOp _ f).trans (Filter.Eventually.of_forall fun x => ?_)
    show f (shift Z (-0) x) = f x
    rw [neg_zero, shift_zero])
  add k l := ContinuousLinearMap.ext fun f => Lp.ext (by
    show ⇑(shiftOp _ f) =ᵐ[sH] ⇑(shiftOp _ (shiftOp _ f))
    filter_upwards [coeFn_shiftOp (mp_shift Z (-(k + l))) f, coeFn_shiftOp (mp_shift Z (-k)) (shiftOp (mp_shift Z (-l)) f),
      (mp_shift Z (-k)).quasiMeasurePreserving.ae_eq_comp (coeFn_shiftOp (mp_shift Z (-l)) f)] with x a b c
    rw [a, b, c]
    show f (shift Z (-(k + l)) x) = f (shift Z (-l) (shift Z (-k) x))
    rw [← shift_add, neg_add, add_comm])
  norm k f := norm_shiftOp _ f

/-! ## The twisted weight of one step -/

omit [∀ k, NeZero (S k)] in
theorem sHol_shift (k : Fin 3 → A) (x : SC) (q : SPlaq S) : sHol (shift Z k x) q = sHol x q := by
  obtain ⟨y, ⟨⟨a, b⟩, hab⟩⟩ := q
  have hab' : a ≠ b := ne_of_lt hab
  have e1 : fac k (sshift y a, b) = fac k (y, b) := by simp [fac, sshift, hab'.symm]
  have e2 : fac k (sshift y b, a) = fac k (y, a) := by simp [fac, sshift, hab']
  simp only [sHol, shift, e1, e2]
  exact Z.cancel _ _ _ _ _ _

omit [∀ k, NeZero (S k)] in
theorem tTerm_shift (k : Fin 3 → A) (x y : SC) (W : TC) (e : SLink S) :
    tTerm x (shift Z k y) W e = 1 - reTrG G (Z.z (fac k e) * (W e.1 * y e * (W (sshift e.1 e.2))⁻¹ * (x e)⁻¹)) / (d : ℝ) := by
  have h : W e.1 * (Z.z (fac k e) * y e) = Z.z (fac k e) * (W e.1 * y e) := by rw [← mul_assoc, ← Z.comm, mul_assoc]
  unfold tTerm shift
  rw [h]; simp only [mul_assoc]

omit [∀ k, NeZero (S k)] in
theorem tTerm_shift2 (k : Fin 3 → A) (x y : SC) (W : TC) (e : SLink S) : tTerm (shift Z k x) (shift Z k y) W e = tTerm x y W e := by
  have c := Z.cancel 0 (fac k e) (W e.1) (y e) (W (sshift e.1 e.2)) (x e)
  simp only [Z.zero, one_mul] at c
  unfold tTerm shift
  rw [c]

/-- A magnetic flux of the slices. -/
abbrev Mag (A : Type) := {d : Fin 3 × Fin 3 // d.1 < d.2} → A

open Classical in
/-- The sheet of a magnetic flux. -/
def sht (φ : Mag A) (q : SPlaq S) : A := if q.1 q.2.1.1 = 0 ∧ q.1 q.2.1.2 = 0 then φ q.2 else 0

/-- The spatial action with a magnetic twist. -/
def sAct (φ : Mag A) (x : SC) : ℝ := ∑ q : SPlaq S, (1 - reTrG G (Z.z (sht φ q) * sHol x q) / (d : ℝ))

theorem sAct_zero (x : SC) : sAct Z 0 x = sActionG G x := by
  refine sum_congr rfl fun q _ => ?_
  have : sht (0 : Mag A) q = 0 := by unfold sht; split_ifs <;> rfl
  rw [this, Z.zero, one_mul]

theorem sAct_shift (φ : Mag A) (k : Fin 3 → A) (x : SC) : sAct Z φ (shift Z k x) = sAct Z φ x := by
  unfold sAct; simp_rw [sHol_shift]

theorem sAct_nonneg (φ : Mag A) (x : SC) : 0 ≤ sAct Z φ x := Finset.sum_nonneg fun q _ => by
  have := (abs_le.1 (abs_re_trace_div_le (Z.z (sht φ q) * sHol x q))).2
  unfold reTrG
  linarith

theorem continuous_sAct (φ : Mag A) : Continuous fun x : SC => sAct Z φ x := by
  unfold sAct sHol
  refine continuous_finsetSum _ fun q _ => continuous_const.sub (Continuous.div_const ?_ _)
  exact continuous_reTr.comp (by fun_prop)

/-- The weight of one step. -/
def step (β : ℝ) (φ : Mag A) (q : SC × TC × SC) : ℝ :=
  Real.exp (-(β / 2) * sAct Z φ q.1) * Real.exp (-(β / 2) * sAct Z φ q.2.2) * Real.exp (-β * tAction q.1 q.2.2 q.2.1)

theorem continuous_step (β : ℝ) (φ : Mag A) : Continuous (step (S := S) Z β φ) := by
  have h1 := (continuous_sAct (S := S) Z φ).comp (continuous_fst : Continuous fun q : SC × TC × SC => q.1)
  have h2 := (continuous_sAct (S := S) Z φ).comp (continuous_snd.comp continuous_snd : Continuous fun q : SC × TC × SC => q.2.2)
  have h3 := continuous_tAction_comp (continuous_fst : Continuous fun q : SC × TC × SC => q.1) (continuous_fst.comp continuous_snd : Continuous fun q : SC × TC × SC => q.2.1)
    (continuous_snd.comp continuous_snd : Continuous fun q : SC × TC × SC => q.2.2)
  exact ((Real.continuous_exp.comp (continuous_const.mul h1)).mul (Real.continuous_exp.comp (continuous_const.mul h2))).mul (Real.continuous_exp.comp (continuous_const.mul h3))

theorem measurable_step' (β : ℝ) (φ : Mag A) : Measurable (step (S := S) Z β φ) := (continuous_step Z β φ).measurable

variable {β : ℝ}

theorem abs_step' (hβ : 0 ≤ β) (φ : Mag A) (q : SC × TC × SC) : |step Z β φ q| ≤ 1 := by
  have h1 : Real.exp (-(β / 2) * sAct Z φ q.1) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sAct_nonneg Z φ q.1])
  have h2 : Real.exp (-(β / 2) * sAct Z φ q.2.2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sAct_nonneg Z φ q.2.2])
  have h3 : Real.exp (-β * tAction q.1 q.2.2 q.2.1) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [tAction_nonneg q.1 q.2.2 q.2.1])
  unfold step
  rw [abs_of_pos (by positivity)]
  exact mul_le_one₀ (mul_le_one₀ h1 (Real.exp_pos _).le h2) (Real.exp_pos _).le h3

theorem step_shift (φ : Mag A) (k : Fin 3 → A) (x y : SC) (W : TC) : step Z β φ (shift Z k x, W, shift Z k y) = step Z β φ (x, W, y) := by
  simp only [step, sAct_shift, tAction, tTerm_shift2]

theorem step_zero (x y : SC) (W : TC) : step Z β 0 (x, W, y) = rho β x W y := by simp only [step, sAct_zero, rho]

/-- The kernel of one step. -/
def ker (β : ℝ) (φ : Mag A) (p : SC × SC) : ℝ := ∫ W, step Z β φ (p.1, W, p.2) ∂tH

theorem measurable_ker (φ : Mag A) : Measurable (ker (S := S) Z β φ) := by
  have h : Measurable fun q : (SC × SC) × TC => step Z β φ (q.1.1, q.2, q.1.2) :=
    (measurable_step' Z β φ).comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := tH)).measurable

theorem abs_ker (hβ : 0 ≤ β) (φ : Mag A) (p : SC × SC) : |ker Z β φ p| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := tH) (Filter.Eventually.of_forall fun W => (Real.norm_eq_abs _).le.trans (abs_step' Z hβ φ (p.1, W, p.2)))
  rw [probReal_univ, mul_one] at h
  rw [← Real.norm_eq_abs]; exact h

theorem ker_symm (φ : Mag A) (x y : SC) : ker Z β φ (x, y) = ker Z β φ (y, x) := by
  simp only [ker, step]
  rw [integral_const_mul, integral_const_mul, integral_temporal_symm]
  ring

theorem ker_shift (φ : Mag A) (k : Fin 3 → A) (x y : SC) : ker Z β φ (shift Z k x, shift Z k y) = ker Z β φ (x, y) := by simp only [ker, step_shift]

/-- The transfer operator with a magnetic twist. -/
def trOp (hβ : 0 ≤ β) (φ : Mag A) : SliceHilbertG G S →L[ℂ] SliceHilbertG G S := kOp (measurable_ker Z φ) (abs_ker Z hβ φ)

theorem shiftC_comm (hβ : 0 ≤ β) (φ : Mag A) (k : Fin 3 → A) : Commute (shiftC (S := S) Z k) (trOp Z hβ φ) :=
  shiftOp_comm _ _ _ fun x y => ker_shift Z φ (-k) x y

open Classical in
/-- **The trace of a power times a shift.** -/
theorem hasSum_twisted (hβ : 0 ≤ β) (φ : Mag A) {ι : Type*} (b : HilbertBasis ι ℂ (SliceHilbertG G S)) {μ : ι → ℝ} {χ : ι → AddChar (Fin 3 → A) ℂ} {m : ℕ}
    (hb : ∀ i, (trOp Z hβ φ ^ m) (b i) = (μ i : ℂ) • b i) (hχ : ∀ i k, shiftC Z k (b i) = χ i k • b i) {j n : ℕ} [NeZero n] (hj : m * j = n) (hn : 2 ≤ n) (k : Fin 3 → A) :
    HasSum (fun i => χ i k * ((μ i ^ j : ℝ) : ℂ))
      ((∫ U, ∏ t : ZMod n, step Z β φ (sliceV U t, sliceW U t, if t = 0 then shift Z k (sliceV U (t + 1)) else sliceV U (t + 1)) ∂(haarConfigG G (Site := RTorus n S)) : ℝ) : ℂ) := by
  have ms := (mp_shift (S := S) Z k).measurable
  have e := integral_steps (G := G) (S := S) n (F := fun t q => step Z β φ (q.1, q.2.1, if t = 0 then shift Z k q.2.2 else q.2.2)) (fun t => by
      refine (measurable_step' Z β φ).comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ?_))
      split_ifs
      · exact ms.comp (measurable_snd.comp measurable_snd)
      · exact measurable_snd.comp measurable_snd) fun t q => abs_step' Z hβ φ _
  dsimp only at e
  rw [e]
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have h := hasSum_shift (measurable_ker (S := S) Z φ) (abs_ker Z hβ φ) (ker_symm Z φ) (mp_shift Z (-k)) ms (shift_neg Z k) (fun x y => ker_shift Z φ (-k) x y) b hb (fun i => hχ i k)
    (shift_neg' Z k) hj
  convert h using 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  refine prod_congr rfl fun t _ => ?_
  by_cases ht : t = 0
  · subst ht; rfl
  · have a : ∀ (i : Decidable (@Eq (Fin (N + 2)) t 0)) (X Y : SC × SC → ℝ), @ite _ (@Eq (Fin (N + 2)) t 0) i X Y = Y := fun i X Y => if_neg ht
    refine Eq.trans ?_ (congrFun (a _ _ _) _).symm
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    exact congrArg (fun y => step Z β φ (V t, W, y)) (if_neg ht)

open Classical in
/-- **Nonnegative numbers with characters**, for all even numbers of steps. -/
theorem exists_family [Fintype A] (hβ : 0 ≤ β) (φ : Mag A) : ∃ (ι : Type) (μ : ι → ℝ) (χ : ι → AddChar (Fin 3 → A) ℂ), (∀ i, 0 ≤ μ i) ∧
    ∀ (j n : ℕ) [NeZero n], 1 ≤ j → 2 * j = n → ∀ k, HasSum (fun i => χ i k * ((μ i ^ j : ℝ) : ℂ))
      ((∫ U, ∏ t : ZMod n, step Z β φ (sliceV U t, sliceW U t, if t = 0 then shift Z k (sliceV U (t + 1)) else sliceV U (t + 1)) ∂(haarConfigG G (Site := RTorus n S)) : ℝ) : ℂ) := by
  let T : SliceHilbertG G S →L[ℂ] SliceHilbertG G S := trOp Z hβ φ
  have hT : ContinuousLinearMap.adjoint T = T := kOp_adjoint _ _ (ker_symm Z φ)
  have e : T ^ 2 = ContinuousLinearMap.adjoint T ∘L T := by rw [hT, pow_two]; rfl
  have pos : (T ^ 2).IsPositive := by rw [e]; exact ContinuousLinearMap.isPositive_adjoint_comp_self T
  have cpt : IsCompactOperator (T ^ 2 : SliceHilbertG G S →L[ℂ] SliceHilbertG G S) := by
    have h : IsCompactOperator T := kOp_compact _ _
    have h2 := h.comp_clm T
    rw [pow_two]; exact h2
  obtain ⟨ι, b, μ, χ, m0, hb, hχ⟩ := exists_joint_basis (rep_shiftC Z) (T ^ 2) cpt pos fun k => (shiftC_comm Z hβ φ k).pow_right 2
  exact ⟨ι, μ, χ, m0, fun j n _ hj hn k => hasSum_twisted Z hβ φ b hb hχ hn (by omega) k⟩

end YangMills.LocalClause

#print axioms YangMills.LocalClause.hasSum_twisted
#print axioms YangMills.LocalClause.exists_family
