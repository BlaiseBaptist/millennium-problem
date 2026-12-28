import YangMills.TrackWC.Hodge
import YangMills.TrackWC.Gauss

/-!
# Track WC, part 20: from the axial gauge to the Laplacian

`split_links`: Lebesgue measure on link functions in the coordinates `Y + dφ + a`, `Y` in the axial gauge, `φ 0 = 0`,
`a` constant; the Jacobian is the number of sites. `AN1_eq`: the Gaussian constant of the axial gauge is
`√V (2π)^(3(V-1)/2) / det' Δ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Matrix YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.R5 YangMills.TrackE
open scoped ENNReal

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Tree links. -/
abbrev TL (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] := {ℓ : Link (QTorus N) // Tree ℓ}
/-- Sites other than the origin. -/
abbrev S0 (N : Fin 4 → ℕ) := {x : QTorus N // x ≠ 0}

theorem add_one_ne {n : ℕ} {a : ZMod n} (h : a ≠ -1) : a + 1 ≠ 0 := fun e => h (eq_neg_of_add_eq_zero_left e)

theorem tree_end_ne {ℓ : Link (QTorus N)} (h : Tree ℓ) : qshift ℓ.site ℓ.dir ≠ 0 := fun e => by
  have := congrFun e ℓ.dir
  rw [qshift_same] at this
  exact add_one_ne h.2 this

theorem tree_bij : Function.Bijective fun ℓ : TL N => (⟨qshift ℓ.1.site ℓ.1.dir, tree_end_ne ℓ.2⟩ : S0 N) := by
  constructor
  · rintro ⟨⟨x, μ⟩, hx⟩ ⟨⟨y, ν⟩, hy⟩ h
    have h1 : qshift x μ = qshift y ν := congrArg Subtype.val h
    have key : ∀ (x y : QTorus N) (μ ν : Fin 4), Tree ⟨x, μ⟩ → Tree ⟨y, ν⟩ → qshift x μ = qshift y ν → ¬ μ < ν :=
      fun x y μ ν hx hy h1 hlt => by
        have h2 := congrFun h1 μ
        rw [qshift_same, qshift_ne _ hlt.ne, show y μ = 0 from hy.1 μ hlt] at h2
        exact add_one_ne hx.2 h2
    have hμ : μ = ν := le_antisymm (not_lt.1 (key y x ν μ hy hx h1.symm)) (not_lt.1 (key x y μ ν hx hy h1))
    subst hμ
    have : x = y := by rw [← back_qshift x μ, h1, back_qshift]
    subst this; rfl
  · rintro ⟨x, hx⟩
    obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hx
    obtain ⟨ν, _, h1, h2⟩ := exists_least (P := fun _ => True) ⟨μ, trivial, hμ⟩
    refine ⟨⟨⟨back x ν, ν⟩, fun κ hκ => ?_, ?_⟩, Subtype.ext (qshift_back x ν)⟩
    · dsimp only at hκ ⊢; rw [back_ne x hκ.ne]; exact h2 κ hκ trivial
    · dsimp only; rw [back_same]; exact sub_one_ne h1

/-- A tree link is determined by its end. -/
def tE (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : TL N ≃ S0 N := Equiv.ofBijective _ tree_bij

/-- Extension by `0` to the origin. -/
def ex0 (ψ : S0 N → ℝ) (x : QTorus N) : ℝ := if h : x = 0 then 0 else ψ ⟨x, h⟩

theorem ex0_zero (ψ : S0 N → ℝ) : ex0 ψ 0 = 0 := dif_pos rfl
theorem ex0_ne (ψ : S0 N → ℝ) (x : S0 N) : ex0 ψ x.1 = ψ x := dif_neg x.2
theorem ex0_res {φ : QTorus N → ℝ} (h : φ 0 = 0) : ex0 (fun x : S0 N => φ x.1) = φ := by
  funext x
  unfold ex0; split_ifs with hx
  · rw [hx, h]
  · rfl
theorem ex0_add (ψ χ : S0 N → ℝ) : ex0 (ψ + χ) = ex0 ψ + ex0 χ := by
  funext x; rw [Pi.add_apply]; unfold ex0; split_ifs <;> simp
theorem measurable_ex0 (x : QTorus N) : Measurable fun ψ : S0 N → ℝ => ex0 ψ x := by
  unfold ex0; split_ifs
  · exact measurable_const
  · exact measurable_pi_apply _

/-- The start of the tree link ending at `x`. -/
def par (x : S0 N) : QTorus N := ((tE N).symm x).1.site

theorem par_spec (x : S0 N) : qshift (par x) ((tE N).symm x).1.dir = x.1 :=
  congrArg Subtype.val ((tE N).apply_symm_apply x)

theorem par_lt (x : S0 N) : ht (fun _ => True) (par x) < ht (fun _ => True) x.1 := by
  have h := par_spec x
  set μ := ((tE N).symm x).1.dir
  have h1 : par x = back x.1 μ := by rw [← h, back_qshift]
  rw [h1]
  refine ht_back_lt trivial ?_
  rw [← h, qshift_same]
  exact add_one_ne ((tE N).symm x).2.2

/-- Differences along the tree. -/
def Bm (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Matrix (S0 N) (S0 N) ℝ :=
  Matrix.of fun x y => (if x = y then 1 else 0) - if par x = y.1 then 1 else 0

theorem Bm_mulVec (ψ : S0 N → ℝ) (x : S0 N) : (Bm N *ᵥ ψ) x = ψ x - ex0 ψ (par x) := by
  simp only [Matrix.mulVec, dotProduct, Bm, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib]
  congr 1
  · simp
  · by_cases h : par x = 0
    · rw [h, ex0_zero]
      exact Finset.sum_eq_zero fun y _ => if_neg fun e => y.2 e.symm
    · rw [Finset.sum_eq_single (⟨par x, h⟩ : S0 N)]
      · rw [if_pos rfl]; exact (ex0_ne ψ ⟨par x, h⟩).symm
      · intro y _ hy; exact if_neg fun e => hy (Subtype.ext e.symm)
      · simp

theorem det_Bm : (Bm N).det = 1 := by
  have ht' : ∀ x y : S0 N, ht (fun _ => True) x.1 ≤ ht (fun _ => True) y.1 → x ≠ y → Bm N x y = 0 :=
    fun x y h hne => by
      have h1 : par x ≠ y.1 := fun e => by have := par_lt x; rw [e] at this; omega
      simp [Bm, hne, h1]
  have hB : (Bm N).BlockTriangular fun x => OrderDual.toDual (ht (fun _ => True) x.1) := fun x y h =>
    ht' x y (le_of_lt h) fun e => by subst e; exact lt_irrefl _ h
  rw [hB.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : (Bm N).toSquareBlock (fun x => OrderDual.toDual (ht (fun _ => True) x.1)) a = 1 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      have h1 : par x ≠ x.1 := fun e => by have := par_lt x; rw [e] at this; omega
      simp [Bm, h1]
    · rw [if_neg fun e => hxy (congrArg Subtype.val e)]
      exact ht' x y (le_of_eq (OrderDual.toDual.injective (hx.trans hy.symm))) hxy
  rw [this, Matrix.det_one]

/-- **The tree links as differences of a function on the sites.** -/
theorem lintegral_tree {F : (TL N → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t = ∫⁻ ψ : S0 N → ℝ, F fun ℓ => gr (ex0 ψ) ℓ.1 := by
  have h1 := (volume_measurePreserving_piCongrLeft (fun _ : TL N => ℝ) (tE N).symm).lintegral_comp hF
  rw [← h1]
  have hm : Measurable fun s : S0 N → ℝ => F (MeasurableEquiv.piCongrLeft (fun _ : TL N => ℝ) (tE N).symm s) :=
    hF.comp (MeasurableEquiv.measurable _)
  have h2 := lintegral_det (Bm N) (by rw [det_Bm]; exact one_ne_zero) hm
  rw [det_Bm, abs_one, inv_one, ENNReal.ofReal_one, one_mul] at h2
  rw [← h2]
  refine lintegral_congr fun ψ => ?_
  congr 1
  funext ℓ
  obtain ⟨x, rfl⟩ := (tE N).symm.surjective ℓ
  have e : MeasurableEquiv.piCongrLeft (fun _ : TL N => ℝ) (tE N).symm (Bm N *ᵥ ψ) ((tE N).symm x) =
      (Bm N *ᵥ ψ) x := Equiv.piCongrLeft_apply_apply (fun _ : TL N => ℝ) (tE N).symm (Bm N *ᵥ ψ) x
  have e2 : gr (ex0 ψ) ((tE N).symm x).1 = ex0 ψ x.1 - ex0 ψ (par x) := congrArg (fun y => ex0 ψ y - _) (par_spec x)
  rw [e, Bm_mulVec, e2, ex0_ne]

/-- The linear function `x ↦ Σ a_μ x_μ`. -/
def lf (a : Fin 4 → ℝ) (x : QTorus N) : ℝ := ∑ μ, a μ * (x μ).val

theorem gr_lf (a : Fin 4 → ℝ) (ℓ : Link (QTorus N)) :
    gr (lf a) ℓ = a ℓ.dir - if Wrap ℓ then N ℓ.dir * a ℓ.dir else 0 := by
  unfold gr lf
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ℓ.dir]
  · rw [qshift_same, val_add_one]
    unfold Wrap
    split_ifs <;> ring
  · intro ν _ hν; rw [qshift_ne _ hν]; ring
  · simp

theorem gr_add (φ χ : QTorus N → ℝ) (ℓ : Link (QTorus N)) : gr (φ + χ) ℓ = gr φ ℓ + gr χ ℓ := by
  simp only [gr, Pi.add_apply]; ring

theorem measurable_gr (ℓ : Link (QTorus N)) : Measurable fun ψ : S0 N → ℝ => gr (ex0 ψ) ℓ :=
  (measurable_ex0 _).sub (measurable_ex0 _)

/-- **New coordinates on the link functions.** -/
theorem split_links {F : (Link (QTorus N) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z = ENNReal.ofReal (nV N) * ∫⁻ a : Fin 4 → ℝ, ∫⁻ ψ : S0 N → ℝ, ∫⁻ v : Off N → ℝ,
      F fun ℓ => cfg 0 0 v ℓ + gr (ex0 ψ) ℓ + a ℓ.dir := by
  have hV := nV_pos (N := N)
  -- measurability in all variables
  have hcT : Measurable fun p : ((TL N → ℝ) × (Fin 4 → ℝ)) × (Off N → ℝ) => cfgT p.1.1 p.1.2 p.2 := by
    refine measurable_pi_lambda _ fun ℓ => ?_
    unfold cfgT; split_ifs
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
    · exact (measurable_pi_apply _).comp measurable_snd
  have hFT := hF.comp hcT
  have hm2 : Measurable fun p : (TL N → ℝ) × (Fin 4 → ℝ) => ∫⁻ v : Off N → ℝ, F (cfgT p.1 p.2 v) :=
    Measurable.lintegral_prod_right' hFT
  have hm1 : Measurable fun t : TL N → ℝ => ∫⁻ h : Fin 4 → ℝ, ∫⁻ v : Off N → ℝ, F (cfgT t h v) :=
    Measurable.lintegral_prod_right' hm2
  -- the wrapping part
  let K : (S0 N → ℝ) → (Fin 4 → ℝ) → (Off N → ℝ) → Link (QTorus N) → ℝ := fun ψ a v ℓ =>
    cfg 0 0 v ℓ + gr (ex0 ψ) ℓ + if Wrap ℓ then N ℓ.dir * a ℓ.dir else 0
  have hKm : Measurable fun p : ((S0 N → ℝ) × (Fin 4 → ℝ)) × (Off N → ℝ) => K p.1.1 p.1.2 p.2 := by
    refine measurable_pi_lambda _ fun ℓ => ?_
    refine Measurable.add (Measurable.add ?_ ((measurable_gr ℓ).comp (measurable_fst.comp measurable_fst))) ?_
    · unfold cfg; split_ifs
      · exact measurable_const
      · exact measurable_const
      · exact (measurable_pi_apply _).comp measurable_snd
    · split_ifs
      · exact ((measurable_pi_apply ℓ.dir).comp (measurable_snd.comp measurable_fst)).const_mul _
      · exact measurable_const
  have e1 : ∫⁻ z, F z = ∫⁻ t : TL N → ℝ, ∫⁻ h : Fin 4 → ℝ, ∫⁻ v : Off N → ℝ, F (cfgT t h v) :=
    lintegral_split (volume : Measure ℝ) hF
  have e2 : ∀ ψ : S0 N → ℝ, ∫⁻ h : Fin 4 → ℝ, ∫⁻ v : Off N → ℝ, F (cfgT (fun ℓ => gr (ex0 ψ) ℓ.1) h v) =
      ENNReal.ofReal (nV N) * ∫⁻ a : Fin 4 → ℝ, ∫⁻ v : Off N → ℝ, F (K ψ a v) := fun ψ => by
    set H : (Fin 4 → ℝ) → ℝ≥0∞ := fun h => ∫⁻ v : Off N → ℝ, F (cfgT (fun ℓ => gr (ex0 ψ) ℓ.1) h v) with hH
    have hHm : Measurable H := hm2.comp measurable_prodMk_left
    let c : Fin 4 → ℝ := fun μ => gr (ex0 ψ) (sp N μ)
    have t1 : ∫⁻ h, H h = ∫⁻ h, H (h + c) := (lintegral_add_right_eq_self H c).symm
    have hdet : (Matrix.diagonal fun μ : Fin 4 => (N μ : ℝ)).det = nV N := by rw [Matrix.det_diagonal, nV_eq]
    have t2 := lintegral_det (Matrix.diagonal fun μ : Fin 4 => (N μ : ℝ)) (by rw [hdet]; exact hV.ne')
      (hHm.comp (measurable_add_const c))
    rw [hdet, abs_of_pos hV] at t2
    have t3 : ∫⁻ h, H (h + c) = ENNReal.ofReal (nV N) *
        ∫⁻ a, H ((Matrix.diagonal fun μ : Fin 4 => (N μ : ℝ)) *ᵥ a + c) := by
      have t2' : ∫⁻ a, H ((Matrix.diagonal fun μ : Fin 4 => (N μ : ℝ)) *ᵥ a + c) =
        ENNReal.ofReal (nV N : ℝ)⁻¹ * ∫⁻ h, H (h + c) := t2
      rw [t2', ← mul_assoc, ← ENNReal.ofReal_mul hV.le, mul_inv_cancel₀ hV.ne', ENNReal.ofReal_one, one_mul]
    rw [show ∫⁻ h, H h = _ from t1.trans t3]
    congr 1
    refine lintegral_congr fun a => ?_
    simp only [hH]
    rw [← lintegral_add_right_eq_self _ fun ℓ : Off N => gr (ex0 ψ) ℓ.1 + if Wrap ℓ.1 then N ℓ.1.dir * a ℓ.1.dir else 0]
    refine lintegral_congr fun v => ?_
    congr 1
    funext ℓ
    simp only [K]
    unfold cfgT cfg
    split_ifs with h1 h2 h3 h4 h5
    · exact absurd h2 h1.not_wrap
    · ring
    · rw [Pi.add_apply, Matrix.mulVec_diagonal]
      simp only [c]
      rw [← spec_iff.1 h3, Pi.zero_apply]; ring
    · exact absurd h3.wrap h4
    · rw [Pi.add_apply]
      dsimp only
      rw [if_pos h5]; ring
    · rw [Pi.add_apply]
      dsimp only
      rw [if_neg h5]; ring
  have hKm2 : Measurable fun p : (S0 N → ℝ) × (Fin 4 → ℝ) => ∫⁻ v : Off N → ℝ, F (K p.1 p.2 v) :=
    Measurable.lintegral_prod_right' (hF.comp hKm)
  rw [e1, lintegral_tree hm1]
  simp only [e2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hKm2.aemeasurable]
  congr 1
  refine lintegral_congr fun a => ?_
  rw [← lintegral_add_right_eq_self (fun ψ : S0 N → ℝ => ∫⁻ v : Off N → ℝ, F (K ψ a v)) fun x => lf a x.1]
  refine lintegral_congr fun ψ => lintegral_congr fun v => ?_
  congr 1
  funext ℓ
  simp only [K]
  rw [ex0_add, gr_add, ex0_res (φ := lf a) (by simp [lf]), gr_lf]
  ring

/-! ## Evaluation -/

/-- The scalar Gaussian form. -/
def Q1 (v : Off N → ℝ) : ℝ := ∑ p, dY (cfg 0 0 v) p ^ 2

variable (N) in
/-- The scalar Gaussian constant. -/
def AN1 : ℝ≥0∞ := ∫⁻ v : Off N → ℝ, ex (-(1 / 2 * Q1 v))

theorem measurable_cfg1 (ℓ : Link (QTorus N)) : Measurable fun v : Off N → ℝ => cfg (0 : ℝ) 0 v ℓ := by
  unfold cfg; split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact measurable_pi_apply _

theorem measurable_Q1 : Measurable (Q1 : (Off N → ℝ) → ℝ) := by
  unfold Q1 dY
  exact Finset.measurable_fun_sum _ fun p _ => ((((measurable_cfg1 _).add (measurable_cfg1 _)).sub
    (measurable_cfg1 _)).sub (measurable_cfg1 _)).pow_const 2

theorem AN_eq_cube : AN N = AN1 N ^ 3 := by
  have h := lintegral_comps (κ := Off N) (τ := Fin 3) (F := fun _ v => ex (-(1 / 2 * Q1 v)))
    fun _ => measurable_ex.comp (measurable_Q1.const_mul _).neg
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [AN, AN1, ← h]
  refine lintegral_congr fun z => ?_
  rw [← ex_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  congr 2
  unfold Q0 Q1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [nsq]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have e : ∀ ℓ : Link (QTorus N), cfg (0 : V3) 0 z ℓ i = cfg (0 : ℝ) 0 (fun k => z k i) ℓ := fun ℓ => by
    unfold cfg; split_ifs <;> rfl
  simp only [dY, Pi.sub_apply, Pi.add_apply, e]

variable (N) in
/-- The gauge volume. -/
def Kc : ℝ≥0∞ := ∫⁻ ψ : S0 N → ℝ, ex (-(1 / 2 * ∑ x, lap (ex0 ψ) x ^ 2))

theorem lap_add (φ χ : QTorus N → ℝ) (x : QTorus N) : lap (φ + χ) x = lap φ x + lap χ x := by
  unfold lap; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring

/-- The gauge volume does not depend on the field. -/
theorem Kc_shift {g : QTorus N → ℝ} (hg : ∑ x, g x = 0) :
    ∫⁻ ψ : S0 N → ℝ, ex (-(1 / 2 * ∑ x, (g x + lap (ex0 ψ) x) ^ 2)) = Kc N := by
  obtain ⟨φ, h0, hφ⟩ := poisson g hg
  rw [Kc, ← lintegral_add_right_eq_self (fun ψ : S0 N → ℝ => ex (-(1 / 2 * ∑ x, lap (ex0 ψ) x ^ 2))) fun x => φ x.1]
  refine lintegral_congr fun ψ => ?_
  simp only [ex0_add, ex0_res h0, lap_add, hφ, add_comm]

/-- Width of one constant mode. -/
def rV (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ≥0∞ := ENNReal.ofReal √(Real.pi / (nV N / 2))

theorem rV_ne_top : rV N ≠ ∞ := ENNReal.ofReal_ne_top

theorem mode_int (s : ℝ) : ∫⁻ a : ℝ, ex (-(1 / 2 * (nV N * (a + s) ^ 2))) = rV N := by
  rw [rV, ← gauss1 (by have := nV_pos (N := N); positivity) s]
  refine lintegral_congr fun a => ?_
  congr 1; ring

theorem mode_int4 (t : Fin 4 → ℝ) :
    ∫⁻ a : Fin 4 → ℝ, ∏ μ, ex (-(1 / 2 * (nV N * (a μ + t μ) ^ 2))) = rV N ^ 4 := by
  have := lintegral_pi_prod (ι := Fin 4) (volume : Measure ℝ)
    (f := fun μ a => ex (-(1 / 2 * (nV N * (a + t μ) ^ 2)))) fun μ => measurable_ex.comp (by fun_prop)
  simp only [mode_int, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem measurable_lap (x : QTorus N) : Measurable fun ψ : S0 N → ℝ => lap (ex0 ψ) x := by
  unfold lap
  exact Finset.measurable_fun_sum _ fun μ _ => (((measurable_ex0 _).const_mul 2).sub (measurable_ex0 _)).sub
    (measurable_ex0 _)

/-- **`Kc` through the determinant.** -/
theorem Kc_eq : Kc N * rV N = ENNReal.ofReal ((Am N).det⁻¹ * tp ^ nV N) := by
  have hV := nV_pos (N := N)
  have h1 := gauss_lin (Am N) det_Am_pos.ne'
  rw [abs_of_pos det_Am_pos] at h1
  rw [show nV N = Fintype.card (QTorus N) from rfl, ← h1]
  simp only [sq_Am]
  -- split off the value at the origin
  let G : (QTorus N → ℝ) → ℝ≥0∞ := fun φ => ex (-(1 / 2 * (∑ x, lap φ x ^ 2 + (∑ x, φ x) ^ 2 / nV N)))
  have hGm : Measurable G := by
    refine measurable_ex.comp (Measurable.neg (Measurable.const_mul ?_ _))
    unfold lap
    fun_prop
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : QTorus N => ℝ) fun x => x = 0
  have he : MeasurePreserving e volume volume := by
    convert volume_preserving_piEquivPiSubtypeProd (fun _ : QTorus N => ℝ) fun x => x = 0 <;> rfl
  have h2 : ∫⁻ φ, G φ = ∫⁻ q : ({x : QTorus N // x = 0} → ℝ) × (S0 N → ℝ), G (e.symm q) :=
    (he.symm.lintegral_comp hGm).symm
  have hval : ∀ (u : {x : QTorus N // x = 0} → ℝ) (ψ : S0 N → ℝ),
      e.symm (u, ψ + fun _ => u ⟨0, rfl⟩) = fun x => ex0 ψ x + u ⟨0, rfl⟩ := fun u ψ => by
    funext x
    show (if h : x = 0 then u ⟨x, h⟩ else (ψ + fun _ => u ⟨0, rfl⟩ : S0 N → ℝ) ⟨x, h⟩) = _
    unfold ex0
    split_ifs with hx
    · subst hx; rw [zero_add]
    · rfl
  have hG2 : ∀ (c : ℝ) (ψ : S0 N → ℝ), G (fun x => ex0 ψ x + c) =
      ex (-(1 / 2 * ∑ x, lap (ex0 ψ) x ^ 2)) * ex (-(1 / 2 * (nV N * (c + (∑ x, ex0 ψ x) / nV N) ^ 2))) := fun c ψ => by
    simp only [G]
    rw [← ex_add]
    congr 1
    have e1 : ∀ x, lap (fun x => ex0 ψ x + c) x = lap (ex0 ψ) x := fun x => by
      unfold lap; exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ x, (ex0 ψ x + c) = ∑ x, ex0 ψ x + nV N * c := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
    simp only [e1, e2]
    field_simp; ring
  have hsm : Measurable fun ψ : S0 N → ℝ => ∑ x, ex0 ψ x := Finset.measurable_fun_sum _ fun x _ => measurable_ex0 x
  have h3 : ∫⁻ q : ({x : QTorus N // x = 0} → ℝ) × (S0 N → ℝ), G (e.symm q) =
      ∫⁻ u : {x : QTorus N // x = 0} → ℝ, ∫⁻ ψ : S0 N → ℝ,
        ex (-(1 / 2 * ∑ x, lap (ex0 ψ) x ^ 2)) *
          ex (-(1 / 2 * (nV N * (u ⟨0, rfl⟩ + (∑ x, ex0 ψ x) / nV N) ^ 2))) := by
    refine (lintegral_prod _ (hGm.comp e.symm.measurable).aemeasurable).trans ?_
    refine lintegral_congr fun u => ?_
    show ∫⁻ ψ : S0 N → ℝ, G (e.symm (u, ψ)) = _
    rw [← lintegral_add_right_eq_self (fun ψ : S0 N → ℝ => G (e.symm (u, ψ))) fun _ => u ⟨0, rfl⟩]
    refine lintegral_congr fun ψ => ?_
    rw [hval, hG2]
  have hM : Measurable fun p : ({x : QTorus N // x = 0} → ℝ) × (S0 N → ℝ) =>
      ex (-(1 / 2 * ∑ x, lap (ex0 p.2) x ^ 2)) *
        ex (-(1 / 2 * (nV N * (p.1 ⟨0, rfl⟩ + (∑ x, ex0 p.2 x) / nV N) ^ 2))) := by
    refine Measurable.mul (measurable_ex.comp (Measurable.neg (Measurable.const_mul ?_ _)))
      (measurable_ex.comp (Measurable.neg (Measurable.const_mul (Measurable.const_mul (Measurable.pow_const ?_ 2) _) _)))
    · exact Finset.measurable_fun_sum _ fun x _ => ((measurable_lap x).comp measurable_snd).pow_const 2
    · exact ((measurable_pi_apply _).comp measurable_fst).add ((hsm.comp measurable_snd).div_const _)
  have h4 : ∀ s : ℝ, ∫⁻ u : {x : QTorus N // x = 0} → ℝ, ex (-(1 / 2 * (nV N * (u ⟨0, rfl⟩ + s) ^ 2))) = rV N :=
    fun s => by
      rw [← mode_int (N := N) s]
      have hu := volume_preserving_funUnique {x : QTorus N // x = 0} ℝ
      have := hu.lintegral_comp (f := fun a : ℝ => ex (-(1 / 2 * (nV N * (a + s) ^ 2))))
        (measurable_ex.comp (by fun_prop))
      rw [← this]
      refine lintegral_congr fun u => ?_
      have : (MeasurableEquiv.funUnique {x : QTorus N // x = 0} ℝ) u = u ⟨0, rfl⟩ :=
        congrArg u (Subsingleton.elim _ _)
      rw [this]
  show _ = ∫⁻ φ, G φ
  rw [h2, h3, lintegral_lintegral_swap hM.aemeasurable, Kc]
  have h5 : ∀ ψ : S0 N → ℝ, ∫⁻ u : {x : QTorus N // x = 0} → ℝ, ex (-(1 / 2 * ∑ x, lap (ex0 ψ) x ^ 2)) *
      ex (-(1 / 2 * (nV N * (u ⟨0, rfl⟩ + (∑ x, ex0 ψ x) / nV N) ^ 2))) =
        ex (-(1 / 2 * ∑ x, lap (ex0 ψ) x ^ 2)) * rV N := fun ψ => by
    rw [lintegral_const_mul' _ _ (ex_ne_top _), h4]
  simp only [h5]
  rw [lintegral_mul_const' _ _ rV_ne_top]

/-- Links as pairs. -/
def lkE (N : Fin 4 → ℕ) : Link (QTorus N) ≃ Fin 4 × QTorus N where
  toFun ℓ := (ℓ.dir, ℓ.site)
  invFun q := ⟨q.2, q.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The gauge fixed integral, diagonal form. -/
theorem Sz_int : ∫⁻ z : Link (QTorus N) → ℝ, ex (-(1 / 2 * Sz z)) =
    ENNReal.ofReal ((√(Am N).det)⁻¹ * tp ^ nV N) ^ 4 := by
  have hm : Measurable fun y : QTorus N → ℝ => ex (-(1 / 2 * (y ⬝ᵥ Am N *ᵥ y))) := by
    refine measurable_ex.comp (Measurable.neg (Measurable.const_mul ?_ _))
    simp only [form_Am]; fun_prop
  have h := lintegral_curry (lkE N) (F := fun _ => fun y => ex (-(1 / 2 * (y ⬝ᵥ Am N *ᵥ y)))) fun _ => hm
  rw [gauss_form _ Am_posDef, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [nV, ← h]
  refine lintegral_congr fun z => ?_
  rw [← ex_sum, Sz_diag, Finset.sum_neg_distrib, ← Finset.mul_sum]; rfl

/-- The gauge fixed integral, axial form. -/
theorem Sz_int' : ∫⁻ z : Link (QTorus N) → ℝ, ex (-(1 / 2 * Sz z)) =
    ENNReal.ofReal (nV N) * (AN1 N * Kc N * rV N ^ 4) := by
  have hFm : Measurable fun z : Link (QTorus N) → ℝ => ex (-(1 / 2 * Sz z)) := by
    refine measurable_ex.comp (Measurable.neg (Measurable.const_mul ?_ _))
    unfold Sz dY dv cmp; fun_prop
  rw [split_links hFm]
  congr 1
  simp only [Sz_gauge]
  let s : (Off N → ℝ) → Fin 4 → ℝ := fun v μ => (∑ x, cmp (cfg 0 0 v) μ x) / nV N
  have e1 : ∀ (a : Fin 4 → ℝ) (ψ : S0 N → ℝ) (v : Off N → ℝ),
      ex (-(1 / 2 * (∑ p, dY (cfg 0 0 v) p ^ 2 + ∑ x, (dv (cfg 0 0 v) x + lap (ex0 ψ) x) ^ 2 +
        ∑ μ, nV N * (a μ + (∑ x, cmp (cfg 0 0 v) μ x) / nV N) ^ 2))) =
      (ex (-(1 / 2 * Q1 v)) * ∏ μ, ex (-(1 / 2 * (nV N * (a μ + s v μ) ^ 2)))) *
        ex (-(1 / 2 * ∑ x, (dv (cfg 0 0 v) x + lap (ex0 ψ) x) ^ 2)) := fun a ψ v => by
    rw [← ex_sum, ← ex_add, ← ex_add]
    congr 1
    change -(1 / 2 * (∑ p, dY (cfg 0 0 v) p ^ 2 + ∑ x, (dv (cfg 0 0 v) x + lap (ex0 ψ) x) ^ 2 +
      ∑ μ, nV N * (a μ + s v μ) ^ 2)) = _
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Q1]
    ring
  have hdvm : ∀ x, Measurable fun v : Off N → ℝ => dv (cfg 0 0 v) x := fun x =>
    Finset.measurable_fun_sum _ fun μ _ => (measurable_cfg1 _).sub (measurable_cfg1 _)
  have hsm : ∀ μ, Measurable fun v : Off N → ℝ => s v μ := fun μ =>
    (Finset.measurable_fun_sum _ fun x _ => measurable_cfg1 _).div_const _
  have hprod : Measurable fun q : (Fin 4 → ℝ) × (Off N → ℝ) =>
      ∏ μ, ex (-(1 / 2 * (nV N * (q.1 μ + s q.2 μ) ^ 2))) :=
    Finset.measurable_fun_prod _ fun μ _ => measurable_ex.comp (Measurable.neg (Measurable.const_mul
      (Measurable.const_mul ((((measurable_pi_apply μ).comp measurable_fst).add
        ((hsm μ).comp measurable_snd)).pow_const 2) _) _))
  have hQ : Measurable fun v : Off N → ℝ => ex (-(1 / 2 * Q1 v)) := measurable_ex.comp (measurable_Q1.const_mul _).neg
  simp only [e1]
  have e2 : ∀ a : Fin 4 → ℝ, ∫⁻ ψ : S0 N → ℝ, ∫⁻ v : Off N → ℝ,
      (ex (-(1 / 2 * Q1 v)) * ∏ μ, ex (-(1 / 2 * (nV N * (a μ + s v μ) ^ 2)))) *
        ex (-(1 / 2 * ∑ x, (dv (cfg 0 0 v) x + lap (ex0 ψ) x) ^ 2)) =
      ∫⁻ v : Off N → ℝ, (ex (-(1 / 2 * Q1 v)) * ∏ μ, ex (-(1 / 2 * (nV N * (a μ + s v μ) ^ 2)))) * Kc N := fun a => by
    have hm : Measurable fun p : (S0 N → ℝ) × (Off N → ℝ) =>
        (ex (-(1 / 2 * Q1 p.2)) * ∏ μ, ex (-(1 / 2 * (nV N * (a μ + s p.2 μ) ^ 2)))) *
          ex (-(1 / 2 * ∑ x, (dv (cfg 0 0 p.2) x + lap (ex0 p.1) x) ^ 2)) := by
      refine Measurable.mul ((hQ.comp measurable_snd).mul
        (hprod.comp (measurable_const.prodMk measurable_snd))) ?_
      refine measurable_ex.comp (Measurable.neg (Measurable.const_mul ?_ _))
      exact Finset.measurable_fun_sum _ fun x _ => (((hdvm x).comp measurable_snd).add
        ((measurable_lap x).comp measurable_fst)).pow_const 2
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun v => ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ex_ne_top _) (ENNReal.prod_ne_top fun _ _ => ex_ne_top _)),
      Kc_shift (sum_dv _)]
  simp only [e2]
  have hm3 : Measurable fun q : (Fin 4 → ℝ) × (Off N → ℝ) =>
      (ex (-(1 / 2 * Q1 q.2)) * ∏ μ, ex (-(1 / 2 * (nV N * (q.1 μ + s q.2 μ) ^ 2)))) * Kc N :=
    ((hQ.comp measurable_snd).mul hprod).mul_const _
  rw [lintegral_lintegral_swap hm3.aemeasurable]
  have e3 : ∀ v : Off N → ℝ, ∫⁻ a : Fin 4 → ℝ,
      (ex (-(1 / 2 * Q1 v)) * ∏ μ, ex (-(1 / 2 * (nV N * (a μ + s v μ) ^ 2)))) * Kc N =
        ex (-(1 / 2 * Q1 v)) * (rV N ^ 4 * Kc N) := fun v => by
    have hpm : Measurable fun a : Fin 4 → ℝ => ∏ μ, ex (-(1 / 2 * (nV N * (a μ + s v μ) ^ 2))) :=
      Finset.measurable_fun_prod _ fun μ _ => measurable_ex.comp (by fun_prop)
    have h1 := lintegral_const_mul' (μ := (volume : Measure (Fin 4 → ℝ))) (ex (-(1 / 2 * Q1 v)))
      (fun a : Fin 4 → ℝ => ∏ μ, ex (-(1 / 2 * (nV N * (a μ + s v μ) ^ 2)))) (ex_ne_top _)
    rw [mode_int4] at h1
    rw [← mul_assoc, ← h1]
    exact lintegral_mul_const _ (hpm.const_mul _)
  simp only [e3]
  rw [lintegral_mul_const _ hQ, ← AN1]; ring

/-- **The Gaussian constant of the axial gauge.** -/
theorem AN1_eq : AN1 N = ENNReal.ofReal (√(nV N) * (Am N).det⁻¹ * (tp ^ (3 * nV N) / tp ^ 3)) := by
  have hV := nV_pos (N := N)
  have hD := det_Am_pos (N := N)
  have ht := tp_pos
  have h := Sz_int.symm.trans (Sz_int' (N := N))
  have hr : rV N = ENNReal.ofReal (tp / √(nV N)) := by
    rw [rV, tp, ← Real.sqrt_div' _ hV.le]; congr 2; field_simp
  have e : AN1 N * Kc N * rV N ^ 4 = AN1 N * ((Kc N * rV N) * rV N ^ 3) := by ring
  have hsV : 0 < √(nV N : ℝ) := Real.sqrt_pos.2 hV
  have hsD : 0 < √(Am N).det := Real.sqrt_pos.2 hD
  rw [e, Kc_eq, hr, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← ENNReal.ofReal_mul hV.le] at h
  set c := (nV N : ℝ) * ((Am N).det⁻¹ * tp ^ nV N * (tp / √(nV N)) ^ 3) with hc
  have hc0 : 0 < c := by positivity
  have h2 : AN1 N = ENNReal.ofReal (((√(Am N).det)⁻¹ * tp ^ nV N) ^ 4) * ENNReal.ofReal c⁻¹ := by
    rw [h, mul_assoc, ← ENNReal.ofReal_mul hc0.le, mul_inv_cancel₀ hc0.ne', ENNReal.ofReal_one, mul_one]
  rw [h2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have q1 : √(Am N).det ^ 4 = (Am N).det ^ 2 := by
    rw [show √(Am N).det ^ 4 = (√(Am N).det ^ 2) ^ 2 by ring, Real.sq_sqrt hD.le]
  have q2 : √(nV N : ℝ) ^ 3 = nV N * √(nV N : ℝ) := by
    rw [show √(nV N : ℝ) ^ 3 = √(nV N : ℝ) ^ 2 * √(nV N : ℝ) by ring, Real.sq_sqrt hV.le]
  rw [hc, mul_pow, inv_pow, q1, div_pow, q2, ← pow_mul, mul_comm (nV N) 4]
  have q3 : tp ^ (4 * nV N) = tp ^ (3 * nV N) * tp ^ nV N := by rw [← pow_add]; congr 1; ring
  rw [q3]
  field_simp

end YangMills.TrackWC
