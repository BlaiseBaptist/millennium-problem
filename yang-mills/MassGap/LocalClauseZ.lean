import MassGap.LocalClauseSlice
import MassGap.BridgeOperator
import MassGap.NeutralCover
import MassGap.LocalClause

/-! # Partition functions with a twist by the centre

**The mass gap is not proved.** `Z` is a finite abelian group `A` in the centre of the gauge group. `twPart Z haar β φ L` is the partition function on the torus with the sides `L` where the plaquettes on the sheet
of the flux `φ` are multiplied by the centre. These are integrals over the group itself. No cover and no smoothness is used.

* `twPart_act`: a permutation of the axes permutes the fluxes;
* `exp_cut`: the weight as a product over the steps along axis `0`. The electric flux is a shift after the first step;
* `twisted`: **`Twisted` with the error 0**, for half sides at least 1, and `covariant`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalClause
open MeasureTheory
open Finset hiding ext
open Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 YangMills.Transfer.Slab BoxBridge
open YangMills.FluxSeed (Through exists_top)
open YangMills.CoverSeed (sheet wgt wgt_pos Twisted)
open YangMills.CoverSeed.Neutral (act ext Covariant act_injective act_value)
open YangMills.BridgeOp
open scoped ComplexConjugate

variable {g : GaugeGroup} {A : Type} [AddCommGroup A] (Z : Centre A g.image)

section Defs
variable {L : Axis → ℕ+}

/-- One plaquette with its twist. -/
def twTerm (φ : Directions → A) (U : BoxConfiguration g L) (p : BoxSite L × Directions) : ℝ :=
  1 - ((Z.z (sheet φ p) * boxPlaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ)

/-- The Wilson energy with the twist `φ`. -/
def twEnergy (φ : Directions → A) (U : BoxConfiguration g L) : ℝ := ∑ p, twTerm Z φ U p

theorem sheet_zero (p : BoxSite L × Directions) : sheet (0 : Directions → A) p = 0 := by unfold sheet; split_ifs <;> rfl

theorem twEnergy_zero (U : BoxConfiguration g L) : twEnergy Z 0 U = boxEnergy U := by
  refine sum_congr rfl fun p _ => ?_
  rw [twTerm, sheet_zero, Z.zero, one_mul]

theorem twEnergy_nonneg (φ : Directions → A) (U : BoxConfiguration g L) : 0 ≤ twEnergy Z φ U := sum_nonneg fun p _ => by
  have := (abs_le.1 (abs_re_trace_div_le_one (Z.z (sheet φ p) * boxPlaquette U p.1 p.2.val.1 p.2.val.2))).2
  unfold twTerm; linarith

theorem continuous_twEnergy (φ : Directions → A) : Continuous fun U : BoxConfiguration g L => twEnergy Z φ U := by
  unfold twEnergy twTerm
  refine continuous_finsetSum _ fun p _ => continuous_const.sub (Continuous.div_const ?_ _)
  exact Complex.continuous_re.comp ((continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_const.mul (continuous_boxPlaquette p.1 _ _)))).matrix_trace)

/-- **The partition function with the twist `φ`.** -/
def twPart (haar : Measure g.image) (β : ℝ) (φ : Directions → A) (L : Axis → ℕ+) : ℝ :=
  ∫ U : BoxConfiguration g L, Real.exp (-β * twEnergy Z φ U) ∂(Measure.pi fun _ => haar)

theorem twPart_zero (haar : Measure g.image) (β : ℝ) (L : Axis → ℕ+) : twPart Z haar β 0 L = partitionFunction g haar β L := by
  unfold twPart partitionFunction; simp_rw [twEnergy_zero]

variable (haar : Measure g.image) [IsProbabilityMeasure haar] {β : ℝ}

theorem twPart_pos (hβ : 0 ≤ β) (φ : Directions → A) (L : Axis → ℕ+) : 0 < twPart Z haar β φ L := by
  have c : Continuous fun U : BoxConfiguration g L => Real.exp (-β * twEnergy Z φ U) := Real.continuous_exp.comp (continuous_const.mul (continuous_twEnergy Z φ))
  have m : AEStronglyMeasurable (fun U : BoxConfiguration g L => Real.exp (-β * twEnergy Z φ U)) (Measure.pi fun _ => haar) := c.aestronglyMeasurable
  have i : Integrable (fun U : BoxConfiguration g L => Real.exp (-β * twEnergy Z φ U)) (Measure.pi fun _ => haar) :=
    Integrable.of_bound m 1 (Filter.Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith [twEnergy_nonneg Z φ U]))
  exact integral_exp_pos i

end Defs

/-! ## Permutations of the axes -/

section Perm
variable {L M : Axis → ℕ+} {f : BoxSite M → BoxSite L} {τ : Equiv.Perm Axis}

theorem re_trace_inv' (u : g.image) : ((u⁻¹).val.val.trace).re = (u.val.val.trace).re := by
  show (Matrix.trace (star u.val.val)).re = _
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]; rfl

theorem sortP_symm (τ : Equiv.Perm Axis) (p : Directions) : sortP τ.symm (sortP τ p) = p := by
  have hp := p.2
  by_cases h : τ p.val.1 < τ p.val.2
  · rw [show sortP τ p = _ from dif_pos h, sortP, dif_pos (by simpa using hp)]; simp
  · rw [show sortP τ p = _ from dif_neg h, sortP, dif_neg (by simpa using hp.le)]; simp

theorem twTerm_act (hf : ∀ x i, f (x + Pi.single i 1) = f x + Pi.single (τ i) 1) (h0 : ∀ x i, f x (τ i) = 0 ↔ x i = 0) (φ : Directions → A)
    (U : BoxConfiguration g L) (x : BoxSite M) (p : Directions) :
    twTerm Z (act τ φ) (fun e : BoxSite M × Axis => U (f e.1, τ e.2)) (x, p) = twTerm Z φ U (f x, sortP τ p) := by
  by_cases h : τ p.val.1 < τ p.val.2
  · have e : sheet (act τ φ) (x, p) = sheet φ (f x, sortP τ p) := by
      rw [sortP, dif_pos h]
      simp only [sheet, h0, act, ext, dif_pos h]
    rw [twTerm, twTerm, e, sortP, dif_pos h]; simp only [boxPlaquette, hf]
  · have h' : τ p.val.2 < τ p.val.1 := lt_of_le_of_ne (not_lt.1 h) fun e => p.2.ne (τ.injective e).symm
    have e : sheet (act τ φ) (x, p) = -sheet φ (f x, sortP τ p) := by
      rw [sortP, dif_neg h]
      simp only [sheet, h0, act, ext, dif_neg h, dif_pos h', and_comm (a := x p.val.2 = 0)]
      split_ifs <;> simp
    have e2 : Z.z (sheet (act τ φ) (x, p)) * boxPlaquette (fun e : BoxSite M × Axis => U (f e.1, τ e.2)) x p.val.1 p.val.2 =
        (Z.z (sheet φ (f x, sortP τ p)) * boxPlaquette U (f x) (sortP τ p).val.1 (sortP τ p).val.2)⁻¹ := by
      rw [e, Z.neg, Z.comm (sheet φ (f x, sortP τ p)), mul_inv_rev, sortP, dif_neg h]
      simp only [boxPlaquette, hf, mul_inv_rev, inv_inv, mul_assoc]
    rw [twTerm, twTerm]
    show 1 - ((Z.z (sheet (act τ φ) (x, p)) * boxPlaquette (fun e : BoxSite M × Axis => U (f e.1, τ e.2)) x p.val.1 p.val.2).val.val.trace).re / _ = _
    rw [e2, re_trace_inv']

/-- **A permutation of the axes permutes the twists.** -/
theorem twPart_act (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (β : ℝ) (φ : Directions → A) (L : Axis → ℕ+) (τ : Equiv.Perm Axis) :
    twPart Z haar β (act τ φ) (L ∘ τ) = twPart Z haar β φ L := by
  let q : Torus L ≃ Torus (L ∘ τ) := qperm (fun i => (L i).val) τ
  have q1 : ∀ (y : BoxSite L) i, q y i = y (τ i) := fun y i => rfl
  have qs : ∀ (y : BoxSite L) i, q (y + Pi.single (τ i) 1) = q y + Pi.single i 1 := fun y i => by
    funext j
    rw [Pi.add_apply, q1, Pi.add_apply, q1]
    by_cases h : j = i
    · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]; rfl
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (τ.injective h')]; rfl
  have q2 : ∀ (z : BoxSite (L ∘ τ)) i, q.symm z (τ i) = z i := fun z i => congrFun (q.apply_symm_apply z) i
  have h1 : ∀ (x : BoxSite (L ∘ τ)) i, q.symm (x + Pi.single i 1) = q.symm x + Pi.single (τ i) 1 := fun x i => by
    rw [Equiv.symm_apply_eq, qs, Equiv.apply_symm_apply]
  have z1 : ∀ (x : BoxSite (L ∘ τ)) i, q.symm x (τ i) = 0 ↔ x i = 0 := fun x i => by rw [q2]; rfl
  let e : (BoxSite (L ∘ τ) × Axis) ≃ (BoxSite L × Axis) := q.symm.prodCongr τ
  let Q : BoxConfiguration g L ≃ᵐ BoxConfiguration g (L ∘ τ) := (MeasurableEquiv.piCongrLeft (fun _ => g.image) e).symm
  have Q1 : ∀ U, Q U = fun x => U (q.symm x.1, τ x.2) := fun U => funext fun x => by
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => g.image) e (Q U) x
    rw [show MeasurableEquiv.piCongrLeft (fun _ => g.image) e (Q U) = U from MeasurableEquiv.apply_symm_apply _ U] at this
    exact this.symm
  have mp : MeasurePreserving Q (Measure.pi fun _ : BoxSite L × Axis => haar) (Measure.pi fun _ : BoxSite (L ∘ τ) × Axis => haar) :=
    (measurePreserving_piCongrLeft (fun _ => haar) e).symm (MeasurableEquiv.piCongrLeft (fun _ => g.image) e)
  let σ : (BoxSite (L ∘ τ) × Directions) ≃ (BoxSite L × Directions) :=
    q.symm.prodCongr ⟨sortP τ, sortP τ.symm, sortP_symm τ, fun p => by simpa using sortP_symm τ.symm p⟩
  have en : ∀ U : BoxConfiguration g L, twEnergy Z (act τ φ) (Q U) = twEnergy Z φ U := fun U => by
    rw [Q1]
    exact Fintype.sum_equiv σ _ _ fun p => twTerm_act Z h1 z1 φ U p.1 p.2
  unfold twPart
  rw [← mp.integral_comp']
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [en])

end Perm

/-! ## The cut along axis `0` -/

section Cut
variable {L : Axis → ℕ+}

/-- The electric and the magnetic part of a flux for the direction `0`. -/
def elOf : (Directions → A) →+ (Fin 3 → A) where
  toFun φ k := φ ⟨(0, k.succ), Fin.succ_pos k⟩
  map_zero' := rfl
  map_add' _ _ := rfl
def magOf (φ : Directions → A) : Mag A := fun d => φ ⟨(d.1.1.succ, d.1.2.succ), Fin.succ_lt_succ_iff.2 d.2⟩

/-- The six planes. -/
def dirS : (Fin 3 ⊕ {d : Fin 3 × Fin 3 // d.1 < d.2}) → Directions :=
  Sum.elim (fun k => ⟨(0, k.succ), Fin.succ_pos k⟩) fun d => ⟨(d.1.1.succ, d.1.2.succ), Fin.succ_lt_succ_iff.2 d.2⟩

theorem dirS_bij : Bijective dirS := by decide

theorem sum_dirs (f : Directions → ℝ) : ∑ p, f p = ∑ k : Fin 3, f ⟨(0, k.succ), Fin.succ_pos k⟩ + ∑ d : {d : Fin 3 × Fin 3 // d.1 < d.2}, f ⟨(d.1.1.succ, d.1.2.succ), Fin.succ_lt_succ_iff.2 d.2⟩ := by
  rw [← (Equiv.ofBijective _ dirS_bij).sum_comp, Fintype.sum_sum_type]; rfl

theorem axis0 (i : Fin 4) : axisA 0 i = i := by simp [axisA]

theorem site_zero (x : RTorus (L 0).val (Sd L 0)) : siteA L 0 x 0 = x.1 := pt_same 0 x.1 x.2
theorem site_succ (x : RTorus (L 0).val (Sd L 0)) (k : Fin 3) : siteA L 0 x k.succ = 0 ↔ x.2 k = 0 := by
  have h : siteA L 0 x ((0 : Axis).succAbove k) = 0 ↔ x.2 k = 0 := by
    rw [show siteA L 0 x ((0 : Axis).succAbove k) = x.2 k from pt_succ 0 x.1 x.2 k]
  rwa [Fin.succAbove_zero_apply] at h

/-- A plaquette of the box is a plaquette of the cut torus. -/
theorem plaq_toBox (V : GaugeConfig (toUGroup g) (RTorus (L 0).val (Sd L 0))) (p : Plaquette (RTorus (L 0).val (Sd L 0))) :
    imageEquiv g (boxPlaquette (toBox g L 0 V) (siteA L 0 p.site) p.dir1 p.dir2) = plaquetteHolonomy V p := by
  have h : ∀ (x : RTorus (L 0).val (Sd L 0)) (i : Fin 4), imageEquiv g (toBox g L 0 V (siteA L 0 x, i)) = V ⟨x, i⟩ := fun x i => by
    have := toBox_apply 0 V x i; rwa [axis0] at this
  have s : ∀ (x : RTorus (L 0).val (Sd L 0)) (i : Fin 4), siteA L 0 x + Pi.single i 1 = siteA L 0 (Lattice4D.shift x i) := fun x i => by
    have := siteA_shift (L := L) 0 x i; rw [axis0, shift_eq] at this; exact this.symm
  simp only [boxPlaquette, plaquetteHolonomy, map_mul, map_inv, s, h, mul_assoc]

open Classical in
/-- **The twisted weight as a product over the steps.** -/
theorem exp_cut (β : ℝ) (φ : Directions → A) (V : GaugeConfig (toUGroup g) (RTorus (L 0).val (Sd L 0))) :
    Real.exp (-β * twEnergy Z φ (toBox g L 0 V)) = ∏ t : ZMod (L 0).val, step (Z.map (imageEquiv g)) β (magOf φ)
      (sliceV V t, sliceW V t, if t = 0 then shift (Z.map (imageEquiv g)) (elOf φ) (sliceV V (t + 1)) else sliceV V (t + 1)) := by
  let Y := Z.map (imageEquiv g)
  let y : ZMod (L 0).val → SConfigG (toUGroup g) (Sd L 0) := fun t => if t = 0 then shift Y (elOf φ) (sliceV V (t + 1)) else sliceV V (t + 1)
  have term : ∀ (x : RTorus (L 0).val (Sd L 0)) (p : Directions), twTerm Z φ (toBox g L 0 V) (siteA L 0 x, p) =
      1 - reTrG (toUGroup g) (Y.z (sheet φ (siteA L 0 x, p)) * plaquetteHolonomy V ⟨x, p.val.1, p.val.2, p.2⟩) / ((g.n + 1 : ℕ) : ℝ) := fun x p => by
    rw [← plaq_toBox V ⟨x, p.val.1, p.val.2, p.2⟩]
    rfl
  have tm : ∀ t, ∑ v : SSite (Sd L 0), ∑ k : Fin 3, twTerm Z φ (toBox g L 0 V) (siteA L 0 (t, v), ⟨(0, k.succ), Fin.succ_pos k⟩) = tAction (sliceV V t) (y t) (sliceW V t) := fun t => by
    unfold tAction
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => sum_congr rfl fun k _ => ?_
    rw [term, show plaquetteHolonomy V ⟨(t, v), 0, k.succ, Fin.succ_pos k⟩ = _ from hol_site_temporal V t v k]
    have sh : sheet φ (siteA L 0 (t, v), (⟨(0, k.succ), Fin.succ_pos k⟩ : Directions)) = if t = 0 then fac (elOf φ) (v, k) else 0 := by
      have a : siteA L 0 (t, v) 0 = 0 ↔ t = 0 := by rw [site_zero]
      have b := site_succ (L := L) (t, v) k
      unfold sheet fac
      dsimp only
      simp only [a, b]
      by_cases h1 : t = 0 <;> by_cases h2 : v k = 0 <;> simp [h1, h2, elOf]
    rw [sh]
    by_cases ht : t = 0
    · rw [if_pos ht, show y t = shift Y (elOf φ) (sliceV V (t + 1)) from if_pos ht, tTerm_shift]
    · rw [if_neg ht, show y t = sliceV V (t + 1) from if_neg ht, Y.zero, one_mul]; rfl
  have sm : ∀ t, ∑ v : SSite (Sd L 0), ∑ d : {d : Fin 3 × Fin 3 // d.1 < d.2}, twTerm Z φ (toBox g L 0 V) (siteA L 0 (t, v), ⟨(d.1.1.succ, d.1.2.succ), Fin.succ_lt_succ_iff.2 d.2⟩) =
      sAct Y (magOf φ) (sliceV V t) := fun t => by
    unfold sAct
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => sum_congr rfl fun d _ => ?_
    rw [term, show plaquetteHolonomy V ⟨(t, v), d.1.1.succ, d.1.2.succ, Fin.succ_lt_succ_iff.2 d.2⟩ = _ from hol_site_spatial V t v d.2]
    have sh : sheet φ (siteA L 0 (t, v), (⟨(d.1.1.succ, d.1.2.succ), Fin.succ_lt_succ_iff.2 d.2⟩ : Directions)) = sht (S := Sd L 0) (magOf φ) (v, d) := by
      have a := site_succ (L := L) (t, v) d.1.1
      have b := site_succ (L := L) (t, v) d.1.2
      unfold sheet sht
      dsimp only
      simp only [a, b]; rfl
    rw [sh]
  have total : twEnergy Z φ (toBox g L 0 V) = ∑ t, (tAction (sliceV V t) (y t) (sliceW V t) + sAct Y (magOf φ) (sliceV V t)) := by
    unfold twEnergy
    rw [Fintype.sum_prod_type, ← (siteA L 0).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    simp_rw [sum_dirs]
    rw [sum_add_distrib, tm, sm]
  have ys : ∀ t, sAct Y (magOf φ) (y t) = sAct Y (magOf φ) (sliceV V (t + 1)) := fun t => by
    show sAct Y (magOf φ) (if t = 0 then _ else _) = _
    split_ifs
    · exact sAct_shift Y _ _ _
    · rfl
  have cyc : ∑ t : ZMod (L 0).val, sAct Y (magOf φ) (sliceV V (t + 1)) = ∑ t, sAct Y (magOf φ) (sliceV V t) := Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
  show _ = ∏ t, step Y β (magOf φ) (sliceV V t, sliceW V t, y t)
  simp only [step, ← Real.exp_add]
  rw [← Real.exp_sum, total]
  congr 1
  simp only [ys]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, cyc]
  ring

open Classical in
theorem twPart_cut (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (β : ℝ) (φ : Directions → A) :
    twPart Z haar β φ L = ∫ V, ∏ t : ZMod (L 0).val, step (Z.map (imageEquiv g)) β (magOf φ)
      (sliceV V t, sliceW V t, if t = 0 then shift (Z.map (imageEquiv g)) (elOf φ) (sliceV V (t + 1)) else sliceV V (t + 1)) ∂(haarConfigG (toUGroup g) (Site := RTorus (L 0).val (Sd L 0))) := by
  have h := integral_toBox haar (0 : ℝ) 0 (fun U : BoxConfiguration g L => Real.exp (-β * twEnergy Z φ U))
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, boltz, wilsonAction] at h
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun V => exp_cut Z β φ V))

end Cut

/-! ## The structure of the twisted partition functions -/

section Structure
variable [Fintype A] (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ}

/-- **Traces along axis `0`**: the numbers and characters depend only on the sides of the slices and the magnetic flux. -/
theorem exists_twist_box (hβ : 0 ≤ β) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (m : Mag A) :
    ∃ (ι : Type) (μ : ι → ℝ) (χ : ι → AddChar (Fin 3 → A) ℂ), (∀ i, 0 ≤ μ i) ∧ ∀ L : Axis → ℕ+, Sd L 0 = S → ∀ j, 1 ≤ j → (L 0).val = 2 * j → ∀ φ : Directions → A, magOf φ = m →
      HasSum (fun i => χ i (elOf φ) * ((μ i ^ j : ℝ) : ℂ)) ((twPart Z haar β φ L : ℝ) : ℂ) := by
  obtain ⟨ι, μ, χ, m0, H⟩ := exists_family (G := toUGroup g) (S := S) (Z.map (imageEquiv g)) hβ m
  refine ⟨ι, μ, χ, m0, fun L hL j hj hn φ hφ => ?_⟩
  subst hL; subst hφ
  rw [twPart_cut]
  exact H j (L 0).val hj hn.symm (elOf φ)

/-- The twisted partition functions for the half sides `s`, with the weight of `Twisted`. -/
def twZ (β : ℝ) (φ : Directions → A) (s : Axis → ℕ) : ℝ := (wgt A)⁻¹ * twPart Z haar β φ (sidesOf s)

theorem wgt_twZ (φ : Directions → A) (s : Axis → ℕ) : wgt A * twZ Z haar β φ s = twPart Z haar β φ (sidesOf s) := by
  rw [twZ, mul_inv_cancel_left₀ wgt_pos.ne']

theorem act_add (τ : Equiv.Perm Axis) (φ ψ : Directions → A) : act τ (φ + ψ) = act τ φ + act τ ψ := funext fun p => by
  simp only [act, ext, Pi.add_apply]
  split_ifs <;> [rfl; exact neg_add _ _; exact (add_zero _).symm]

theorem act_zero (τ : Equiv.Perm Axis) : act τ (0 : Directions → A) = 0 := by
  have := act_add τ (0 : Directions → A) 0
  rwa [add_zero, left_eq_add] at this

theorem twZ_act (φ : Directions → A) (s : Axis → ℕ) (τ : Equiv.Perm Axis) : twZ Z haar β (act τ φ) (s ∘ τ) = twZ Z haar β φ s := by
  unfold twZ
  rw [← twPart_act Z haar β φ (sidesOf s) τ]; rfl

theorem covariant : Covariant (twZ Z haar β) := fun τ s => ⟨act τ, act_injective τ, act_value τ, fun φ => twZ_act Z haar φ s τ⟩

/-- **The twisted partition functions have the structure `Twisted`, with the error 0.** -/
theorem twisted (hβ : 0 ≤ β) {lo : ℕ} (hlo : 1 ≤ lo) (hi : ℕ) : Twisted (twZ Z haar β) 0 lo hi where
  nonneg φ s := mul_nonneg (inv_nonneg.2 wgt_pos.le) (twPart_pos Z haar hβ φ _).le
  pos s _ := mul_pos (inv_pos.2 wgt_pos) (twPart_pos Z haar hβ 0 _)
  symm τ s := by have := twZ_act Z haar (β := β) 0 s τ; rwa [act_zero] at this
  spec a φ s hφ hs := by
    let τ : Equiv.Perm Axis := Equiv.swap 0 a
    let S := Sd (sidesOf (s ∘ τ)) 0
    obtain ⟨ι, μ, χ, m0, H⟩ := exists_twist_box Z haar hβ S (magOf (act τ φ))
    let r : (Directions → A) →+ (Fin 3 → A) := elOf.comp ⟨⟨act τ, act_zero τ⟩, act_add τ⟩
    -- the fluxes through `a` become electric
    have thr : ∀ φ : Directions → A, (∀ p, Through a p → φ p = 0) → elOf (act τ φ) = 0 := fun φ h => funext fun k => by
      show ext φ (τ 0) (τ k.succ) = 0
      have t0 : τ 0 = a := Equiv.swap_apply_left _ _
      rw [t0]; unfold ext
      split_ifs with h1 h2
      · exact h _ (Or.inl rfl)
      · rw [h _ (Or.inr rfl), neg_zero]
      · rfl
    have off : ∀ k : Directions → A, (∀ p, ¬ Through a p → k p = 0) → magOf (act τ k) = 0 := fun k h => funext fun d => by
      show ext k (τ d.1.1.succ) (τ d.1.2.succ) = 0
      have ne : ∀ i : Fin 3, τ i.succ ≠ a := fun i e => Fin.succ_ne_zero i (τ.injective (e.trans (Equiv.swap_apply_left _ _).symm))
      unfold ext
      split_ifs with h1 h2
      · exact h _ fun t => t.elim (ne _) (ne _)
      · rw [h _ fun t => t.elim (ne _) (ne _), neg_zero]
      · rfl
    have key : ∀ k : Directions → A, (∀ p, ¬ Through a p → k p = 0) → ∀ t, 1 ≤ t → HasSum (fun i => χ i (r k) * ((μ i ^ t : ℝ) : ℂ)) ((wgt A * twZ Z haar β (φ + k) (update s a t) : ℝ) : ℂ) := fun k hk t ht => by
      rw [← twZ_act Z haar (φ + k) (update s a t) τ, wgt_twZ, act_add]
      have e : update s a t ∘ τ = update (s ∘ τ) 0 t := by
        funext i
        by_cases hi : i = 0
        · subst hi; rw [update_self, Function.comp_apply, show τ 0 = a from Equiv.swap_apply_left _ _, update_self]
        · have : τ i ≠ a := fun e => hi (τ.injective (e.trans (Equiv.swap_apply_left _ _).symm))
          rw [update_of_ne hi, Function.comp_apply, update_of_ne this]; rfl
      rw [e]
      have h := H (sidesOf (update (s ∘ τ) 0 t)) (sd_update _ 0 t) t ht (side_update _ 0 ht) (act τ φ + act τ k) (by
        funext d
        have := congrFun (off k hk) d
        show act τ φ _ + act τ k _ = act τ φ _
        rw [show act τ k _ = 0 from this, add_zero])
      rw [map_add, thr φ hφ, zero_add] at h
      exact h
    have key0 : ∀ t, 1 ≤ t → HasSum (fun i => μ i ^ t) (wgt A * twZ Z haar β φ (update s a t)) := fun t ht => by
      have h := key 0 (fun _ _ => rfl) t ht
      simp only [map_zero, AddChar.map_zero_eq_one, one_mul, add_zero] at h
      exact Complex.hasSum_ofReal.1 h
    have p2 : 0 < ∑' i, μ i ^ 2 := by
      rw [(key0 2 (by omega)).tsum_eq, wgt_twZ]; exact twPart_pos Z haar hβ _ _
    obtain ⟨j, top, jp⟩ := exists_top m0 two_ne_zero (key0 2 (by omega)).summable p2
    refine ⟨ι, μ, j, fun i => (χ i).compAddMonoidHom r, m0, top, jp, fun t ht => (key0 t (by omega)).summable, fun k hk t t1 t2 => ?_⟩
    rw [show (∑' i, ((χ i).compAddMonoidHom r) k * ((μ i ^ t : ℝ) : ℂ)) = _ from (key k hk t (by omega)).tsum_eq, sub_self, norm_zero, zero_mul]

end Structure
end YangMills.LocalClause

#print axioms YangMills.LocalClause.twPart_act
#print axioms YangMills.LocalClause.twisted
#print axioms YangMills.LocalClause.covariant
