import MassGap.TransferSlabCompose
import MassGap.TransferPlan
import MassGap.BoxSpectral

/- Partly adapted from `bridge/MassGapBridge/InsertionPublic.lean` of
JoseClaudioSJr/yang-mills-mass-gap-lean at 2c29c74.

MIT License

Copyright (c) 2026 José Cláudio da Silva Junior

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE. -/

/-! # Wilson moments of slab observables are traces

The periodic lattice `Site l` has time as its last axis; the slab files have time first.
`toPublic` identifies the configurations. `read a V` lists the slab variables of `V` on the time
window `a, …, a + m + 1`, with `a` an element of `ℤ/l`. In these terms

* `splitL_read`, `splitR_read`: a window splits into two adjacent ones;
* `read_translate`, `read_mirror`: how translation and time reflection act;
* `hasSum_trace_read`: `∑ᵢ ⟪bᵢ, T^{r+1} A_F bᵢ⟫ = Z ∫ F(read a V) dμ(V)` for the Wilson law `μ` on
  the torus of side `l = r + m + 2`, any window position `a` and any Hilbert basis `b`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Transfer
open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge Slab

/-! ## The two lattices -/

/-- The three transverse sides. -/
abbrev Sl (l : ℕ+) : Fin 3 → ℕ := fun _ => l.val

instance neZero_side (l : ℕ+) : NeZero l.val := ⟨l.ne_zero⟩

/-- The site with time `t` and transverse position `y`. -/
def at' (l : ℕ+) (t : ZMod l.val) (y : SSite (Sl l)) : Site l := ![y 0, y 1, y 2, t]

def siteE (l : ℕ+) : RTorus l.val (Sl l) ≃ Torus (fun _ => l) where
  toFun x := at' l x.1 x.2
  invFun s := (s 3, fun k => s k.castSucc)
  left_inv x := by
    obtain ⟨t, y⟩ := x
    refine Prod.ext rfl (funext fun k => ?_)
    fin_cases k <;> rfl
  right_inv s := by funext i; fin_cases i <;> rfl

/-- Direction `0` (time) goes to `3`, and `k + 1` to `k`. -/
def axisPerm : Equiv.Perm (Fin 4) where
  toFun := ![3, 0, 1, 2]
  invFun := ![1, 2, 3, 0]
  left_inv := by decide
  right_inv := by decide

theorem siteE_shift (l : ℕ+) (x : RTorus l.val (Sl l)) (i : Fin 4) :
    siteE l (Lattice4D.shift x i) = Lattice4D.shift (siteE l x) (axisPerm i) := by
  obtain ⟨t, y⟩ := x
  funext j
  rw [shift_rtorus, YangMillsMassGap.R5.shift_qtorus]
  induction i using Fin.cases with
  | zero =>
    simp only [rshift, Fin.cases_zero]
    fin_cases j <;> simp [siteE, at', qshift, axisPerm]
  | succ k =>
    simp only [rshift, Fin.cases_succ]
    fin_cases k <;> fin_cases j <;> simp [siteE, at', sshift, qshift, axisPerm]

variable (g : GaugeGroup) (l : ℕ+)

abbrev RT := RTorus l.val (Sl l)

def linkR : Link (RT l) ≃ Link (Torus fun _ => l) :=
  YangMillsMassGap.LSymm.linkMap (siteE l) axisPerm

def toQ : GaugeConfig (toUGroup g) (RT l) ≃ᵐ GaugeConfig (toUGroup g) (Torus fun _ => l) :=
  MeasurableEquiv.piCongrLeft (fun _ => (toUGroup g).carrier) (linkR l)

def toPublic : GaugeConfig (toUGroup g) (RT l) ≃ᵐ Configuration g l :=
  (toQ g l).trans (configE g fun _ => l).symm

theorem toQ_apply (U : GaugeConfig (toUGroup g) (RT l)) (e : Link (RT l)) :
    toQ g l U (linkR l e) = U e :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => (toUGroup g).carrier) (linkR l) U e

theorem boltz_toQ (β : ℝ) (U : GaugeConfig (toUGroup g) (RT l)) :
    boltz β (toQ g l U) = boltz β U := by
  have h := YangMillsMassGap.LSymm.wilsonAction_iso (G := toUGroup g) (siteE l) axisPerm
    (siteE_shift l) β (toQ g l U)
  have hU : (fun e => toQ g l U (YangMillsMassGap.LSymm.linkMap (siteE l) axisPerm e)) = U :=
    funext fun e => toQ_apply g l U e
  rw [hU] at h
  unfold boltz
  rw [h]

theorem exp_energy_eq (β : ℝ) (V : Configuration g l) :
    Real.exp (-β * wilsonEnergy V) = boltz β (configE g (fun _ => l) V) := by
  rw [boltz, wilsonAction, ← boxEnergy_const, boxEnergy_eq, neg_mul]

theorem exp_energy_toPublic (β : ℝ) (U : GaugeConfig (toUGroup g) (RT l)) :
    Real.exp (-β * wilsonEnergy (toPublic g l U)) = boltz β U := by
  rw [exp_energy_eq]
  show boltz β ((configE g fun _ => l) ((configE g fun _ => l).symm (toQ g l U))) = _
  rw [MeasurableEquiv.apply_symm_apply, boltz_toQ]

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem measurePreserving_toPublic : MeasurePreserving (toPublic g l)
    (haarConfigG (toUGroup g) (Site := RT l)) (Measure.pi fun _ : Site l × Axis => haar) := by
  have h1 := measurePreserving_piCongrLeft
    (fun _ : Link (Torus fun _ => l) => haarG (toUGroup g)) (linkR l)
  exact ((measurePreserving_configE g (fun _ => l) haar).symm (configE g fun _ => l)).comp h1

theorem integral_public_eq (β : ℝ) (f : Configuration g l → ℝ) :
    ∫ V, f V * Real.exp (-β * wilsonEnergy V) ∂(Measure.pi fun _ : Site l × Axis => haar) =
      ∫ U, f (toPublic g l U) * boltz β U ∂(haarConfigG (toUGroup g) (Site := RT l)) := by
  rw [← (measurePreserving_toPublic g l haar).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [exp_energy_toPublic]

theorem toPublic_apply (U : GaugeConfig (toUGroup g) (RT l)) (x : RT l) (i : Fin 4) :
    imageEquiv g (toPublic g l U (siteE l x, axisPerm i)) = U ⟨x, i⟩ := by
  rw [← configE_apply]
  show configE g (fun _ => l) ((configE g fun _ => l).symm (toQ g l U)) ⟨siteE l x, axisPerm i⟩ = _
  rw [MeasurableEquiv.apply_symm_apply]
  exact toQ_apply g l U ⟨x, i⟩

/-! ## Reading a time window -/

variable {g l}

/-- Slab variables of `V` on the times `a, …, a + m + 1`. -/
def read (m : ℕ) (a : ZMod l.val) (V : Configuration g l) : SlabObs (toUGroup g) (Sl l) m :=
  (fun j e => imageEquiv g (V (at' l (a + (j : ℕ)) e.1, e.2.castSucc)),
    fun j y => imageEquiv g (V (at' l (a + (j : ℕ)) y, timeAxis)))

theorem measurable_read (m : ℕ) (a : ZMod l.val) : Measurable (read (g := g) m a) := by
  have h := (continuous_imageEquiv g).measurable
  exact (measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ =>
    h.comp (measurable_pi_apply _)).prodMk (measurable_pi_lambda _ fun _ =>
      measurable_pi_lambda _ fun _ => h.comp (measurable_pi_apply _))

theorem splitL_read (m₁ m₂ : ℕ) (a : ZMod l.val) (V : Configuration g l) :
    splitL (read (m₁ + (m₂ + 1)) a V) = read m₁ a V := rfl

theorem splitR_read (m₁ m₂ : ℕ) (a : ZMod l.val) (V : Configuration g l) :
    splitR (read (m₁ + (m₂ + 1)) a V) = read m₂ (a + ((m₁ + 1 : ℕ) : ZMod l.val)) V := by
  have h : ∀ j : ℕ, a + ((j + (m₁ + 1) : ℕ) : ZMod l.val) = a + ((m₁ + 1 : ℕ) : ZMod l.val) + (j : ℕ) := fun j => by
    push_cast; ring
  refine Prod.ext (funext fun j => funext fun e => ?_) (funext fun j => funext fun y => ?_)
  · show imageEquiv g (V (at' l (a + ((j.val + (m₁ + 1) : ℕ) : ZMod l.val)) e.1, _)) = _
    rw [h]; rfl
  · show imageEquiv g (V (at' l (a + ((j.val + (m₁ + 1) : ℕ) : ZMod l.val)) y, _)) = _
    rw [h]; rfl

/-- Translation in time by `d` lattice units. -/
def timeStep (l : ℕ+) (d : ZMod l.val) : Site l := Pi.single timeAxis d

def translate (b : Site l) (V : Configuration g l) : Configuration g l := fun e => V (e.1 + b, e.2)

theorem at'_add (t d : ZMod l.val) (y : SSite (Sl l)) :
    at' l t y + timeStep l d = at' l (t + d) y := by
  funext i; fin_cases i <;> simp [at', timeStep, Fin.ext_iff, Pi.single_apply]

theorem timeMirror_at' (t : ZMod l.val) (y : SSite (Sl l)) :
    timeMirror (at' l t y) = at' l (-t) y := by
  funext i; fin_cases i <;> simp [at', timeMirror, Fin.ext_iff]

theorem read_translate (m : ℕ) (a d : ZMod l.val) (V : Configuration g l) :
    read m a (translate (timeStep l d) V) = read m (a + d) V := by
  simp only [read, translate, at'_add, add_right_comm]

theorem read_mirror (m : ℕ) (a : ZMod l.val) (V : Configuration g l) :
    read m a (timeMirrorLinks V) = thetaObs (read m (-a - ((m + 1 : ℕ) : ZMod l.val)) V) := by
  refine Prod.ext (funext fun j => funext fun e => ?_) (funext fun j => funext fun y => ?_)
  · have hk : e.2.castSucc ≠ timeAxis := (Fin.castSucc_lt_last _).ne
    show imageEquiv g (timeMirrorLinks V (at' l (a + (j : ℕ)) e.1, e.2.castSucc)) =
      imageEquiv g (V (at' l (-a - ((m + 1 : ℕ) : ZMod l.val) + ((Fin.rev j : Fin (m + 2)) : ℕ)) e.1, _))
    unfold timeMirrorLinks
    rw [if_neg hk]
    dsimp only
    rw [timeMirror_at', Fin.val_rev, Nat.cast_sub (by omega)]
    congr 5
    push_cast; ring
  · show imageEquiv g (timeMirrorLinks V (at' l (a + (j : ℕ)) y, timeAxis)) =
      (imageEquiv g (V (at' l (-a - ((m + 1 : ℕ) : ZMod l.val) + ((Fin.rev j : Fin (m + 1)) : ℕ)) y, _)))⁻¹
    unfold timeMirrorLinks
    rw [if_pos rfl]
    dsimp only
    have e1 : timeMirror (at' l (a + (j : ℕ)) y) - Pi.single timeAxis 1 =
        at' l (-a - ((m + 1 : ℕ) : ZMod l.val) + ((Fin.rev j : Fin (m + 1)) : ℕ)) y := by
      rw [timeMirror_at', sub_eq_iff_eq_add, show (Pi.single timeAxis 1 : Site l) =
        timeStep l 1 from rfl, at'_add, Fin.val_rev, Nat.cast_sub (by omega)]
      congr 1
      push_cast; ring
    rw [e1, map_inv]

/-! ## Translation invariance and normalization -/

def shiftE (b : Site l) : (Site l × Axis) ≃ (Site l × Axis) :=
  (Equiv.addRight b).prodCongr (Equiv.refl _)

theorem translate_eq (b : Site l) : translate (g := g) b =
    ⇑(MeasurableEquiv.piCongrLeft (fun _ => g.image) (shiftE b).symm) := by
  funext V e
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => g.image) (shiftE b).symm V
    (shiftE b e)
  rw [Equiv.symm_apply_apply] at h
  rw [h]; rfl

theorem wilsonEnergy_translate (b : Site l) (V : Configuration g l) :
    wilsonEnergy (translate b V) = wilsonEnergy V := by
  unfold wilsonEnergy
  have hp : ∀ (x : Site l) (i j : Axis), plaquette (translate b V) x i j =
      plaquette V (x + b) i j := fun x i j => by
    simp only [plaquette, translate, add_right_comm]
  simp_rw [hp]
  exact Fintype.sum_equiv ((Equiv.addRight b).prodCongr (Equiv.refl _)) _ _ fun _ => rfl

theorem integral_translate (β : ℝ) (b : Site l) (f : Configuration g l → ℝ) :
    ∫ V, f (translate b V) * Real.exp (-β * wilsonEnergy V)
        ∂(Measure.pi fun _ : Site l × Axis => haar) =
      ∫ V, f V * Real.exp (-β * wilsonEnergy V) ∂(Measure.pi fun _ : Site l × Axis => haar) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Site l × Axis => haar) (shiftE b).symm
  rw [← hmp.integral_comp' (g := fun V => f V * Real.exp (-β * wilsonEnergy V))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only
  rw [← translate_eq, wilsonEnergy_translate]

theorem measurable_exp_energy (β : ℝ) :
    Measurable fun V : Configuration g l => Real.exp (-β * wilsonEnergy V) := by
  have h : (fun V : Configuration g l => Real.exp (-β * wilsonEnergy V)) =
      (fun W => boltz β W) ∘ (configE g fun _ => l) := funext fun V => exp_energy_eq g l β V
  rw [h]
  exact (continuous_boltz β).measurable.comp (configE g fun _ => l).measurable

/-- The normalizing constant of the Wilson law. -/
abbrev Zl (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image) (β : ℝ) : ℝ :=
  partitionFunction g haar β fun _ => l

theorem slab_self (l : ℕ+) : slab l l = fun _ => l := by funext i; simp [slab]

theorem integral_split {β : ℝ} (hβ : 0 ≤ β) {I : Configuration g l → ℂ} (hI : Measurable I)
    {K : ℝ} (hK : ∀ V, ‖I V‖ ≤ K) :
    (Zl g l haar β : ℂ) * ∫ V, I V ∂wilsonLaw g l β haar =
      ((∫ V, (I V).re * Real.exp (-β * wilsonEnergy V)
          ∂(Measure.pi fun _ : Site l × Axis => haar) : ℝ) : ℂ) +
        Complex.I * ((∫ V, (I V).im * Real.exp (-β * wilsonEnergy V)
          ∂(Measure.pi fun _ : Site l × Axis => haar) : ℝ) : ℂ) := by
  have hZ : 0 < Zl g l haar β := partitionFunction_pos haar hβ _
  have hE := measurable_exp_energy (g := g) (l := l) β
  have hden : Measurable fun V : Configuration g l =>
      ENNReal.ofReal (Real.exp (-β * wilsonEnergy V) / Zl g l haar β) :=
    ENNReal.measurable_ofReal.comp (hE.div_const _)
  have hw : ∫ V, I V ∂wilsonLaw g l β haar =
      ∫ V, ((Real.exp (-β * wilsonEnergy V) / Zl g l haar β : ℝ) : ℂ) * I V
        ∂(Measure.pi fun _ : Site l × Axis => haar) := by
    show ∫ V, I V ∂((Measure.pi fun _ : Site l × Axis => haar).withDensity
      fun U => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Zl g l haar β)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hden
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), Complex.real_smul]
  have hint : Integrable (fun V : Configuration g l =>
      ((Real.exp (-β * wilsonEnergy V) : ℝ) : ℂ) * I V)
      (Measure.pi fun _ : Site l × Axis => haar) := by
    refine Integrable.of_bound ((Complex.measurable_ofReal.comp hE).mul hI).aestronglyMeasurable
      K (Filter.Eventually.of_forall fun V => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), exp_energy_eq]
    calc boltz β _ * ‖I V‖ ≤ 1 * K :=
          mul_le_mul (boltz_le_one hβ _) (hK V) (norm_nonneg _) zero_le_one
      _ = K := one_mul K
  have e : ∀ V : Configuration g l,
      ((Real.exp (-β * wilsonEnergy V) / Zl g l haar β : ℝ) : ℂ) * I V =
        ((Zl g l haar β : ℝ) : ℂ)⁻¹ * (((Real.exp (-β * wilsonEnergy V) : ℝ) : ℂ) * I V) :=
    fun V => by push_cast; ring
  rw [hw]
  simp_rw [e]
  rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hZ.ne'), one_mul]
  apply Complex.ext
  · have hre := integral_re hint
    simp only [RCLike.re_to_complex] at hre
    rw [← hre]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp [mul_comm]
  · have him := integral_im hint
    simp only [RCLike.im_to_complex] at him
    rw [← him]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, add_zero]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp [mul_comm]

/-! ## The trace identity -/

/-- The slice space and the transfer operator of the torus of side `l`. -/
abbrev Slice (g : GaugeGroup) (l : ℕ+) := SliceHilbertG (toUGroup g) (Sl l)

abbrev Tr (g : GaugeGroup) (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) : Slice g l →L[ℂ] Slice g l :=
  transferOpG (toUGroup g) (S := Sl l) hβ

/-- `placeG` reads the window at the end of the torus. -/
theorem place_eq_read {r m : ℕ} (hl : l.val = r + (m + 2)) (F : SlabObs (toUGroup g) (Sl l) m → ℝ)
    {β : ℝ} : ∫ U, F (read m (r : ℕ) (toPublic g l U)) * boltz β U
        ∂(haarConfigG (toUGroup g) (Site := RT l)) =
      ∫ U, placeG (toUGroup g) r F (slicesG (toUGroup g) U) * boltz β U
        ∂(haarConfigG (toUGroup g) (Site := RTorus (r + (m + 2)) (Sl l))) := by
  have key : ∀ n : ℕ, (hn : NeZero n) → (h : n = r + (m + 2)) →
      ∫ U, F ((fun j e => sliceV U ((r : ZMod n) + (j : ℕ)) e),
          fun j y => sliceW U ((r : ZMod n) + (j : ℕ)) y) * boltz β U
        ∂(haarConfigG (toUGroup g) (Site := RTorus n (Sl l))) =
      ∫ U, placeG (toUGroup g) r F (slicesG (toUGroup g) U) * boltz β U
        ∂(haarConfigG (toUGroup g) (Site := RTorus (r + (m + 2)) (Sl l))) := by
    intro n hn h
    subst h
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have e : ∀ j : ℕ, (h : j < m + 2) → ((r : ZMod (r + (m + 2))) + (j : ℕ)) =
        (Fin.natAdd r ⟨j, h⟩ : Fin (r + (m + 2))) := fun j h => by
      apply ZMod.val_injective
      rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rfl
    dsimp only [placeG, slicesG]
    congr 3
    · funext j; rw [e j.1 j.2]
    · funext j; rw [e j.1 (by omega)]; rfl
  rw [← key l.val inferInstance hl]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  congr 2
  refine Prod.ext (funext fun j => funext fun e => ?_) (funext fun j => funext fun y => ?_)
  · have h := toPublic_apply g l U ((r : ZMod l.val) + (j : ℕ), e.1) e.2.succ
    have h2 : axisPerm e.2.succ = e.2.castSucc := by
      generalize e.2 = k; revert k; decide
    rw [h2] at h
    exact h
  · exact toPublic_apply g l U ((r : ZMod l.val) + (j : ℕ), y) 0

/-- **A Wilson moment is a trace.** -/
theorem hasSum_trace_read {β : ℝ} (hβ : 0 ≤ β) {r m : ℕ} (hl : l.val = r + (m + 2))
    {F : SlabObs (toUGroup g) (Sl l) m → ℂ} (hF : Measurable F) {K : ℝ} (hK : ∀ x, ‖F x‖ ≤ K)
    (a : ZMod l.val) {ι : Type*} (b : HilbertBasis ι ℂ (Slice g l)) :
    HasSum (fun i => inner ℂ (b i) ((Tr g l hβ ^ (r + 1)) (slabOpC hβ hF hK (b i))))
      ((Zl g l haar β : ℂ) * ∫ V, F (read m a V) ∂wilsonLaw g l β haar) := by
  have hr : ∀ V : Configuration g l, read m a V =
      read m (r : ℕ) (translate (timeStep l (a - (r : ℕ))) V) := fun V => by
    rw [read_translate, add_sub_cancel]
  have h := hasSum_trace_torus_slabC (r := r) hβ hF hK b
  have hsp := integral_split haar hβ (I := fun V => F (read m a V))
    (hF.comp (measurable_read m a)) fun V => hK _
  rw [hsp]
  have key : ∀ F' : SlabObs (toUGroup g) (Sl l) m → ℝ,
      ∫ V, F' (read m a V) * Real.exp (-β * wilsonEnergy V)
          ∂(Measure.pi fun _ : Site l × Axis => haar) =
        ∫ U, placeG (toUGroup g) r F' (slicesG (toUGroup g) U) * boltz β U
          ∂(haarConfigG (toUGroup g) (Site := RTorus (r + (m + 2)) (Sl l))) := fun F' => by
    simp_rw [hr]
    rw [integral_translate haar β (timeStep l (a - (r : ℕ))) fun V => F' (read m (r : ℕ) V),
      integral_public_eq g l haar β fun V => F' (read m (r : ℕ) V), place_eq_read hl]
  have h1 := key (Complex.re ∘ F)
  have h2 := key (Complex.im ∘ F)
  simp only [Function.comp_apply] at h1 h2 ⊢
  rw [h1, h2]
  exact h

end YangMills.Transfer

#print axioms YangMills.Transfer.hasSum_trace_read
