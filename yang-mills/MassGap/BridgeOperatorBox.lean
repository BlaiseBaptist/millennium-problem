import MassGap.BridgeOperatorTrace
import MassGap.CoverSeedGap
import MassGap.FluxRare
import MassGap.FluxRareMoreDivide

/-! # The operator with shifts in each of the four directions

**The mass gap is not proved.** A torus with four sides `L` is cut into slices orthogonal to any axis `a`. The slices have the three other sides, the number of steps is `L a`.

* `StripRule`: a magnetic flux for each slice and an electric flux for each step, for one direction. The values are fluxes in the planes `Off a` and `Thr a`, with the orientation of `Directions`;
* `Splits`: a configuration has the flux `φ` as read by the rule;
* `exists_box_family`: **the exact trace formula** on the torus, with the weight `|A|³`. The numbers and characters depend only on the three sides of the slice;
* `hasSum_block_box`: the trace of a power of `block` for a set of slices. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.BridgeOp
open MeasureTheory Finset YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 YangMills.Transfer YangMills.Transfer.Slab BoxBridge
open YangMills.FluxSeed (Through)
open YangMills.CoverSeed (wgt)

/-! ## Cutting the torus -/

section Cut
variable {g : GaugeGroup} {L : Axis → ℕ+}

/-- The three sides of a slice orthogonal to `a`. -/
abbrev Sd (L : Axis → ℕ+) (a : Axis) : Fin 3 → ℕ := fun k => (L (a.succAbove k)).val

instance neZero_sd (L : Axis → ℕ+) (a : Axis) : ∀ k, NeZero (Sd L a k) := fun k => ⟨(L (a.succAbove k)).ne_zero⟩
instance neZero_L (L : Axis → ℕ+) (a : Axis) : NeZero (L a).val := ⟨(L a).ne_zero⟩

/-- The site at time `t` and position `y`. -/
def pt (a : Axis) (t : ZMod (L a).val) (y : SSite (Sd L a)) : BoxSite L := Fin.insertNth (α := fun i => ZMod (L i).val) a t y

theorem pt_same (a : Axis) (t : ZMod (L a).val) (y : SSite (Sd L a)) : pt a t y a = t := Fin.insertNth_apply_same _ _ _
theorem pt_succ (a : Axis) (t : ZMod (L a).val) (y : SSite (Sd L a)) (k : Fin 3) : pt a t y (a.succAbove k) = y k :=
  Fin.insertNth_apply_succAbove (α := fun i => ZMod (L i).val) _ _ _ _

/-- The slice at time `t`. -/
def sliceAt (a : Axis) (U : BoxConfiguration g L) (t : ZMod (L a).val) : SConfigG (toUGroup g) (Sd L a) := fun e => imageEquiv g (U (pt a t e.1, a.succAbove e.2))
/-- The links from time `t` to `t + 1`. -/
def linksAt (a : Axis) (U : BoxConfiguration g L) (t : ZMod (L a).val) : TConfigG (toUGroup g) (Sd L a) := fun y => imageEquiv g (U (pt a t y, a))
/-- One time step. -/
def stepAt (a : Axis) (U : BoxConfiguration g L) (t : ZMod (L a).val) : SConfigG (toUGroup g) (Sd L a) × TConfigG (toUGroup g) (Sd L a) × SConfigG (toUGroup g) (Sd L a) :=
  (sliceAt a U t, linksAt a U t, sliceAt a U (t + 1))

/-- Direction `0` goes to `a`, the others to the other axes. -/
def axisA (a : Axis) : Equiv.Perm (Fin 4) := (finSuccEquiv' (0 : Fin 4)).trans (finSuccEquiv' a).symm

theorem axisA_zero (a : Axis) : axisA a 0 = a := by simp [axisA]
theorem axisA_succ (a : Axis) (k : Fin 3) : axisA a k.succ = a.succAbove k := by
  simp only [axisA, Equiv.trans_apply]
  rw [← Fin.succAbove_zero_apply, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]

def siteA (L : Axis → ℕ+) (a : Axis) : RTorus (L a).val (Sd L a) ≃ Torus L where
  toFun x := pt a x.1 x.2
  invFun s := (s a, fun k => s (a.succAbove k))
  left_inv x := Prod.ext (pt_same a x.1 x.2) (funext fun k => pt_succ a x.1 x.2 k)
  right_inv s := by
    funext i
    refine Fin.succAboveCases a ?_ (fun k => ?_) i
    · exact pt_same a _ _
    · exact pt_succ a _ _ k

theorem siteA_shift (a : Axis) (x : RTorus (L a).val (Sd L a)) (i : Fin 4) : siteA L a (Lattice4D.shift x i) = Lattice4D.shift (siteA L a x) (axisA a i) := by
  rw [shift_rtorus, shift_eq]
  show pt a (rshift x i).1 (rshift x i).2 = pt a x.1 x.2 + Pi.single (axisA a i) 1
  funext j
  rw [Pi.add_apply]
  induction i using Fin.cases with
  | zero =>
    rw [axisA_zero]
    refine Fin.succAboveCases a ?_ (fun k => ?_) j
    · rw [pt_same, pt_same, Pi.single_eq_same]; rfl
    · rw [pt_succ, pt_succ, Pi.single_eq_of_ne (Fin.succAbove_ne a k), add_zero]; rfl
  | succ m =>
    rw [axisA_succ]
    refine Fin.succAboveCases a ?_ (fun k => ?_) j
    · rw [pt_same, pt_same, Pi.single_eq_of_ne (Fin.succAbove_ne a m).symm, add_zero]; rfl
    · rw [pt_succ, pt_succ]
      show sshift x.2 m k = _
      unfold sshift
      by_cases h : k = m
      · subst h; rw [if_pos rfl, Pi.single_eq_same]
      · rw [if_neg h, Pi.single_eq_of_ne fun h' => h (Fin.succAbove_right_injective h')]

variable (g L) in
def linkA (a : Axis) : Link (RTorus (L a).val (Sd L a)) ≃ Link (Torus L) := YangMillsMassGap.LSymm.linkMap (siteA L a) (axisA a)

variable (g L) in
def toT (a : Axis) : GaugeConfig (toUGroup g) (RTorus (L a).val (Sd L a)) ≃ᵐ GaugeConfig (toUGroup g) (Torus L) :=
  MeasurableEquiv.piCongrLeft (fun _ => (toUGroup g).carrier) (linkA L a)

variable (g L) in
/-- The configurations on the cut torus are those on the box. -/
def toBox (a : Axis) : GaugeConfig (toUGroup g) (RTorus (L a).val (Sd L a)) ≃ᵐ BoxConfiguration g L := (toT g L a).trans (configE g L).symm

theorem toT_apply (a : Axis) (V : GaugeConfig (toUGroup g) (RTorus (L a).val (Sd L a))) (e : Link (RTorus (L a).val (Sd L a))) : toT g L a V (linkA L a e) = V e :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => (toUGroup g).carrier) (linkA L a) V e

theorem toBox_apply (a : Axis) (V : GaugeConfig (toUGroup g) (RTorus (L a).val (Sd L a))) (x : RTorus (L a).val (Sd L a)) (i : Fin 4) :
    imageEquiv g (toBox g L a V (siteA L a x, axisA a i)) = V ⟨x, i⟩ := by
  rw [← configE_apply]
  show configE g L ((configE g L).symm (toT g L a V)) ⟨siteA L a x, axisA a i⟩ = _
  rw [MeasurableEquiv.apply_symm_apply]
  exact toT_apply a V ⟨x, i⟩

theorem sliceAt_toBox (a : Axis) (V : GaugeConfig (toUGroup g) (RTorus (L a).val (Sd L a))) (t : ZMod (L a).val) : sliceAt a (toBox g L a V) t = sliceV V t := funext fun e => by
  have := toBox_apply a V (t, e.1) e.2.succ
  rw [axisA_succ] at this; exact this

theorem linksAt_toBox (a : Axis) (V : GaugeConfig (toUGroup g) (RTorus (L a).val (Sd L a))) (t : ZMod (L a).val) : linksAt a (toBox g L a V) t = sliceW V t := funext fun y => by
  have := toBox_apply a V (t, y) 0
  rw [axisA_zero] at this; exact this

theorem exp_toBox (β : ℝ) (a : Axis) (V : GaugeConfig (toUGroup g) (RTorus (L a).val (Sd L a))) : Real.exp (-β * boxEnergy (toBox g L a V)) = boltz β V := by
  have h := YangMillsMassGap.LSymm.wilsonAction_iso (G := toUGroup g) (siteA L a) (axisA a) (siteA_shift a) β (toT g L a V)
  have hU : (fun e => toT g L a V (YangMillsMassGap.LSymm.linkMap (siteA L a) (axisA a) e)) = V := funext fun e => toT_apply a V e
  rw [hU] at h
  rw [FluxRare.boltz_eq]
  show boltz β (configE g L ((configE g L).symm (toT g L a V))) = _
  rw [MeasurableEquiv.apply_symm_apply]
  unfold boltz
  rw [h]

/-- **The integral over the box is the integral over the cut torus.** -/
theorem integral_toBox (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (β : ℝ) (a : Axis) (F : BoxConfiguration g L → ℝ) :
    ∫ U, F U * Real.exp (-β * boxEnergy U) ∂(Measure.pi fun _ : BoxSite L × Axis => haar) =
      ∫ V, F (toBox g L a V) * boltz β V ∂(haarConfigG (toUGroup g) (Site := RTorus (L a).val (Sd L a))) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Link (Torus L) => haarG (toUGroup g)) (linkA L a)
  have mp : MeasurePreserving (toBox g L a) (haarConfigG (toUGroup g) (Site := RTorus (L a).val (Sd L a))) (Measure.pi fun _ : BoxSite L × Axis => haar) :=
    ((measurePreserving_configE g L haar).symm (configE g L)).comp h1
  rw [← mp.integral_comp']
  exact integral_congr_ae (Filter.Eventually.of_forall fun V => by dsimp only; rw [exp_toBox])

end Cut

/-! ## The rule and what it reads -/

instance (a : Axis) : DecidablePred (Through a) := fun p => inferInstanceAs (Decidable (p.val.1 = a ∨ p.val.2 = a))

/-- The planes through `a`, and the other planes. -/
abbrev Thr (a : Axis) := {p : Directions // Through a p}
abbrev Off (a : Axis) := {p : Directions // ¬ Through a p}

theorem card_thr (a : Axis) : Fintype.card (Thr a) = 3 := by revert a; decide

/-- **A strip rule** for the direction `a` and slices with the sides `S`. The values where the flux is not defined are free, for example `0`. `odd`: reflection of the step reverses the electric flux. -/
structure StripRule (A : Type) [AddCommGroup A] {d : ℕ} (G : YangMillsMassGap.G5A.UGroup d) (S : Fin 3 → ℕ) (a : Axis) where
  /-- The magnetic flux of a slice. -/
  mag : SConfigG G S → Off a → A
  /-- The electric flux of a step. -/
  ele : SConfigG G S × TConfigG G S × SConfigG G S → Thr a → A
  mag_meas : ∀ m, MeasurableSet {x | mag x = m}
  ele_meas : ∀ e, MeasurableSet {x | ele x = e}
  odd : ∀ x W y, ele (y, fun v => (W v)⁻¹, x) = -ele (x, W, y)

section Read
variable {g : GaugeGroup} {L : Axis → ℕ+} {A : Type} [AddCommGroup A]

/-- **The rule reads the flux `φ`**: every slice has the magnetic part of `φ`, and the electric fluxes of the steps add up to the electric part. -/
def Splits {a : Axis} (R : StripRule A (toUGroup g) (Sd L a) a) (U : BoxConfiguration g L) (φ : Directions → A) : Prop :=
  (∀ t, R.mag (sliceAt a U t) = fun p => φ p.1) ∧ ∑ t, R.ele (stepAt a U t) = fun p => φ p.1

open Classical in
/-- The weight of the configurations for which the rule reads `φ`. -/
def readZ (haar : Measure g.image) (β : ℝ) {a : Axis} (R : StripRule A (toUGroup g) (Sd L a) a) (φ : Directions → A) : ℝ :=
  ∫ U, (if Splits R U φ then 1 else 0) * Real.exp (-β * boxEnergy U) ∂(Measure.pi fun _ : BoxSite L × Axis => haar)

/-- The part of a flux in the planes through `a`. -/
def resT (A : Type) [AddCommGroup A] (a : Axis) : (Directions → A) →+ (Thr a → A) where
  toFun φ p := φ p
  map_zero' := rfl
  map_add' _ _ := rfl

variable [Fintype A] (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

/-- **The trace formula on the torus, exact**, for the direction `a` and the magnetic flux `φ`. The states depend on the sides `S` of the slices only. The number of steps `L a` is even. -/
theorem exists_box_family {β : ℝ} (hβ : 0 ≤ β) {a : Axis} (R : ∀ (S : Fin 3 → ℕ) [∀ k, NeZero (S k)], StripRule A (toUGroup g) S a) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)]
    {φ : Directions → A} (hφ : ∀ p, Through a p → φ p = 0) :
    ∃ (ι : Type) (μ : ι → ℝ) (χ : ι → AddChar (Directions → A) ℂ), (∀ i, 0 ≤ μ i) ∧ (∀ j, 1 ≤ j → Summable fun i => μ i ^ j) ∧
      ∀ L : Axis → ℕ+, Sd L a = S → ∀ j, 1 ≤ j → (L a).val = 2 * j → ∀ k : Directions → A, (∀ p, ¬ Through a p → k p = 0) →
        HasSum (fun i => χ i k * ((μ i ^ j : ℝ) : ℂ)) ((wgt A * readZ haar β (R (Sd L a)) (φ + k) : ℝ) : ℂ) := by
  classical
  have hE : MeasurableSet {x | (R S).mag x = fun p => φ p.1} := (R S).mag_meas _
  obtain ⟨ι, μ, χ, m0, sm, H⟩ := exists_twist_family hβ (measurable_endsIn hE) (abs_endsIn _) (endsIn_symm _) (R S).ele_meas (fun a W b => (R S).odd a W b)
  refine ⟨ι, μ, fun i => (χ i).compAddMonoidHom (resT A a), m0, sm, fun L hL j hj hn k hk => ?_⟩
  subst hL
  have h := H (resT A a k) j (L a).val hj hn.symm
  have card : (Fintype.card (Thr a → A) : ℝ) = wgt A := by rw [Fintype.card_fun, card_thr]; push_cast; rfl
  rw [card] at h
  suffices hs : readZ haar β (R (Sd L a)) (φ + k) = twistZ β (endsIn {x | (R (Sd L a)).mag x = fun p => φ p.1}) (R (Sd L a)).ele (L a).val (resT A a k) by rw [hs]; exact h
  unfold readZ twistZ
  rw [integral_toBox haar β a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only
  congr 1
  have e1 := prod_endsIn {x | (R (Sd L a)).mag x = fun p => φ p.1} (sliceV V) (sliceW V)
  rw [e1]
  have m : (∀ t, sliceV V t ∈ {x | (R (Sd L a)).mag x = fun p => φ p.1}) ↔ ∀ t, (R (Sd L a)).mag (sliceAt a (toBox g L a V) t) = fun p => (φ + k) p.1 := by
    refine forall_congr' fun t => ?_
    rw [sliceAt_toBox]
    show _ = _ ↔ _
    rw [show (fun p : Off a => (φ + k) p.1) = fun p : Off a => φ p.1 from funext fun p => by rw [Pi.add_apply, hk p.1 p.2, add_zero]]
  have s : (∑ t, (R (Sd L a)).ele (stepAt a (toBox g L a V) t) = fun p => (φ + k) p.1) ↔ ∑ t, (R (Sd L a)).ele (sliceV V t, sliceW V t, sliceV V (t + 1)) = resT A a k := by
    simp only [stepAt, sliceAt_toBox, linksAt_toBox]
    rw [show (fun p : Thr a => (φ + k) p.1) = resT A a k from funext fun p => by rw [Pi.add_apply, hφ p.1 p.2, zero_add]; rfl]
  by_cases h1 : ∀ t, sliceV V t ∈ {x | (R (Sd L a)).mag x = fun p => φ p.1}
  · rw [Set.indicator_of_mem (by exact h1), one_mul]
    by_cases h2 : ∑ t, (R (Sd L a)).ele (sliceV V t, sliceW V t, sliceV V (t + 1)) = resT A a k
    · rw [if_pos h2, if_pos (show Splits (R (Sd L a)) (toBox g L a V) (φ + k) from ⟨m.1 h1, s.2 h2⟩)]
    · rw [if_neg h2, if_neg fun h => h2 (s.1 h.2)]
  · rw [Set.indicator_of_notMem (by exact h1), zero_mul, if_neg fun h => h1 (m.2 h.1)]

open Classical in
/-- **The trace of a power of the block** for a set of slices orthogonal to `a`, on a torus with any number of steps. -/
theorem hasSum_block_box {β : ℝ} (hβ : 0 ≤ β) {a : Axis} (h2 : 2 ≤ (L a).val) {E : Set (SConfigG (toUGroup g) (Sd L a))} (hE : MeasurableSet E) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbertG (toUGroup g) (Sd L a))) {μ : ι → ℝ} (hb : ∀ i, YangMills.Defect.block (G := toUGroup g) hβ hE (b i) = (μ i : ℂ) • b i) :
    HasSum (fun i => μ i ^ (L a).val) (∫ U, (if ∀ t, sliceAt a U t ∈ E then 1 else 0) * Real.exp (-β * boxEnergy U) ∂(Measure.pi fun _ : BoxSite L × Axis => haar)) := by
  have h := hasSum_block_ring hβ hE b hb h2
  convert h using 1
  rw [integral_toBox haar β a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only
  congr 1
  simp only [sliceAt_toBox, Set.indicator, Set.mem_setOf_eq]

end Read
end YangMills.BridgeOp

#print axioms YangMills.BridgeOp.exists_box_family
#print axioms YangMills.BridgeOp.hasSum_block_box
