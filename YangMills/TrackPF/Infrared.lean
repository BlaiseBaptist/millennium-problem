import YangMills.TrackPF.Chain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Track PF: the infrared bound in one direction

`Λ ≃ Fin n × Y` is a finite set of sites, periodic of even length `n ≥ 4` in the first direction.
Spins `φ (σ x)` are unit vectors. The weight is `exp(β Σ_x ⟨φ σ_x, φ σ_{x+1}⟩)` times any bounded
weight that acts inside each slice and is the same on all slices. `infrared`:
`E (Σ_x ⟨h_x, φ σ_x - φ σ_{x+1}⟩)² ≤ (1/β) Σ_x |h_x|²`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace YangMills.TrackPF

theorem cosh_lower (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, Real.cosh_sq] at this
    linarith
  have h2 : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
    rw [← sq_abs (x / 2), ← sq_abs (Real.sinh (x / 2)), Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.2 (abs_nonneg _)) 2
  rw [h]; nlinarith

section tuples
variable {X : Type*} [MeasurableSpace X]

theorem mcons {W : Type*} [MeasurableSpace W] {k : ℕ} {f : W → X} {g : W → Fin k → X}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun w => (Fin.cons (f w) (g w) : Fin (k + 1) → X) := by
  rw [measurable_pi_iff]
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]; exact hf
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp hg

theorem msnoc {W : Type*} [MeasurableSpace W] {k : ℕ} {f : W → X} {g : W → Fin k → X}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun w => (Fin.snoc (g w) (f w) : Fin (k + 1) → X) := by
  rw [measurable_pi_iff]
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [Fin.snoc_last]; exact hf
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp hg

theorem piFin_symm (k : ℕ) (w : X × (Fin k → X)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => X) 0).symm w
      = (Fin.cons w.1 w.2 : Fin (k + 1) → X) := by
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']

theorem lintegral_fin_prod (ν : Measure X) [SigmaFinite ν] (n : ℕ) (f : Fin n → X → ENNReal)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ z, ∏ i, f i (z i) ∂(Measure.pi fun _ : Fin n => ν) = ∏ i, ∫⁻ t, f i t ∂ν := by
  induction n with
  | zero => simp
  | succ n ih =>
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
    have mf : Measurable fun z : Fin (n + 1) → X => ∏ i, f i (z i) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    rw [← mp.lintegral_comp mf]
    simp_rw [piFin_symm, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have mg : Measurable fun z : Fin n → X => ∏ i : Fin n, f i.succ (z i) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (hf 0).aemeasurable mg.aemeasurable, ih _ fun i => hf i.succ]

end tuples

section ring
variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {β : ℝ} {φ : X → V}

variable {ν} in
theorem mkb (hφ : Measurable φ) (h : V) {W : Type*} [MeasurableSpace W] {f g : W → X}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun y => kb β φ h (f y) (g y) := by
  unfold kb; exact (measurable_gk β).comp (((hφ.comp hf).sub (hφ.comp hg)).sub_const h)

/-- A chain kernel as an integral over the interior points. -/
theorem P_ofFn (hβ : 0 ≤ β) (hφ : Measurable φ) (k : ℕ) (h : Fin (k + 1) → V) (x y : X) :
    P ν β φ (List.ofFn h) x y = ∫ z : Fin k → X, ∏ i : Fin (k + 1),
      kb β φ (h i) ((Fin.cons x z : Fin (k + 1) → X) i) ((Fin.snoc z y : Fin (k + 1) → X) i)
        ∂(Measure.pi fun _ => ν) := by
  induction k generalizing x with
  | zero =>
    rw [Measure.pi_of_empty _ (fun i => i.elim0), integral_dirac, Fin.prod_univ_one]
    rfl
  | succ k ih =>
    rw [List.ofFn_succ, P_cons (by simp)]
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0).symm
    rw [← mp.integral_comp']
    have m1 : Measurable fun w : X × (Fin k → X) => ∏ i : Fin (k + 1 + 1),
        kb β φ (h i) ((Fin.cons x (Fin.cons w.1 w.2 : Fin (k + 1) → X) : Fin (k + 1 + 1) → X) i)
          ((Fin.snoc (Fin.cons w.1 w.2 : Fin (k + 1) → X) y : Fin (k + 1 + 1) → X) i) := by
      have c0 := mcons (k := k) (measurable_fst (α := X) (β := Fin k → X)) measurable_snd
      have c1 := mcons (f := fun _ : X × (Fin k → X) => x) measurable_const c0
      have c2 := msnoc (f := fun _ : X × (Fin k → X) => y) measurable_const c0
      refine Finset.measurable_prod _ fun i _ => ?_
      refine mkb hφ (h i) ?_ ?_
      · exact measurable_pi_iff.1 c1 i
      · exact measurable_pi_iff.1 c2 i
    simp_rw [piFin_symm]
    rw [integral_prod]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only []
      rw [ih, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only []
      rw [Fin.prod_univ_succ (n := k + 1)]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fin.cons_succ, ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_succ]
    · refine Integrable.of_bound m1.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => kb_nonneg _ _ _)]
      exact Finset.prod_le_one (fun i _ => kb_nonneg _ _ _) fun i _ => kb_le_one hβ _ _ _

/-- The ring as an integral over all its points. -/
theorem tr_ofFn (hβ : 0 ≤ β) (hφ : Measurable φ) (k : ℕ) (h : Fin (k + 1) → V) :
    tr ν β φ (List.ofFn h) = ∫ z : Fin (k + 1) → X, ∏ i, kb β φ (h i) (z i) (z (i + 1))
      ∂(Measure.pi fun _ => ν) := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0).symm
  rw [← mp.integral_comp']
  simp_rw [piFin_symm]
  have c0 := mcons (k := k) (measurable_fst (α := X) (β := Fin k → X)) measurable_snd
  rw [integral_prod]
  · unfold tr
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only []
    rw [P_ofFn ν hβ hφ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, Fin.last_add_one, Fin.cons_zero]
    · rw [Fin.snoc_castSucc, Fin.coeSucc_eq_succ, Fin.cons_succ]
  · refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1
      (Filter.Eventually.of_forall fun w => ?_)
    · refine Finset.measurable_prod _ fun i _ => ?_
      refine mkb hφ (h i) ?_ ?_
      · exact measurable_pi_iff.1 c0 i
      · exact measurable_pi_iff.1 c0 (i + 1)
    · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => kb_nonneg _ _ _)]
      exact Finset.prod_le_one (fun i _ => kb_nonneg _ _ _) fun i _ => kb_le_one hβ _ _ _

theorem ring_domination (hβ : 0 ≤ β) (hφ : Measurable φ) {k m : ℕ} (hm : 1 ≤ m)
    (hk : k + 1 = 2 * (m + 1)) (h : Fin (k + 1) → V) :
    ∫ z : Fin (k + 1) → X, ∏ i, kb β φ (h i) (z i) (z (i + 1)) ∂(Measure.pi fun _ => ν) ≤
      ∫ z : Fin (k + 1) → X, ∏ i, kb β φ (0 : V) (z i) (z (i + 1)) ∂(Measure.pi fun _ => ν) := by
  have h1 := tr_ofFn ν hβ hφ k h
  have h2 := tr_ofFn ν hβ hφ k (fun _ => (0 : V))
  rw [← h1, ← h2]
  have := tr_le (ν := ν) hβ hφ hm (List.ofFn h) (by rw [List.length_ofFn, hk])
  rwa [zs, ← hk, ← List.ofFn_const] at this

end ring

section lattice
variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Λ Y : Type*} [Fintype Λ] [Fintype Y] {k : ℕ}

/-- Slices and sites. -/
theorem measurePreserving_slices (e : Λ ≃ Fin (k + 1) × Y) :
    MeasurePreserving (fun (z : Fin (k + 1) → Y → S) (x : Λ) => z (e x).1 (e x).2)
      (Measure.pi fun _ => Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  refine ⟨by fun_prop, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have : (fun (z : Fin (k + 1) → Y → S) (x : Λ) => z (e x).1 (e x).2) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => Set.univ.pi fun y => s (e.symm (i, y)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i y; simpa using h (e.symm (i, y))
    · intro h x; simpa using h (e x).1 (e x).2
  rw [this, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [← Fintype.prod_prod_type' (fun i y => μ (s (e.symm (i, y))))]
  exact (Fintype.prod_equiv e _ _ (by simp)).symm

/-- The neighbour in the ring direction. -/
def nx (e : Λ ≃ Fin (k + 1) × Y) (x : Λ) : Λ := e.symm ((e x).1 + 1, (e x).2)

/-- The weight: coupling along the ring times an equal weight `w` on each slice. -/
def wt (β : ℝ) (φ : S → E) (w : (Y → S) → ℝ) (e : Λ ≃ Fin (k + 1) × Y) (σ : Λ → S) : ℝ :=
  Real.exp (β * ∑ x, ⟪φ (σ x), φ (σ (nx e x))⟫_ℝ) * ∏ i, w fun y => σ (e.symm (i, y))

variable {μ} {β : ℝ} {φ : S → E} {w : (Y → S) → ℝ}

theorem measurable_wt (hφ : Measurable φ) (hw : Measurable w) (e : Λ ≃ Fin (k + 1) × Y) :
    Measurable (wt β φ w e) := by
  unfold wt
  refine Measurable.mul (by fun_prop) (Finset.measurable_prod _ fun i _ => hw.comp (by fun_prop))

theorem wt_nonneg (hw0 : ∀ s, 0 ≤ w s) (e : Λ ≃ Fin (k + 1) × Y) (σ : Λ → S) :
    0 ≤ wt β φ w e σ :=
  mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => hw0 _)

theorem abs_inner_le (h1 : ∀ s, ‖φ s‖ = 1) (s t : S) : |⟪φ s, φ t⟫_ℝ| ≤ 1 := by
  have := abs_real_inner_le_norm (φ s) (φ t)
  rwa [h1, h1, one_mul] at this

theorem wt_le (hβ : 0 ≤ β) (h1 : ∀ s, ‖φ s‖ = 1) (hw0 : ∀ s, 0 ≤ w s) {c : ℝ}
    (hc : ∀ s, w s ≤ c) (e : Λ ≃ Fin (k + 1) × Y) (σ : Λ → S) :
    wt β φ w e σ ≤ Real.exp (β * Fintype.card Λ) * c ^ (k + 1) := by
  unfold wt
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => hw0 _) (Real.exp_pos _).le
  · refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hβ)
    calc _ ≤ ∑ _x : Λ, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => (le_abs_self _).trans (abs_inner_le h1 _ _)
      _ = _ := by simp
  · calc _ ≤ ∏ _i : Fin (k + 1), c := Finset.prod_le_prod (fun _ _ => hw0 _) fun _ _ => hc _
      _ = _ := by simp

/-- The linear observable `Σ_x ⟨h_x, φ σ_x - φ σ_{x+1}⟩`. -/
def lin (φ : S → E) (e : Λ ≃ Fin (k + 1) × Y) (h : Λ → E) (σ : Λ → S) : ℝ :=
  ∑ x, ⟪h x, φ (σ x) - φ (σ (nx e x))⟫_ℝ

theorem measurable_lin (hφ : Measurable φ) (e : Λ ≃ Fin (k + 1) × Y) (h : Λ → E) :
    Measurable (lin φ e h) := by unfold lin; fun_prop

/-- **Gaussian domination on the lattice**, for shifts on the bonds of the ring direction. -/
theorem lattice_domination (hβ : 0 ≤ β) (hφ : Measurable φ) (h1 : ∀ s, ‖φ s‖ = 1)
    (hw : Measurable w) (hw0 : ∀ s, 0 ≤ w s) {c : ℝ} (hc : ∀ s, w s ≤ c)
    (e : Λ ≃ Fin (k + 1) × Y) {m : ℕ} (hm : 1 ≤ m) (hk : k + 1 = 2 * (m + 1)) (h : Λ → E) :
    ∫ σ, Real.exp (β * lin φ e h σ) * wt β φ w e σ ∂(Measure.pi fun _ => μ) ≤
      Real.exp (β / 2 * ∑ x, ‖h x‖ ^ 2) * ∫ σ, wt β φ w e σ ∂(Measure.pi fun _ => μ) := by
  let ν₀ : Measure (Y → S) := Measure.pi fun _ => μ
  let W : (Y → S) → NNReal := fun s => (w s).toNNReal
  have hW : Measurable W := hw.real_toNNReal
  let ν : Measure (Y → S) := ν₀.withDensity fun s => (W s : ENNReal)
  haveI : IsFiniteMeasure ν := by
    refine isFiniteMeasure_withDensity ?_
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal c) ENNReal.ofReal_ne_top ?_
    calc _ ≤ ∫⁻ _s, ENNReal.ofReal c ∂ν₀ :=
          lintegral_mono fun s => ENNReal.ofReal_le_ofReal (hc s)
      _ = _ := by simp [ν₀]
  let Φ : (Y → S) → PiLp 2 (fun _ : Y => E) := fun s => WithLp.toLp 2 fun y => φ (s y)
  letI : MeasurableSpace (PiLp 2 (fun _ : Y => E)) := borel _
  haveI : BorelSpace (PiLp 2 (fun _ : Y => E)) := ⟨rfl⟩
  have hΦ : Measurable Φ :=
    (PiLp.continuous_toLp 2 (fun _ : Y => E)).measurable.comp (by fun_prop)
  -- densities on the product of slices
  have dens : ∀ F : (Fin (k + 1) → Y → S) → ℝ,
      ∫ z, F z ∂(Measure.pi fun _ => ν) = ∫ z, (∏ i, w (z i)) * F z ∂(Measure.pi fun _ => ν₀) := by
    intro F
    have hpi : (Measure.pi fun _ : Fin (k + 1) => ν) =
        (Measure.pi fun _ : Fin (k + 1) => ν₀).withDensity fun z => ((∏ i, W (z i) : NNReal) : ENNReal) := by
      refine Measure.pi_eq fun s hs => ?_
      rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
      have : ∀ z : Fin (k + 1) → Y → S, (Set.univ.pi s).indicator
          (fun z => ((∏ i, W (z i) : NNReal) : ENNReal)) z =
          ∏ i, (s i).indicator (fun t => (W t : ENNReal)) (z i) := by
        intro z
        by_cases hz : z ∈ Set.univ.pi s
        · rw [Set.indicator_of_mem hz]
          push_cast
          exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hz i trivial)
            (fun t => (W t : ENNReal))).symm
        · rw [Set.indicator_of_notMem hz]
          simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
          obtain ⟨i, hi⟩ := hz
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
      simp_rw [this]
      rw [lintegral_fin_prod ν₀ (k + 1) (fun i t => (s i).indicator (fun t => (W t : ENNReal)) t)
        (fun i => hW.coe_nnreal_ennreal.indicator (hs i))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]
    have mW : Measurable fun z : Fin (k + 1) → Y → S => ∏ i, W (z i) :=
      Finset.measurable_prod _ fun i _ => hW.comp (measurable_pi_apply i)
    rw [hpi, integral_withDensity_eq_integral_smul mW]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [NNReal.smul_def, NNReal.coe_prod, smul_eq_mul, W]
    congr 1
    exact Finset.prod_congr rfl fun i _ => Real.coe_toNNReal _ (hw0 _)
  -- the weight on slices
  have key : ∀ (g : Λ → E) (z : Fin (k + 1) → Y → S),
      (∏ i, w (z i)) * ∏ i, kb β Φ (WithLp.toLp 2 fun y => g (e.symm (i, y))) (z i) (z (i + 1)) =
      (Real.exp (β * lin φ e g fun x => z (e x).1 (e x).2) *
        wt β φ w e fun x => z (e x).1 (e x).2) *
        Real.exp (-(β / 2) * ∑ x, ‖g x‖ ^ 2 - β * Fintype.card Λ) := by
    intro g z
    have s1 : ∀ f : Λ → ℝ, ∑ x, f x = ∑ i, ∑ y, f (e.symm (i, y)) := fun f => by
      rw [← Fintype.sum_prod_type' (fun i y => f (e.symm (i, y)))]
      exact Fintype.sum_equiv e _ _ (by simp)
    unfold kb gk wt
    rw [← Real.exp_sum]
    have : ∏ i, w (fun y => (fun x => z (e x).1 (e x).2) (e.symm (i, y))) = ∏ i, w (z i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1; funext y; simp
    rw [this]
    have hx : ∀ a b c d : ℝ, a * (b * d) * c = d * (a * b * c) := by intros; ring
    rw [hx, ← Real.exp_add, ← Real.exp_add]
    congr 2
    have card : (Fintype.card Λ : ℝ) = ∑ _x : Λ, (1 : ℝ) := by simp
    unfold lin nx
    rw [card, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, s1, s1, s1, s1,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.apply_symm_apply]
    change -(β / 2) * ‖φ (z i y) - φ (z (i + 1) y) - g (e.symm (i, y))‖ ^ 2 = _
    rw [norm_sub_sq_real, norm_sub_sq_real, h1, h1, real_inner_comm (g (e.symm (i, y)))]
    ring
  have mp := measurePreserving_slices μ e
  have conv : ∀ g : Λ → E, ∫ z : Fin (k + 1) → Y → S,
      ∏ i, kb β Φ (WithLp.toLp 2 fun y => g (e.symm (i, y))) (z i) (z (i + 1))
        ∂(Measure.pi fun _ => ν) =
      (∫ σ, Real.exp (β * lin φ e g σ) * wt β φ w e σ ∂(Measure.pi fun _ => μ)) *
        Real.exp (-(β / 2) * ∑ x, ‖g x‖ ^ 2 - β * Fintype.card Λ) := by
    intro g
    rw [dens, ← integral_mul_const, ← mp.map_eq, integral_map mp.measurable.aemeasurable]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun z => key g z)
    · exact ((((measurable_lin hφ e g).const_mul β).exp.mul (measurable_wt hφ hw e)).mul_const
        _).aestronglyMeasurable
  have dom := ring_domination ν hβ hΦ hm hk (fun i => WithLp.toLp 2 fun y => h (e.symm (i, y)))
  rw [conv h] at dom
  have c0 := conv (fun _ => 0)
  have z0 : (WithLp.toLp 2 fun _ : Y => (0 : E)) = (0 : PiLp 2 fun _ : Y => E) := rfl
  simp only [z0] at c0
  rw [c0] at dom
  have l0 : ∀ σ : Λ → S, lin φ e (fun _ => 0) σ = 0 := fun σ => by simp [lin]
  simp only [l0, mul_zero, Real.exp_zero, one_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_sub] at dom
  have hx : Real.exp (-(β / 2) * ∑ x, ‖h x‖ ^ 2 - β * Fintype.card Λ) =
      Real.exp (-(β * Fintype.card Λ)) * (Real.exp (β / 2 * ∑ x, ‖h x‖ ^ 2))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [hx] at dom
  have p1 := Real.exp_pos (-(β * Fintype.card Λ))
  have p2 := Real.exp_pos (β / 2 * ∑ x, ‖h x‖ ^ 2)
  set I := ∫ σ, Real.exp (β * lin φ e h σ) * wt β φ w e σ ∂(Measure.pi fun _ => μ)
  have : I * (Real.exp (β / 2 * ∑ x, ‖h x‖ ^ 2))⁻¹ ≤ ∫ σ, wt β φ w e σ ∂(Measure.pi fun _ => μ) := by
    refine le_of_mul_le_mul_right ?_ p1
    calc _ = _ := by ring
      _ ≤ _ := dom
  rwa [← div_eq_mul_inv, div_le_iff₀ p2, mul_comm] at this

/-- **The infrared bound**, second-moment form. -/
theorem infrared (hβ : 0 < β) (hφ : Measurable φ) (h1 : ∀ s, ‖φ s‖ = 1)
    (hw : Measurable w) (hw0 : ∀ s, 0 ≤ w s) {c : ℝ} (hc : ∀ s, w s ≤ c)
    (e : Λ ≃ Fin (k + 1) × Y) {m : ℕ} (hm : 1 ≤ m) (hk : k + 1 = 2 * (m + 1)) (h : Λ → E) :
    ∫ σ, lin φ e h σ ^ 2 * wt β φ w e σ ∂(Measure.pi fun _ => μ) ≤
      (1 / β * ∑ x, ‖h x‖ ^ 2) * ∫ σ, wt β φ w e σ ∂(Measure.pi fun _ => μ) := by
  set H := ∑ x, ‖h x‖ ^ 2 with hH
  set Z := ∫ σ, wt β φ w e σ ∂(Measure.pi fun _ : Λ => μ) with hZ
  set I := ∫ σ, lin φ e h σ ^ 2 * wt β φ w e σ ∂(Measure.pi fun _ : Λ => μ) with hI
  have hZ0 : 0 ≤ Z := integral_nonneg fun σ => wt_nonneg hw0 e σ
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc0 : 0 ≤ c := by
    obtain ⟨s⟩ : Nonempty S := μ.nonempty_of_neZero
    exact (hw0 fun _ => s).trans (hc _)
  -- everything is bounded
  have lb : ∀ (g : Λ → E) (σ : Λ → S), |lin φ e g σ| ≤ ∑ x, ‖g x‖ * 2 := by
    intro g σ
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_sub_le _ _).trans ?_
    rw [h1, h1]; norm_num
  have wb := wt_le (e := e) hβ.le h1 hw0 hc
  have mw := measurable_wt (β := β) hφ hw e
  have int : ∀ {F : (Λ → S) → ℝ} {b : ℝ}, Measurable F → (∀ σ, |F σ| ≤ b) →
      Integrable (fun σ => F σ * wt β φ w e σ) (Measure.pi fun _ : Λ => μ) := by
    intro F b hF hb
    refine Integrable.of_bound (hF.mul mw).aestronglyMeasurable
      (b * (Real.exp (β * Fintype.card Λ) * c ^ (k + 1))) (Filter.Eventually.of_forall fun σ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_nonneg hw0 e σ)]
    exact mul_le_mul (hb σ) (wb σ) (wt_nonneg hw0 e σ) ((abs_nonneg _).trans (hb σ))
  -- the bound at size ε
  have step : ∀ ε : ℝ, β ^ 2 * ε ^ 2 / 2 * I ≤ (Real.exp (β * ε ^ 2 * H / 2) - 1) * Z := by
    intro ε
    have d : ∀ s : ℝ, s ^ 2 = 1 → ∫ σ, Real.exp (s * (β * ε * lin φ e h σ)) * wt β φ w e σ
        ∂(Measure.pi fun _ : Λ => μ) ≤ Real.exp (β * ε ^ 2 * H / 2) * Z := by
      intro s hs
      have := lattice_domination (μ := μ) hβ.le hφ h1 hw hw0 hc e hm hk fun x => (s * ε) • h x
      have e1 : ∀ σ, β * lin φ e (fun x => (s * ε) • h x) σ = s * (β * ε * lin φ e h σ) := by
        intro σ
        unfold lin
        simp_rw [inner_smul_left, ← Finset.mul_sum]
        simp; ring
      have e2 : β / 2 * ∑ x, ‖(s * ε) • h x‖ ^ 2 = β * ε ^ 2 * H / 2 := by
        simp_rw [norm_smul, mul_pow, ← Finset.mul_sum, ← hH, Real.norm_eq_abs, sq_abs, mul_pow, hs]
        ring
      simp_rw [e1, e2] at this
      exact this
    have d1 := d 1 (by norm_num)
    have d2 := d (-1) (by norm_num)
    have eb : ∀ s : ℝ, |s| = 1 → ∀ σ, |Real.exp (s * (β * ε * lin φ e h σ))| ≤
        Real.exp (|β * ε| * ∑ x, ‖h x‖ * 2) := by
      intro s hs σ
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul, hs, one_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (lb h σ) (abs_nonneg _)
    have me : ∀ s : ℝ, Measurable fun σ : Λ → S => Real.exp (s * (β * ε * lin φ e h σ)) := fun s =>
      (((measurable_lin hφ e h).const_mul _).const_mul _).exp
    have i1 := int (me 1) (eb 1 (by simp))
    have i2 := int (me (-1)) (eb (-1) (by simp))
    have i3 := int (F := fun _ => 1) (b := 1) measurable_const (by simp)
    have i4 := int (F := fun σ => lin φ e h σ ^ 2) (b := (∑ x, ‖h x‖ * 2) ^ 2)
      ((measurable_lin hφ e h).pow_const 2) (fun σ => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (lb h σ) 2)
    have mono : ∫ σ, (2 * (1 * wt β φ w e σ) + β ^ 2 * ε ^ 2 * (lin φ e h σ ^ 2 * wt β φ w e σ))
          ∂(Measure.pi fun _ : Λ => μ) ≤
        ∫ σ, (Real.exp (1 * (β * ε * lin φ e h σ)) * wt β φ w e σ +
          Real.exp (-1 * (β * ε * lin φ e h σ)) * wt β φ w e σ) ∂(Measure.pi fun _ : Λ => μ) := by
      refine integral_mono ((i3.const_mul 2).add (i4.const_mul _)) (i1.add i2) fun σ => ?_
      have hw' := wt_nonneg (β := β) (φ := φ) hw0 e σ
      have hch := cosh_lower (β * ε * lin φ e h σ)
      rw [Real.cosh_eq] at hch
      simp only [one_mul, neg_mul]
      nlinarith
    rw [integral_add i1 i2, integral_add (i3.const_mul 2) (i4.const_mul _)] at mono
    simp only [integral_const_mul, one_mul] at mono
    simp only [one_mul] at d1
    rw [← hI, ← hZ] at mono
    linarith
  -- let ε → 0
  have lim : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → β ^ 2 / 2 * I ≤ (β * H / 2) * Real.exp (β * H / 2 * δ) * Z := by
    intro δ hδ hδ1
    have s := step (√δ)
    rw [Real.sq_sqrt hδ.le] at s
    have ex : Real.exp (β * δ * H / 2) - 1 ≤ (β * δ * H / 2) * Real.exp (β * δ * H / 2) := by
      have := Real.add_one_le_exp (-(β * δ * H / 2))
      have hp := Real.exp_pos (β * δ * H / 2)
      have he : Real.exp (-(β * δ * H / 2)) * Real.exp (β * δ * H / 2) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have := s.trans (mul_le_mul_of_nonneg_right ex hZ0)
    refine le_of_mul_le_mul_left ?_ hδ
    calc _ = β ^ 2 * δ / 2 * I := by ring
      _ ≤ _ := this
      _ = _ := by rw [show β * δ * H / 2 = β * H / 2 * δ by ring]; ring
  have cont : Filter.Tendsto (fun δ : ℝ => (β * H / 2) * Real.exp (β * H / 2 * δ) * Z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((β * H / 2) * Real.exp (β * H / 2 * 0) * Z)) := by
    refine Filter.Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
  have fin : β ^ 2 / 2 * I ≤ (β * H / 2) * Real.exp (β * H / 2 * 0) * Z := by
    refine ge_of_tendsto cont ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
    exact lim δ hδ.1 hδ.2
  rw [mul_zero, Real.exp_zero, mul_one] at fin
  have hβ2 : 0 < β ^ 2 / 2 := by positivity
  refine le_of_mul_le_mul_left (fin.trans (le_of_eq ?_)) hβ2
  field_simp

end lattice

end YangMills.TrackPF
