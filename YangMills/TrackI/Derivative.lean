import YangMills.TrackI.Expect

/-!
# Track I, item 1: the defect as an integral of a finite-size plaquette difference

`plaq = 1 − Re tr U_p / d`. For `L ≥ 1`, `0 ≤ β`:

* `defect_zero_beta`: `defect G 0 L = 0`;
* `defect_eq_integral_sum`: `defect = ∫₀^β Σ_{p ∈ (2L)⁴} (⟨plaq p⟩_{(2L)⁴} − ⟨plaq (cov p)⟩_{L×(2L)³})`;
* `defect_eq_integral`: `= ∫₀^β 16 L⁴ Σ_o (P_{(2L)⁴}(o) − P_{L×(2L)³}(o))`, `o` over 6 orientations;
* `defect_eq_integral_two`: `= ∫₀^β 48 L⁴ (2 P_{(2L)⁴} − P^time_{L×(2L)³} − P^space_{L×(2L)³})`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMillsMassGap.LSymm Dob.Seed Dob.Geom

namespace YangMills.TrackI

variable {d : ℕ} {G : UGroup d}

/-- The six plaquette orientations `μ < ν`. -/
abbrev Ori := {o : Fin 4 × Fin 4 // o.1 < o.2}

/-- Mean plaquette `⟨1 − Re tr U_p/d⟩` at the origin of `RTorus n S`, in the plane `(μ, ν)`. -/
noncomputable def meanPlaq (G : UGroup d) (n : ℕ) (S : Fin 3 → ℕ) [NeZero n] [∀ k, NeZero (S k)]
    (β : ℝ) (μ ν : Fin 4) : ℝ :=
  ∫ U, pterm U (0 : RTorus n S) μ ν ∂(ymMeasureG G (Site := RTorus n S) β)

section General

variable {n : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem shift_add (x a : RTorus n S) (μ : Fin 4) :
    Lattice4D.shift x μ + a = Lattice4D.shift (x + a) μ := by
  induction μ using Fin.cases with
  | zero =>
    refine Prod.ext ?_ rfl
    show x.1 + 1 + a.1 = x.1 + a.1 + 1
    ring
  | succ k =>
    refine Prod.ext rfl (funext fun j => ?_)
    show (x.2 j + if j = k then 1 else 0) + a.2 j = (x.2 j + a.2 j) + if j = k then 1 else 0
    ring

/-- **Translation invariance of the mean plaquette.** -/
theorem expect_pterm_translate {β : ℝ} (hβ : 0 ≤ β) (x : RTorus n S) (μ ν : Fin 4) :
    ∫ U, pterm U x μ ν ∂(ymMeasureG G (Site := RTorus n S) β) = meanPlaq G n S β μ ν := by
  have := expect_pterm_iso (G := G) (Equiv.addRight x) (Equiv.refl (Fin 4))
    (fun y μ => shift_add y x μ) hβ 0 μ ν
  simpa [meanPlaq] using this.symm

theorem expect_plaq {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette (RTorus n S)) :
    ∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus n S) β)
      = meanPlaq G n S β p.dir1 p.dir2 :=
  expect_pterm_translate hβ p.site p.dir1 p.dir2

theorem meanPlaq_symm (β : ℝ) (μ ν : Fin 4) : meanPlaq G n S β μ ν = meanPlaq G n S β ν μ := by
  unfold meanPlaq
  simp only [pterm_symm _ _ μ ν]

theorem continuousOn_meanPlaq (o : Ori) :
    ContinuousOn (fun β => meanPlaq G n S β o.1.1 o.1.2) (Ici 0) :=
  continuousOn_expect (continuous_plaqTerm ⟨0, o.1.1, o.1.2, o.2⟩)

theorem meanPlaq_nonneg (β : ℝ) (o : Ori) : 0 ≤ meanPlaq G n S β o.1.1 o.1.2 :=
  integral_nonneg fun U => plaqTerm_nonneg U ⟨0, o.1.1, o.1.2, o.2⟩

theorem sum_plaquette (f : Ori → ℝ) :
    ∑ p : Plaquette (RTorus n S), f ⟨(p.dir1, p.dir2), p.h_lt⟩
      = Fintype.card (RTorus n S) * ∑ o : Ori, f o := by
  rw [← (plaqEquiv (RTorus n S)).symm.sum_comp, Fintype.sum_prod_type]
  show ∑ _x : RTorus n S, ∑ o : Ori, f o = _
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end General

section Defect

variable {L : ℕ} [NeZero L]

/-- Sum over the six orientations of the mean plaquette in `(2L)⁴` minus that in `L × (2L)³`. -/
noncomputable def plaqDiff (G : UGroup d) (L : ℕ) [NeZero L] (β : ℝ) : ℝ :=
  ∑ o : Ori, (meanPlaq G (2 * L) (Ssp L) β o.1.1 o.1.2 - meanPlaq G L (Ssp L) β o.1.1 o.1.2)

theorem defect_zero_beta (G : UGroup d) (L : ℕ) : defect G 0 L = 0 := by
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h
    have hz : ZqG G 0 ![0, 0, 0, 0] = 1 := dif_neg fun h => absurd (h 0) (by simp)
    simp only [defect, E8.seed0, FwG, mul_zero, hz, Real.log_one, sub_zero]
  · haveI : NeZero L := ⟨h.ne'⟩
    exact (seed0_eq_Fseed (G := G) 0).trans Fseed_zero

theorem card_sites : (Fintype.card (RTorus (2 * L) (Ssp L)) : ℝ) = 16 * (L : ℝ) ^ 4 := by
  have h := card_plaq_seed (L := L)
  rw [card_plaquette] at h
  push_cast at h ⊢
  nlinarith

theorem sum_plaq_diff {β : ℝ} (hβ : 0 ≤ β) :
    ∑ p : Plaquette (RTorus (2 * L) (Ssp L)),
        (∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus (2 * L) (Ssp L)) β)
          - ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG G (Site := RTorus L (Ssp L)) β))
      = 16 * (L : ℝ) ^ 4 * plaqDiff G L β := by
  simp only [expect_plaq hβ, homP]
  rw [← card_sites]
  exact sum_plaquette fun o =>
    meanPlaq G (2 * L) (Ssp L) β o.1.1 o.1.2 - meanPlaq G L (Ssp L) β o.1.1 o.1.2

theorem hasDerivAt_defect {β : ℝ} (hβ : 0 ≤ β) :
    HasDerivAt (fun b => defect G b L) (16 * (L : ℝ) ^ 4 * plaqDiff G L β) β := by
  have h := hasDerivAt_Fseed (G := G) (L := L) (S := Ssp L) hβ
  rw [sum_plaq_diff hβ] at h
  have e : (fun b => defect G b L) = Fseed G L (Ssp L) := funext fun b => seed0_eq_Fseed b
  rw [e]; exact h

theorem continuousOn_plaqDiff : ContinuousOn (plaqDiff G L) (Ici 0) :=
  continuousOn_finsetSum _ fun o _ => (continuousOn_meanPlaq o).sub (continuousOn_meanPlaq o)

theorem uIcc_subset_Ici {β : ℝ} (hβ : 0 ≤ β) : uIcc 0 β ⊆ Ici (0 : ℝ) := by
  rw [uIcc_of_le hβ]; exact Icc_subset_Ici_self

theorem intervalIntegrable_plaqDiff {β : ℝ} (hβ : 0 ≤ β) :
    IntervalIntegrable (plaqDiff G L) volume 0 β :=
  (continuousOn_plaqDiff.mono (uIcc_subset_Ici hβ)).intervalIntegrable

/-- **Item 1, reduced by translation symmetry.** -/
theorem defect_eq_integral {β : ℝ} (hβ : 0 ≤ β) :
    defect G β L = ∫ t in (0 : ℝ)..β, 16 * (L : ℝ) ^ 4 * plaqDiff G L t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := β)
    (f := fun b => defect G b L) (f' := fun t => 16 * (L : ℝ) ^ 4 * plaqDiff G L t)
    (fun t ht => hasDerivAt_defect (uIcc_subset_Ici hβ ht))
    ((intervalIntegrable_plaqDiff hβ).const_mul _)
  rw [h, defect_zero_beta, sub_zero]

/-- **Item 1, sum over plaquettes of the `(2L)⁴` box.** -/
theorem defect_eq_integral_sum {β : ℝ} (hβ : 0 ≤ β) :
    defect G β L = ∫ t in (0 : ℝ)..β, ∑ p : Plaquette (RTorus (2 * L) (Ssp L)),
        (∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus (2 * L) (Ssp L)) t)
          - ∫ U, plaqTerm U (homP cov p) ∂(ymMeasureG G (Site := RTorus L (Ssp L)) t)) := by
  rw [defect_eq_integral hβ]
  exact intervalIntegral.integral_congr fun t ht => (sum_plaq_diff (uIcc_subset_Ici hβ ht)).symm

end Defect

/-! ## Axis permutations: only two orientations matter -/

section Axes

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- Permuting the spatial axes of a box with equal spatial sides. -/
def spaceIso (σ : Equiv.Perm (Fin 3)) : RTorus n (fun _ => M) ≃ RTorus n (fun _ => M) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr σ (Equiv.refl _))

theorem spaceIso_shift (σ : Equiv.Perm (Fin 3)) (x : RTorus n (fun _ => M)) (μ : Fin 4) :
    spaceIso σ (Lattice4D.shift x μ)
      = Lattice4D.shift (spaceIso σ x) (Equiv.Perm.decomposeFin.symm (0, σ) μ) := by
  induction μ using Fin.cases with
  | zero => simp [spaceIso, rt_shift_zero]
  | succ k =>
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
    rw [rt_shift_succ, rt_shift_succ]
    refine Prod.ext rfl (funext fun j => ?_)
    show x.2 (σ.symm j) + (if σ.symm j = k then 1 else 0) = x.2 (σ.symm j) + if j = σ k then 1 else 0
    simp only [Equiv.symm_apply_eq]

theorem meanPlaq_space {β : ℝ} (hβ : 0 ≤ β) (σ : Equiv.Perm (Fin 3)) (μ ν : Fin 4) :
    meanPlaq G n (fun _ => M) β μ ν = meanPlaq G n (fun _ => M) β
      (Equiv.Perm.decomposeFin.symm (0, σ) μ) (Equiv.Perm.decomposeFin.symm (0, σ) ν) := by
  have h := expect_pterm_iso (G := G) (spaceIso (n := n) (M := M) σ) _ (spaceIso_shift σ) hβ 0 μ ν
  exact h.trans (expect_pterm_translate hβ _ _ _)

/-- Exchanging time with the first spatial axis of the box `M⁴`. -/
def timeIso : RTorus M (fun _ => M) ≃ RTorus M (fun _ => M) where
  toFun x := (x.2 0, Fin.cons x.1 (Fin.tail x.2))
  invFun x := (x.2 0, Fin.cons x.1 (Fin.tail x.2))
  left_inv x := by simp
  right_inv x := by simp

theorem rt_shift_snd {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] (x : RTorus n S) (μ : Fin 4)
    (j : Fin 3) : (Lattice4D.shift x μ).2 j = x.2 j + if μ = j.succ then 1 else 0 := by
  induction μ using Fin.cases with
  | zero => simp [rt_shift_zero, (Fin.succ_ne_zero j).symm]
  | succ k => simp [rt_shift_succ, sshift, eq_comm]

theorem timeIso_shift (x : RTorus M (fun _ => M)) (μ : Fin 4) :
    timeIso (Lattice4D.shift x μ) = Lattice4D.shift (timeIso x) (Equiv.swap 0 1 μ) := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · rw [rt_shift_fst]
    show (Lattice4D.shift x μ).2 0 = x.2 0 + _
    rw [rt_shift_snd]
    congr 1
    fin_cases μ <;> rfl
  · rw [rt_shift_snd]
    induction j using Fin.cases with
    | zero =>
      show (Lattice4D.shift x μ).1 = x.1 + _
      rw [rt_shift_fst]
      congr 1
      fin_cases μ <;> rfl
    | succ j =>
      show (Lattice4D.shift x μ).2 j.succ = x.2 j.succ + _
      rw [rt_shift_snd]
      congr 1
      fin_cases μ <;> fin_cases j <;> rfl

theorem meanPlaq_time {β : ℝ} (hβ : 0 ≤ β) (μ ν : Fin 4) :
    meanPlaq G M (fun _ => M) β μ ν
      = meanPlaq G M (fun _ => M) β (Equiv.swap 0 1 μ) (Equiv.swap 0 1 ν) := by
  have h := expect_pterm_iso (G := G) (timeIso (M := M)) _ timeIso_shift hβ 0 μ ν
  exact h.trans (expect_pterm_translate hβ _ _ _)

theorem sum_ori (f : Fin 4 → Fin 4 → ℝ) :
    ∑ o : Ori, f o.1.1 o.1.2 = f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  have h : ∑ o : Ori, f o.1.1 o.1.2 = ∑ o : Fin 4 × Fin 4, if o.1 < o.2 then f o.1 o.2 else 0 :=
    sum_lt_pairs fun o => f o.1 o.2
  rw [h, Fintype.sum_prod_type]
  simp [Fin.sum_univ_four]
  ring

/-- With equal spatial sides: 3 time-like planes and 3 space-like planes. -/
theorem sum_meanPlaq {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] (hS : S = fun _ => M) {β : ℝ}
    (hβ : 0 ≤ β) : ∑ o : Ori, meanPlaq G n S β o.1.1 o.1.2
      = 3 * (meanPlaq G n S β 0 1 + meanPlaq G n S β 1 2) := by
  subst hS
  rw [sum_ori]
  have e1 := meanPlaq_space (G := G) (n := n) (M := M) hβ (Equiv.swap 0 1) 0 1
  have e2 := meanPlaq_space (G := G) (n := n) (M := M) hβ (Equiv.swap 0 2) 0 1
  have e3 := meanPlaq_space (G := G) (n := n) (M := M) hβ (Equiv.swap 1 2) 1 2
  have e4 := meanPlaq_space (G := G) (n := n) (M := M) hβ (Equiv.swap 0 2) 1 2
  rw [show Equiv.Perm.decomposeFin.symm (0, Equiv.swap (0 : Fin 3) 1) 0 = 0 by decide,
    show Equiv.Perm.decomposeFin.symm (0, Equiv.swap (0 : Fin 3) 1) 1 = 2 by decide] at e1
  rw [show Equiv.Perm.decomposeFin.symm (0, Equiv.swap (0 : Fin 3) 2) 0 = 0 by decide,
    show Equiv.Perm.decomposeFin.symm (0, Equiv.swap (0 : Fin 3) 2) 1 = 3 by decide] at e2
  rw [show Equiv.Perm.decomposeFin.symm (0, Equiv.swap (1 : Fin 3) 2) 1 = 1 by decide,
    show Equiv.Perm.decomposeFin.symm (0, Equiv.swap (1 : Fin 3) 2) 2 = 3 by decide] at e3
  rw [show Equiv.Perm.decomposeFin.symm (0, Equiv.swap (0 : Fin 3) 2) 1 = 3 by decide,
    show Equiv.Perm.decomposeFin.symm (0, Equiv.swap (0 : Fin 3) 2) 2 = 2 by decide,
    meanPlaq_symm β 3 2] at e4
  linarith

/-- In the box `M⁴` time-like and space-like mean plaquettes agree. -/
theorem meanPlaq_time_space {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] (hS : S = fun _ => M) {β : ℝ}
    (hβ : 0 ≤ β) : meanPlaq G M S β 1 2 = meanPlaq G M S β 0 1 := by
  subst hS
  have e := meanPlaq_time (G := G) (M := M) hβ 1 2
  have e1 := meanPlaq_space (G := G) (n := M) (M := M) hβ (Equiv.swap 0 1) 0 1
  rw [show Equiv.Perm.decomposeFin.symm (0, Equiv.swap (0 : Fin 3) 1) 0 = 0 by decide,
    show Equiv.Perm.decomposeFin.symm (0, Equiv.swap (0 : Fin 3) 1) 1 = 2 by decide] at e1
  rw [show Equiv.swap (0 : Fin 4) 1 1 = 0 by decide,
    show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide] at e
  rw [e, e1]

end Axes

theorem Ssp_eq (L : ℕ) : Ssp L = fun _ => 2 * L := by
  funext k; fin_cases k <;> rfl

theorem plaqDiff_eq {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β) :
    plaqDiff G L β = 3 * (2 * meanPlaq G (2 * L) (Ssp L) β 0 1
      - meanPlaq G L (Ssp L) β 0 1 - meanPlaq G L (Ssp L) β 1 2) := by
  unfold plaqDiff
  rw [Finset.sum_sub_distrib, sum_meanPlaq (Ssp_eq L) hβ, sum_meanPlaq (Ssp_eq L) hβ,
    meanPlaq_time_space (Ssp_eq L) hβ]
  ring

/-- **Item 1, fully reduced**: three numbers per coupling. -/
theorem defect_eq_integral_two {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β) :
    defect G β L = ∫ t in (0 : ℝ)..β, 48 * (L : ℝ) ^ 4 *
      (2 * meanPlaq G (2 * L) (Ssp L) t 0 1
        - meanPlaq G L (Ssp L) t 0 1 - meanPlaq G L (Ssp L) t 1 2) := by
  rw [defect_eq_integral hβ]
  refine intervalIntegral.integral_congr fun t ht => ?_
  show 16 * (L : ℝ) ^ 4 * plaqDiff G L t = _
  rw [plaqDiff_eq (uIcc_subset_Ici hβ ht)]
  ring

end YangMills.TrackI

#print axioms YangMills.TrackI.defect_zero_beta
#print axioms YangMills.TrackI.defect_eq_integral_sum
#print axioms YangMills.TrackI.defect_eq_integral
#print axioms YangMills.TrackI.defect_eq_integral_two
