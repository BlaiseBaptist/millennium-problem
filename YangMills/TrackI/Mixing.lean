import YangMills.TrackI.Derivative

/-!
# Track I, item 2a: time clustering in ONE box bounds the finite-size plaquette difference

`TimeMixing G β n S ε`: in the Wilson measure `ymMeasureG G β` of the box `n × S`,
`|⟨plaq_p · g⟩ − ⟨plaq_p⟩⟨g⟩| ≤ ε(R) · ⟨|g|⟩` for every plaquette `p` and every continuous `g` that
depends only on links at periodic time distance `≥ R` from `p`.

`meanPlaq_compare`: `TimeMixing` in the `2L × S` box gives
`|P_{L × S}(o) − P_{2L × S}(o)| ≤ ε((L−1)/2)`, with constant 1.

Proof: the density `h` of the `L × S` measure relative to the `2L × S` measure (seen on a window of
`L` slices) depends only on links outside the window's interior, is `≥ 0` and has mean `1`. So the
difference is `Cov(plaq, h)`. The norm in `TimeMixing` must be `L¹`: `h` has no useful `L²` or `L^∞`
bound (only `exp(O(β L³))`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMillsMassGap.LSymm Dob.Seed Dob.Geom Dob.Wilson Dob.Slab

namespace YangMills.TrackI

variable {d : ℕ} {G : UGroup d}

/-- Periodic distance on `ℤ/n`. -/
def tdist {n : ℕ} (a b : ZMod n) : ℕ := (a - b).valMinAbs.natAbs

/-- **Clustering hypothesis** in the time direction for the Wilson measure of the box `n × S`. -/
def TimeMixing (G : UGroup d) (β : ℝ) (n : ℕ) (S : Fin 3 → ℕ) [NeZero n] [∀ k, NeZero (S k)]
    (ε : ℕ → ℝ) : Prop :=
  ∀ (p : Plaquette (RTorus n S)) (R : ℕ) (g : GaugeConfig G (RTorus n S) → ℝ), Continuous g →
    (∀ U U' : GaugeConfig G (RTorus n S),
      (∀ ℓ : Link (RTorus n S), R ≤ tdist ℓ.site.1 p.site.1 → U ℓ = U' ℓ) → g U = g U') →
    |∫ U, plaqTerm U p * g U ∂(ymMeasureG G (Site := RTorus n S) β)
        - (∫ U, plaqTerm U p ∂(ymMeasureG G (Site := RTorus n S) β))
          * ∫ U, g U ∂(ymMeasureG G (Site := RTorus n S) β)|
      ≤ ε R * ∫ U, |g U| ∂(ymMeasureG G (Site := RTorus n S) β)

/-! ## Marginals of a product measure -/

theorem map_comp_pi {I J M : Type*} [Fintype I] [Fintype J] [MeasurableSpace M]
    (ν : Measure M) [IsProbabilityMeasure ν] {e : I → J} (he : Function.Injective e) :
    (Measure.pi fun _ : J => ν).map (fun U i => U (e i)) = Measure.pi fun _ : I => ν := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hm : Measurable fun (U : J → M) (i : I) => U (e i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (e i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (U : J → M) (i : I) => U (e i)) ⁻¹' univ.pi s
      = univ.pi fun j => {x | ∀ i, e i = j → x ∈ s i} := by
    ext U
    simp only [mem_preimage, mem_univ_pi, mem_setOf_eq]
    exact ⟨fun h j i hi => hi ▸ h i, fun h i => h (e i) i rfl⟩
  rw [hpre, Measure.pi_pi]
  symm
  refine Finset.prod_of_injOn e he.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_ ?_
  · intro j _ hj
    have : {x : M | ∀ i, e i = j → x ∈ s i} = univ := by
      refine eq_univ_of_forall fun x i hi => absurd ⟨i, ?_, hi⟩ hj
      exact Finset.mem_coe.2 (Finset.mem_univ i)
    rw [this, measure_univ]
  · intro i _
    congr 1
    ext x
    exact ⟨fun hx i' hi' => he hi' ▸ hx, fun hx => hx i rfl⟩

/-! ## The window of `L` slices inside the `2L` box -/

section Window

variable {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- The window: slices `0, …, L − 1` of the `2L` box. -/
def inc (x : RTorus L S) : RTorus (2 * L) S := ((x.1.val : ZMod (2 * L)), x.2)

theorem inc_val (x : RTorus L S) : (inc x).1.val = x.1.val :=
  ZMod.val_cast_of_lt (by have := ZMod.val_lt x.1; omega)

theorem inc_injective : Function.Injective (inc (L := L) (S := S)) := by
  intro x y h
  have h1 : x.1.val = y.1.val := by rw [← inc_val x, ← inc_val y, h]
  have h2 : (inc x).2 = (inc y).2 := by rw [h]
  exact Prod.ext (ZMod.val_injective _ h1) h2

theorem homL_inc_injective : Function.Injective (homL (inc (L := L) (S := S))) := by
  rintro ⟨x, μ⟩ ⟨y, ν⟩ h
  simp only [homL, Link.mk.injEq] at h ⊢
  exact ⟨inc_injective h.1, h.2⟩

theorem homP_inc_injective : Function.Injective (homP (inc (L := L) (S := S))) := by
  rintro ⟨x, μ, ν, h1⟩ ⟨y, μ', ν', h2⟩ h
  simp only [homP, Plaquette.mk.injEq] at h ⊢
  exact ⟨inc_injective h.1, h.2⟩

/-- Restriction of a configuration to the window. -/
def res (U : GaugeConfig G (RTorus (2 * L) S)) : GaugeConfig G (RTorus L S) :=
  fun ℓ => U (homL inc ℓ)

theorem continuous_res : Continuous (res (G := G) (L := L) (S := S)) :=
  continuous_pi fun _ => continuous_apply _

theorem haar_res : (haarConfigG G (Site := RTorus (2 * L) S)).map res
    = haarConfigG G (Site := RTorus L S) :=
  map_comp_pi (haarG G) homL_inc_injective

theorem inc_shift (x : RTorus L S) (hx : x.1.val + 1 < L) (μ : Fin 4) :
    inc (Lattice4D.shift x μ) = Lattice4D.shift (inc x) μ := by
  induction μ using Fin.cases with
  | zero =>
    refine Prod.ext ?_ rfl
    show (((x.1 + 1).val : ℕ) : ZMod (2 * L)) = (x.1.val : ZMod (2 * L)) + 1
    rw [val_add_one_eq _ hx]; push_cast; rfl
  | succ k => rfl

theorem plaqTerm_res (U : GaugeConfig G (RTorus (2 * L) S)) (q : Plaquette (RTorus L S))
    (hq : q.site.1.val + 1 < L) : plaqTerm (res U) q = plaqTerm U (homP inc q) := by
  unfold plaqTerm plaquetteHolonomy
  simp only [res, homL, homP, inc_shift _ hq]

/-- Slices outside the interior `1, …, L − 2` of the window. -/
def Far (t : ZMod (2 * L)) : Prop := t.val = 0 ∨ L ≤ t.val + 1

theorem far_succ {t : ZMod (2 * L)} (h : L ≤ t.val + 1) : Far (L := L) (t + 1) := by
  have hL := NeZero.pos L
  by_cases h2 : t.val + 1 < 2 * L
  · right; rw [val_add_one_eq _ h2]; omega
  · left
    have hv := ZMod.val_lt t
    have : t.val + 1 = 2 * L := by omega
    have h3 : t + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val t]
      have : ((t.val + 1 : ℕ) : ZMod (2 * L)) = 0 := by rw [this]; exact ZMod.natCast_self _
      push_cast at this; exact this
    rw [h3]; exact ZMod.val_zero

theorem plaq_far {p : Plaquette (RTorus (2 * L) S)} (hp : L ≤ p.site.1.val + 1)
    {U U' : GaugeConfig G (RTorus (2 * L) S)}
    (h : ∀ ℓ : Link (RTorus (2 * L) S), Far (L := L) ℓ.site.1 → U ℓ = U' ℓ) :
    plaqTerm U p = plaqTerm U' p := by
  refine plaqTerm_congr p fun ℓ hℓ => h ℓ ?_
  rcases time_of_mem_supp hℓ with e | e <;> rw [e]
  · exact Or.inr hp
  · exact far_succ hp

theorem plaq_res_far {q : Plaquette (RTorus L S)} (hq : ¬ q.site.1.val + 1 < L)
    {U U' : GaugeConfig G (RTorus (2 * L) S)}
    (h : ∀ ℓ : Link (RTorus (2 * L) S), Far (L := L) ℓ.site.1 → U ℓ = U' ℓ) :
    plaqTerm (res U) q = plaqTerm (res U') q := by
  refine plaqTerm_congr q fun ℓ hℓ => h _ ?_
  have hv := ZMod.val_lt q.site.1
  show Far (inc ℓ.site).1
  unfold Far
  rw [inc_val]
  rcases time_of_mem_supp hℓ with e | e <;> rw [e]
  · right; omega
  · left
    have h1 : q.site.1.val + 1 = L := by omega
    have h3 : q.site.1 + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val q.site.1]
      have : ((q.site.1.val + 1 : ℕ) : ZMod L) = 0 := by rw [h1]; exact ZMod.natCast_self _
      push_cast at this; exact this
    rw [h3]; exact ZMod.val_zero

/-- Action of the `2L` box minus action of the window closed up periodically. -/
noncomputable def actDiff (U : GaugeConfig G (RTorus (2 * L) S)) : ℝ := act U - act (res U)

theorem continuous_actDiff : Continuous (actDiff (G := G) (L := L) (S := S)) :=
  continuous_act.sub (continuous_act.comp continuous_res)

/-- `actDiff` depends only on links outside the interior of the window. -/
theorem actDiff_local {U U' : GaugeConfig G (RTorus (2 * L) S)}
    (h : ∀ ℓ : Link (RTorus (2 * L) S), Far (L := L) ℓ.site.1 → U ℓ = U' ℓ) :
    actDiff U = actDiff U' := by
  have key : ∑ q : Plaquette (RTorus L S), (plaqTerm (res U) q - plaqTerm (res U') q)
      = ∑ p : Plaquette (RTorus (2 * L) S), (plaqTerm U p - plaqTerm U' p) := by
    refine Finset.sum_of_injOn (homP inc) homP_inc_injective.injOn
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_ ?_
    · intro p _ hp
      rw [sub_eq_zero]
      refine plaq_far ?_ h
      by_contra hc
      apply hp
      refine ⟨⟨((p.site.1.val : ZMod L), p.site.2), p.dir1, p.dir2, p.h_lt⟩,
        Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
      have e : inc (((p.site.1.val : ZMod L), p.site.2) : RTorus L S) = p.site := by
        refine Prod.ext ?_ rfl
        show (((p.site.1.val : ZMod L).val : ℕ) : ZMod (2 * L)) = p.site.1
        rw [ZMod.val_cast_of_lt (by omega), ZMod.natCast_zmod_val]
      simp only [homP, e]
    · intro q _
      by_cases hq : q.site.1.val + 1 < L
      · rw [plaqTerm_res U q hq, plaqTerm_res U' q hq]
      · rw [plaq_res_far hq h, plaq_far (p := homP inc q) _ h, sub_self, sub_self]
        show L ≤ (inc q.site).1.val + 1
        rw [inc_val]; omega
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key
  unfold actDiff act
  linarith

/-! ## The `L` box as a reweighting of the `2L` box -/

/-- Density of the `L × S` measure relative to the `2L × S` measure on the window. -/
noncomputable def dens (β : ℝ) (U : GaugeConfig G (RTorus (2 * L) S)) : ℝ :=
  Real.exp (β * actDiff U) * (partitionG G (Site := RTorus (2 * L) S) β
    * (partitionG G (Site := RTorus L S) β)⁻¹)

theorem continuous_dens (β : ℝ) : Continuous (dens (G := G) (L := L) (S := S) β) :=
  ((continuous_actDiff.const_smul β).rexp).mul continuous_const

theorem dens_nonneg {β : ℝ} (hβ : 0 ≤ β) (U : GaugeConfig G (RTorus (2 * L) S)) :
    0 ≤ dens β U :=
  mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (partition_pos hβ).le (inv_nonneg.2 (partition_pos hβ).le))

theorem expect_window {β : ℝ} (hβ : 0 ≤ β) {f : GaugeConfig G (RTorus L S) → ℝ}
    (hf : Continuous f) :
    ∫ V, f V ∂(ymMeasureG G (Site := RTorus L S) β)
      = ∫ U, f (res U) * dens β U ∂(ymMeasureG G (Site := RTorus (2 * L) S) β) := by
  have hZ := (partition_pos (G := G) (Site := RTorus (2 * L) S) hβ).ne'
  rw [expect_eq_num hβ, expect_eq_num hβ]
  have e : num β (fun U : GaugeConfig G (RTorus (2 * L) S) => f (res U) * dens β U)
      = (partitionG G (Site := RTorus (2 * L) S) β * (partitionG G (Site := RTorus L S) β)⁻¹)
        * num β f := by
    have h1 : num β f = ∫ U, Real.exp (-(β * act (res U))) * f (res U)
        ∂(haarConfigG G (Site := RTorus (2 * L) S)) := by
      have hc : Continuous fun V : GaugeConfig G (RTorus L S) => Real.exp (-(β * act V)) * f V :=
        (continuous_const.mul continuous_act).neg.rexp.mul hf
      unfold num
      rw [← haar_res (G := G) (L := L) (S := S)]
      exact integral_map continuous_res.measurable.aemeasurable hc.aestronglyMeasurable
    rw [h1, ← integral_const_mul]
    unfold num
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [dens, actDiff]
    have : Real.exp (-(β * act (res U)))
        = Real.exp (-(β * act U)) * Real.exp (β * (act U - act (res U))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  rw [e, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hZ, one_mul]

theorem expect_dens {β : ℝ} (hβ : 0 ≤ β) :
    ∫ U, dens β U ∂(ymMeasureG G (Site := RTorus (2 * L) S) β) = 1 := by
  haveI := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus L S) hβ
  have h := expect_window (G := G) (L := L) (S := S) hβ (f := fun _ => 1) continuous_const
  simpa using h.symm

theorem far_tdist {t : ZMod (2 * L)} (h : Far (L := L) t) :
    (L - 1) / 2 ≤ tdist t ((L / 2 : ℕ) : ZMod (2 * L)) := by
  have hL := NeZero.pos L
  have hm : ((L / 2 : ℕ) : ZMod (2 * L)).val = L / 2 := ZMod.val_cast_of_lt (by omega)
  have ht := ZMod.val_lt t
  unfold tdist
  rw [ZMod.valMinAbs_natAbs_eq_min]
  rcases le_or_gt (L / 2) t.val with hle | hlt
  · rw [ZMod.val_sub (by rw [hm]; exact hle), hm]
    rcases h with h | h <;> omega
  · have h0 : t.val = 0 := by rcases h with h | h <;> omega
    have ht0 : t = 0 := (ZMod.val_eq_zero t).1 h0
    rw [ht0, zero_sub, ZMod.neg_val, hm]
    split_ifs with hz
    · have := congrArg ZMod.val hz
      rw [hm, ZMod.val_zero] at this
      omega
    · omega

/-- **Clustering in the `2L × S` box bounds the finite-size difference of the mean plaquette.** -/
theorem meanPlaq_compare {β : ℝ} (hβ : 0 ≤ β) {ε : ℕ → ℝ}
    (hmix : TimeMixing G β (2 * L) S ε) (hL : 3 ≤ L) (o : Ori) :
    |meanPlaq G L S β o.1.1 o.1.2 - meanPlaq G (2 * L) S β o.1.1 o.1.2| ≤ ε ((L - 1) / 2) := by
  have hm : ((L / 2 : ℕ) : ZMod L).val = L / 2 := ZMod.val_cast_of_lt (by omega)
  let q : Plaquette (RTorus L S) := ⟨(((L / 2 : ℕ) : ZMod L), 0), o.1.1, o.1.2, o.2⟩
  have hq : q.site.1.val + 1 < L := by
    show ((L / 2 : ℕ) : ZMod L).val + 1 < L
    rw [hm]; omega
  have hp : (homP inc q).site.1 = ((L / 2 : ℕ) : ZMod (2 * L)) := by
    show ((((L / 2 : ℕ) : ZMod L).val : ℕ) : ZMod (2 * L)) = _
    rw [hm]
  have h := hmix (homP inc q) ((L - 1) / 2) (dens β) (continuous_dens β) (fun U U' hU => by
    unfold dens
    rw [actDiff_local (U := U) (U' := U') fun ℓ hℓ => hU ℓ (by rw [hp]; exact far_tdist hℓ)])
  simp only [abs_of_nonneg (dens_nonneg hβ _), expect_dens hβ, mul_one] at h
  have h1 := expect_window (G := G) (L := L) (S := S) hβ (continuous_plaqTerm q)
  simp only [plaqTerm_res _ q hq] at h1
  rw [← h1, expect_plaq hβ, expect_plaq hβ] at h
  exact h

end Window

end YangMills.TrackI

#print axioms YangMills.TrackI.meanPlaq_compare
