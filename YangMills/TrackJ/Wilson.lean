import YangMills.TrackJ.Structure

/-!
# Track J: Wilson's theory is `WilsonLike`, for every gauge group
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackJ

variable {d : ℕ}

/-- Wilson's partition function on the box `a × b × c × e`. -/
def wilsonZ (G : UGroup d) : Family := fun β a b c e => ZqG G β ![a, b, c, e]

theorem defectOf_wilsonZ (G : UGroup d) (β : ℝ) (L : ℕ) :
    defectOf (wilsonZ G) β L = defect G β L := rfl

theorem seedAtOf_wilsonZ (G : UGroup d) (β : ℝ) (L : ℕ) :
    SeedAtOf (wilsonZ G) β L ↔ SeedAt G β L := Iff.rfl

theorem allCouplingsOf_wilsonZ : AllCouplingsOf (wilsonZ UGroup.su2) ↔ SU2AllCouplings := Iff.rfl

theorem scalingSeedOf_wilsonZ : ScalingSeedOf (wilsonZ UGroup.su2) ↔ SU2ScalingSeed := Iff.rfl

theorem wilsonZ_symSpec (G : UGroup d) {β : ℝ} (hβ : 0 ≤ β) : Syl.SymSpec (wilsonZ G β) where
  s01 a b c e := by
    unfold wilsonZ
    rw [← Zq_perm β ![b, a, c, e] (Equiv.swap 0 1)]
    congr 1; funext μ; fin_cases μ <;> rfl
  s12 a b c e := by
    unfold wilsonZ
    rw [← Zq_perm β ![a, c, b, e] (Equiv.swap 1 2)]
    congr 1; funext μ; fin_cases μ <;> rfl
  s23 a b c e := by
    unfold wilsonZ
    rw [← Zq_perm β ![a, b, e, c] (Equiv.swap 2 3)]
    congr 1; funext μ; fin_cases μ <;> rfl
  spec _ _ _ hb hc hd := eigen_family hβ hb hc hd

/-- The law of the action under product Haar measure gives the Laplace representation. -/
theorem partitionG_isLaplace (G : UGroup d) (X : Type) [Lattice4D X] [Fintype X] [DecidableEq X] :
    IsLaplace (fun β => partitionG G (Site := X) β) (12 * (Fintype.card X : ℝ)) := by
  have hm : Measurable (Dob.Seed.act (G := G) (X := X)) := Dob.Seed.continuous_act.measurable
  refine ⟨(haarConfigG G (Site := X)).map Dob.Seed.act,
    Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, fun β => ?_⟩
  · refine (ae_map_iff hm.aemeasurable measurableSet_Icc).2 (Filter.Eventually.of_forall fun U => ?_)
    refine ⟨Dob.Seed.act_nonneg U, (Dob.Seed.act_le U).trans (le_of_eq ?_)⟩
    rw [card_plaquette]; push_cast; ring
  · rw [integral_map hm.aemeasurable (by fun_prop)]
    exact Dob.Seed.partition_eq β

theorem wilsonZ_isLaplace (G : UGroup d) (a b c e : ℕ) :
    IsLaplace (fun β => wilsonZ G β a b c e) (12 * ((a * b * c * e : ℕ) : ℝ)) := by
  by_cases h : ∀ μ, 0 < (![a, b, c, e] : Fin 4 → ℕ) μ
  · haveI : ∀ μ, NeZero ((![a, b, c, e] : Fin 4 → ℕ) μ) := fun μ => ⟨(h μ).ne'⟩
    have hc : Fintype.card (QTorus ![a, b, c, e]) = a * b * c * e := by
      rw [Fintype.card_pi]
      simp only [ZMod.card, Fin.prod_univ_four]
      rfl
    have := partitionG_isLaplace G (QTorus ![a, b, c, e])
    rw [hc] at this
    have e1 : (fun β => wilsonZ G β a b c e) =
        fun β => partitionG G (Site := QTorus ![a, b, c, e]) β := by
      funext β; exact Zq_eq β _
    rw [e1]; exact this
  · refine ⟨Measure.dirac 0, inferInstance, ?_, fun β => ?_⟩
    · rw [ae_dirac_iff (by exact measurableSet_Icc)]
      exact ⟨le_rfl, by positivity⟩
    · rw [integral_dirac]
      show ZqG G β _ = _
      rw [ZqG, dif_neg h]; simp

/-- **Wilson's lattice gauge theory with any gauge group is `WilsonLike`.** -/
theorem wilson_wilsonLike (G : UGroup d) : WilsonLike (wilsonZ G) where
  symSpec _ hβ := wilsonZ_symSpec G hβ
  laplace := wilsonZ_isLaplace G
  strong β s R L hβ hs hθ hR hRL := by
    haveI : NeZero L := ⟨by omega⟩
    exact Dob.Seed.seed0_bound (G := G) hβ hs hθ hR hRL

end YangMills.TrackJ
