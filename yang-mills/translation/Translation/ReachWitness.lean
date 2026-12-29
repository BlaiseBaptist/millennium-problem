import Translation.InsertionsWitness
import MassGap.FluxReachRare

/-! # The strong goal for `SO(3)` from two clauses about one named family

`InsertionsWitness.lean` names the published family and proves `PowerInsertions` for it. `FluxReachMain.lean` proves
`RuleReached` for constants `δ` and `c` that depend only on the group and its cover by `SU(2)`, and
`FluxReachRare.lean` proves `PowerRare`. Two clauses are left, `CoreBox` and `CoreSmooth`. Both are **open** here, so the
mass gap is not proved. There is no published hypothesis: the compiled proof of the published theorem is used. -/

set_option autoImplicit false
namespace YangMills.PublishedInsertions
open LocalBox FluxReach

/-- The `δ` of `FluxReach.ruleReached`. -/
noncomputable def reachDelta {g : GaugeGroup} (d : DoubleCover g) : ℝ := (ruleReached d).choose

/-- The `c` of `FluxReach.ruleReached`. -/
noncomputable def reachCount {g : GaugeGroup} (d : DoubleCover g) : ℕ := (ruleReached d).choose_spec.choose

theorem reach_spec {g : GaugeGroup} (d : DoubleCover g) : 0 < reachDelta d ∧ 0 < reachCount d ∧
    ∀ C : WilsonFamily g, RuleReached C (fluxRule C d.toCover) (fluxCoreBy (reachCount d) C (d.coverAt (reachDelta d))) :=
  (ruleReached d).choose_spec.choose_spec

/-- **The strong goal for a group doubly covered by `SU(2)`**, from two **open** clauses about its published family. -/
theorem massGapStrongFor_of_box (g : GaugeGroup) (hg : g.IsSimple) (d : DoubleCover g)
    (box : CoreBox (family g hg) (reachSectors (family g hg) d (reachDelta d) (reachCount d)))
    (smooth : CoreSmooth (family g hg) (reachSectors (family g hg) d (reachDelta d) (reachCount d))) :
    YangMillsMassGapStrongFor g := by
  obtain ⟨B, h⟩ := realizes g hg
  obtain ⟨hδ, hc, hr⟩ := reach_spec d
  have even : ∀ p, Even ((family g hg).period p).val := by
    obtain ⟨_, tr, _⟩ := h.upstream
    exact fun p => even_iff_two_dvd.2 (dvd_trans (by norm_num) (tr.periodFour p))
  exact ⟨B, _, h.withMassGap (localDecay_of_core h.upstream
    (fun N p => haveI := borel_configuration (g := g) (Transfer.side (family g hg) N p)
      (isOpen_sparseBy (reachCount d) (d.coverAt (reachDelta d)) _ _ _).measurableSet)
    box smooth (coreReached_of_rule (hr _))
    (coreRare_of_power (family_powerInsertions g hg)
      (powerRare_fluxCoreBy hc h.upstream.construction.1 even _ (d.roundAt hδ))))⟩

/-- **The strong goal for `SO(3)`**, from two **open** clauses about one named family. -/
theorem SO3.massGapStrong_of_box
    (box : CoreBox SO3.family (reachSectors SO3.family LocalBox.SO3.cover (reachDelta LocalBox.SO3.cover)
      (reachCount LocalBox.SO3.cover)))
    (smooth : CoreSmooth SO3.family (reachSectors SO3.family LocalBox.SO3.cover (reachDelta LocalBox.SO3.cover)
      (reachCount LocalBox.SO3.cover))) : YangMillsMassGapStrongFor LocalBox.SO3.group :=
  massGapStrongFor_of_box _ LocalBox.SO3.isSimple LocalBox.SO3.cover box smooth

end YangMills.PublishedInsertions

#print axioms YangMills.PublishedInsertions.massGapStrongFor_of_box
#print axioms YangMills.PublishedInsertions.SO3.massGapStrong_of_box
