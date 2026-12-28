import YangMills.TrackB.Openness

/-!
# Track B, part 4: "no critical point"

For every gauge group, the seed holds at all couplings iff the seeded set is closed, iff the least
seeded scale has an a priori bound on each `[0, β₁)`. If it fails there is a least failing
coupling `βc ≥ 1/18`; the least seeded scale diverges as `β ↑ βc`, at least like
`(βc − β)^(−1/4)`, and the defect at `βc` exceeds `0.058` at every scale.

Nothing here says that SU(2) has no such `βc`.
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap Set Filter Topology

namespace YangMills.TrackB

variable {d : ℕ} (G : G5A.UGroup d)

/-- The seed at every coupling; `SU2AllCouplings` is the case `G = SU(2)`. -/
def AllCouplings : Prop := ∀ β, 0 ≤ β → ∃ L, SeedAt G β L

theorem su2AllCouplings_eq : SU2AllCouplings = AllCouplings G5A.UGroup.su2 := rfl

/-- The least seeded scale. Junk value `0` when there is no seed, so every statement below about it
also asserts that a seed exists. -/
def leastSeed (β : ℝ) : ℕ := sInf {L | SeedAt G β L}

theorem leastSeed_spec {β : ℝ} (h : ∃ L, SeedAt G β L) : SeedAt G β (leastSeed G β) :=
  Nat.sInf_mem h

theorem leastSeed_le {β : ℝ} {L : ℕ} (h : SeedAt G β L) : leastSeed G β ≤ L := Nat.sInf_le h

/-- `βc` is the least failing coupling: seeded at every `0 ≤ β < βc`, and at `βc` the defect
exceeds `0.058` at every scale `L ≥ 256`. -/
def IsCritical (βc : ℝ) : Prop :=
  0 ≤ βc ∧ (∀ β, 0 ≤ β → β < βc → ∃ L, SeedAt G β L) ∧ ∀ L, 256 ≤ L → 0.058 < defect G βc L

variable {G}

theorem IsCritical.not_seeded {βc : ℝ} (h : IsCritical G βc) : ¬ ∃ L, SeedAt G βc L :=
  fun ⟨L, hL, hd⟩ => (h.2.2 L hL).not_ge hd

theorem IsCritical.ge {βc : ℝ} (h : IsCritical G βc) : 1 / 18 ≤ βc := by
  by_contra hlt
  exact h.not_seeded (seedUpTo_of_lt G (not_le.1 hlt) βc h.1 le_rfl)

theorem IsCritical.unique {β₁ β₂ : ℝ} (h₁ : IsCritical G β₁) (h₂ : IsCritical G β₂) : β₁ = β₂ := by
  rcases lt_trichotomy β₁ β₂ with h | h | h
  · exact absurd (h₂.2.1 β₁ h₁.1 h) h₁.not_seeded
  · exact h
  · exact absurd (h₁.2.1 β₂ h₂.1 h) h₂.not_seeded

variable (G)

/-- **The seed fails somewhere iff there is a least failing coupling.** -/
theorem not_allCouplings_iff : ¬ AllCouplings G ↔ ∃ βc, IsCritical G βc := by
  constructor
  · intro h
    set F : Set ℝ := Ici 0 ∩ (seededOpen G)ᶜ with hF
    have hcl : IsClosed F := isClosed_Ici.inter (isOpen_seededOpen G).isClosed_compl
    have hne : F.Nonempty := by
      unfold AllCouplings at h
      push Not at h
      obtain ⟨β, h0, hn⟩ := h
      refine ⟨β, h0, fun hs => ?_⟩
      obtain ⟨L, hL⟩ := ((mem_seededSet_iff G).1 ⟨h0, hs⟩).2
      exact hn L hL
    have hbd : BddBelow F := ⟨0, fun _ hx => hx.1⟩
    have hm : sInf F ∈ F := hcl.csInf_mem hne hbd
    refine ⟨sInf F, hm.1, fun β h0 hlt => ?_, fun L hL => ?_⟩
    · have : β ∉ F := notMem_of_lt_csInf hlt hbd
      have hs : β ∈ seededOpen G := by
        by_contra hc
        exact this ⟨h0, hc⟩
      exact ((mem_seededSet_iff G).1 ⟨h0, hs⟩).2
    · by_contra hle
      exact hm.2 ((mem_seededSet_iff G).2 ⟨hm.1, L, hL, not_lt.1 hle⟩).2
  · rintro ⟨βc, hc⟩ h
    exact hc.not_seeded (h βc hc.1)

variable {G}

/-- Just below `βc` (indeed near `βc`), no scale `≤ M` is seeded. -/
theorem IsCritical.eventually_not_seedAt {βc : ℝ} (h : IsCritical G βc) (M : ℕ) :
    ∀ᶠ β in 𝓝 βc, ∀ L ≤ M, ¬ SeedAt G β L := by
  have h1 : ∀ᶠ β in 𝓝 βc, ∀ L ∈ Finset.range (M + 1), ¬ SeedAt G β L := by
    rw [Filter.eventually_all_finset]
    intro L _
    by_cases hL : 256 ≤ L
    · filter_upwards [(continuous_defect G L).continuousAt.eventually (lt_mem_nhds (h.2.2 L hL))]
        with β hβ hs
      exact hs.2.not_gt hβ
    · exact .of_forall fun β hs => hL hs.1
  filter_upwards [h1] with β hβ L hL
  exact hβ L (Finset.mem_range.2 (by omega))

/-- **Divergence**: the least seeded scale tends to `∞` as `β ↑ βc`. -/
theorem IsCritical.tendsto_leastSeed {βc : ℝ} (h : IsCritical G βc) :
    Tendsto (leastSeed G) (𝓝[<] βc) atTop := by
  have hpos : 0 < βc := by linarith [h.ge]
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [(h.eventually_not_seedAt M).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin, (lt_mem_nhds hpos).filter_mono nhdsWithin_le_nhds] with β hβ hlt h0
  by_contra hM
  exact hβ _ (not_le.1 hM).le (leastSeed_spec G (h.2.1 β h0.le hlt))

/-- **Rate**: every seeded `(β, L)` below `βc` has `L ≥ (10¹⁵ (βc − β))^(−1/4)`. -/
theorem IsCritical.rate {βc β : ℝ} (h : IsCritical G βc) (h0 : 0 ≤ β) (hlt : β < βc) {L : ℕ}
    (hL : SeedAt G β L) : 1 < 10 ^ 15 * (βc - β) * (L : ℝ) ^ 4 := by
  by_contra hc
  exact h.not_seeded ⟨_, seedAt_extend G h0 hlt.le hL (not_lt.1 hc)⟩

/-- If `L` is seeded at `β`, the defect at scale `400 L` differs by more than `0.021` between `β`
and `βc`. -/
theorem IsCritical.jump {βc β : ℝ} (h : IsCritical G βc) (h0 : 0 ≤ β) {L : ℕ}
    (hL : SeedAt G β L) : 0.021 < defect G βc (400 * L) - defect G β (400 * L) := by
  have h1 := h.2.2 (400 * L) (by have := hL.1; omega)
  have h2 := defect_upgrade G h0 hL
  linarith

variable (G)

/-- **Closedness.** The seed holds at all couplings iff the seeded set is closed. (`[0, ∞)` is
closed, so closed in `ℝ` and closed in `[0, ∞)` agree: `isClosed_seededSet_rel_iff`.) -/
theorem allCouplings_iff_isClosed : AllCouplings G ↔ IsClosed (seededSet G) := by
  constructor
  · intro h
    have : seededSet G = Ici 0 := by
      ext β; exact ⟨fun hβ => hβ.1, fun hβ => (mem_seededSet_iff G).2 ⟨hβ, h β hβ⟩⟩
    rw [this]; exact isClosed_Ici
  · intro hcl
    by_contra hn
    obtain ⟨βc, hc⟩ := (not_allCouplings_iff G).1 hn
    have hpos : 0 < βc := by linarith [hc.ge]
    have hsub : Ico 0 βc ⊆ seededSet G := fun β hβ =>
      (mem_seededSet_iff G).2 ⟨hβ.1, hc.2.1 β hβ.1 hβ.2⟩
    have hm : βc ∈ closure (Ico 0 βc) := by
      rw [closure_Ico hpos.ne]; exact ⟨hpos.le, le_rfl⟩
    exact hc.not_seeded ((mem_seededSet_iff G).1 (hcl.closure_subset_iff.2 hsub hm)).2

theorem isClosed_seededSet_rel_iff :
    IsClosed ((↑) ⁻¹' seededSet G : Set (Ici (0 : ℝ))) ↔ IsClosed (seededSet G) := by
  constructor
  · intro h
    have := isClosed_Ici.isClosedEmbedding_subtypeVal.isClosedMap _ h
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 (fun _ hβ => hβ.1)] at this
  · exact fun h => h.preimage continuous_subtype_val

/-- **Uniform bound.** The seed holds at all couplings iff on each `[0, β₁)` some seeded scale is
bounded. The direction `←` only uses existence of the seeds. -/
theorem allCouplings_iff_bounded : AllCouplings G ↔
    ∀ β₁ : ℝ, ∃ M : ℕ, ∀ β, 0 ≤ β → β < β₁ → (∃ L, SeedAt G β L) ∧ leastSeed G β ≤ M := by
  constructor
  · intro h β₁
    have hcov : Icc 0 β₁ ⊆ ⋃ L : ℕ, {β | 256 ≤ L ∧ defect G β L < 0.058} := fun β hβ => by
      obtain ⟨L, hL, hd⟩ := (exists_seedAt_iff_lt G hβ.1).1 (h β hβ.1)
      exact mem_iUnion.2 ⟨L, hL, hd⟩
    obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover _ (fun L => by
      by_cases hL : 256 ≤ L
      · simpa [hL] using isOpen_lt (continuous_defect G L) continuous_const
      · simp [hL]) hcov
    refine ⟨t.sup id, fun β h0 h1 => ⟨h β h0, ?_⟩⟩
    obtain ⟨L, hLt, hL, hd⟩ : ∃ L ∈ t, 256 ≤ L ∧ defect G β L < 0.058 := by
      obtain ⟨L, hLt, hL⟩ := mem_iUnion₂.1 (ht ⟨h0, h1.le⟩)
      exact ⟨L, hLt, hL⟩
    exact (leastSeed_le G ⟨hL, hd.le⟩).trans (Finset.le_sup (f := id) hLt)
  · intro h β h0
    obtain ⟨M, hM⟩ := h (β + 1)
    exact (hM β h0 (by linarith)).1

/-- **A priori bound** (the useful form): it is enough to bound the least seeded scale on
`[0, β₁)` *assuming* that every coupling there is seeded. -/
theorem allCouplings_iff_apriori : AllCouplings G ↔
    ∀ β₁ : ℝ, (∀ β, 0 ≤ β → β < β₁ → ∃ L, SeedAt G β L) →
      ∃ M : ℕ, ∀ β, 0 ≤ β → β < β₁ → leastSeed G β ≤ M := by
  constructor
  · intro h β₁ _
    obtain ⟨M, hM⟩ := (allCouplings_iff_bounded G).1 h β₁
    exact ⟨M, fun β h0 h1 => (hM β h0 h1).2⟩
  · intro h
    by_contra hn
    obtain ⟨βc, hc⟩ := (not_allCouplings_iff G).1 hn
    obtain ⟨M, hM⟩ := h βc hc.2.1
    have hpos : 0 < βc := by linarith [hc.ge]
    obtain ⟨β, hβ, hlt, h0⟩ := ((hc.tendsto_leastSeed.eventually_gt_atTop M).and
      ((eventually_mem_nhdsWithin).and
        ((lt_mem_nhds hpos).filter_mono nhdsWithin_le_nhds))).exists
    exact (hM β h0.le hlt).not_gt hβ

/-! ## SU(2) -/

theorem su2AllCouplings_iff_isClosed :
    SU2AllCouplings ↔ IsClosed (seededSet G5A.UGroup.su2) := allCouplings_iff_isClosed _

theorem su2AllCouplings_iff_bounded : SU2AllCouplings ↔
    ∀ β₁ : ℝ, ∃ M : ℕ, ∀ β, 0 ≤ β → β < β₁ →
      (∃ L, SeedAt G5A.UGroup.su2 β L) ∧ leastSeed G5A.UGroup.su2 β ≤ M :=
  allCouplings_iff_bounded _

theorem su2AllCouplings_iff_apriori : SU2AllCouplings ↔
    ∀ β₁ : ℝ, (∀ β, 0 ≤ β → β < β₁ → ∃ L, SeedAt G5A.UGroup.su2 β L) →
      ∃ M : ℕ, ∀ β, 0 ≤ β → β < β₁ → leastSeed G5A.UGroup.su2 β ≤ M :=
  allCouplings_iff_apriori _

/-- **The critical coupling, if T2 fails.** -/
theorem su2_critical_of_not (h : ¬ SU2AllCouplings) : ∃ βc : ℝ, 1 / 100 < βc ∧
    (∀ β, 0 ≤ β → β < βc → ∃ L, SeedAt G5A.UGroup.su2 β L) ∧
    (∀ L, 256 ≤ L → 0.058 < defect G5A.UGroup.su2 βc L) ∧
    Tendsto (leastSeed G5A.UGroup.su2) (𝓝[<] βc) atTop ∧
    ∀ β, 0 ≤ β → β < βc →
      1 < 10 ^ 15 * (βc - β) * (leastSeed G5A.UGroup.su2 β : ℝ) ^ 4 := by
  obtain ⟨βc, hc⟩ := (not_allCouplings_iff _).1 h
  exact ⟨βc, by linarith [hc.ge], hc.2.1, hc.2.2, hc.tendsto_leastSeed,
    fun β h0 hlt => hc.rate h0 hlt (leastSeed_spec _ (hc.2.1 β h0 hlt))⟩

end YangMills.TrackB

#print axioms YangMills.TrackB.analyticAt_defect
#print axioms YangMills.TrackB.abs_defect_sub_le
#print axioms YangMills.TrackB.exists_seedAt_iff_lt
#print axioms YangMills.TrackB.isOpen_seededSet_rel
#print axioms YangMills.TrackB.Icc_subset_seededSet
#print axioms YangMills.TrackB.SeedUpTo.extend
#print axioms YangMills.TrackB.seedUpTo_explicit
#print axioms YangMills.TrackB.not_allCouplings_iff
#print axioms YangMills.TrackB.su2AllCouplings_iff_isClosed
#print axioms YangMills.TrackB.isClosed_seededSet_rel_iff
#print axioms YangMills.TrackB.su2AllCouplings_iff_bounded
#print axioms YangMills.TrackB.su2AllCouplings_iff_apriori
#print axioms YangMills.TrackB.su2_critical_of_not
