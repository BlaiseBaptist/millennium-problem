import MassGap.LocalClauseMain
import MassGap.CoverSeedMain

/-! # Second reading of the box test that allows light centre fluxes

**The mass gap is not proved.**

* `twistSeed_of_boxTest`: the old box test gives `TwistSeed`, for every group in the centre;
* `subsingleton_kernel`: a cover of a simply connected group by a simply connected group is trivial. So `twistSeed_of_classSeed`: for simply connected groups the old clause gives `TwistSeed`;
* `new_of_old`: the clause of the present main theorem gives the clause of `yangMillsMassGapStrong_of_twist_or_neutral`, for every group;
* `yangMillsMassGapStrong_split`: `PowerInsertions` is asked only of groups that are not simply connected;
* `no_box_of_massless`: if the states without flux do not come close to one state on large boxes, at one fixed coupling, no box passes. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalClause.Referee
open MeasureTheory Filter Finset YangMills.LocalBox
open YangMills.BridgeOp (sidesOf)
open YangMills.CoverSeed (ClassSeed)
open YangMills.CoverSeed.Neutral (ClassNeutralSeed neutral classNeutralSeed_of_classSeed)

variable {g : GaugeGroup} {A : Type} [AddCommGroup A] [Fintype A]

/-- For the periodic partition function the defect is the old one, on the box with the side `2 L`. -/
theorem boxDefect_periodic (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (β : ℝ) (L : ℕ+) :
    boxDefect (partitionFunction g haar β) L = defectAt g haar β (2 * L) := by
  have key : ∀ t : ℕ+, partitionFunction g haar β (sidesOf ![(t : ℕ), 2 * L, 2 * L, 2 * L]) = partitionFunction g haar β (slab (2 * t) (2 * (2 * L))) := fun t => by
    rw [← partitionFunction_perm g haar β (slab (2 * t) (2 * (2 * L))) (Equiv.swap 0 3)]
    congr 1
    funext i
    apply PNat.eq
    have := t.pos; have := L.pos
    fin_cases i <;> simp [sidesOf, slab, timeAxis, Nat.toPNat'_coe, Fin.last, Equiv.swap_apply_def]
  have k2 := key (2 * L)
  rw [PNat.mul_coe, show ((2 : ℕ+) : ℕ) = 2 from rfl] at k2
  unfold boxDefect defectAt
  rw [key L, k2]

/-- **The old box test gives the new clause**, with `B = 0`, for every group in the centre. -/
theorem twistSeed_of_boxTest {C : WilsonFamily g} (reg : WilsonRegularity C) (Z : Centre A g.image) (seed : C.SeedAlongCouplings) : TwistSeed Z C := by
  haveI := C.probability; haveI := C.invariantHaar
  obtain ⟨Q, one⟩ := UltraSlab.oneSlab_of_seedAlongCouplings reg seed (show (0 : ℝ) < 0.01 by norm_num)
  refine ⟨Q, one.mono fun p one => (one.and_eventually (reg.eventually_beta_pos.and (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256))).mono ?_⟩
  rintro N ⟨ind, hβ, hd⟩
  have hd : 256 ≤ (C.denominator N : ℕ) := hd
  have q1 : (C.denominator N : ℕ) ≤ ((Q * C.denominator N : ℕ+) : ℕ) := by rw [PNat.mul_coe]; exact Nat.le_mul_of_pos_left _ Q.pos
  refine ⟨⊥, Fintype.ofFinite _, ((Q * C.denominator N : ℕ+) : ℕ), hd.trans q1, q1, (PNat.mul_coe _ _).le, ?_⟩
  rw [twSum_bot, boxDefect_periodic]
  have d := UltraSlab.defectAt_le_of_boxIndep C.haar (hβ p).le (by norm_num) ind
  have l := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 - 0.01) by norm_num)
  norm_num at l d ⊢
  linarith

/-- **A connected cover of a simply connected group is trivial.** -/
theorem subsingleton_kernel (κ : FiniteCover g) (hg : SimplyConnectedSpace g.image) (hH : ConnectedSpace κ.H.image) : Subsingleton κ.Z := by
  haveI := compactSpace_image κ.H
  have qm : Topology.IsQuotientMap κ.π := (κ.continuous.isClosedMap).isQuotientMap κ.continuous κ.surj
  have fin : (κ.π.ker : Set κ.H.image).Finite := (Set.finite_range κ.ι).subset fun u hu => (κ.kernel u).1 hu
  haveI : Finite κ.π.ker := fin
  have cov : IsCoveringMap κ.π := (qm.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom ⟨inferInstance⟩).isCoveringMap
  obtain ⟨F, ⟨F1, F2⟩, -⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id g.image) 1 1 (map_one _)
  have e : (F ∘ κ.π : κ.H.image → κ.H.image) = id := cov.eq_of_comp_eq (F.continuous.comp κ.continuous) continuous_id
    (by rw [← Function.comp_assoc, F2]; rfl) 1 (by show F (κ.π 1) = 1; rw [map_one, F1])
  refine ⟨fun a b => κ.ι_inj ?_⟩
  have p : ∀ z, κ.π (κ.ι z) = 1 := fun z => (κ.kernel _).2 ⟨z, rfl⟩
  have q : ∀ z, κ.ι z = F 1 := fun z => by rw [← p z]; exact (congrFun e (κ.ι z)).symm
  rw [q a, q b]

/-- **Simply connected groups: the old clause gives the new one**, with any group in the centre. -/
theorem twistSeed_of_classSeed (hg : SimplyConnectedSpace g.image) {C : WilsonFamily g} (reg : WilsonRegularity C) (Z : Centre A g.image) {κ : FiniteCover g}
    (hκ : ConnectedSpace κ.H.image) (seed : ClassSeed κ C) : TwistSeed Z C := by
  haveI := subsingleton_kernel κ hg hκ
  exact twistSeed_of_boxTest reg Z ((CoverSeed.Uniform.classSeed_iff_seedAlongCouplings κ reg).1 seed)

/-- **The clause of the present main theorem gives the new one**, for every group. No group loses. -/
theorem new_of_old {C : WilsonFamily g} (h : ∃ κ : FiniteCover g, SimplyConnectedSpace κ.H.image ∧ ClassSeed κ C) :
    (∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (Z : Centre A g.image), TwistSeed Z C) ∨ ∃ κ : FiniteCover g, ClassNeutralSeed κ C := by
  obtain ⟨κ, -, h⟩ := h
  exact Or.inr ⟨κ, classNeutralSeed_of_classSeed κ h⟩

/-- **The strong goal with `PowerInsertions` only where it is used.** For simply connected groups the plain published theorem is enough. `seed` and `seed'` are **open**. -/
theorem yangMillsMassGapStrong_split (published : UpstreamFullExistence)
    (powers : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image → ∃ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C ∧ PowerInsertions C)
    (seed : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → SimplyConnectedSpace g.image → ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
      ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (Z : Centre A g.image), TwistSeed Z C)
    (seed' : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image → ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C → PowerInsertions C →
      (∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (Z : Centre A g.image), TwistSeed Z C) ∨ ∃ κ : FiniteCover g, ClassNeutralSeed κ C) : YangMillsMassGapStrong := by
  intro g hg hc
  by_cases hs : SimplyConnectedSpace g.image
  · obtain ⟨B, C, real⟩ := published g hg
    obtain ⟨A, _, _, Z, h⟩ := seed g hg hc hs B C real
    exact ⟨B, C, real.withMassGap_of_pairDecay (pairDecay_of_twist real.upstream Z h)⟩
  · obtain ⟨B, C, real, ins⟩ := powers g hg hc hs
    rcases seed' g hg hc hs B C real ins with ⟨A, _, _, Z, h⟩ | ⟨κ, h⟩
    · exact ⟨B, C, real.withMassGap_of_pairDecay (pairDecay_of_twist real.upstream Z h)⟩
    · exact ⟨B, C, real.withMassGap_of_pairDecay (CoverSeed.Neutral.pairDecay_of_classNeutral real.upstream ins κ h)⟩

/-- **No box passes by luck.** Fix the coupling. If the defect of the states without flux stays above some `c > 0` on arbitrarily large boxes, the normalized sum over the twists passes on no box with `L ≥ 256`.
This holds for the lattice theory itself, for any gauge group. For the twists by a subgroup `B`, take `Z.restrict B`. -/
theorem no_box_of_massless (Z : Centre A g.image) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β) {c : ℝ} (c0 : 0 < c)
    (low : ∀ S₀ : ℕ, ∃ S, S₀ ≤ S ∧ c ≤ 2 * Real.log (neutral (twZ Z haar β) S (2 * S) (2 * S) (2 * S)) - Real.log (neutral (twZ Z haar β) (2 * S) (2 * S) (2 * S) (2 * S)))
    {L : ℕ} (hL : 256 ≤ L) : ¬ boxDefect (twSum Z haar β) L ≤ 0.05 := by
  rw [← defect_eq]
  exact CoverSeed.NeutralReferee.no_box_of_persistent (lo := 2) (fun hi => twisted Z haar hβ (by omega) hi) le_rfl (covariant Z haar) c0 low hL (by omega) ⊤

end YangMills.LocalClause.Referee

#print axioms YangMills.LocalClause.Referee.twistSeed_of_boxTest
#print axioms YangMills.LocalClause.Referee.subsingleton_kernel
#print axioms YangMills.LocalClause.Referee.twistSeed_of_classSeed
#print axioms YangMills.LocalClause.Referee.new_of_old
#print axioms YangMills.LocalClause.Referee.yangMillsMassGapStrong_split
#print axioms YangMills.LocalClause.Referee.no_box_of_massless
