import MassGap.BridgeOperator
import MassGap.FluxRareMoreSigned
import MassGap.AveragedCoreSetGap
import MassGap.CoverSeedAll

/-! # `ClassBridge` for every finite central cover

**The mass gap is not proved.** This file puts the signed strip rule (`FluxBridgeSigned.lean`) and the rarity of long lines (`FluxRareMoreCore.lean`) into `classBridge_of_strips`.

* `classBridge`: **`ClassBridge κ C`**, for every cover `κ` and every family with `WilsonRegularity` and even periods. It has no other hypothesis;
* `yangMillsMassGapStrong_of_two_boxes`: the strong goal without the hypothesis `bridge`. `pair` and `seed` are still **open**. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.BridgeOp
open MeasureTheory Filter Finset Function BoxBridge
open YangMillsMassGap.R5 (SConfigG TConfigG)
open YangMills.FluxSeed (Through lineLength)
open YangMills.CoverSeed (classSet ClassBridge ClassSeed)
open YangMills.FluxBridge (Good slc lnk planes card_two up pair_uniq)
open YangMills.FluxRare.Signed (ts ts_sq)
open YangMills.FluxRare.Lift (flx flx_pair)
open YangMills.BridgeSigned (smag sele sele_refl measurableSet_smag measurableSet_sele class_of_good cut)

variable {g : GaugeGroup} (κ : YangMills.FluxCover g)

/-! ## The planes as the strip rule numbers them -/

theorem exists_off (a : Axis) (q : Off a) : ∃ i, ({q.1.val.1, q.1.val.2} : Finset Axis) = up a (univ.erase i) := by revert a q; decide
theorem exists_thr (a : Axis) (q : Thr a) : ∃ k, ({q.1.val.1, q.1.val.2} : Finset Axis) = {a, a.succAbove k} := by revert a q; decide
theorem off_of (a : Axis) (i : Fin 3) : ∃ q : Off a, ({q.1.val.1, q.1.val.2} : Finset Axis) = up a (univ.erase i) := by revert a i; decide
theorem thr_of (a : Axis) (k : Fin 3) : ∃ q : Thr a, ({q.1.val.1, q.1.val.2} : Finset Axis) = {a, a.succAbove k} := by revert a k; decide

def offI (a : Axis) (q : Off a) : Fin 3 := (exists_off a q).choose
def thrI (a : Axis) (q : Thr a) : Fin 3 := (exists_thr a q).choose
theorem offI_eq (a : Axis) (q : Off a) : ({q.1.val.1, q.1.val.2} : Finset Axis) = up a (univ.erase (offI a q)) := (exists_off a q).choose_spec
theorem thrI_eq (a : Axis) (q : Thr a) : ({q.1.val.1, q.1.val.2} : Finset Axis) = {a, a.succAbove (thrI a q)} := (exists_thr a q).choose_spec
theorem offI_surj (a : Axis) (i : Fin 3) : ∃ q, offI a q = i := by
  obtain ⟨q, hq⟩ := off_of a i
  exact ⟨q, ((planes a).1 _ _).1 ((offI_eq a q).symm.trans hq)⟩
theorem thrI_surj (a : Axis) (k : Fin 3) : ∃ q, thrI a q = k := by
  obtain ⟨q, hq⟩ := thr_of a k
  exact ⟨q, ((planes a).2.2 _ _).1 ((thrI_eq a q).symm.trans hq)⟩

/-! ## The rule -/

section Rule
variable {S : Fin 3 → ℕ}

/-- The slice and the time links with values in the gauge group of the family. -/
def bS (x : SConfigG (toUGroup g) S) : FluxBridge.Sc g S := fun e => (imageEquiv g).symm (x e)
def bT (W : TConfigG (toUGroup g) S) : FluxBridge.Tc g S := fun y => (imageEquiv g).symm (W y)

theorem measurable_bS : Measurable (bS (g := g) (S := S)) := measurable_pi_lambda _ fun e => (continuous_imageEquiv_symm g).measurable.comp (measurable_pi_apply e)
theorem measurable_bT : Measurable (bT (g := g) (S := S)) := measurable_pi_lambda _ fun e => (continuous_imageEquiv_symm g).measurable.comp (measurable_pi_apply e)

/-- **The strip rule of a finite central cover**, in the form of `StripRule`. The sign `ts` turns the plane from time first to smaller axis first. -/
def signedRule (ρ ρ' : ℕ) (a : Axis) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] : StripRule κ.Z (toUGroup g) S a where
  mag x q := smag κ ρ (bS x) (offI a q)
  ele x q := ts a {thrI a q} • sele κ ρ ρ' (bS x.1) (bT x.2.1) (bS x.2.2) (thrI a q)
  mag_meas m := measurableSet_setOf.2 (measurable_of_fibres (c := fun x : SConfigG (toUGroup g) S => smag κ ρ (bS x)) (fun v => measurable_bS (measurableSet_smag κ ρ v))
    fun v => ((fun q => v (offI a q)) = m : Prop))
  ele_meas e := measurableSet_setOf.2 (measurable_of_fibres
    (c := fun x : SConfigG (toUGroup g) S × TConfigG (toUGroup g) S × SConfigG (toUGroup g) S => sele κ ρ ρ' (bS x.1) (bT x.2.1) (bS x.2.2))
    (fun v => ((measurable_bS.comp measurable_fst).prodMk ((measurable_bT.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_bS.comp (measurable_snd.comp measurable_snd))))
      (measurableSet_sele κ ρ ρ' v)) fun v => ((fun q => ts a {thrI a q} • v (thrI a q)) = e : Prop))
  odd x W y := by
    funext q
    have h : bT (fun v => (W v)⁻¹) = fun v => (bT W v)⁻¹ := funext fun v => map_inv _ _
    show ts a {thrI a q} • sele κ ρ ρ' (bS y) (bT fun v => (W v)⁻¹) (bS x) (thrI a q) = -(ts a {thrI a q} • sele κ ρ ρ' (bS x) (bT W) (bS y) (thrI a q))
    rw [h, sele_refl, Pi.neg_apply, smul_neg]

end Rule

variable {L : Axis → ℕ+}

theorem bS_sliceAt (a : Axis) (U : BoxConfiguration g L) (t : ZMod (L a).val) : bS (sliceAt a U t) = slc a U t := funext fun _ => (imageEquiv g).symm_apply_apply _
theorem bT_linksAt (a : Axis) (U : BoxConfiguration g L) (t : ZMod (L a).val) : bT (linksAt a U t) = lnk a U t := funext fun _ => (imageEquiv g).symm_apply_apply _

/-- **On a good configuration the rule reads the class**, in every direction. -/
theorem class_iff_splits {ρ₁ ρ₂ ρ₃ r ρ₅ : ℕ} (n1 : ∀ i, 2 * ρ₁ + 2 < (L i).val) (n3 : ∀ i, 2 * ρ₃ + 2 < (L i).val) (nr : ∀ i, 2 * r + 2 < (L i).val)
    (n5 : ∀ i, 2 * ρ₅ + 2 < (L i).val) {U : BoxConfiguration g L} (G : Good (cut κ) ρ₁ ρ₂ ρ₃ r ρ₅ U) (a : Axis) (φ : Directions → κ.Z) :
    U ∈ classSet κ r φ ↔ Splits (signedRule κ ρ₂ (ρ₃ + 1 + ρ₂) a (Sd L a)) U φ := by
  obtain ⟨-, h⟩ := class_of_good κ L ρ₁ ρ₂ ρ₃ r ρ₅ n1 n3 nr n5 U G
  obtain ⟨same, h⟩ := h a
  rw [h φ]
  have m : ∀ t (q : Off a), (signedRule κ ρ₂ (ρ₃ + 1 + ρ₂) a (Sd L a)).mag (sliceAt a U t) q = smag κ ρ₂ (slc a U 0) (offI a q) := fun t q => by
    show smag κ ρ₂ (bS (sliceAt a U t)) (offI a q) = _
    rw [bS_sliceAt]; exact congrFun (same t 0) _
  have e : ∀ q : Thr a, (∑ t, (signedRule κ ρ₂ (ρ₃ + 1 + ρ₂) a (Sd L a)).ele (stepAt a U t)) q =
      ts a {thrI a q} • ∑ s, sele κ ρ₂ (ρ₃ + 1 + ρ₂) (slc a U s) (lnk a U s) (slc a U (s + 1)) (thrI a q) := fun q => by
    rw [Finset.sum_apply, smul_sum]
    refine sum_congr rfl fun t _ => ?_
    show ts a {thrI a q} • sele κ ρ₂ (ρ₃ + 1 + ρ₂) (bS (sliceAt a U t)) (bT (linksAt a U t)) (bS (sliceAt a U (t + 1))) (thrI a q) = _
    rw [bS_sliceAt, bS_sliceAt, bT_linksAt]
  have f1 : ∀ q : Off a, flx φ (up a (univ.erase (offI a q))) = φ q.1 := fun q => by rw [← offI_eq, flx_pair]
  have f2 : ∀ q : Thr a, flx φ {a, a.succAbove (thrI a q)} = φ q.1 := fun q => by rw [← thrI_eq, flx_pair]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => funext fun q => ?_, funext fun q => ?_⟩
    · rw [m, h1, f1]
    · rw [e, h2, smul_smul, ts_sq, one_smul, f2]
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun k => ?_⟩
    · obtain ⟨q, rfl⟩ := offI_surj a i
      rw [f1, ← m 0 q]; exact congrFun (h1 0) q
    · obtain ⟨q, rfl⟩ := thrI_surj a k
      have := congrFun h2 q
      rw [e] at this
      rw [f2, ← this, smul_smul, ts_sq, one_smul]

/-! ## The bridge -/

/-- **`ClassBridge` holds for every finite central cover.** It is about structure and contains no gap. -/
theorem classBridge {C : WilsonFamily g} (reg : WilsonRegularity C) (even : ∀ p, 2 ∣ (C.period p : ℕ)) : ClassBridge κ C := by
  obtain ⟨ρ₁, ρ₂, ρ₃, ρ₅, rare, -, -⟩ := FluxRare.good_rare_core reg even (BridgeSigned.cut_pos κ)
  let Y : StripData κ :=
    { rule := fun N _ a S _ => signedRule κ (ρ₂ N) (ρ₃ N + 1 + ρ₂ N) a S
      bad := fun N _ L => {U | ¬ Good (cut κ) (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) U}
      bad_meas := fun N _ L => (FluxRare.measurable_good _ _ _ _ _ _).compl }
  refine classBridge_of_strips reg even Y ?_ ?_
  · refine Eventually.of_forall fun p => ?_
    filter_upwards [rare p 0 1 one_pos] with N hN s hs U hU
    obtain ⟨b, -⟩ := hN s hs
    have G : Good (cut κ) (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) U := not_not.1 hU
    have side : ∀ i, (sidesOf s i).val = 2 * s i := fun i => by
      show ((Nat.toPNat' (2 * s i) : ℕ+) : ℕ) = _
      rw [Nat.toPNat'_coe, if_pos (by have := (b i).1; omega)]
    have n1 : ∀ i, 2 * ρ₁ N + 2 < (sidesOf s i).val := fun i => by rw [side]; exact (b i).1
    have n3 : ∀ i, 2 * ρ₃ N + 2 < (sidesOf s i).val := fun i => by rw [side]; exact (b i).2.1
    have nr : ∀ i, 2 * lineLength C N + 2 < (sidesOf s i).val := fun i => by rw [side]; exact (b i).2.2.1
    have n5 : ∀ i, 2 * ρ₅ N + 2 < (sidesOf s i).val := fun i => by rw [side]; exact (b i).2.2.2
    have key := class_iff_splits κ n1 n3 nr n5 G
    obtain ⟨φ, hφ⟩ := (class_of_good κ (sidesOf s) _ _ _ _ _ n1 n3 nr n5 U G).1
    exact ⟨φ, fun φ' => ⟨fun h => ((key 0 φ).1 hφ).unique ((key 0 φ').1 h), fun h => h ▸ hφ⟩, fun a => (key a φ).1 hφ⟩
  · exact Eventually.of_forall fun p K η hη => (rare p K η hη).mono fun N hN s hs => (hN s hs).2

open GradedAll LocalBox CoverSeed in
/-- **The strong goal for all connected simple groups, from one box for each group.** `pair` and `seed` are **open**. The structure `ClassBridge` is no longer a hypothesis. -/
theorem yangMillsMassGapStrong_of_two_boxes (published : PublishedWithPowers) (covers : CoversAssumed)
    (pair : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image → ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g),
      Strong.Realizes B C → PowerInsertions C → ∃ Q : ℕ+, Converse.OnePair C Q 0.01 0.001)
    (seed : ∀ (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected) (hs : ¬ SimplyConnectedSpace g.image) (B : Strong.Maxwell.Reference g)
      (C : WilsonFamily g), Strong.Realizes B C → PowerInsertions C → ClassSeed (coverOf covers g hg hc hs) C) : YangMillsMassGapStrong :=
  yangMillsMassGapStrong_of_boxes published covers pair seed fun _ _ _ _ _ _ real _ =>
    classBridge _ real.upstream.construction.1 fun p => even_iff_two_dvd.1 (Ultra.even_of_realizes real.upstream p)

end YangMills.BridgeOp

#print axioms YangMills.BridgeOp.classBridge
#print axioms YangMills.BridgeOp.yangMillsMassGapStrong_of_two_boxes
