import MassGap.GradedDefectLabel
import MassGap.GradedDefectLimit

/-! # `SO(3)` from the graded criterion alone

**Warning.** `RuleGradedCore C κ` is **false** for every double cover (`AveragedSector.lean`, `not_ruleGradedCore`). So the theorems here that assume it are correct but
vacuous. The labels and the references remain useful.

**The mass gap is not proved.** `RuleGradedCore C κ` is the graded criterion for one density, `rule * Boltzmann`, with a roughness
that is bounded on flat configurations. With the published property `PowerInsertions` it gives the strong goal for every group with a
double cover by `SU(2)` (`massGapStrongFor_of_rule`), `SO(3)` among them. The clause `CoreGrowth` is gone.

* `exists_shifted_class`: every core configuration lies in the class of a moved smooth reference;
* `labelledCore_of_rule`: the flux sectors have labels, the magnetic flux of a slice. So `LabelledCore` holds.

The route gives `PairDecay`, not `LocalDecay`. The strong goal needs no more. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Defect
open Filter Finset Function BoxBridge
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.Transfer YangMills.LocalBox YangMills.FluxReach YangMills.FluxReach.RefereeGraded YangMills.Ultra
open scoped Topology Quaternion

variable {g : GaugeGroup}

/-! ## Labels of the classes -/

theorem flux_of_mk (κ : DoubleCover g) {P D : ℕ+} (hD : 24 ≤ (D : ℕ)) {A B : Configuration g (P * D)}
    (h : Quot.mk (lineRule κ.toCover P D (D / 2)).Step A = Quot.mk _ B) (S : Finset Axis) : flux κ A S = flux κ B S :=
  congrArg (Quot.lift (fun U : Configuration g (P * D) => flux κ U S) fun _ _ h => flux_step κ hD h S) h

/-- **Every core configuration lies in the class of the moved reference of its flux.** -/
theorem exists_shifted_class (κ : DoubleCover g) : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 16 ≤ c ∧ ∃ D₀ L₀ : ℕ, 24 ≤ D₀ ∧ ∀ P D : ℕ+,
    4 ≤ (P : ℕ) → D₀ ≤ (D : ℕ) → ∀ L : ℕ, L₀ ≤ L → L ≤ D → ∀ U ∈ sparseBy c (κ.coverAt δ) P D L,
      U ∈ (lineRule κ.toCover P D (D / 2)).good ∧ ∃ φ : Directions → ZMod 2,
        shconf P D κ φ ∈ (lineRule κ.toCover P D (D / 2)).cls (Quot.mk _ U) ∧ ∀ p : Directions, flux κ U {p.val.1, p.val.2} = φ p := by
  obtain ⟨δ, c, hδ, hc, D₀, L₀, H⟩ := exists_smooth_class κ
  obtain ⟨ε₁, hε₁, hcl₁⟩ := clean_of_near κ
  obtain ⟨ε₂, hε₂, hcl₂⟩ := clean_of_near_at κ hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.pi / min ε₁ ε₂)
  refine ⟨min δ 1, max c 16, lt_min hδ one_pos, min_le_right _ _, le_max_right _ _, D₀ + 24 + M, L₀, by omega,
    fun P D hP hD L hL hLD U hU => ?_⟩
  have hU' := sparseBy_mono (le_max_left c 16) (clean_at_mono κ (min_le_left δ 1)) hU
  have hside : (P * D : ℕ+).val = (P : ℕ) * D := rfl
  have hl2 : 2 ≤ (P * D : ℕ+).val := by rw [hside]; nlinarith
  have hm : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hD1 : (1 : ℝ) ≤ ((D : ℕ) : ℝ) := by exact_mod_cast D.pos
  have hr2 : Real.pi / ((D : ℕ) : ℝ) ^ 2 < min ε₁ ε₂ := by
    refine lt_of_le_of_lt (div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) (by nlinarith : ((D : ℕ) : ℝ) ≤ ((D : ℕ) : ℝ) ^ 2)) ?_
    have h1 : (M : ℝ) ≤ ((D : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ (D : ℕ))
    rw [div_lt_iff₀ (by linarith)]
    have := (div_lt_iff₀ hm).1 (hM.trans_le h1)
    linarith
  have s1 : ∀ φ c, sconf κ P D φ ∈ clean κ.toCover c := fun φ c =>
    hcl₁ _ hl2 _ (sref P D φ) (fun _ => rfl) c fun q _ => ⟨_, (sref_small hP φ q.1 q.2).trans_lt (hr2.trans_le (min_le_left _ _))⟩
  have t1 : ∀ φ c, shconf P D κ φ ∈ clean κ.toCover c := fun φ c =>
    hcl₁ _ hl2 _ (shref P D φ) (fun _ => rfl) c fun q _ => ⟨_, (shref_small hP φ q.1 q.2).trans_lt (hr2.trans_le (min_le_left _ _))⟩
  have t2 : ∀ φ, shconf P D κ φ ∈ sparseBy c (κ.coverAt δ) P D L := fun φ x A _ hA => by
    obtain ⟨e, he⟩ : A.Nonempty := card_pos.1 (Nat.pos_of_ne_zero fun h => by rw [h] at hA; omega)
    exact ⟨e, he, hcl₂ _ hl2 _ (shref P D φ) (fun _ => rfl) e fun q _ =>
      ⟨_, (shref_small hP φ q.1 q.2).trans_lt (hr2.trans_le (min_le_right _ _))⟩⟩
  have h24 : 24 ≤ (D : ℕ) := by omega
  obtain ⟨gU, φ, hφ⟩ := H P D hP (by omega) L hL hLD U hU'
  obtain ⟨gV, ψ, hψ⟩ := H P D hP (by omega) L hL hLD _ (t2 φ)
  have e : ψ = φ := funext fun q => by
    rw [← sref_flux κ hP (by omega) ψ (s1 ψ) q, flux_of_mk κ h24 hψ.2, shref_flux κ hP (by omega) φ (t1 φ)]
  subst e
  exact ⟨gU, ψ, ⟨gV, hψ.2.symm.trans hφ.2⟩, fun p => by rw [← flux_of_mk κ h24 hφ.2, sref_flux κ hP (by omega) ψ (s1 ψ)]⟩

/-- The magnetic flux: the flux in the spatial planes. -/
def spl {l : ℕ+} (κ : DoubleCover g) (U : Configuration g l) (p : Directions) : ZMod 2 :=
  if p.val.2 = tm then 0 else flux κ U {p.val.1, p.val.2}

theorem dir_ne (p : Directions) (h : p.val.2 ≠ tm) : tm ∉ ({p.val.1, p.val.2} : Finset Axis) := by
  revert h; revert p; decide

/-- The slices of the configurations in `O` with flux `m`. -/
def sliceSet {l : ℕ+} (κ : DoubleCover g) (O : Set (Configuration g l)) (m : Directions → ZMod 2) : Set (SConfigG (toUGroup g) (Sl l)) :=
  {x | ∃ U ∈ O, spl κ U = m ∧ ∃ t, slice t U = x}

/-- A configuration with one slice replaced. -/
def putSlice {l : ℕ+} (t : ZMod l.val) (U : Configuration g l) (x : SConfigG (toUGroup g) (Sl l)) : Configuration g l := fun e =>
  if h : e.1 tm = t ∧ e.2 ≠ tm then (imageEquiv g).symm (x (fun k => e.1 k.castSucc, e.2.castPred h.2)) else U e

theorem continuous_putSlice {l : ℕ+} (t : ZMod l.val) (U : Configuration g l) : Continuous (putSlice t U) := continuous_pi fun e => by
  unfold putSlice
  split_ifs with h
  · exact (continuous_imageEquiv_symm g).comp (continuous_apply _)
  · exact continuous_const

theorem slice_putSlice {l : ℕ+} (t : ZMod l.val) (U : Configuration g l) (x : SConfigG (toUGroup g) (Sl l)) :
    slice t (putSlice t U x) = x := funext fun e => by
  have h : (at' l t e.1, e.2.castSucc).1 tm = t ∧ (at' l t e.1, e.2.castSucc).2 ≠ tm := ⟨rfl, Fin.castSucc_ne_last _⟩
  show imageEquiv g (putSlice t U x (at' l t e.1, e.2.castSucc)) = x e
  rw [putSlice, dif_pos h, MulEquiv.apply_symm_apply]
  congr 1
  refine Prod.ext (funext fun k => ?_) (Fin.ext rfl)
  fin_cases k <;> rfl

theorem putSlice_slice {l : ℕ+} (t : ZMod l.val) (U : Configuration g l) : putSlice t U (slice t U) = U := funext fun e => by
  unfold putSlice
  split_ifs with h
  · show (imageEquiv g).symm (imageEquiv g (U (at' l t fun k => e.1 k.castSucc, (e.2.castPred h.2).castSucc))) = U e
    rw [MulEquiv.symm_apply_apply]
    congr 1
    refine Prod.ext (funext fun a => ?_) (Fin.castSucc_castPred _ _)
    have h1 := h.1
    fin_cases a
    · rfl
    · rfl
    · rfl
    · exact h1.symm
  · rfl

section Torus
variable {C : WilsonFamily g} {N p : ℕ}

theorem measurableSet_sliceSet (κ : DoubleCover g) (h4 : 4 ≤ (C.period p : ℕ)) (hD : 24 ≤ (C.denominator N : ℕ))
    {O : Set (Configuration g (side C N p))} (hO : IsOpen O) (good : ∀ U ∈ O, U ∈ (fluxRule C κ.toCover N p).good) (m : Directions → ZMod 2) :
    MeasurableSet (sliceSet κ O m) := by
  refine IsOpen.measurableSet (isOpen_iff_mem_nhds.2 ?_)
  rintro x ⟨U, hU, hm, t, rfl⟩
  have o1 := (fluxRule C κ.toCover N p).isOpen_cls h4 (Quot.mk _ U)
  have o2 : IsOpen (putSlice t U ⁻¹' (O ∩ (fluxRule C κ.toCover N p).cls (Quot.mk _ U))) := (hO.inter o1).preimage (continuous_putSlice t U)
  refine mem_of_superset (o2.mem_nhds ?_) fun y hy => ⟨_, hy.1, ?_, t, slice_putSlice t U y⟩
  · show putSlice t U (slice t U) ∈ O ∩ (fluxRule C κ.toCover N p).cls (Quot.mk _ U)
    rw [putSlice_slice]; exact ⟨hU, good U hU, rfl⟩
  · rw [← hm]
    funext q
    unfold spl
    rw [flux_of_mk (P := C.period p) (D := C.denominator N) κ hD hy.2.2]

end Torus

/-! ## The open input is one clause -/

/-- **The flux sectors have labels.** `δ` and `c` depend on the cover only. -/
theorem labelledCore_of_rule (κ : DoubleCover g) : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧ ∀ C : WilsonFamily g,
    CoreCovered C (reachSectors C κ δ c) (fluxCoreBy c C (κ.coverAt δ)) ∧
      (RuleGradedCore C κ → LabelledCore C (reachSectors C κ δ c) (fluxCoreBy c C (κ.coverAt δ)) (Directions → ZMod 2)) := by
  classical
  obtain ⟨δ, c, hδ, hδ1, hc, D₀, L₀, hD₀, H⟩ := exists_shifted_class κ
  refine ⟨δ, c, hδ, by omega, fun C => ?_⟩
  have hDn : Tendsto (fun N => ((C.denominator N : ℕ))) atTop atTop := C.denominatorStrict.tendsto_atTop
  -- one torus
  have one : ∀ p, 4 ≤ (C.period p : ℕ) → ∀ᶠ N : ℕ in atTop,
      (∀ U ∈ fluxCoreBy c C (κ.coverAt δ) N p, ∃ j, 0 < ((reachSectors C κ δ c N p).sector j).density U) ∧
        ∃ Λ : SliceLabels (reachSectors C κ δ c N p) (fluxCoreBy c C (κ.coverAt δ) N p) (Directions → ZMod 2),
          ∀ (L : ℝ) (h : (reachSectors C κ δ c N p).J → Site (C.period p) → Configuration g (side C N p) → ℝ),
            (∀ j U, Flat κ (C.period p) (C.denominator N) U → ∀ y, h j y U ≤ L) → Λ.Calm h ((C.period p : ℕ) / 4 - 1) L := fun p hP => by
    filter_upwards [hDn.eventually_ge_atTop (D₀ + 24 + 2 ^ L₀)] with N hN
    have hD : D₀ + 24 + 2 ^ L₀ ≤ (C.denominator N : ℕ) := hN
    have h2L : 0 < 2 ^ L₀ := by positivity
    have hL : L₀ ≤ Nat.log 2 (C.denominator N) ^ 2 := by
      have h1 : L₀ ≤ Nat.log 2 (C.denominator N) := (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 (by omega)
      exact h1.trans (Nat.le_self_pow two_ne_zero _)
    have lD := log_sq_le (D := (C.denominator N : ℕ)) (by omega)
    have h24 : 24 ≤ (C.denominator N : ℕ) := by omega
    have go : ∀ U ∈ fluxCoreBy c C (κ.coverAt δ) N p, U ∈ (fluxRule C κ.toCover N p).good ∧ ∃ φ : Directions → ZMod 2,
        shconf (C.period p) (C.denominator N) κ φ ∈ (fluxRule C κ.toCover N p).cls (Quot.mk _ U) ∧
          ∀ q : Directions, flux (l := side C N p) κ U {q.val.1, q.val.2} = φ q :=
      H (C.period p) (C.denominator N) hP (by omega) _ hL lD
    have fin : Finite {q : Quot (fluxRule C κ.toCover N p).Step //
        ∃ U ∈ fluxCoreBy c C (κ.coverAt δ) N p, U ∈ (fluxRule C κ.toCover N p).cls q} := by
      choose φ hφ using fun q : {q : Quot (fluxRule C κ.toCover N p).Step //
          ∃ U ∈ fluxCoreBy c C (κ.coverAt δ) N p, U ∈ (fluxRule C κ.toCover N p).cls q} =>
        (show ∃ φ, shconf (C.period p) (C.denominator N) κ φ ∈ (fluxRule C κ.toCover N p).cls q.1 by
          obtain ⟨U, hU, hUq⟩ := q.2
          obtain ⟨φ, h1, -⟩ := (go U hU).2
          exact ⟨φ, hUq.2 ▸ h1⟩)
      exact Finite.of_injective φ fun a b hab => Subtype.ext ((hφ a).2.symm.trans (hab ▸ (hφ b).2))
    refine ⟨fun U hU => ⟨⟨Quot.mk _ U, hP, ⟨U, hU, (go U hU).1, rfl⟩, fin⟩, (density_pos_iff _ _ _ _).2 ⟨(go U hU).1, rfl⟩⟩, ?_⟩
    -- the label of a class is the flux of any member
    choose V hV hVq using fun j : (reachSectors C κ δ c N p).J => j.2.2.1
    have same : ∀ (j : (reachSectors C κ δ c N p).J) U, U ∈ (fluxRule C κ.toCover N p).cls j.1 → ∀ S, flux (l := side C N p) κ U S = flux (l := side C N p) κ (V j) S :=
      fun j U hU S => flux_of_mk (P := C.period p) (D := C.denominator N) κ h24 (hU.2.trans (hVq j).2.symm) S
    let Λ : SliceLabels (reachSectors C κ δ c N p) (fluxCoreBy c C (κ.coverAt δ) N p) (Directions → ZMod 2) :=
      { lab := fun j => spl κ (V j)
        A := sliceSet κ (fluxCoreBy c C (κ.coverAt δ) N p)
        meas := measurableSet_sliceSet κ hP h24 (isOpen_sparseBy c (κ.coverAt δ) _ _ _) fun U hU => (go U hU).1
        disj := fun m m' hm => Set.disjoint_left.2 (by
          rintro x ⟨U, hU, h1, t, h2⟩ ⟨U', hU', h1', t', h2'⟩
          refine hm (h1.symm.trans (Eq.trans (funext fun q => ?_) h1'))
          unfold spl
          split_ifs with hq
          · rfl
          · exact flux_eq_of_slice (P := C.period p) (D := C.denominator N) κ (by linarith) hP (by omega) hc lD hU hU' (h2.trans h2'.symm)
              (dir_ne q hq))
        mem := fun U hU j hj t => ⟨U, hU, funext fun q => by
          unfold spl
          rw [same j U ((density_pos_iff _ _ _ _).1 hj)], t, rfl⟩ }
    refine ⟨Λ, fun L h hh i j hij => ?_⟩
    obtain ⟨φ, hφ, fφ⟩ := (go _ (hV i)).2
    obtain ⟨ψ, hψ, fψ⟩ := (go _ (hV j)).2
    have hij : spl κ (V i) = spl κ (V j) := hij
    refine ⟨_, _, (density_pos_iff _ _ _ _).2 ((hVq i).2 ▸ hφ), (density_pos_iff _ _ _ _).2 ((hVq j).2 ▸ hψ),
      fun e he => shconf_agree κ hP (fun q hq => ?_) e he, fun y => ⟨hh i _ (shconf_flat κ hP φ) y, hh j _ (shconf_flat κ hP ψ) y⟩⟩
    have := congrFun hij q
    unfold spl at this
    rw [if_neg hq, if_neg hq, fφ, fψ] at this
    exact this
  constructor
  · filter_upwards [C.periodStrict.tendsto_atTop.eventually_ge_atTop 4] with p hp
    exact (one p hp).mono fun N h => h.1
  · rintro ⟨r, δ₀, c₀, B, φ₀, K, h1, h2, h3, h4, h5, h6, box⟩
    refine ⟨r, δ₀, c₀, B, φ₀, K, h1, h2, h3, h4, h5, h6, ?_⟩
    filter_upwards [box, C.periodStrict.tendsto_atTop.eventually_ge_atTop (2 * r + 4)] with p box hp
    have hp : 2 * r + 4 ≤ (C.period p : ℕ) := hp
    refine (box.and_eventually (one p (by omega))).mono ?_
    rintro N ⟨⟨h, gr, flat⟩, -, Λ, calm⟩
    exact ⟨fun _ => h, fun j => sectors_graded_of_rule j hp gr, Λ, calm _ _ fun _ => flat⟩

/-- **The pair moments settle, from the graded criterion for the rule.** **`box` is false** (`not_ruleGradedCore`). `ins` is a theorem for the published family. -/
theorem pairDecay_of_rule (κ : DoubleCover g) {C : WilsonFamily g} (real : Upstream.Realizes C) (box : RuleGradedCore C κ)
    (ins : PowerInsertions C) : ∃ m : ℝ, 0 < m ∧ C.PairDecay m := by
  obtain ⟨δ, c, hδ, hc, H⟩ := labelledCore_of_rule κ
  have even : ∀ p, Even (C.period p).val := by
    obtain ⟨_, tr, _⟩ := real
    exact fun p => even_iff_two_dvd.2 (dvd_trans (by norm_num) (tr.periodFour p))
  exact pairDecay_of_labelled real (fun N p => haveI := borel_configuration (g := g) (side C N p)
      (isOpen_sparseBy c (κ.coverAt δ) _ _ _).measurableSet) (corePositive_rule _ _) ((H C).2 box) (H C).1
    (coreRare_of_power ins (powerRare_fluxCoreBy hc real.construction.1 even _ (κ.roundAt hδ)))

/-- **The strong goal for a group with a double cover by `SU(2)`.** `published` is the published theorem with its property
`PowerInsertions`. **`opens` is false** (`not_ruleGradedCore`), so this is vacuous. -/
theorem massGapStrongFor_of_rule (κ : DoubleCover g)
    (published : ∃ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C ∧ PowerInsertions C)
    (opens : ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C → RuleGradedCore C κ) :
    YangMillsMassGapStrongFor g := by
  obtain ⟨B, C, hC, ins⟩ := published
  exact ⟨B, C, hC.withMassGap_of_pairDecay (pairDecay_of_rule κ hC.upstream (opens B C hC) ins)⟩

/-- **Vacuous: `opens` is false** (`not_ruleGradedCore`). The strong goal for `SO(3)` from the graded criterion for one density. -/
theorem SO3_massGapStrong_of_rule
    (published : ∃ (B : Strong.Maxwell.Reference SO3.group) (C : WilsonFamily SO3.group), Strong.Realizes B C ∧ PowerInsertions C)
    (opens : ∀ (B : Strong.Maxwell.Reference SO3.group) (C : WilsonFamily SO3.group), Strong.Realizes B C → RuleGradedCore C SO3.cover) :
    YangMillsMassGapStrongFor SO3.group := massGapStrongFor_of_rule SO3.cover published opens

end YangMills.Defect

#print axioms YangMills.Defect.labelledCore_of_rule
#print axioms YangMills.Defect.pairDecay_of_rule
#print axioms YangMills.Defect.massGapStrongFor_of_rule
#print axioms YangMills.Defect.SO3_massGapStrong_of_rule
