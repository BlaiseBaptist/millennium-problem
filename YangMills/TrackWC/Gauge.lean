import YangMills.TrackWC.Stokes

/-!
# Track WC, part 2: the full axial gauge in the integral

`Off`: links that are neither in the tree nor special. `cfg h v`: the configuration with `1` on the tree,
`h μ` on the special link in direction `μ` and `v` on `Off`.
`lintegral_gauge`: the Haar integral of a gauge invariant function is its integral over `h` and `v`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackE YangMills.TrackBI
open scoped ENNReal

namespace YangMills.TrackWC

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The remaining links. -/
abbrev Off (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] := {ℓ : Link (QTorus N) // ¬ Tree ℓ ∧ ¬ Spec ℓ}

/-- The special link in direction `μ`. -/
def sp (N : Fin 4 → ℕ) (μ : Fin 4) : Link (QTorus N) := ⟨fun ν => if ν = μ then -1 else 0, μ⟩

theorem spec_sp (μ : Fin 4) : Spec (sp N μ) := ⟨fun _ hν => if_neg hν, if_pos rfl⟩

theorem spec_iff {ℓ : Link (QTorus N)} : Spec ℓ ↔ ℓ = sp N ℓ.dir := by
  refine ⟨fun h => ?_, fun h => h ▸ spec_sp _⟩
  obtain ⟨x, μ⟩ := ℓ
  have : x = fun ν => if ν = μ then -1 else 0 := by
    funext ν
    split_ifs with hν
    · subst hν; exact h.2
    · exact h.1 ν hν
  simp only [sp, ← this]

/-- Configuration in the full axial gauge, with values in any type with a base point. -/
def cfg {X : Type*} (e : X) (h : Fin 4 → X) (v : Off N → X) (ℓ : Link (QTorus N)) : X :=
  if ht : Tree ℓ then e else if hs : Spec ℓ then h ℓ.dir else v ⟨ℓ, ht, hs⟩

section cfg
variable {X : Type*} (e : X) (h : Fin 4 → X) (v : Off N → X)

theorem cfg_tree {ℓ : Link (QTorus N)} (hℓ : Tree ℓ) : cfg e h v ℓ = e := dif_pos hℓ
theorem cfg_spec {ℓ : Link (QTorus N)} (hℓ : Spec ℓ) : cfg e h v ℓ = h ℓ.dir := by
  rw [cfg, dif_neg fun ht => ht.not_spec hℓ, dif_pos hℓ]
theorem cfg_off (ℓ : Off N) : cfg e h v ℓ = v ℓ := by
  rw [cfg, dif_neg ℓ.2.1, dif_neg ℓ.2.2]
end cfg

/-- The gauge transformation to the full axial gauge. -/
def gF (U : GaugeConfig G (QTorus N)) : GaugeTransformation G (QTorus N) := fun x =>
  ln U 3 (low 3 x) (x 3).val * ln U 2 (low 2 x) (x 2).val * ln U 1 (low 1 x) (x 1).val *
    ln U 0 x (x 0).val

theorem ln_zero (U : GaugeConfig G (QTorus N)) (μ : Fin 4) (x : QTorus N) : ln U μ x 0 = 1 := rfl

theorem ln_congr (U : GaugeConfig G (QTorus N)) (μ : Fin 4) {x y : QTorus N}
    (h : ∀ ν, ν ≠ μ → x ν = y ν) (n : ℕ) : ln U μ x n = ln U μ y n := by
  have : ∀ c, Function.update x μ c = Function.update y μ c := fun c => by
    funext ν
    by_cases hν : ν = μ
    · subst hν; simp
    · simp [hν, h ν hν]
  unfold ln; simp only [this]

theorem gF_step (U : GaugeConfig G (QTorus N)) {ℓ : Link (QTorus N)} (h : Tree ℓ) :
    gF U (qshift ℓ.site ℓ.dir) = gF U ℓ.site * U ℓ := by
  obtain ⟨x, μ⟩ := ℓ
  obtain ⟨hl, hne⟩ := h
  dsimp only at hl hne ⊢
  have e0 : (qshift x μ) μ = x μ + 1 := qshift_same x μ
  have ev : ((qshift x μ) μ).val = (x μ).val + 1 := by rw [e0, val_succ hne]
  have key : ln U μ (qshift x μ) ((x μ).val + 1) = ln U μ x (x μ).val * U ⟨x, μ⟩ := by
    rw [ln_congr U μ (fun ν hν => qshift_ne x hν), ln_succ]
  have hlow : low μ x = x := by
    funext ν; unfold low; split_ifs with hν; exact (hl ν hν).symm; rfl
  have hlow' : low μ (qshift x μ) = qshift x μ := by
    funext ν; unfold low; split_ifs with hν
    · rw [qshift_ne x hν.ne, hl ν hν]
    · rfl
  have hhi : ∀ κ, μ < κ → ∀ n, ln U κ (low κ (qshift x μ)) n = ln U κ (low κ x) n := fun κ hκ n => by
    refine ln_congr U κ (fun ν _ => ?_) n
    unfold low
    split_ifs with hν
    · rfl
    · exact qshift_ne x fun e => hν (e ▸ hκ)
  have hv : ∀ κ, κ ≠ μ → (qshift x μ) κ = x κ := fun κ hκ => qshift_ne x hκ
  unfold gF
  fin_cases μ
  · simp only [Fin.zero_eta] at *
    rw [ev, key, hhi 3 (by decide), hhi 2 (by decide), hhi 1 (by decide), hv 3 (by decide),
      hv 2 (by decide), hv 1 (by decide)]
    simp only [mul_assoc]
  · simp only [Fin.mk_one] at *
    rw [ev, hlow, hlow', key, hhi 3 (by decide), hhi 2 (by decide), hv 3 (by decide),
      hv 2 (by decide), hv 0 (by decide), hl 0 (by decide), ZMod.val_zero, ln_zero, ln_zero]
    simp only [mul_assoc, mul_one]
  · simp only [Fin.reduceFinMk] at *
    rw [ev, hlow, hlow', key, hhi 3 (by decide), hv 3 (by decide), hv 1 (by decide),
      hv 0 (by decide), hl 0 (by decide), hl 1 (by decide), ZMod.val_zero, ZMod.val_zero]
    simp only [ln_zero, mul_assoc, mul_one]
  · simp only [Fin.reduceFinMk] at *
    rw [ev, hlow, hlow', key, hv 2 (by decide), hv 1 (by decide),
      hv 0 (by decide), hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), ZMod.val_zero,
      ZMod.val_zero, ZMod.val_zero]
    simp only [ln_zero, mul_assoc, mul_one]

theorem gF_congr {U U' : GaugeConfig G (QTorus N)} (h : ∀ ℓ, Tree ℓ → U ℓ = U' ℓ) : gF U = gF U' := by
  have key : ∀ (μ : Fin 4) (x : QTorus N) (n : ℕ), (∀ ν, ν < μ → x ν = 0) → n < N μ →
      ln U μ x n = ln U' μ x n := fun μ x n hx hn => by
    unfold ln
    congr 1
    refine List.map_congr_left fun k hk => h _ ⟨fun ν hν => ?_, ?_⟩
    · dsimp only at hν ⊢; rw [Function.update_of_ne hν.ne]; exact hx ν hν
    · dsimp only
      rw [Function.update_self]
      intro e
      have h1 : ((k + 1 : ℕ) : ZMod (N μ)) = 0 := by push_cast; rw [e]; ring
      rw [ZMod.natCast_eq_zero_iff] at h1
      have := Nat.le_of_dvd (by omega) h1
      have := List.mem_range.1 hk
      omega
  funext x
  unfold gF
  rw [key 3 _ _ (fun ν hν => by simp [low, hν]) (ZMod.val_lt _),
    key 2 _ _ (fun ν hν => by simp [low, hν]) (ZMod.val_lt _),
    key 1 _ _ (fun ν hν => by simp [low, hν]) (ZMod.val_lt _),
    key 0 _ _ (fun ν hν => absurd hν (Fin.not_lt_zero _)) (ZMod.val_lt _)]

/-- Splitting of the links. -/
def linkSplit (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    {ℓ : Link (QTorus N) // Tree ℓ} ⊕ (Fin 4 ⊕ Off N) ≃ Link (QTorus N) where
  toFun := Sum.elim (fun ℓ => ℓ.1) (Sum.elim (sp N) fun ℓ => ℓ.1)
  invFun ℓ := if ht : Tree ℓ then .inl ⟨ℓ, ht⟩ else
    if hs : Spec ℓ then .inr (.inl ℓ.dir) else .inr (.inr ⟨ℓ, ht, hs⟩)
  left_inv := by
    rintro (ℓ | μ | ℓ)
    · simp [ℓ.2]
    · have h : ¬ Tree (sp N μ) := fun h => h.not_spec (spec_sp μ)
      simp only [Sum.elim_inr, Sum.elim_inl, dif_neg h, dif_pos (spec_sp μ)]; rfl
    · simp [ℓ.2.1, ℓ.2.2]
  right_inv ℓ := by
    by_cases ht : Tree ℓ
    · simp [ht]
    · by_cases hs : Spec ℓ
      · simp only [dif_neg ht, dif_pos hs, Sum.elim_inr, Sum.elim_inl]; exact (spec_iff.1 hs).symm
      · simp [ht, hs]

/-- Configuration with arbitrary values on the tree. -/
def cfgT {X : Type*} (t : {ℓ : Link (QTorus N) // Tree ℓ} → X) (h : Fin 4 → X)
    (v : Off N → X) (ℓ : Link (QTorus N)) : X :=
  if ht : Tree ℓ then t ⟨ℓ, ht⟩ else if hs : Spec ℓ then h ℓ.dir else v ⟨ℓ, ht, hs⟩

theorem lintegral_split {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {F : (Link (QTorus N) → X) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ U, F U ∂(Measure.pi fun _ => μ) =
      ∫⁻ t, ∫⁻ h, ∫⁻ v, F (cfgT t h v) ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ)
        ∂(Measure.pi fun _ => μ) := by
  have m1 := measurePreserving_piCongrLeft (fun _ : Link (QTorus N) => μ) (linkSplit N)
  have m2 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ :
    {ℓ : Link (QTorus N) // Tree ℓ} ⊕ (Fin 4 ⊕ Off N) => X) (fun _ => μ)
  have m3 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin 4 ⊕ Off N => X)
    (fun _ => μ)
  have m3' := (MeasurePreserving.id (Measure.pi fun _ : {ℓ : Link (QTorus N) // Tree ℓ} =>
    μ)).prod m3
  have m := (m1.comp m2).comp m3'
  have hc : ∀ t h v, ((MeasurableEquiv.piCongrLeft (fun _ : Link (QTorus N) => X) (linkSplit N)
      ∘ (MeasurableEquiv.sumPiEquivProdPi (fun _ => X)).symm) ∘
        Prod.map id (MeasurableEquiv.sumPiEquivProdPi (fun _ => X)).symm) (t, h, v) =
      cfgT t h v := fun t h v => by
    funext ℓ
    obtain ⟨i, rfl⟩ := (linkSplit N).surjective ℓ
    refine (Equiv.piCongrLeft_apply_apply (fun _ : Link (QTorus N) => X) (linkSplit N) _ i).trans ?_
    obtain ℓ | μ | ℓ := i
    · show t ℓ = _; simp [cfgT, linkSplit, ℓ.2]
    · show h μ = _
      have h' : ¬ Tree (sp N μ) := fun h => h.not_spec (spec_sp μ)
      simp only [cfgT, linkSplit, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl, dif_neg h',
        dif_pos (spec_sp μ)]; rfl
    · show v ℓ = _; simp [cfgT, linkSplit, ℓ.2.1, ℓ.2.2]
  rw [← m.lintegral_comp hF]
  refine (lintegral_prod _ (hF.comp m.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun t => ?_
  refine (lintegral_prod _ ((hF.comp m.measurable).comp measurable_prodMk_left).aemeasurable).trans ?_
  refine lintegral_congr fun h => lintegral_congr fun v => ?_
  exact congrArg F (hc t h v)

theorem measurable_cfg {X : Type*} [MeasurableSpace X] (e : X) :
    Measurable fun p : (Fin 4 → X) × (Off N → X) => cfg e p.1 p.2 := by
  refine measurable_pi_lambda _ fun ℓ => ?_
  unfold cfg
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

/-- Haar is invariant under two-sided translations of each coordinate. -/
theorem lintegral_translate {ι : Type*} [Fintype ι] {F : (ι → G.carrier) → ℝ≥0∞} (hF : Measurable F)
    (a b : ι → G.carrier) : ∫⁻ v, F (fun i => a i * v i * b i) ∂(Measure.pi fun _ => haarG G) =
      ∫⁻ v, F v ∂(Measure.pi fun _ => haarG G) := by
  have h : MeasurePreserving (fun (v : ι → G.carrier) i => a i * v i * b i)
      (Measure.pi fun _ => haarG G) (Measure.pi fun _ => haarG G) :=
    measurePreserving_pi _ _ fun i => ⟨((continuous_const.mul continuous_id).mul
      continuous_const).measurable, haarSU2_map_mul_mul _ _⟩
  exact h.lintegral_comp hF

/-- **The full axial gauge.** -/
theorem lintegral_gauge {F : GaugeConfig G (QTorus N) → ℝ≥0∞} (hF : Measurable F)
    (hG : ∀ g U, F (gaugeAction g U) = F U) :
    ∫⁻ U, F U ∂haarConfigG G (Site := QTorus N) =
      ∫⁻ h, ∫⁻ v, F (cfg 1 h v) ∂(Measure.pi fun _ => haarG G) ∂(Measure.pi fun _ => haarG G) := by
  unfold haarConfigG
  rw [lintegral_split (haarG G) hF]
  have hm : Measurable fun p : (Fin 4 → G.carrier) × (Off N → G.carrier) => F (cfg 1 p.1 p.2) :=
    hF.comp (measurable_cfg 1)
  have key : ∀ t : {ℓ : Link (QTorus N) // Tree ℓ} → G.carrier,
      ∫⁻ h, ∫⁻ v, F (cfgT t h v) ∂(Measure.pi fun _ : Off N => haarG G)
        ∂(Measure.pi fun _ : Fin 4 => haarG G) =
      ∫⁻ h, ∫⁻ v, F (cfg 1 h v) ∂(Measure.pi fun _ : Off N => haarG G)
        ∂(Measure.pi fun _ : Fin 4 => haarG G) := fun t => by
    set g := gF (cfgT t 1 1) with hg
    have e : ∀ h v, F (cfgT t h v) = F (cfg 1 (fun μ => g (sp N μ).site * h μ *
        (g (qshift (sp N μ).site (sp N μ).dir))⁻¹)
        (fun ℓ => g ℓ.1.site * v ℓ * (g (qshift ℓ.1.site ℓ.1.dir))⁻¹)) := fun h v => by
      rw [← hG g]
      congr 1
      funext ℓ
      unfold gaugeAction
      by_cases ht : Tree ℓ
      · rw [cfg_tree _ _ _ ht]
        have h1 : g = gF (cfgT t h v) := gF_congr fun ℓ hℓ => by simp [cfgT, hℓ]
        show g ℓ.site * _ * (g (qshift ℓ.site ℓ.dir))⁻¹ = 1
        rw [h1, gF_step _ ht]; group
      · by_cases hs : Spec ℓ
        · rw [cfg_spec _ _ _ hs, cfgT, dif_neg ht, dif_pos hs]
          have h2 := spec_iff.1 hs
          have h3 : ℓ.site = (sp N ℓ.dir).site := congrArg Link.site h2
          show g ℓ.site * _ * (g (qshift ℓ.site ℓ.dir))⁻¹ = _
          rw [h3]; rfl
        · rw [cfg_off _ _ _ ⟨ℓ, ht, hs⟩, cfgT, dif_neg ht, dif_neg hs]; rfl
    simp only [e]
    rw [← lintegral_translate (hm.lintegral_prod_right')
      (fun μ => g (sp N μ).site) (fun μ => (g (qshift (sp N μ).site (sp N μ).dir))⁻¹)]
    refine lintegral_congr fun h => ?_
    exact lintegral_translate (hm.comp measurable_prodMk_left)
      (fun ℓ : Off N => g ℓ.1.site) (fun ℓ => (g (qshift ℓ.1.site ℓ.1.dir))⁻¹)
  simp only [key]
  simp

end YangMills.TrackWC
