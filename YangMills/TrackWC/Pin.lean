import YangMills.TrackWC.Center
import YangMills.TrackBI.Chess

/-!
# Track WC, part 26: all links on the axes fixed

`pin μ p q h U`: the configuration `U` with the links on the four axes through the origin replaced by constants. The
product along the axis `μ` is `p q`, along the other axes `h ν`. The Haar integral over `U` of a gauge invariant
function of `pin μ p q h U` is its integral in the full axial gauge at the constant modes `h` with `h μ := p q`
(`lintegral_pin`). So it depends on `p`, `q` only through `p q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackE YangMills.TrackD YangMills.TrackBI
open scoped ENNReal

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Links on the axes through the origin. -/
def Ax (ℓ : Link (QTorus N)) : Prop := ∀ ν, ν ≠ ℓ.dir → ℓ.site ν = 0
instance (ℓ : Link (QTorus N)) : Decidable (Ax ℓ) := by unfold Ax; infer_instance

/-- The constants on the axes. -/
def pv (μ : Fin 4) (p q : S2) (h : Fin 4 → S2) (ℓ : Link (QTorus N)) : S2 :=
  if ℓ.dir = μ then (if ℓ.site ℓ.dir = 0 then p else if ℓ.site ℓ.dir = -1 then q else 1)
  else if ℓ.site ℓ.dir = -1 then h ℓ.dir else 1

/-- The axes fixed. -/
def pin (μ : Fin 4) (p q : S2) (h : Fin 4 → S2) (U : Cf N) : Cf N := fun ℓ =>
  if Ax ℓ then pv μ p q h ℓ else U ℓ

theorem continuous_pin (μ : Fin 4) (p q : S2) (h : Fin 4 → S2) : Continuous (pin (N := N) μ p q h) := by
  refine continuous_pi fun ℓ => ?_
  unfold pin
  split_ifs
  · exact continuous_const
  · exact continuous_apply _

theorem Spec.ax {ℓ : Link (QTorus N)} (h : Spec ℓ) : Ax ℓ := h.1
theorem not_ax {ℓ : Link (QTorus N)} (h1 : ¬ Tree ℓ) (h2 : ¬ Spec ℓ) : ¬ Ax ℓ := fun h => by
  by_cases hw : ℓ.site ℓ.dir = -1
  · exact h2 ⟨h, hw⟩
  · exact h1 ⟨fun ν hν => h ν hν.ne, hw⟩

theorem pin_cfgT (μ : Fin 4) (p q : S2) (h : Fin 4 → S2) (t : {ℓ : Link (QTorus N) // Tree ℓ} → S2)
    (h' : Fin 4 → S2) (v : Off N → S2) : pin μ p q h (cfgT t h' v) =
      cfgT (fun ℓ => if Ax ℓ.1 then pv μ p q h ℓ.1 else t ℓ) (fun ν => pv μ p q h (sp N ν)) v := by
  funext ℓ
  unfold pin
  by_cases ht : Tree ℓ
  · simp only [cfgT, dif_pos ht]
  · by_cases hs : Spec ℓ
    · rw [if_pos hs.ax, cfgT, dif_neg ht, dif_pos hs]
      exact congrArg _ (spec_iff.1 hs)
    · rw [if_neg (not_ax ht hs)]
      simp only [cfgT, dif_neg ht, dif_neg hs]

theorem qshift_sp (μ : Fin 4) : qshift (sp N μ).site (sp N μ).dir = 0 := by
  funext ν
  show (if ν = μ then (-1 : ZMod (N ν)) else 0) + (if ν = μ then 1 else 0) = 0
  split_ifs <;> simp

theorem gF_zero (U : Cf N) : gF U 0 = 1 := by
  unfold gF
  simp only [Pi.zero_apply, ZMod.val_zero, ln_zero, mul_one]

/-- **Fixed tree links are gauged away**, for the integral over the free links alone. -/
theorem lintegral_cfgT {F : Cf N → ℝ≥0∞} (hF : Measurable F)
    (hG : ∀ (g : GaugeTransformation UGroup.su2 (QTorus N)) U, F (gaugeAction g U) = F U)
    (t : {ℓ : Link (QTorus N) // Tree ℓ} → S2) (k : Fin 4 → S2) :
    ∫⁻ v, F (cfgT t k v) ∂(Measure.pi fun _ : Off N => sig) =
      ∫⁻ v, F (cfg 1 (fun ν => gF (G := UGroup.su2) (cfgT t 1 1) (sp N ν).site * k ν) v)
        ∂(Measure.pi fun _ : Off N => sig) := by
  set g := gF (G := UGroup.su2) (cfgT t 1 1) with hg
  have g0 : g 0 = 1 := gF_zero _
  have hm : Measurable fun v : Off N → S2 => cfg 1 (fun ν => g (sp N ν).site * k ν) v := by
    refine measurable_pi_lambda _ fun ℓ => ?_
    unfold cfg
    split_ifs
    · exact measurable_const
    · exact measurable_const
    · exact measurable_pi_apply _
  have e : ∀ v, F (cfgT t k v) = F (cfg 1 (fun ν => g (sp N ν).site * k ν)
      (fun ℓ => g ℓ.1.site * v ℓ * (g (qshift ℓ.1.site ℓ.1.dir))⁻¹)) := fun v => by
    rw [← hG g]
    congr 1
    funext ℓ
    unfold gaugeAction
    by_cases ht : Tree ℓ
    · rw [cfg_tree _ _ _ ht]
      have h1 : g = gF (cfgT t k v) := gF_congr fun ℓ hℓ => by simp [cfgT, hℓ]
      show g ℓ.site * _ * (g (qshift ℓ.site ℓ.dir))⁻¹ = 1
      rw [h1, gF_step _ ht]; group
    · by_cases hs : Spec ℓ
      · rw [cfg_spec _ _ _ hs, cfgT, dif_neg ht, dif_pos hs]
        have h2 := spec_iff.1 hs
        have h3 : ℓ.site = (sp N ℓ.dir).site := congrArg Link.site h2
        have h4 : qshift ℓ.site ℓ.dir = 0 := by rw [h3]; exact qshift_sp ℓ.dir
        show g ℓ.site * _ * (g (qshift ℓ.site ℓ.dir))⁻¹ = _
        rw [h4, g0, inv_one, mul_one, h3]
      · rw [cfg_off _ _ _ ⟨ℓ, ht, hs⟩, cfgT, dif_neg ht, dif_neg hs]; rfl
  simp only [e]
  exact lintegral_translate (G := UGroup.su2) (hF.comp hm)
    (fun ℓ : Off N => g ℓ.1.site) (fun ℓ => (g (qshift ℓ.1.site ℓ.1.dir))⁻¹)

/-- A line whose links after the first are `1`. -/
theorem ln_first (U : Cf N) (ν : Fin 4) (x : QTorus N) {a : S2} (h0 : U ⟨Function.update x ν 0, ν⟩ = a) :
    ∀ n : ℕ, 1 ≤ n → (∀ k : ℕ, 1 ≤ k → k < n → U ⟨Function.update x ν (k : ZMod (N ν)), ν⟩ = 1) →
      ln (G := UGroup.su2) U ν x n = a := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _; simp [ln, h0]
  | succ n hn ih =>
    intro h
    have h1 := ih fun k hk hkn => h k hk (by omega)
    have h2 := h n hn (by omega)
    unfold ln at h1 ⊢
    rw [List.range_succ, List.map_append, List.prod_append, h1]
    simp [h2]

theorem gF_sp (U : Cf N) (ν : Fin 4) : gF (G := UGroup.su2) U (sp N ν).site =
    ln (G := UGroup.su2) U ν (sp N ν).site ((-1 : ZMod (N ν))).val := by
  have hz : ∀ κ, κ ≠ ν → (sp N ν).site κ = 0 := fun κ hκ => if_neg hκ
  have hs : (sp N ν).site ν = -1 := if_pos rfl
  have hl : ∀ κ n, κ = ν → ln (G := UGroup.su2) U κ (low κ (sp N ν).site) n =
      ln (G := UGroup.su2) U κ (sp N ν).site n := fun κ n hκ => ln_congr U κ (fun i hi => by
    unfold low; split_ifs
    · exact (hz i (hκ ▸ hi)).symm
    · rfl) n
  unfold gF
  fin_cases ν
  · simp only [Fin.zero_eta] at *
    rw [hz 3 (by decide), hz 2 (by decide), hz 1 (by decide), hs]
    simp only [ZMod.val_zero, ln_zero, one_mul]
  · simp only [Fin.mk_one] at *
    rw [hz 3 (by decide), hz 2 (by decide), hz 0 (by decide), hs, hl 1 _ rfl]
    simp only [ZMod.val_zero, ln_zero, one_mul, mul_one]
  · simp only [Fin.reduceFinMk] at *
    rw [hz 3 (by decide), hz 1 (by decide), hz 0 (by decide), hs, hl 2 _ rfl]
    simp only [ZMod.val_zero, ln_zero, one_mul, mul_one]
  · simp only [Fin.reduceFinMk] at *
    rw [hz 2 (by decide), hz 1 (by decide), hz 0 (by decide), hs, hl 3 _ rfl]
    simp only [ZMod.val_zero, ln_zero, mul_one]

theorem cast_ne {n k : ℕ} [NeZero n] (h1 : 1 ≤ k) (h2 : k + 1 < n) : (k : ZMod n) ≠ 0 ∧ (k : ZMod n) ≠ -1 := by
  constructor
  · intro e
    rw [ZMod.natCast_eq_zero_iff] at e
    exact absurd (Nat.le_of_dvd (by omega) e) (by omega)
  · intro e
    have : ((k + 1 : ℕ) : ZMod n) = 0 := by push_cast; rw [e]; ring
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)

theorem val_neg_one' {n : ℕ} [NeZero n] (h : 2 ≤ n) : ((-1 : ZMod n)).val + 1 = n := by
  have e : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [e, ZMod.val_natCast_of_lt (by omega)]; omega

/-- The constant modes of the fixed configuration. -/
theorem gF_pin (hN : ∀ μ, 2 ≤ N μ) (μ : Fin 4) (p q : S2) (h : Fin 4 → S2)
    (t : {ℓ : Link (QTorus N) // Tree ℓ} → S2) (ν : Fin 4) :
    gF (G := UGroup.su2) (cfgT (fun ℓ => if Ax ℓ.1 then pv μ p q h ℓ.1 else t ℓ) 1 1) (sp N ν).site *
      pv μ p q h (sp N ν) = Function.update h μ (p * q) ν := by
  have h2 := hN ν
  have hv := val_neg_one' h2
  have h01 : (0 : ZMod (N ν)) ≠ -1 := by
    intro e
    have := hv
    rw [← e, ZMod.val_zero] at this; omega
  have hval : ∀ c : ZMod (N ν), c ≠ -1 → (cfgT (fun ℓ : {ℓ : Link (QTorus N) // Tree ℓ} =>
      if Ax ℓ.1 then pv μ p q h ℓ.1 else t ℓ) 1 1) ⟨Function.update (sp N ν).site ν c, ν⟩ =
        if ν = μ then (if c = 0 then p else 1) else 1 := fun c hc => by
    have ha : Ax (⟨Function.update (sp N ν).site ν c, ν⟩ : Link (QTorus N)) := fun κ hκ => by
      dsimp only at hκ ⊢
      rw [Function.update_of_ne hκ]; exact if_neg hκ
    have hT : Tree (⟨Function.update (sp N ν).site ν c, ν⟩ : Link (QTorus N)) :=
      ⟨fun κ hκ => ha κ (ne_of_lt hκ), by dsimp only; rwa [Function.update_self]⟩
    rw [cfgT, dif_pos hT, if_pos ha]
    have hu : Function.update (sp N ν).site ν c ν = c := Function.update_self _ _ _
    simp only [pv, hu, if_neg hc]
  rw [gF_sp, ln_first _ ν _ (hval 0 h01) _ (by omega) fun k hk hk2 => by
    obtain ⟨a1, a2⟩ := cast_ne (n := N ν) hk (by omega)
    rw [hval _ a2, if_neg a1]; simp]
  have hs : (sp N ν).site ν = -1 := if_pos rfl
  unfold pv
  show _ * (if ν = μ then (if (sp N ν).site ν = 0 then p else if (sp N ν).site ν = -1 then q else 1)
    else if (sp N ν).site ν = -1 then h ν else 1) = _
  rw [hs, if_neg h01.symm, if_pos rfl, if_pos rfl]
  by_cases hν : ν = μ
  · subst hν; simp
  · simp [hν]

/-- **The integral with fixed axes.** -/
theorem lintegral_pin (hN : ∀ μ, 2 ≤ N μ) {F : Cf N → ℝ≥0∞} (hF : Measurable F)
    (hG : ∀ (g : GaugeTransformation UGroup.su2 (QTorus N)) U, F (gaugeAction g U) = F U)
    (μ : Fin 4) (p q : S2) (h : Fin 4 → S2) :
    ∫⁻ U, F (pin μ p q h U) ∂(Measure.pi fun _ : Link (QTorus N) => sig) =
      ∫⁻ v, F (cfg 1 (Function.update h μ (p * q)) v) ∂(Measure.pi fun _ : Off N => sig) := by
  rw [lintegral_split sig (F := fun U => F (pin μ p q h U)) (hF.comp (continuous_pin μ p q h).measurable)]
  have key : ∀ t h', ∫⁻ v, F (pin μ p q h (cfgT t h' v)) ∂(Measure.pi fun _ : Off N => sig) =
      ∫⁻ v, F (cfg 1 (Function.update h μ (p * q)) v) ∂(Measure.pi fun _ : Off N => sig) := fun t h' => by
    simp only [pin_cfgT]
    rw [lintegral_cfgT hF hG]
    simp only [gF_pin hN]
  simp only [key]
  simp

end YangMills.TrackWC
