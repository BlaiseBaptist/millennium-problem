import YangMills.TrackG.Disintegration
import YangMills.TrackG.Compare
import YangMillsMassGap.R5_Wilson

/-!
# Track G, part 3: exact blocking of the Wilson partition function

The fine torus `QTorus (fine R N)` has sides `R * N μ`, the block torus `QTorus N` has sides `N μ`.
The block link `(y, μ)` is the ordered product `hol` of the `R` fine links on the straight path
from `R y` to `R y + R e_μ`. `pathDensity β V` integrates the Boltzmann weight over all fine links
at fixed block links `V`. `isBlocked_pathDensity` says that it is the exact density of the block
links under the Wilson weight, and `partition_eq_integral_pathDensity` is the partition identity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5

noncomputable section

namespace YangMills.TrackG

variable {d : ℕ} {G : UGroup d}

/-- Sides of the fine torus. -/
def fine (R : ℕ) (N : Fin 4 → ℕ) : Fin 4 → ℕ := fun μ => R * N μ

variable {R : ℕ} [hR : NeZero R] {N : Fin 4 → ℕ} [hN : ∀ μ, NeZero (N μ)]

instance fine_neZero : ∀ μ, NeZero (fine R N μ) := fun μ =>
  ⟨Nat.mul_ne_zero hR.out (hN μ).out⟩

/-- The `k`-th link on the path of the block link `ℓ`. -/
def pathLink (ℓ : Link (QTorus N)) (k : ℕ) : Link (QTorus (fine R N)) :=
  ⟨fun ν => ((R * (ℓ.site ν).val + if ν = ℓ.dir then k else 0 : ℕ) : ZMod (fine R N ν)), ℓ.dir⟩

theorem pathLink_val (ℓ : Link (QTorus N)) {k : ℕ} (hk : k < R) (ν : Fin 4) :
    ((pathLink (R := R) ℓ k).site ν).val = R * (ℓ.site ν).val + if ν = ℓ.dir then k else 0 := by
  refine ZMod.val_cast_of_lt ?_
  have h1 : (ℓ.site ν).val + 1 ≤ N ν := ZMod.val_lt _
  have h2 : (if ν = ℓ.dir then k else 0) < R := by split_ifs <;> omega
  calc R * (ℓ.site ν).val + (if ν = ℓ.dir then k else 0) < R * ((ℓ.site ν).val + 1) := by
        rw [mul_add, mul_one]; omega
    _ ≤ R * N ν := Nat.mul_le_mul_left R h1

/-- The paths of distinct block links are disjoint. -/
theorem pathLink_inj {ℓ ℓ' : Link (QTorus N)} {k k' : ℕ} (hk : k < R) (hk' : k' < R)
    (h : pathLink (R := R) ℓ k = pathLink ℓ' k') : ℓ = ℓ' ∧ k = k' := by
  have hd : ℓ.dir = ℓ'.dir := congrArg (fun m : Link (QTorus (fine R N)) => m.dir) h
  have hs : ∀ ν, R * (ℓ.site ν).val + (if ν = ℓ.dir then k else 0) =
      R * (ℓ'.site ν).val + if ν = ℓ.dir then k' else 0 := fun ν => by
    have := congrArg (fun m : Link (QTorus (fine R N)) => (m.site ν).val) h
    simp only [pathLink_val _ hk, pathLink_val _ hk'] at this
    rwa [← hd] at this
  have hRp : 0 < R := Nat.pos_of_ne_zero hR.out
  have hkk : k = k' := by
    have := congrArg (· % R) (hs ℓ.dir)
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] using this
  refine ⟨?_, hkk⟩
  obtain ⟨s, μ⟩ := ℓ
  obtain ⟨s', μ'⟩ := ℓ'
  obtain rfl : μ = μ' := hd
  congr 1
  funext ν
  apply ZMod.val_injective
  have := hs ν
  rw [hkk] at this
  dsimp only at this ⊢
  exact Nat.eq_of_mul_eq_mul_left hRp (by omega)

/-- Holonomy of the first `m` links of the path of `ℓ`. -/
def holUpTo (m : ℕ) (U : GaugeConfig G (QTorus (fine R N))) (ℓ : Link (QTorus N)) : G.carrier :=
  ((List.range m).map fun k => U (pathLink ℓ k)).prod

/-- **Block link**: holonomy of the straight path of length `R`. -/
def hol (U : GaugeConfig G (QTorus (fine R N))) : GaugeConfig G (QTorus N) := holUpTo R U

/-- The last link of a path. -/
def lastLink (ℓ : Link (QTorus N)) : Link (QTorus (fine R N)) := pathLink ℓ (R - 1)

theorem lastLink_injective : Function.Injective (lastLink (R := R) (N := N)) := fun _ _ h =>
  have hp : R - 1 < R := Nat.sub_lt (Nat.pos_of_ne_zero hR.out) one_pos
  (pathLink_inj hp hp h).1

/-- Inverse holonomy of all links of the path but the last. -/
def restInv (U : GaugeConfig G (QTorus (fine R N))) : GaugeConfig G (QTorus N) :=
  fun ℓ => (holUpTo (R - 1) U ℓ)⁻¹

theorem continuous_holUpTo (m : ℕ) :
    Continuous (holUpTo m : GaugeConfig G (QTorus (fine R N)) → GaugeConfig G (QTorus N)) := by
  refine continuous_pi fun ℓ => ?_
  exact continuous_list_prod _ fun k _ => continuous_apply _

theorem continuous_restInv :
    Continuous (restInv : GaugeConfig G (QTorus (fine R N)) → GaugeConfig G (QTorus N)) :=
  continuous_pi fun ℓ => ((continuous_apply ℓ).comp (continuous_holUpTo (R - 1))).inv

/-- Fine configuration with block links `V`. -/
def lift (V : GaugeConfig G (QTorus N)) (U : GaugeConfig G (QTorus (fine R N))) :
    GaugeConfig G (QTorus (fine R N)) := fill lastLink restInv V U

/-- `lift V U` has block links exactly `V`. -/
theorem hol_lift (V : GaugeConfig G (QTorus N)) (U : GaugeConfig G (QTorus (fine R N))) :
    hol (lift V U) = V := by
  funext ℓ
  have hRp : 0 < R := Nat.pos_of_ne_zero hR.out
  have e : R = (R - 1) + 1 := by omega
  have hrest : holUpTo (R - 1) (lift V U) ℓ = holUpTo (R - 1) U ℓ := by
    unfold holUpTo
    congr 1
    refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.1 hk
    refine fill_of_notMem _ _ _ fun ℓ' h => ?_
    have := (pathLink_inj (by omega) (by omega) h).2
    omega
  have hs : hol (lift V U) ℓ = holUpTo (R - 1) (lift V U) ℓ * lift V U (lastLink ℓ) := by
    have er : List.range R = List.range (R - 1) ++ [R - 1] := by
      conv_lhs => rw [e]
      exact List.range_succ
    unfold hol holUpTo lastLink
    rw [er, List.map_append, List.prod_append]
    simp
  rw [hs, hrest, lift, fill_apply lastLink_injective, restInv, mul_inv_cancel_left]

theorem continuous_lift : Continuous fun p : GaugeConfig G (QTorus N) ×
    GaugeConfig G (QTorus (fine R N)) => lift p.1 p.2 := by
  refine continuous_pi fun i => ?_
  unfold lift fill
  split_ifs with h
  · exact ((continuous_apply _).comp (continuous_restInv.comp continuous_snd)).mul
      ((continuous_apply _).comp continuous_fst)
  · exact (continuous_apply _).comp continuous_snd

/-- **Exact disintegration of the fine Haar measure at fixed block links.** -/
theorem lintegral_lift {f : GaugeConfig G (QTorus (fine R N)) → ENNReal} (hf : Measurable f) :
    ∫⁻ V, ∫⁻ U, f (lift V U) ∂haarConfigG G (Site := QTorus (fine R N))
      ∂haarConfigG G (Site := QTorus N) =
      ∫⁻ U, f U ∂haarConfigG G (Site := QTorus (fine R N)) :=
  lintegral_fill (haarG G) lastLink_injective continuous_restInv.measurable hf

/-- The blocked density: the Boltzmann weight integrated at fixed block links. -/
def pathDensity (R : ℕ) [NeZero R] (β : ℝ) (V : GaugeConfig G (QTorus N)) : ℝ :=
  ∫ U, boltz β (lift V U) ∂haarConfigG G (Site := QTorus (fine R N))

theorem continuous_boltz_lift (β : ℝ) : Continuous fun p : GaugeConfig G (QTorus N) ×
    GaugeConfig G (QTorus (fine R N)) => boltz β (lift p.1 p.2) :=
  (continuous_boltz β).comp continuous_lift

theorem integrable_boltz_lift {β : ℝ} (hβ : 0 ≤ β) (V : GaugeConfig G (QTorus N)) :
    Integrable (fun U => boltz β (lift V U)) (haarConfigG G (Site := QTorus (fine R N))) :=
  Integrable.of_bound ((continuous_boltz_lift β).comp
      (Continuous.prodMk_right V)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs, boltz, abs_of_pos (Real.exp_pos _)]
      exact boltz_le_one hβ _)

theorem pathDensity_pos {β : ℝ} (hβ : 0 ≤ β) (V : GaugeConfig G (QTorus N)) :
    0 < pathDensity R β V := by
  refine (Real.exp_pos (-(2 * β * Fintype.card (Plaquette (QTorus (fine R N)))))).trans_le ?_
  calc _ = ∫ _U, Real.exp (-(2 * β * Fintype.card (Plaquette (QTorus (fine R N)))))
        ∂haarConfigG G (Site := QTorus (fine R N)) := by simp
    _ ≤ _ := integral_mono (integrable_const _) (integrable_boltz_lift hβ V) fun U =>
        boltz_ge hβ _

theorem pathDensity_le_one {β : ℝ} (hβ : 0 ≤ β) (V : GaugeConfig G (QTorus N)) :
    pathDensity R β V ≤ 1 := by
  calc pathDensity R β V ≤ ∫ _U, (1 : ℝ) ∂haarConfigG G (Site := QTorus (fine R N)) :=
        integral_mono (integrable_boltz_lift hβ V) (integrable_const _) fun U =>
          boltz_le_one hβ _
    _ = 1 := by simp

theorem measurable_pathDensity (β : ℝ) :
    Measurable (pathDensity R β : GaugeConfig G (QTorus N) → ℝ) :=
  ((continuous_boltz_lift β).stronglyMeasurable.integral_prod_right').measurable

theorem ofReal_pathDensity {β : ℝ} (hβ : 0 ≤ β) (V : GaugeConfig G (QTorus N)) :
    ENNReal.ofReal (pathDensity R β V) =
      ∫⁻ U, ENNReal.ofReal (boltz β (lift V U)) ∂haarConfigG G (Site := QTorus (fine R N)) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_boltz_lift hβ V)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)

theorem measurable_hol :
    Measurable (hol : GaugeConfig G (QTorus (fine R N)) → GaugeConfig G (QTorus N)) :=
  (continuous_holUpTo R).measurable

/-- **Exact blocking.** Under the Wilson weight the block links have density `pathDensity`. -/
theorem isBlocked_pathDensity {β : ℝ} (hβ : 0 ≤ β) :
    IsBlocked (haarConfigG G (Site := QTorus (fine R N))) (haarConfigG G (Site := QTorus N))
      (Kernel.deterministic hol measurable_hol) (boltz β) (pathDensity R β) where
  pos := pathDensity_pos hβ
  integrable := Integrable.of_bound (measurable_pathDensity β).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun V => by
      rw [Real.norm_eq_abs, abs_of_pos (pathDensity_pos hβ V)]
      exact pathDensity_le_one hβ V)
  push := by
    have hm : Measurable fun U : GaugeConfig G (QTorus (fine R N)) =>
        ENNReal.ofReal (boltz β U) := ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
    rw [Measure.deterministic_comp_eq_map]
    ext s hs
    rw [Measure.map_apply measurable_hol hs, withDensity_apply _ (measurable_hol hs),
      withDensity_apply _ hs, ← lintegral_indicator (measurable_hol hs), ← lintegral_indicator hs,
      ← lintegral_lift (hm.indicator (measurable_hol hs))]
    refine lintegral_congr fun V => ?_
    by_cases hV : V ∈ s
    · have : ∀ U : GaugeConfig G (QTorus (fine R N)), lift V U ∈ hol ⁻¹' s := fun U => by
        rw [Set.mem_preimage, hol_lift]; exact hV
      simp only [Set.indicator_of_mem hV, Set.indicator_of_mem (this _), ofReal_pathDensity hβ V]
    · have : ∀ U : GaugeConfig G (QTorus (fine R N)), lift V U ∉ hol ⁻¹' s := fun U => by
        rw [Set.mem_preimage, hol_lift]; exact hV
      simp only [Set.indicator_of_notMem hV, Set.indicator_of_notMem (this _), lintegral_zero]

/-- **The Wilson partition function is the integral of its blocked density.** -/
theorem partition_eq_integral_pathDensity {β : ℝ} (hβ : 0 ≤ β) :
    partitionG G (Site := QTorus (fine R N)) β =
      ∫ V, pathDensity R β V ∂haarConfigG G (Site := QTorus N) :=
  ((isBlocked_pathDensity hβ).integral_eq (integrable_boltz hβ) fun _ => (Real.exp_pos _).le).symm

end YangMills.TrackG
