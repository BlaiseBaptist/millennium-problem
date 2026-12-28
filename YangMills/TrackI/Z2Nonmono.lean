import YangMills.TrackI.Z2Count

/-!
# Track I, item 3: the defect is not monotone in `β` for `ℤ₂`

`not_monotone_defect_z2`: `β ↦ defect z2 β 1` is not monotone on `[0, ∞)`.

As `β → ∞` the partition functions tend to the Haar mass of the flat configurations. The next
term is `e^{−8β}` on `1 × 2³` (a flipped space-like link costs only four plaquettes, because its two
time-like plaquettes are degenerate) but at most `e^{−12β}` on `2⁴`. So the defect approaches its
limit from above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Dob.Seed

namespace YangMills.TrackI

variable {d : ℕ} {G : UGroup d} {X : Type} [Lattice4D X] [Fintype X] [DecidableEq X]

/-- Haar mass of the configurations with action exactly `a`. -/
noncomputable def massAt (G : UGroup d) (X : Type) [Lattice4D X] [Fintype X] (a : ℝ) : ℝ :=
  (haarConfigG G (Site := X)).real {U | (∑ p : Plaquette X, plaqTerm U p) = a}

theorem measurableSet_act (a : ℝ) : MeasurableSet {U : GaugeConfig G X | act U = a} :=
  (isClosed_eq continuous_act continuous_const).measurableSet

/-- `Z ≤ m₀ + e^{−cβ}` if the action vanishes or is at least `c`. -/
theorem partition_le {β c : ℝ} (hβ : 0 ≤ β) (h : ∀ U : GaugeConfig G X, act U = 0 ∨ c ≤ act U) :
    partitionG G (Site := X) β ≤ massAt G X 0 + Real.exp (-(c * β)) := by
  have hi : Integrable (fun U : GaugeConfig G X =>
      ({U | act U = 0} : Set (GaugeConfig G X)).indicator (fun _ => (1 : ℝ)) U
        + Real.exp (-(c * β))) (haarConfigG G (Site := X)) :=
    ((integrable_const _).indicator (measurableSet_act 0)).add (integrable_const _)
  have h1 := integral_mono (integrable_boltz (G := G) (Site := X) hβ) hi fun U => by
    show Real.exp (-(β * act U)) ≤ _
    by_cases h0 : act U = 0
    · rw [indicator_of_mem (show U ∈ {U | act U = 0} from h0), h0]
      simp [(Real.exp_pos _).le]
    · rw [indicator_of_notMem (show U ∉ {U | act U = 0} from h0), zero_add]
      refine Real.exp_le_exp.2 ?_
      have := (h U).resolve_left h0
      nlinarith
  refine h1.trans (le_of_eq ?_)
  rw [integral_add ((integrable_const _).indicator (measurableSet_act 0)) (integrable_const _),
    integral_indicator_const _ (measurableSet_act 0)]
  simp [massAt, act]

/-- `m₀ + m_a e^{−aβ} ≤ Z`. -/
theorem le_partition {β a : ℝ} (hβ : 0 ≤ β) (ha : a ≠ 0) :
    massAt G X 0 + massAt G X a * Real.exp (-(a * β)) ≤ partitionG G (Site := X) β := by
  have i0 := (integrable_const (1 : ℝ) (μ := haarConfigG G (Site := X))).indicator
    (measurableSet_act (G := G) (X := X) 0)
  have ia := (integrable_const (Real.exp (-(a * β))) (μ := haarConfigG G (Site := X))).indicator
    (measurableSet_act (G := G) (X := X) a)
  have h1 := integral_mono (i0.add ia) (integrable_boltz (G := G) (Site := X) hβ) fun U => by
    show indicator _ _ U + indicator _ _ U ≤ Real.exp (-(β * act U))
    by_cases h0 : act U = 0
    · rw [indicator_of_mem (show U ∈ {U | act U = 0} from h0),
        indicator_of_notMem (show U ∉ {U | act U = a} from fun h => ha (h.symm.trans h0)), h0]
      simp
    · rw [indicator_of_notMem (show U ∉ {U | act U = 0} from h0), zero_add]
      by_cases h2 : act U = a
      · rw [indicator_of_mem (show U ∈ {U | act U = a} from h2), h2, mul_comm]
      · rw [indicator_of_notMem (show U ∉ {U | act U = a} from h2)]
        exact (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_) h1
  rw [integral_add' i0 ia, integral_indicator_const _ (measurableSet_act 0),
    integral_indicator_const _ (measurableSet_act a)]
  simp [massAt, act]

/-- If the action is isolated at the value `a` and takes it, the mass is positive. -/
theorem massAt_pos {a : ℝ} (U₀ : GaugeConfig G X) (h0 : act U₀ = a)
    (hiso : ∀ U : GaugeConfig G X, |act U - a| < 1 → act U = a) : 0 < massAt G X a := by
  have e : {U : GaugeConfig G X | (∑ p : Plaquette X, plaqTerm U p) = a}
      = {U | |act U - a| < 1} := by
    ext U
    exact ⟨fun h => by
      have h' : act U = a := h
      show |act U - a| < 1
      rw [h', sub_self, abs_zero]; exact one_pos, fun h => hiso U h⟩
  have ho : IsOpen {U : GaugeConfig G X | |act U - a| < 1} :=
    isOpen_lt (continuous_act.sub continuous_const).abs continuous_const
  haveI : (haarConfigG G (Site := X)).IsOpenPosMeasure := by
    unfold haarConfigG; infer_instance
  unfold massAt
  rw [e]
  refine ENNReal.toReal_pos (ho.measure_pos _ ⟨U₀, ?_⟩).ne' (measure_ne_top _ _)
  show |act U₀ - a| < 1
  rw [h0, sub_self, abs_zero]; exact one_pos

theorem z2_int (U : GaugeConfig z2 X) (k : ℕ) (h : |act U - k| < 1) : act U = k := by
  rw [act_z2] at h ⊢
  have h1 : |((cnt fun ℓ => bit (U ℓ) : ℕ) : ℤ) - (k : ℤ)| < 1 := by exact_mod_cast h
  have h2 := Int.abs_lt_one_iff.1 h1
  have h3 : (cnt fun ℓ => bit (U ℓ)) = k := by omega
  rw [h3]

theorem act_flat : act (fun _ => 1 : GaugeConfig z2 X) = 0 := by
  rw [act_z2]
  have : cnt (fun ℓ : Link X => bit ((fun _ => 1 : GaugeConfig z2 X) ℓ)) = 0 := by
    unfold cnt
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun μ _ =>
      Finset.sum_eq_zero fun ν _ => ?_
    simp [pb, bit]
  rw [this]; norm_num

/-- **The defect is not monotone in the coupling** for the gauge group `ℤ₂` at `L = 1`. -/
theorem not_monotone_defect_z2 : ¬ MonotoneOn (fun β => defect z2 β 1) (Ici 0) := by
  intro hmono
  set a₁ := massAt z2 Xs 0 with ha₁
  set b := massAt z2 Xs 8 with hb
  set a₂ := massAt z2 Xb 0 with ha₂
  have pa₁ : 0 < a₁ := massAt_pos _ act_flat fun U h => by simpa using z2_int U 0 (by simpa using h)
  have pa₂ : 0 < a₂ := massAt_pos _ act_flat fun U h => by simpa using z2_int U 0 (by simpa using h)
  have pb : 0 < b := by
    obtain ⟨U, hU⟩ := exists_act_eight
    exact massAt_pos U hU fun V h => by simpa using z2_int V 8 (by simpa using h)
  have hF : ∀ β, defect z2 β 1 = 2 * Real.log (partitionG z2 (Site := Xs) β)
      - Real.log (partitionG z2 (Site := Xb) β) := fun β => seed0_eq_Fseed (G := z2) (L := 1) β
  -- lower bound at one coupling
  have hlim : ∀ c : ℝ, 0 < c → Tendsto (fun β : ℝ => Real.exp (-(c * β))) atTop (nhds 0) :=
    fun c hc => Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
  obtain ⟨β, hq, hβ⟩ := (((hlim 4 (by norm_num)).eventually_lt_const
    (show 0 < 2 * b * a₂ / a₁ by positivity)).and (eventually_ge_atTop 0)).exists
  have hlow : 2 * Real.log a₁ - Real.log a₂ < defect z2 β 1 := by
    rw [hF]
    have z1 := le_partition (G := z2) (X := Xs) (a := 8) hβ (by norm_num)
    have z2' := partition_le (G := z2) (X := Xb) (c := 12) hβ act_gap_big
    have p2 := partition_pos (G := z2) (Site := Xb) hβ
    have p1 := partition_pos (G := z2) (Site := Xs) hβ
    set q := Real.exp (-(4 * β)) with hqdef
    have q0 : 0 < q := Real.exp_pos _
    have q8 : Real.exp (-(8 * β)) = q ^ 2 := by
      rw [hqdef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have q12 : Real.exp (-(12 * β)) = q ^ 3 := by
      rw [hqdef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [q8] at z1
    rw [q12] at z2'
    have hq' : q * a₁ < 2 * b * a₂ := by rwa [lt_div_iff₀ pa₁] at hq
    have hkey : a₁ ^ 2 * partitionG z2 (Site := Xb) β < partitionG z2 (Site := Xs) β ^ 2 * a₂ := by
      have h1 : a₁ ^ 2 * partitionG z2 (Site := Xb) β ≤ a₁ ^ 2 * (a₂ + q ^ 3) :=
        mul_le_mul_of_nonneg_left z2' (by positivity)
      have h2 : (a₁ + b * q ^ 2) ^ 2 * a₂ ≤ partitionG z2 (Site := Xs) β ^ 2 * a₂ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) z1 2) pa₂.le
      have h3 : a₁ ^ 2 * (a₂ + q ^ 3) < (a₁ + b * q ^ 2) ^ 2 * a₂ := by
        have h4 : a₁ * q ^ 2 * (q * a₁) < a₁ * q ^ 2 * (2 * b * a₂) :=
          mul_lt_mul_of_pos_left hq' (by positivity)
        have h5 : 0 ≤ (b * q ^ 2) ^ 2 * a₂ := by positivity
        nlinarith
      linarith
    have h6 := Real.log_lt_log (by positivity) hkey
    rw [Real.log_mul (by positivity) p2.ne', Real.log_mul (by positivity) pa₂.ne', Real.log_pow,
      Real.log_pow] at h6
    push_cast at h6
    linarith
  -- upper bound at all later couplings
  have hup : ∀ β', β ≤ β' → defect z2 β 1 ≤
      2 * Real.log (a₁ + Real.exp (-(1 * β'))) - Real.log a₂ := by
    intro β' h
    have hβ' : 0 ≤ β' := hβ.trans h
    refine (hmono hβ hβ' h).trans ?_
    show defect z2 β' 1 ≤ _
    rw [hF]
    have z1 := partition_le (G := z2) (X := Xs) (c := 1) hβ' act_gap_small
    have z2' := le_partition (G := z2) (X := Xb) (a := 8) hβ' (by norm_num)
    have p1 := partition_pos (G := z2) (Site := Xs) hβ'
    have m8 : 0 ≤ massAt z2 Xb 8 * Real.exp (-(8 * β')) :=
      mul_nonneg measureReal_nonneg (Real.exp_pos _).le
    have l1 := Real.log_le_log p1 z1
    have l2 := Real.log_le_log pa₂ (show a₂ ≤ partitionG z2 (Site := Xb) β' by linarith)
    linarith
  have hT : Tendsto (fun β' : ℝ => 2 * Real.log (a₁ + Real.exp (-(1 * β'))) - Real.log a₂) atTop
      (nhds (2 * Real.log a₁ - Real.log a₂)) := by
    have h1 := (hlim 1 one_pos).const_add a₁
    rw [add_zero] at h1
    exact ((h1.log pa₁.ne').const_mul 2).sub_const _
  have := ge_of_tendsto hT ((eventually_ge_atTop β).mono hup)
  linarith

end YangMills.TrackI

#print axioms YangMills.TrackI.not_monotone_defect_z2
