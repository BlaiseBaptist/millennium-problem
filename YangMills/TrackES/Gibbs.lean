import YangMills.TrackSF.Flow
import YangMills.TrackC.Growth

/-!
# Track ES, part 1: strong coupling for a general plaquette potential

`h : G → ℝ` continuous with `0 ≤ h ≤ 2` (`Term h`) takes the place of `1 - Re tr / d`; the weight is `exp (-β h)`.
No symmetry of `h` is used. `Fh_bound`: the defect of the box `L` is at most
`#plaquettes · 8 s^{-(R-1)} β` if `18 β s < 1`, `2 ≤ R`, `2 R + 1 ≤ L`.

Adapted from `DobWilson`, `DobGeom`, `DobSlab`, `DobSeed` (vendor, MIT, José Cláudio da Silva Junior): the proofs are
theirs, with the Wilson plaquette term replaced by `h`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory Function Set
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Dob Dob.Wilson Dob.Geom Dob.Slab

noncomputable section

namespace YangMills.TrackES

variable {d : ℕ} {G : UGroup d}

/-- An admissible plaquette potential. -/
structure Term (h : G.carrier → ℝ) : Prop where
  cont : Continuous h
  nonneg : ∀ x, 0 ≤ h x
  le_two : ∀ x, h x ≤ 2

variable {h : G.carrier → ℝ}

section General

variable {X : Type*} [Lattice4D X]

/-- The potential of one plaquette. -/
def pt (h : G.carrier → ℝ) (U : GaugeConfig G X) (p : Plaquette X) : ℝ := h (plaquetteHolonomy U p)

theorem Term.cont_pt (hh : Term h) (p : Plaquette X) : Continuous fun U : GaugeConfig G X => pt h U p :=
  hh.cont.comp (continuous_holonomy p)
theorem Term.pt_nonneg (hh : Term h) (U : GaugeConfig G X) (p : Plaquette X) : 0 ≤ pt h U p := hh.nonneg _
theorem Term.pt_le_two (hh : Term h) (U : GaugeConfig G X) (p : Plaquette X) : pt h U p ≤ 2 := hh.le_two _

variable [DecidableEq X]

theorem pt_congr (p : Plaquette X) {U U' : GaugeConfig G X} (hU : ∀ ℓ ∈ plaqSupp p, U ℓ = U' ℓ) :
    pt h U p = pt h U' p := by
  unfold pt plaquetteHolonomy
  simp only [plaqSupp, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hU
  obtain ⟨h1, h2, h3, h4⟩ := hU
  simp only [h1, h2, h3, h4]

theorem pt_update_of_not_mem (p : Plaquette X) (U : GaugeConfig G X) (ℓ : Link X) (t : G.carrier)
    (hℓ : ℓ ∉ plaqSupp p) : pt h (update U ℓ t) p = pt h U p :=
  pt_congr p fun ℓ' h' => update_of_ne (by rintro rfl; exact hℓ h') _ _

theorem pt_pullback {Y : Type*} [Lattice4D Y] {φ : X → Y}
    (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) μ) (U : GaugeConfig G Y) (p : Plaquette X) :
    pt h (fun ℓ => U (homL φ ℓ)) p = pt h U (homP φ p) := by
  unfold pt plaquetteHolonomy
  simp only [homL, homP, hφ]

variable [Fintype X]

/-- The action at coupling 1. -/
def act (h : G.carrier → ℝ) (U : GaugeConfig G X) : ℝ := ∑ p : Plaquette X, pt h U p

/-- The action. -/
def actH (h : G.carrier → ℝ) (β : ℝ) (U : GaugeConfig G X) : ℝ := β * ∑ p : Plaquette X, pt h U p

theorem Term.cont_act (hh : Term h) : Continuous (act (X := X) h) :=
  continuous_finsetSum _ fun p _ => hh.cont_pt p

theorem Term.cont_actH (hh : Term h) (β : ℝ) : Continuous (actH (X := X) h β) :=
  continuous_const.mul hh.cont_act

/-- The conditional law of one link. -/
def kerH (h : G.carrier → ℝ) (β : ℝ) (ℓ : Link X) : GaugeConfig G X → G.carrier → ℝ :=
  condK (haarG G) (actH h β) ℓ

theorem Term.kerData (hh : Term h) {β : ℝ} (hβ : 0 ≤ β) (J : Finset (Link X)) :
    KerDataTV (haarG G) (fun ℓ => kerH h β ℓ) J (coef β) := by
  have hV := hh.cont_actH (X := X) β
  refine ⟨fun i _ => continuous_condK _ hV i, fun i _ => condK_nonneg _ hV i,
    fun i _ => condK_norm _ hV i, fun i _ => condK_indep _ i, fun i _ x j t hji => ?_, fun i j => ?_⟩
  · have hω : 0 ≤ 2 * 2 * β * (mult i j : ℝ) := by positivity
    have := condK_infl (haarG G) hV i j hω (fun x t s s' =>
      osc_local (fun p U => pt h U p) plaqSupp hβ (fun p U => hh.pt_nonneg U p)
        (fun p U => hh.pt_le_two U p) (fun p U ℓ t h' => pt_update_of_not_mem p U ℓ t h') hji x t s s') x t
    have hc : coef β i j = β * (mult i j : ℝ) := by simp [coef, hji]
    rw [hc]
    unfold kerH
    linarith
  · unfold coef
    split_ifs
    · exact le_rfl
    · positivity

/-- The partition function. -/
def Zh (h : G.carrier → ℝ) (X : Type*) [Lattice4D X] [Fintype X] (β : ℝ) : ℝ :=
  ∫ U, Real.exp (-(β * act h U)) ∂(haarConfigG G (Site := X))

theorem integrable_cont {f : GaugeConfig G X → ℝ} (hf : Continuous f) :
    Integrable f (haarConfigG G (Site := X)) := Dob.integrable_of_continuous' hf

theorem Term.cont_boltz (hh : Term h) (β : ℝ) :
    Continuous fun U : GaugeConfig G X => Real.exp (-(β * act h U)) :=
  (continuous_const.mul hh.cont_act).neg.rexp

theorem Term.Zh_pos (hh : Term h) (β : ℝ) : 0 < Zh h X β :=
  integral_exp_pos (integrable_cont (hh.cont_boltz β))

/-- The normalized Gibbs measure. -/
def gibbs (h : G.carrier → ℝ) (X : Type*) [Lattice4D X] [Fintype X] (β : ℝ) : Measure (GaugeConfig G X) :=
  (ENNReal.ofReal (Zh h X β))⁻¹ •
    (haarConfigG G (Site := X)).withDensity fun U => ENNReal.ofReal (Real.exp (-(β * act h U)))

theorem Term.integral_gibbs (hh : Term h) (β : ℝ) (f : GaugeConfig G X → ℝ) :
    ∫ U, f U ∂(gibbs h X β) = (Zh h X β)⁻¹ * ∫ U, Real.exp (-(β * act h U)) * f U
      ∂(haarConfigG G (Site := X)) := by
  have hmeas : Measurable fun U : GaugeConfig G X => ENNReal.ofReal (Real.exp (-(β * act h U))) :=
    ENNReal.measurable_ofReal.comp (hh.cont_boltz (X := X) β).measurable
  simp only [gibbs, integral_smul_measure]
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hh.Zh_pos (X := X) β).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem Term.isProb (hh : Term h) (β : ℝ) : IsProbabilityMeasure (gibbs h X β) := by
  constructor
  have hZ : ENNReal.ofReal (Zh h X β) ≠ 0 := (ENNReal.ofReal_pos.2 (hh.Zh_pos β)).ne'
  rw [gibbs, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_cont (hh.cont_boltz β))
      (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le)]
  exact ENNReal.inv_mul_cancel hZ ENNReal.ofReal_ne_top

theorem Term.gibbs_invariant (hh : Term h) {β : ℝ} (ℓ : Link X) {g : GaugeConfig G X → ℝ}
    (hg : Continuous g) :
    ∫ U, Kop (haarG G) (kerH h β ℓ) ℓ g U ∂(gibbs h X β) = ∫ U, g U ∂(gibbs h X β) := by
  rw [hh.integral_gibbs, hh.integral_gibbs]
  congr 1
  have := condK_invariant (haarG G) (hh.cont_actH (X := X) β) ℓ hg
  simp only [mul_comm (Real.exp _)]
  exact this

/-! ### The derivative of `log Z` -/

theorem Term.act_bounds (hh : Term h) (U : GaugeConfig G X) :
    0 ≤ act h U ∧ act h U ≤ 2 * Fintype.card (Plaquette X) := by
  refine ⟨Finset.sum_nonneg fun p _ => hh.pt_nonneg U p, ?_⟩
  calc act h U ≤ ∑ _p : Plaquette X, (2 : ℝ) := Finset.sum_le_sum fun p _ => hh.pt_le_two U p
    _ = 2 * Fintype.card (Plaquette X) := by simp [mul_comm]


theorem Term.hasDerivAt_Zh (hh : Term h) (β : ℝ) :
    HasDerivAt (fun b => Zh h X b)
      (∫ U, -(act h U * Real.exp (-(β * act h U))) ∂(haarConfigG G (Site := X))) β := by
  set C : ℝ := 2 * Fintype.card (Plaquette X)
  have hC0 : 0 ≤ C := by positivity
  have hA : ∀ U : GaugeConfig G X, |act h U| ≤ C := fun U => by
    rw [abs_of_nonneg ((hh.act_bounds U).1)]; exact (hh.act_bounds U).2
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarConfigG G (Site := X))
    (F := fun b U => Real.exp (-(b * act h U)))
    (F' := fun b U => -(act h U * Real.exp (-(b * act h U))))
    (x₀ := β) (s := Metric.ball β 1) (bound := fun _ => C * Real.exp ((|β| + 1) * C))
    (Metric.ball_mem_nhds β one_pos)
    (Filter.Eventually.of_forall fun b =>
      (hh.cont_boltz b).aestronglyMeasurable)
    (integrable_cont (hh.cont_boltz β))
    ((hh.cont_act.mul (hh.cont_boltz β)).neg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun U b hb => by
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul (hA U) _ (Real.exp_pos _).le hC0
      apply Real.exp_le_exp.mpr
      have hb' : |b| ≤ |β| + 1 := by
        have := Metric.mem_ball.mp hb
        rw [Real.dist_eq] at this
        have := abs_sub_abs_le_abs_sub b β
        linarith
      calc -(b * act h U) ≤ |b * act h U| := neg_le_abs _
        _ = |b| * |act h U| := abs_mul _ _
        _ ≤ (|β| + 1) * C := mul_le_mul hb' (hA U) (abs_nonneg _) (by positivity))
    (integrable_const _)
    (Filter.Eventually.of_forall fun U b _ => by
      have := (hasDerivAt_mul_const (act h U) (x := b)).neg.exp
      exact this.congr_deriv (by simp only [Pi.neg_apply]; ring_nf))
  exact key.2

theorem Term.hasDerivAt_logZh (hh : Term h) (β : ℝ) :
    HasDerivAt (fun b => Real.log (Zh h X b)) (-∑ p : Plaquette X, ∫ U, pt h U p ∂(gibbs h X β)) β := by
  haveI := hh.isProb (X := X) β
  have e : ∑ p : Plaquette X, ∫ U, pt h U p ∂(gibbs h X β) = ∫ U, act h U ∂(gibbs h X β) := by
    unfold act
    exact (integral_finsetSum _ fun p _ => Dob.integrable_of_continuous' (hh.cont_pt p)).symm
  have := (hh.hasDerivAt_Zh (X := X) β).log (hh.Zh_pos β).ne'
  convert this using 1
  rw [e, hh.integral_gibbs, integral_neg, div_eq_inv_mul, mul_neg]
  congr 2
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)

/-- The part of the action that contains the link `ℓ`. -/
def locH (h : G.carrier → ℝ) (β : ℝ) (ℓ : Link X) (U : GaugeConfig G X) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette X => ℓ ∈ plaqSupp p), pt h U p

theorem kerH_eq_local (β : ℝ) (ℓ : Link X) (U : GaugeConfig G X) :
    kerH h β ℓ U = condK (haarG G) (locH h β ℓ) ℓ U := by
  unfold kerH
  apply condK_split (haarG G) ℓ
    (A := fun U => β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette X => ℓ ∉ plaqSupp p),
      pt h U p)
  · intro U
    simp only [actH, locH, ← mul_add]
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  · intro U s
    refine congrArg (β * ·) (Finset.sum_congr rfl fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact pt_update_of_not_mem p U ℓ s hp

end General

section Slab

variable {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem kerH_cover (hL : 1 < L) (hS : ∀ k, 1 < S k) (β : ℝ)
    (ℓ : Link (RTorus (2 * L) S)) (V : GaugeConfig G (RTorus (2 * L) S))
    (U : GaugeConfig G (RTorus L S))
    (hVU : ∀ p : Plaquette (RTorus (2 * L) S), ℓ ∈ plaqSupp p →
      ∀ ℓ' ∈ plaqSupp p, V ℓ' = U (homL cov ℓ')) :
    kerH h β ℓ V = kerH h β (homL cov ℓ) U := by
  rw [kerH_eq_local, kerH_eq_local]
  apply condK_congr
  intro r
  unfold locH
  congr 1
  have hne : ∀ (y : RTorus L S) μ, Lattice4D.shift y μ ≠ y := rt_shift_ne hL hS
  calc ∑ p ∈ Finset.univ.filter (fun p : Plaquette (RTorus (2 * L) S) => ℓ ∈ plaqSupp p),
        pt h (update V ℓ r) p
      = ∑ p ∈ Finset.univ.filter (fun p : Plaquette (RTorus (2 * L) S) => ℓ ∈ plaqSupp p),
        pt h (fun ℓ' => update U (homL cov ℓ) r (homL cov ℓ')) p := by
        apply Finset.sum_congr rfl; intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        apply pt_congr; intro ℓ' hℓ'
        by_cases he : ℓ' = ℓ
        · subst he; simp
        · have hc : homL cov ℓ' ≠ homL cov ℓ := fun h =>
            he (homL_inj_supp cov_shift hne hℓ' hp h)
          rw [update_of_ne he, update_of_ne hc]
          exact hVU p hp ℓ' hℓ'
    _ = ∑ p ∈ Finset.univ.filter (fun p : Plaquette (RTorus (2 * L) S) => ℓ ∈ plaqSupp p),
        pt h (update U (homL cov ℓ) r) (homP cov p) := by
        apply Finset.sum_congr rfl; intro p _
        exact pt_pullback cov_shift _ p
    _ = _ := sum_local cov_shift rt_shift_inj rt_shift_surj rt_shift_inj hne ℓ
        (fun q => pt h (update U (homL cov ℓ) r) q)



theorem Term.plaq_compare (hh : Term h) {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s) (hθ : 18 * β * s < 1)
    {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 1 < S k)
    (p₀ : Plaquette (RTorus (2 * L) S)) :
    |∫ U, pt h U p₀ ∂(gibbs h (RTorus (2 * L) S) β)
      - ∫ U, pt h U (homP cov p₀) ∂(gibbs h (RTorus L S) β)|
      ≤ 8 * (s⁻¹) ^ (R - 1) := by
  haveI := hh.isProb (X := RTorus (2 * L) S) β
  haveI := hh.isProb (X := RTorus L S) β
  have hL1 : 1 < L := by omega
  have hRL' : 2 * R < L := by omega
  have hR2 : 2 * R < 2 * L := by omega
  have hs0 : s ≠ 0 := by positivity
  have hsinv0 : 0 < s⁻¹ := inv_pos.mpr (by linarith)
  have hsinv1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hk0 : ∀ ℓ ∈ plaqSupp p₀, kk p₀.site.1 R ℓ = R ∨ kk p₀.site.1 R ℓ = R + 1 := by
    intro ℓ hℓ
    unfold kk
    rcases time_of_mem_supp hℓ with h | h <;> rw [h]
    · left; rw [sub_self, zero_add]; exact ZMod.val_cast_of_lt (by omega)
    · right
      rw [show p₀.site.1 + 1 - p₀.site.1 + (R : ZMod (2 * L)) = ((R + 1 : ℕ) : ZMod (2 * L)) by
        push_cast; ring]
      exact ZMod.val_cast_of_lt (by omega)
  let J : Finset (Link (RTorus (2 * L) S)) :=
    Finset.univ.filter fun ℓ => 1 ≤ kk p₀.site.1 R ℓ ∧ kk p₀.site.1 R ℓ ≤ 2 * R - 1
  let dist : Link (RTorus (2 * L) S) → ℕ :=
    fun ℓ => min (kk p₀.site.1 R ℓ) (2 * R - kk p₀.site.1 R ℓ)
  let w : Link (RTorus (2 * L) S) → ℝ :=
    fun ℓ => if kk p₀.site.1 R ℓ ≤ 2 * R then (s⁻¹) ^ dist ℓ else 1
  let δ : Link (RTorus (2 * L) S) → ℝ := fun ℓ => if ℓ ∈ plaqSupp p₀ then 2 else 0
  let ν := (gibbs h (RTorus L S) β).map (slabMap p₀.site.1 R)
  haveI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (continuous_slabMap _ _).measurable.aemeasurable
  have hℓ0 : (⟨p₀.site, p₀.dir1⟩ : Link (RTorus (2 * L) S)) ∈ plaqSupp p₀ := by
    simp [plaqSupp]
  have hJ : J.Nonempty := ⟨⟨p₀.site, p₀.dir1⟩, by
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hk0 _ hℓ0 with h | h <;> rw [h] <;> omega⟩
  have hK := hh.kerData (X := RTorus (2 * L) S) hβ J
  have hwpos : ∀ j, 0 < w j := by
    intro j; simp only [w]; split_ifs
    · exact pow_pos hsinv0 _
    · exact one_pos
  have hwb : ∀ j ∉ J, 1 ≤ w j := by
    intro j hj
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hj
    simp only [w, dist]
    split_ifs with h
    · have : min (kk p₀.site.1 R j) (2 * R - kk p₀.site.1 R j) = 0 := by omega
      rw [this, pow_zero]
    · exact le_rfl
  have hstep : ∀ i ∈ J, ∀ j, coef β i j ≠ 0 → w j ≤ s * w i := by
    intro i hi j hc
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hn := kk_neighbor hR2 hi.1 hi.2 (time_of_coef_ne hc)
    have hj2 : kk p₀.site.1 R j ≤ 2 * R := by omega
    have hi2 : kk p₀.site.1 R i ≤ 2 * R := by omega
    simp only [w, dist, if_pos hj2, if_pos hi2]
    obtain ⟨e, he⟩ : ∃ e, min (kk p₀.site.1 R i) (2 * R - kk p₀.site.1 R i) = e + 1 :=
      ⟨min (kk p₀.site.1 R i) (2 * R - kk p₀.site.1 R i) - 1, by omega⟩
    rw [he]
    calc (s⁻¹) ^ min (kk p₀.site.1 R j) (2 * R - kk p₀.site.1 R j) ≤ (s⁻¹) ^ e :=
          pow_le_pow_of_le_one hsinv0.le hsinv1 (by omega)
      _ = s * (s⁻¹) ^ (e + 1) := by
          rw [pow_succ, mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  have hθ' : ∀ i ∈ J, ∑ j, coef β i j * w j ≤ (18 * β * s) * w i := by
    intro i hi
    calc ∑ j, coef β i j * w j ≤ ∑ j, coef β i j * (s * w i) := by
          apply Finset.sum_le_sum; intro j _
          by_cases hc : coef β i j = 0
          · rw [hc, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hstep i hi j hc) (hK.cnonneg i j)
      _ = (∑ j, coef β i j) * (s * w i) := by rw [Finset.sum_mul]
      _ ≤ (18 * β) * (s * w i) :=
          mul_le_mul_of_nonneg_right (sum_coef_le hβ i)
            (mul_nonneg (by linarith) (hwpos i).le)
      _ = (18 * β * s) * w i := by ring
  have hμ : ∀ i ∈ J, ∀ g : GaugeConfig G (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ x, Kop (haarG G) (kerH h β i) i g x ∂(gibbs h (RTorus (2 * L) S) β)
        = ∫ x, g x ∂(gibbs h (RTorus (2 * L) S) β) :=
    fun i _ g hg => hh.gibbs_invariant i hg
  have hν : ∀ i ∈ J, ∀ g : GaugeConfig G (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ x, Kop (haarG G) (kerH h β i) i g x ∂ν = ∫ x, g x ∂ν := by
    intro i hi g hg
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi2 : kk p₀.site.1 R i ≤ 2 * R := by omega
    have hKc : Continuous (Kop (haarG G) (kerH h β i) i g) :=
      continuous_Kop' _ ((hh.kerData hβ {i}).cont i
        (Finset.mem_singleton_self i)) i hg
    rw [integral_map (continuous_slabMap _ _).measurable.aemeasurable hKc.aestronglyMeasurable,
      integral_map (continuous_slabMap _ _).measurable.aemeasurable hg.aestronglyMeasurable]
    have hpt : ∀ U, Kop (haarG G) (kerH h β i) i g (slabMap p₀.site.1 R U)
        = Kop (haarG G) (kerH h β (homL cov i)) (homL cov i)
            (fun U => g (slabMap p₀.site.1 R U)) U := by
      intro U
      have hk : kerH h β i (slabMap p₀.site.1 R U) = kerH h β (homL cov i) U := by
        apply kerH_cover hL1 hS
        intro p hp ℓ' hℓ'
        have ht := time_diff_of_mem_supp hp hℓ'
        have hn := kk_neighbor hR2 hi.1 hi.2 ht
        have : kk p₀.site.1 R ℓ' ≤ 2 * R := by omega
        simp only [slabMap, if_pos this]
      simp only [Kop, hk, slabMap_update hRL' U hi2]
    simp only [hpt]
    exact hh.gibbs_invariant (homL cov i) (hg.comp (continuous_slabMap _ _))
  have hg : Continuous fun U : GaugeConfig G (RTorus (2 * L) S) => pt h U p₀ :=
    hh.cont_pt p₀
  have hδ0 : ∀ j, 0 ≤ δ j := by intro j; simp only [δ]; split_ifs <;> norm_num
  have hosc : OscBound (fun U : GaugeConfig G (RTorus (2 * L) S) => pt h U p₀) δ := by
    intro x j t
    simp only [δ]
    split_ifs with hj
    · have := hh.pt_nonneg (update x j t) p₀; have := hh.pt_le_two (update x j t) p₀
      have := hh.pt_nonneg x p₀; have := hh.pt_le_two x p₀
      rw [abs_le]; constructor <;> linarith
    · rw [pt_update_of_not_mem p₀ x j t hj, sub_self, abs_zero]
  have key := compare_tv (haarG G) hJ hK hθ hθ' hwpos hwb _ ν hμ hν hg hδ0 hosc
  have hνg : ∫ x, pt h x p₀ ∂ν
      = ∫ U, pt h U (homP cov p₀) ∂(gibbs h (RTorus L S) β) := by
    rw [integral_map (continuous_slabMap _ _).measurable.aemeasurable hg.aestronglyMeasurable]
    congr 1; funext U
    rw [← pt_pullback cov_shift]
    apply pt_congr; intro ℓ hℓ
    have : kk p₀.site.1 R ℓ ≤ 2 * R := by rcases hk0 ℓ hℓ with h | h <;> omega
    simp only [slabMap, if_pos this]
  rw [hνg] at key
  refine key.trans ?_
  unfold Phi
  have hsub := Finset.sum_subset (Finset.subset_univ (plaqSupp p₀)) (f := fun j => w j * δ j)
    (fun j _ hj => by simp only [δ, if_neg hj, mul_zero])
  rw [← hsub]
  calc ∑ j ∈ plaqSupp p₀, w j * δ j ≤ ∑ j ∈ plaqSupp p₀, (s⁻¹) ^ (R - 1) * 2 := by
        apply Finset.sum_le_sum; intro j hj
        simp only [δ, if_pos hj]
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        have hk := hk0 j hj
        have h2 : kk p₀.site.1 R j ≤ 2 * R := by omega
        simp only [w, dist, if_pos h2]
        exact pow_le_pow_of_le_one hsinv0.le hsinv1 (by omega)
    _ = (plaqSupp p₀).card * ((s⁻¹) ^ (R - 1) * 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * ((s⁻¹) ^ (R - 1) * 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_plaqSupp_le p₀
    _ = 8 * (s⁻¹) ^ (R - 1) := by ring


/-- `2 log Z(L × S) − log Z(2L × S)`. -/
def Fh (h : G.carrier → ℝ) (L : ℕ) (S : Fin 3 → ℕ) [NeZero L] [∀ k, NeZero (S k)] (β : ℝ) : ℝ :=
  2 * Real.log (Zh h (RTorus L S) β) - Real.log (Zh h (RTorus (2 * L) S) β)

theorem Term.hasDerivAt_Fh (hh : Term h) (β : ℝ) :
    HasDerivAt (Fh h L S) (∑ p : Plaquette (RTorus (2 * L) S),
        (∫ U, pt h U p ∂(gibbs h (RTorus (2 * L) S) β)
          - ∫ U, pt h U (homP cov p) ∂(gibbs h (RTorus L S) β))) β := by
  have h1 := (hh.hasDerivAt_logZh (X := RTorus L S) β).const_mul 2
  have h2 := hh.hasDerivAt_logZh (X := RTorus (2 * L) S) β
  have h3 : HasDerivAt (Fh h L S) _ β := h1.sub h2
  refine h3.congr_deriv ?_
  rw [Finset.sum_sub_distrib, sum_cov_plaq (fun q => ∫ U, pt h U q ∂(gibbs h (RTorus L S) β)),
    nsmul_eq_mul]
  push_cast; ring

theorem Fh_zero : Fh h L S 0 = 0 := by simp [Fh, Zh]

/-- **The defect of a general weight at strong coupling.** -/
theorem Term.Fh_bound (hh : Term h) {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s) (hθ : 18 * β * s < 1)
    {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 1 < S k) :
    |Fh h L S β| ≤ (Fintype.card (Plaquette (RTorus (2 * L) S)) * (8 * (s⁻¹) ^ (R - 1))) * β := by
  have hbd : ∀ b ∈ Ico (0 : ℝ) β, ‖∑ p : Plaquette (RTorus (2 * L) S),
        (∫ U, pt h U p ∂(gibbs h (RTorus (2 * L) S) b)
          - ∫ U, pt h U (homP cov p) ∂(gibbs h (RTorus L S) b))‖
        ≤ (Fintype.card (Plaquette (RTorus (2 * L) S)) : ℝ) * (8 * (s⁻¹) ^ (R - 1)) := by
    intro b hb
    have hθb : 18 * b * s < 1 := by nlinarith [hb.2]
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ => hh.plaq_compare hb.1 hs hθb hR hRL hS p).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun b _ => (hh.hasDerivAt_Fh (L := L) (S := S) b).hasDerivWithinAt) hbd β ⟨hβ, le_rfl⟩
  rw [Fh_zero, sub_zero, sub_zero, Real.norm_eq_abs] at this
  exact this

end Slab

end YangMills.TrackES
