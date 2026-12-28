import YangMills.TrackBI.Tree
import YangMills.TrackH.Main
import YangMills.TrackE.SU2

/-!
# Track FA, part 1: twist eaters, and a lower bound for twisted partition functions

`G` is a gauge group with `-1 ∈ G` and two elements `I`, `J` with `I J = -J I` (SU(2): `iσ₁`, `iσ₂`).

* `eater I J m`: the link configuration equal to `I` on the time links leaving the layer `x₀ = -1`, to
  `J` on the links in direction `i` leaving the layer `x_i = -1` when `m i = 1`, and to `1` elsewhere.
* `eats_eater`: each of its plaquette holonomies is the central sign of the temporal twist `m`. So the
  twisted Wilson action vanishes at it: a centre twist costs no classical energy.
* `Ztw_lower`: `exp(-48 β V r²/d) m(r)^(3V + N₂N₃) ≤ Z_twist(m)`, the bound that Track BI proves for `Z`.
* `ratio_lower`: `log Z_twist(m) - log Z ≥ -C V + 4 N₂N₃ log m(1/√β)`.

Nothing here is uniform in the size of the box.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackE YangMills.TrackH YangMills.TrackBI

noncomputable section

namespace YangMills.TrackFA

variable {d : ℕ} {G : UGroup d}

/-! ## Any lattice: a configuration that eats the twist -/

section General

variable {X : Type} [Lattice4D X]

/-- `Ω` eats the twist `s`: every plaquette holonomy of `Ω` is the central element `(-1)^{s p}`. -/
def Eats (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (s : Plaquette X → ZMod 2)
    (Ω : GaugeConfig G X) : Prop :=
  ∀ p, plaquetteHolonomy Ω p = zc h (s p)

/-- The twisted plaquette term is a squared distance to the central element `(-1)^{s p}`. -/
theorem twTerm_eq_dist [NeZero d] (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier)
    (s : Plaquette X → ZMod 2) (U : GaugeConfig G X) (p : Plaquette X) :
    twTerm s U p = dG (plaquetteHolonomy U p) (zc h (s p)) ^ 2 / (2 * d) := by
  have h1 := one_sub_reTr (zc h (s p) * plaquetteHolonomy U p)
  have h2 : dG (zc h (s p) * plaquetteHolonomy U p) 1 =
      dG (plaquetteHolonomy U p) (zc h (s p)) := by
    rw [← dG_mul_left (zc h (s p))⁻¹, inv_mul_cancel_left, mul_one, zc_inv]
  rw [← h2, ← h1]
  unfold twTerm reTrG
  rw [re_trace_zc]

/-- The twisted action vanishes at a configuration that eats the twist. -/
theorem twTerm_eats [NeZero d] {h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier}
    {s : Plaquette X → ZMod 2} {Ω : GaugeConfig G X} (hΩ : Eats h s Ω) (p : Plaquette X) :
    twTerm s Ω p = 0 := by
  rw [twTerm_eq_dist h, hΩ p, dG_self, zero_pow two_ne_zero, zero_div]

/-- Near such a configuration the twisted plaquette terms are small. -/
theorem twTerm_near [NeZero d] {h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier}
    {s : Plaquette X → ZMod 2} {Ω : GaugeConfig G X} (hΩ : Eats h s Ω) {r : ℝ}
    {U : GaugeConfig G X} (hU : ∀ ℓ, dG (U ℓ) (Ω ℓ) ≤ r) (p : Plaquette X) :
    twTerm s U p ≤ (4 * r) ^ 2 / (2 * d) := by
  have h2 : dG (plaquetteHolonomy U p) (zc h (s p)) ≤ 4 * r := by
    rw [← hΩ p]
    have i1 := hU ⟨p.site, p.dir1⟩
    have i2 := hU ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩
    have i3 := hU ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩
    have i4 := hU ⟨p.site, p.dir2⟩
    rw [← dG_inv] at i3 i4
    unfold plaquetteHolonomy
    refine (dG_mul _ _ _ _).trans ?_
    refine (add_le_add ((dG_mul _ _ _ _).trans (add_le_add (dG_mul _ _ _ _) le_rfl)) le_rfl).trans ?_
    linarith
  rw [twTerm_eq_dist h]
  gcongr
  exact dG_nonneg _ _

variable [Fintype X]

theorem twBoltz_gauge (β : ℝ) (s : Plaquette X → ZMod 2) (g : GaugeTransformation G X)
    (U : GaugeConfig G X) : twBoltz β s (gaugeAction g U) = twBoltz β s U := by
  unfold twBoltz twTerm
  simp only [trace_gauge_invariant]

end General

/-! ## The torus -/

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **Tree gauge for a twisted weight.** The links of the forest can be set to `1`. -/
theorem twPartition_tree (β : ℝ) (s : Plaquette (QTorus N) → ZMod 2) :
    twPartition G β s = ∫ U, twBoltz β s (ow sT 1 U) ∂haarConfigG G (Site := QTorus N) := by
  have hc : Continuous fun U : GaugeConfig G (QTorus N) => twBoltz β s (ow sT 1 U) :=
    (continuous_twBoltz β s).comp ((continuous_ow sT).comp (Continuous.prodMk_right 1))
  refine (integral_ow (haarG G) sT (continuous_twBoltz β s)).trans ?_
  have key : ∀ V : {ℓ : Link (QTorus N) // sT ℓ = 0} → G.carrier,
      ∫ U, twBoltz β s (ow sT V U) ∂(Measure.pi fun _ : Link (QTorus N) => haarG G) =
        ∫ U, twBoltz β s (ow sT 1 U) ∂haarConfigG G (Site := QTorus N) := fun V => by
    set g := gT (ow sT V 1) with hg
    have e : ∀ U : GaugeConfig G (QTorus N),
        twBoltz β s (ow sT V U) = twBoltz β s (ow sT 1 (gaugeAction g U)) := fun U => by
      rw [← twBoltz_gauge β s g (ow sT V U)]
      congr 1
      funext ℓ
      by_cases h : sT ℓ = 0
      · rw [ow_plane sT _ _ h]
        have := gT_tree (ow sT V 1) (sT_zero.1 h)
        rw [ow_plane sT _ _ h] at this
        unfold gaugeAction
        rw [ow_plane sT _ _ h]
        exact this
      · rw [ow_off sT _ _ h]
        unfold gaugeAction
        rw [ow_off sT _ _ h]
    simp only [e]
    exact integral_gaugeAction g (fun U => twBoltz β s (ow sT 1 U)) hc.aestronglyMeasurable
  simp only [key]
  simp

/-- The group element carried by the links in direction `μ` that leave the layer `x_μ = -1`. -/
def ev (I J : G.carrier) (m : K3) (μ : Fin 4) : G.carrier :=
  Fin.cases I (fun i => if m i = 1 then J else 1) μ

/-- **The twist eater.** -/
def eater (I J : G.carrier) (m : K3) : GaugeConfig G (QTorus N) := fun ℓ =>
  if ℓ.site ℓ.dir = -1 then ev I J m ℓ.dir else 1

/-- The stacks of `Track H`, at the corner `(-1, -1, -1, -1)`. -/
def corner : Fin 3 → QTorus N := fun _ _ => -1

omit [∀ μ, NeZero (N μ)] in
theorem eater_tree (I J : G.carrier) (m : K3) {ℓ : Link (QTorus N)} (h : Tr ℓ) :
    eater I J m ℓ = 1 := by
  obtain ⟨x, μ⟩ := ℓ
  rcases h with ⟨hd, h0⟩ | ⟨hd, -, h1⟩
  · dsimp only at hd h0
    subst hd
    exact if_neg h0
  · dsimp only at hd h1
    subst hd
    exact if_neg h1

/-- The holonomy of the eater is a commutator. -/
theorem hol_eater (I J : G.carrier) (m : K3) (p : Plaquette (QTorus N)) :
    plaquetteHolonomy (eater (N := N) I J m) p =
      (if p.site p.dir1 = -1 then ev I J m p.dir1 else 1) *
        (if p.site p.dir2 = -1 then ev I J m p.dir2 else 1) *
          (if p.site p.dir1 = -1 then ev I J m p.dir1 else 1)⁻¹ *
            (if p.site p.dir2 = -1 then ev I J m p.dir2 else 1)⁻¹ := by
  obtain ⟨x, μ, ν, hlt⟩ := p
  have h1 : (Lattice4D.shift x μ) ν = x ν := shift_other x hlt.ne'
  have h2 : (Lattice4D.shift x ν) μ = x μ := shift_other x hlt.ne
  unfold plaquetteHolonomy eater
  simp only [h1, h2]

omit [∀ μ, NeZero (N μ)] in
theorem stack_corner (m : K3) (x : QTorus N) (μ : Fin 4) (i : Fin 3) (hlt : μ < i.succ) :
    stack m (corner (N := N)) ⟨x, μ, i.succ, hlt⟩ =
      if μ = 0 ∧ x 0 = -1 ∧ x i.succ = -1 then m i else 0 := by
  unfold stack
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp only [Pi.smul_apply, stack1, corner, smul_eq_mul, true_and]
    split_ifs <;> simp
  · intro j _ hj
    have : i.succ ≠ j.succ := fun e => hj (Fin.succ_injective _ e).symm
    simp [stack1, this]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **The eater eats the temporal twist `m`.** -/
theorem eats_eater (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {I J : G.carrier}
    (hIJ : I * J = zc h 1 * (J * I)) (m : K3) :
    Eats h (stack m (corner (N := N))) (eater I J m) := by
  rintro ⟨x, μ, ν, hlt⟩
  obtain ⟨i, rfl⟩ : ∃ i : Fin 3, ν = i.succ :=
    ⟨ν.pred ((Fin.zero_le μ).trans_lt hlt).ne', (Fin.succ_pred _ _).symm⟩
  rw [hol_eater, stack_corner]
  dsimp only
  have hc : I * J * I⁻¹ * J⁻¹ = zc h 1 := by rw [hIJ]; group
  rcases zmod2_cases (m i) with hm | hm
  · -- the twist is absent in this plane
    have e : ev I J m i.succ = 1 := by simp [ev, hm]
    rw [e]
    by_cases hμ : μ = 0
    · subst hμ
      simp [hm]
    · simp [hμ]
  · by_cases hμ : μ = 0
    · subst hμ
      have e0 : ev I J m 0 = I := rfl
      have e1 : ev I J m i.succ = J := by simp [ev, hm]
      rw [e0, e1, hm]
      by_cases a : x 0 = -1 <;> by_cases b : x i.succ = -1 <;> simp [a, b, hc]
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, μ = j.succ := ⟨μ.pred hμ, (Fin.succ_pred _ _).symm⟩
      have e1 : ev I J m i.succ = J := by simp [ev, hm]
      have e0 : ev I J m j.succ = 1 ∨ ev I J m j.succ = J := by
        simp only [ev, Fin.cases_succ]; split_ifs <;> simp
      rcases e0 with e0 | e0 <;> rw [e0, e1] <;>
        by_cases a : x j.succ = -1 <;> by_cases b : x i.succ = -1 <;> simp [a, b, hμ]

/-- **Lower bound for a twisted partition function**, of the same form as for `Z`. -/
theorem Ztw_lower [NeZero d] (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {I J : G.carrier}
    (hIJ : I * J = zc h 1 * (J * I)) (m : K3) {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 ≤ β) :
    Real.exp (-(β * (6 * Fintype.card (QTorus N) * ((4 * r) ^ 2 / (2 * d))))) *
      TrackE.m G r ^ (3 * Fintype.card (QTorus N) + N 2 * N 3) ≤ Ztw G β N m := by
  classical
  rw [Ztw_eq h β N m corner]
  set s := stack m (corner (N := N)) with hs
  set Ω : GaugeConfig G (QTorus N) := eater I J m with hΩ
  have hE : Eats h s Ω := eats_eater h hIJ m
  let B : Set (GaugeConfig G (QTorus N)) :=
    Set.univ.pi fun ℓ => if Tr ℓ then Set.univ else {u | dG u (Ω ℓ) ≤ r}
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun ℓ => by
    split_ifs
    · exact MeasurableSet.univ
    · exact (isClosed_near (Ω ℓ) r).measurableSet
  have hB : (haarConfigG G (Site := QTorus N)).real B =
      TrackE.m G r ^ (3 * Fintype.card (QTorus N) + N 2 * N 3) := by
    have e : ∀ ℓ : Link (QTorus N), haarG G (if Tr ℓ then Set.univ else {u | dG u (Ω ℓ) ≤ r}) =
        if Tr ℓ then 1 else ENNReal.ofReal (TrackE.m G r) := fun ℓ => by
      split_ifs
      · simp
      · rw [← haar_ball (Ω ℓ), Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [Measure.real, haarConfigG, Measure.pi_pi]
    simp only [e]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, card_offTree,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (m_nonneg _)]
  have hc : Continuous fun U : GaugeConfig G (QTorus N) => twBoltz β s (ow sT 1 U) :=
    (continuous_twBoltz β s).comp ((continuous_ow sT).comp (Continuous.prodMk_right 1))
  rw [twPartition_tree, ← hB, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine (setIntegral_mono_on (integrable_const _).integrableOn (intC hc).integrableOn hBm
    fun U hU => ?_).trans (setIntegral_le_integral (intC hc)
      (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le))
  refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ))
  have hnear : ∀ ℓ, dG (ow sT 1 U ℓ) (Ω ℓ) ≤ r := fun ℓ => by
    by_cases h0 : sT ℓ = 0
    · rw [ow_plane sT _ _ h0, hΩ, eater_tree I J m (sT_zero.1 h0)]
      show dG 1 1 ≤ r
      rw [dG_self]; exact hr
    · rw [ow_off sT _ _ h0]
      have := hU ℓ trivial
      dsimp only at this
      rw [if_neg fun h' => h0 (sT_zero.2 h')] at this
      exact this
  refine (Finset.sum_le_sum fun p _ => twTerm_near hE hnear p).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, card_plaquette, nsmul_eq_mul]
  push_cast; ring

/-- **The twisted free energy at weak coupling**, every gauge group with a twist eater:
`log Z_twist(m) - log Z ≥ -C V + 4 N₂N₃ log m(1/√β)`, with `C` depending on the group only. -/
theorem ratio_lower [NeZero d] (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {I J : G.carrier}
    (hIJ : I * J = zc h 1 * (J * I)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 < β →
      0 < TrackE.m G (1 / √β) → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (∀ μ, 2 ≤ N μ) → ∀ m : K3,
        -(C * Fintype.card (QTorus N)) + 4 * (N 2 * N 3 : ℕ) * Real.log (TrackE.m G (1 / √β)) ≤
          Real.log (Ztw G β N m) - Real.log (ZqG G β N) := by
  obtain ⟨C₁, hC₁, hJ⟩ := singleLink_le (G := G)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨48 / d + 3 * |Real.log C₁|, by positivity, fun β hβ hm N _ hN m => ?_⟩
  set ℓ := Real.log (TrackE.m G (1 / √β)) with hℓ
  set X : ℝ := (Fintype.card (QTorus N) : ℝ) with hX
  set W : ℝ := ((N 2 * N 3 : ℕ) : ℝ) with hW
  have hrβ : β * (1 / √β) ^ 2 = 1 := by rw [div_pow, one_pow, Real.sq_sqrt hβ.le]; field_simp
  -- lower bound for the twisted function
  have hlow : -(48 / d * X) + (3 * X + W) * ℓ ≤ Real.log (Ztw G β N m) := by
    have h1 := Ztw_lower (N := N) h hIJ m (r := 1 / √β) (β := β) (by positivity) hβ.le
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at h3
    push_cast at h3
    refine (le_of_eq ?_).trans h3
    have e : β * (6 * X * ((4 * (1 / √β)) ^ 2 / (2 * d))) = 48 / d * X := by
      have : (4 * (1 / √β)) ^ 2 = 16 * (1 / √β) ^ 2 := by ring
      rw [this, show β * (6 * X * (16 * (1 / √β) ^ 2 / (2 * d))) =
        48 / d * X * (β * (1 / √β) ^ 2) by ring, hrβ, mul_one]
    rw [← hX, e, ← hℓ, hW]
    push_cast; ring
  -- upper bound for the untwisted one
  have hup : Real.log (ZqG G β N) ≤ (3 * X - 3 * W) * Real.log (singleLink G β) := by
    rw [Zq_eq]
    exact partition_upper (G := G) hN hβ.le
  have hWX : W ≤ X := by
    rw [hW, hX, card_site]
    have h0 : 1 ≤ N 0 * N 1 := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _))
    exact_mod_cast Nat.le_mul_of_pos_left _ h0
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hJl := Real.log_le_log singleLink_pos (hJ β hβ)
  rw [Real.log_mul hC₁.ne' hm.ne'] at hJl
  have h4 := hup.trans (mul_le_mul_of_nonneg_left hJl (by linarith : (0 : ℝ) ≤ 3 * X - 3 * W))
  have h5 : (3 * X - 3 * W) * Real.log C₁ ≤ 3 * X * |Real.log C₁| := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have e6 : (48 / d + 3 * |Real.log C₁|) * X = 48 / d * X + 3 * X * |Real.log C₁| := by ring
  rw [e6]
  nlinarith

end YangMills.TrackFA

#print axioms YangMills.TrackFA.eats_eater
#print axioms YangMills.TrackFA.Ztw_lower
#print axioms YangMills.TrackFA.ratio_lower
