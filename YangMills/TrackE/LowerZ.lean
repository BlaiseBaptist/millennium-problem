import YangMills.TrackE.Balls
import YangMills.TrackE.FlatCount

/-!
# Track E: a lower bound for the partition function from flat toral configurations

Let `T : ℝ → G` be a one-parameter subgroup. The constant configurations `U_{x,μ} = h_μ` with
`h_μ = T (j_μ / (M N_μ))`, `j ∈ {0..M-1}⁴`, are flat. Counting them together with their gauge
orbits (gauge functions equal to `1` at the origin) gives, with `X` sites and `H = Σ N_μ`,

  `M⁴ exp(-β 6X (4r)²/(2d)) m(r)^(4X) ≤ Z_β · m(H r)^(X-1)`   (`partition_lower`),

provided the points `T (i/M)` are more than `2 N_μ r` apart.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackE

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped ENNReal

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The toral element attached to the label `i` in direction `μ`. -/
def tor (T : ℝ → G.carrier) (N : Fin 4 → ℕ) (M : ℕ) (j : Fin 4 → Fin M) (μ : Fin 4) : G.carrier :=
  T ((j μ : ℕ) / (M * N μ))

theorem isClosed_near (v : G.carrier) (r : ℝ) : IsClosed {u : G.carrier | dG u v ≤ r} := by
  have h : Continuous fun u : G.carrier => dG u v :=
    continuous_fr.comp (continuous_subtype_val.sub continuous_const)
  exact isClosed_le h continuous_const

/-- Configurations within `r` of the constant configuration `h`. -/
def box (N : Fin 4 → ℕ) (h : Fin 4 → G.carrier) (r : ℝ) : Set (GaugeConfig G (QTorus N)) :=
  {U | ∀ ℓ, dG (U ℓ) (h ℓ.dir) ≤ r}

omit [∀ μ, NeZero (N μ)] in
theorem step_right {h : Fin 4 → G.carrier} {r : ℝ} {g : GaugeTransformation G (QTorus N)}
    {U : GaugeConfig G (QTorus N)} (hU : gaugeAction g U ∈ box N h r) (x : QTorus N) (μ : Fin 4) :
    dG (h μ * g (qshift x μ)) (g x * U ⟨x, μ⟩) ≤ r := by
  have h1 := hU ⟨x, μ⟩
  have h2 : dG (g x * U ⟨x, μ⟩ * (g (qshift x μ))⁻¹) (h μ) ≤ r := h1
  rw [← dG_mul_right (g (qshift x μ)), inv_mul_cancel_right, dG_comm] at h2
  exact h2

omit [∀ μ, NeZero (N μ)] in
theorem step_left {h : Fin 4 → G.carrier} {r : ℝ} {g : GaugeTransformation G (QTorus N)}
    {U : GaugeConfig G (QTorus N)} (hU : gaugeAction g U ∈ box N h r) (x : QTorus N) (μ : Fin 4) :
    dG (g (qshift x μ)) ((h μ)⁻¹ * (g x * U ⟨x, μ⟩)) ≤ r := by
  have := step_right hU x μ
  rwa [← dG_mul_left (h μ)⁻¹, inv_mul_cancel_left] at this

/-- A gauge function equal to `1` at the origin that brings `U` near `h` is determined up to
`height x * r` at every site. -/
theorem site_bound (h : Fin 4 → G.carrier) {r : ℝ} (hr : 0 ≤ r) (U : GaugeConfig G (QTorus N)) :
    ∀ (n : ℕ) (x : QTorus N), height x = n → ∃ Q : G.carrier,
      ∀ g : GaugeTransformation G (QTorus N), g 0 = 1 → gaugeAction g U ∈ box N h r →
        dG (g x) Q ≤ n * r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro x hx
    by_cases h0 : x = 0
    · refine ⟨1, fun g hg _ => ?_⟩
      rw [h0, hg, dG_self]; positivity
    · obtain ⟨μ, hμ⟩ : ∃ μ, x μ ≠ 0 := by
        by_contra hc; push Not at hc; exact h0 (funext hc)
      have hlt := height_back_lt hμ
      obtain ⟨Q, hQ⟩ := IH _ (hx ▸ hlt) (back x μ) rfl
      refine ⟨(h μ)⁻¹ * (Q * U ⟨back x μ, μ⟩), fun g hg hU => ?_⟩
      have h1 := step_left hU (back x μ) μ
      rw [qshift_back] at h1
      have h2 := hQ g hg hU
      have h3 : dG ((h μ)⁻¹ * (g (back x μ) * U ⟨back x μ, μ⟩))
          ((h μ)⁻¹ * (Q * U ⟨back x μ, μ⟩)) ≤ height (back x μ) * r := by
        rw [dG_mul_left, dG_mul_right]; exact h2
      have h4 : ((height (back x μ) : ℝ) + 1) * r ≤ n * r := by
        refine mul_le_mul_of_nonneg_right ?_ hr
        exact_mod_cast (hx ▸ hlt : height (back x μ) < n)
      linarith [dG_triangle (g x) _ _ |>.trans (add_le_add h1 h3)]

omit [∀ μ, NeZero (N μ)] in
/-- The holonomy label is determined by `U` up to `N_μ r`. -/
theorem loop_bound {T : ℝ → G.carrier} (hT : ∀ a b, T (a + b) = T a * T b) (M : ℕ)
    (r : ℝ) (U : GaugeConfig G (QTorus N)) (μ : Fin 4) (hN : N μ ≠ 0) :
    ∃ W : G.carrier, ∀ (j : Fin 4 → Fin M) (g : GaugeTransformation G (QTorus N)), g 0 = 1 →
      gaugeAction g U ∈ box N (tor T N M j) r → dG (T ((j μ : ℕ) / M)) W ≤ N μ * r := by
  let pt : ℕ → QTorus N := fun n ν => if ν = μ then (n : ZMod (N ν)) else 0
  have hpt : ∀ n, qshift (pt n) μ = pt (n + 1) := fun n => by
    funext ν; simp only [qshift, pt]; split_ifs <;> simp
  have hT0 : T 0 = 1 := by
    have := hT 0 0; rw [add_zero] at this; exact (mul_eq_left.1 this.symm)
  have key : ∀ n : ℕ, ∃ P : G.carrier, ∀ (j : Fin 4 → Fin M)
      (g : GaugeTransformation G (QTorus N)), g 0 = 1 → gaugeAction g U ∈ box N (tor T N M j) r →
      dG (T (n * ((j μ : ℕ) / (M * N μ))) * g (pt n)) P ≤ n * r := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, fun j g hg _ => ?_⟩
      have : pt 0 = 0 := by funext ν; simp [pt]
      rw [this, hg, Nat.cast_zero, zero_mul, hT0, one_mul, dG_self, zero_mul]
    | succ n ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨P * U ⟨pt n, μ⟩, fun j g hg hU => ?_⟩
      have h1 := step_right hU (pt n) μ
      rw [hpt] at h1
      have h2 := hP j g hg hU
      have e : T ((n + 1 : ℕ) * ((j μ : ℕ) / (M * N μ))) =
          T (n * ((j μ : ℕ) / (M * N μ))) * tor T N M j μ := by
        rw [tor, ← hT]; congr 1; push_cast; ring
      have h3 : dG (T ((n + 1 : ℕ) * ((j μ : ℕ) / (M * N μ))) * g (pt (n + 1)))
          (T (n * ((j μ : ℕ) / (M * N μ))) * g (pt n) * U ⟨pt n, μ⟩) ≤ r := by
        rw [e, mul_assoc, mul_assoc, dG_mul_left]; exact h1
      have h4 : dG (T (n * ((j μ : ℕ) / (M * N μ))) * g (pt n) * U ⟨pt n, μ⟩)
          (P * U ⟨pt n, μ⟩) ≤ n * r := by rw [dG_mul_right]; exact h2
      have := dG_triangle _ _ _ |>.trans (add_le_add h3 h4)
      push_cast at this ⊢
      linarith
  obtain ⟨P, hP⟩ := key (N μ)
  refine ⟨P, fun j g hg hU => ?_⟩
  have h1 := hP j g hg hU
  have h0 : pt (N μ) = 0 := by
    funext ν; simp only [pt]; split_ifs with h
    · subst h; simp
    · rfl
  have hN' : (N μ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have e : (N μ : ℝ) * ((j μ : ℕ) / (M * N μ)) = (j μ : ℕ) / M := by field_simp
  rwa [h0, hg, mul_one, e] at h1

theorem height_le (x : QTorus N) : height x ≤ ∑ μ, N μ :=
  Finset.sum_le_sum fun μ _ => (ZMod.val_lt (x μ)).le

/-- Set the gauge function to `1` at the origin. -/
def pin (g : GaugeTransformation G (QTorus N)) : GaugeTransformation G (QTorus N) :=
  open scoped Classical in Function.update g 0 1

/-- For each `U`, the pinned gauge functions bringing `U` near some toral configuration have
measure at most `m(H r)^(X-1)`, counted with multiplicity in the labels. -/
theorem gauge_volume_le {T : ℝ → G.carrier} (hT : ∀ a b, T (a + b) = T a * T b) {M : ℕ} {r : ℝ}
    (hr : 0 ≤ r)
    (hsep : ∀ (μ : Fin 4) (i j : Fin M), i ≠ j →
      2 * (N μ * r) < dG (T ((i : ℕ) / M)) (T ((j : ℕ) / M)))
    (U : GaugeConfig G (QTorus N)) :
    ∫⁻ g : GaugeTransformation G (QTorus N), ∑ j : Fin 4 → Fin M,
        (box N (tor T N M j) r).indicator (1 : GaugeConfig G (QTorus N) → ℝ≥0∞) (gaugeAction (pin g) U)
        ∂(Measure.pi fun _ => haarG G) ≤
      ENNReal.ofReal (m G ((∑ μ, N μ : ℕ) * r)) ^ (Fintype.card (QTorus N) - 1) := by
  classical
  have hpin : ∀ g : GaugeTransformation G (QTorus N), pin g 0 = 1 := fun g => by simp [pin]
  choose W hW using fun μ => loop_bound hT M r U μ (NeZero.ne (N μ))
  have huniq : ∀ j j' : Fin 4 → Fin M, (∃ g, gaugeAction (pin g) U ∈ box N (tor T N M j) r) →
      (∃ g, gaugeAction (pin g) U ∈ box N (tor T N M j') r) → j = j' := by
    rintro j j' ⟨g, hg⟩ ⟨g', hg'⟩
    funext μ
    by_contra hne
    have h1 := hW μ j _ (hpin g) hg
    have h2 := hW μ j' _ (hpin g') hg'
    rw [dG_comm] at h2
    have := dG_triangle _ _ _ |>.trans (add_le_add h1 h2)
    linarith [hsep μ _ _ hne]
  by_cases hex : ∃ j, ∃ g, gaugeAction (pin g) U ∈ box N (tor T N M j) r
  swap
  · have : ∀ g : GaugeTransformation G (QTorus N), ∑ j : Fin 4 → Fin M,
        (box N (tor T N M j) r).indicator (1 : GaugeConfig G (QTorus N) → ℝ≥0∞) (gaugeAction (pin g) U) = 0 := fun g =>
      Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (fun h => hex ⟨j, g, h⟩) _
    simp only [this, lintegral_zero, zero_le]
  obtain ⟨j0, hj0⟩ := hex
  choose Q hQ using fun x => site_bound (tor T N M j0) hr U (height x) x rfl
  set R : ℝ := (∑ μ, N μ : ℕ) * r with hR
  let B : QTorus N → Set G.carrier := fun x => if x = 0 then Set.univ else {u | dG u (Q x) ≤ R}
  have hBm : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi fun x => by
    simp only [B]; split_ifs
    · exact MeasurableSet.univ
    · exact (isClosed_near (Q x) R).measurableSet
  have hle : ∀ g : GaugeTransformation G (QTorus N), ∑ j : Fin 4 → Fin M,
      (box N (tor T N M j) r).indicator (1 : GaugeConfig G (QTorus N) → ℝ≥0∞) (gaugeAction (pin g) U) ≤
        (Set.univ.pi B).indicator 1 g := by
    intro g
    rw [Finset.sum_eq_single j0 (fun j _ hj => Set.indicator_of_notMem
      (fun h => hj (huniq j j0 ⟨g, h⟩ hj0)) _) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hg : gaugeAction (pin g) U ∈ box N (tor T N M j0) r
    · have : g ∈ Set.univ.pi B := fun x _ => by
        simp only [B]; split_ifs with h0
        · trivial
        · have h1 := hQ x (pin g) (hpin g) hg
          have h2 : pin g x = g x := by simp [pin, h0]
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast height_le x) hr)
      rw [Set.indicator_of_mem hg, Set.indicator_of_mem this]; rfl
    · rw [Set.indicator_of_notMem hg]; exact zero_le
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_indicator_one hBm, Measure.pi_pi]
  have hB : ∀ x, haarG G (B x) = if x = 0 then 1 else ENNReal.ofReal (m G R) := fun x => by
    simp only [B]; split_ifs
    · exact measure_univ
    · rw [← haar_ball (Q x), Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp only [hB]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

omit [∀ μ, NeZero (N μ)] in
theorem plaq_near [NeZero d] {h : Fin 4 → G.carrier} (hc : ∀ μ ν, h μ * h ν = h ν * h μ) {r : ℝ}
    {U : GaugeConfig G (QTorus N)} (hU : U ∈ box N h r) (p : Plaquette (QTorus N)) :
    plaqTerm U p ≤ (4 * r) ^ 2 / (2 * d) := by
  have h1 : plaqTerm U p = dG (plaquetteHolonomy U p) 1 ^ 2 / (2 * d) := one_sub_reTr _
  have h2 : dG (plaquetteHolonomy U p) 1 ≤ 4 * r := by
    have e : (1 : G.carrier) = h p.dir1 * h p.dir2 * (h p.dir1)⁻¹ * (h p.dir2)⁻¹ := by
      rw [hc]; group
    rw [e]
    have i1 := hU ⟨p.site, p.dir1⟩
    have i2 := hU ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩
    have i3 := hU ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩
    have i4 := hU ⟨p.site, p.dir2⟩
    rw [← dG_inv] at i3 i4
    unfold plaquetteHolonomy
    refine (dG_mul _ _ _ _).trans ?_
    refine (add_le_add ((dG_mul _ _ _ _).trans (add_le_add (dG_mul _ _ _ _) le_rfl)) le_rfl).trans ?_
    simp only at i1 i2 i3 i4 ⊢
    linarith
  rw [h1]
  gcongr
  exact dG_nonneg _ _

theorem haar_box (h : Fin 4 → G.carrier) (r : ℝ) :
    haarConfigG G (Site := QTorus N) (box N h r) =
      ENNReal.ofReal (m G r) ^ (4 * Fintype.card (QTorus N)) := by
  have : box N h r = Set.univ.pi fun ℓ : Link (QTorus N) => {u | dG u (h ℓ.dir) ≤ r} := by
    ext U; simp [box, Set.mem_pi]
  rw [this, haarConfigG, Measure.pi_pi]
  have hb : ∀ v : G.carrier, haarG G {u | dG u v ≤ r} = ENNReal.ofReal (m G r) := fun v => by
    rw [← haar_ball v, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp only [hb, Finset.prod_const, Finset.card_univ, card_link]

omit [∀ μ, NeZero (N μ)] in
theorem isClosed_box (h : Fin 4 → G.carrier) (r : ℝ) : IsClosed (box N h r) := by
  have : box N h r = ⋂ ℓ, {U : GaugeConfig G (QTorus N) | dG (U ℓ) (h ℓ.dir) ≤ r} := by
    ext U; simp [box]
  rw [this]
  refine isClosed_iInter fun ℓ => ?_
  have hc : Continuous fun U : GaugeConfig G (QTorus N) => U ℓ := continuous_apply ℓ
  exact (isClosed_near (h ℓ.dir) r).preimage hc

omit [∀ μ, NeZero (N μ)] in
theorem continuous_pin_action : Continuous fun p : GaugeTransformation G (QTorus N) ×
    GaugeConfig G (QTorus N) => gaugeAction (pin p.1) p.2 := by
  classical
  have h1 : ∀ x, Continuous fun p : GaugeTransformation G (QTorus N) ×
      GaugeConfig G (QTorus N) => pin p.1 x := fun x => by
    by_cases h : x = 0
    · have : (fun p : GaugeTransformation G (QTorus N) × GaugeConfig G (QTorus N) => pin p.1 x) =
          fun _ => 1 := by funext p; simp [pin, h]
      rw [this]; exact continuous_const
    · have : (fun p : GaugeTransformation G (QTorus N) × GaugeConfig G (QTorus N) => pin p.1 x) =
          fun p => p.1 x := by funext p; simp [pin, h]
      rw [this]; exact (continuous_apply x).comp continuous_fst
  exact continuous_pi fun ℓ => ((h1 _).mul ((continuous_apply ℓ).comp continuous_snd)).mul
    (h1 _).inv

/-- **Lower bound for `Z` from flat toral configurations.** -/
theorem partition_lower [NeZero d] {T : ℝ → G.carrier} (hT : ∀ a b, T (a + b) = T a * T b)
    {M : ℕ} {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 ≤ β)
    (hsep : ∀ (μ : Fin 4) (i j : Fin M), i ≠ j →
      2 * (N μ * r) < dG (T ((i : ℕ) / M)) (T ((j : ℕ) / M))) :
    (M : ℝ) ^ 4 * Real.exp (-(β * (6 * Fintype.card (QTorus N) * ((4 * r) ^ 2 / (2 * d))))) *
        m G r ^ (4 * Fintype.card (QTorus N)) ≤
      partitionG G (Site := QTorus N) β *
        m G ((∑ μ, N μ : ℕ) * r) ^ (Fintype.card (QTorus N) - 1) := by
  set X := Fintype.card (QTorus N) with hX
  set E := Real.exp (-(β * (6 * X * ((4 * r) ^ 2 / (2 * d))))) with hE
  have hcomm : ∀ (j : Fin 4 → Fin M) (μ ν : Fin 4),
      tor T N M j μ * tor T N M j ν = tor T N M j ν * tor T N M j μ := fun j μ ν => by
    simp only [tor, ← hT, add_comm]
  let b : GaugeConfig G (QTorus N) → ℝ≥0∞ := fun U => ENNReal.ofReal (boltz β U)
  have hbm : Measurable b := ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
  let χ : GaugeConfig G (QTorus N) → ℝ≥0∞ := fun U => ∑ j : Fin 4 → Fin M,
    (box N (tor T N M j) r).indicator (1 : GaugeConfig G (QTorus N) → ℝ≥0∞) U
  have hχm : Measurable χ := Finset.measurable_sum _ fun j _ =>
    measurable_one.indicator (isClosed_box _ r).measurableSet
  -- each gauge function contributes the same amount
  have hlow : ∀ g : GaugeTransformation G (QTorus N),
      (M : ℝ≥0∞) ^ 4 * (ENNReal.ofReal E * ENNReal.ofReal (m G r) ^ (4 * X)) ≤
        ∫⁻ U, b U * χ (gaugeAction (pin g) U) ∂(haarConfigG G (Site := QTorus N)) := by
    intro g
    have e1 : ∫⁻ U, b U * χ (gaugeAction (pin g) U) ∂(haarConfigG G (Site := QTorus N)) =
        ∫⁻ U, b U * χ U ∂(haarConfigG G (Site := QTorus N)) := by
      have h := lintegral_map (μ := haarConfigG G (Site := QTorus N)) (hbm.mul hχm)
        (measurable_gaugeAction (pin g))
      rw [haarConfig_gauge_invariant] at h
      refine Eq.trans ?_ h.symm
      refine lintegral_congr fun U => ?_
      simp only [b, Pi.mul_apply, boltz_gauge]
    rw [e1]
    have e2 : ∀ U, b U * χ U = ∑ j : Fin 4 → Fin M, (box N (tor T N M j) r).indicator b U :=
      fun U => by
        simp only [χ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : U ∈ box N (tor T N M j) r <;> simp [h]
    simp only [e2]
    rw [lintegral_finsetSum _ fun j _ => hbm.indicator (isClosed_box _ r).measurableSet]
    have e3 : ∀ j : Fin 4 → Fin M, ENNReal.ofReal E * ENNReal.ofReal (m G r) ^ (4 * X) ≤
        ∫⁻ U, (box N (tor T N M j) r).indicator b U ∂(haarConfigG G (Site := QTorus N)) := by
      intro j
      rw [lintegral_indicator (isClosed_box _ r).measurableSet, ← haar_box (tor T N M j) r,
        ← setLIntegral_const]
      refine setLIntegral_mono hbm fun U hU => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ)
      refine (Finset.sum_le_sum fun p _ => plaq_near (hcomm j) hU p).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, card_plaquette, nsmul_eq_mul]
      push_cast; ring
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => e3 j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  have hjoint : Measurable (Function.uncurry fun (g : GaugeTransformation G (QTorus N))
      (U : GaugeConfig G (QTorus N)) => b U * χ (gaugeAction (pin g) U)) :=
    (hbm.comp measurable_snd).mul (hχm.comp continuous_pin_action.measurable)
  have hmain : (M : ℝ≥0∞) ^ 4 * (ENNReal.ofReal E * ENNReal.ofReal (m G r) ^ (4 * X)) ≤
      ENNReal.ofReal (partitionG G (Site := QTorus N) β) *
        ENNReal.ofReal (m G ((∑ μ, N μ : ℕ) * r)) ^ (X - 1) := by
    calc _ = ∫⁻ _g : GaugeTransformation G (QTorus N),
          (M : ℝ≥0∞) ^ 4 * (ENNReal.ofReal E * ENNReal.ofReal (m G r) ^ (4 * X))
            ∂(Measure.pi fun _ => haarG G) := by simp
      _ ≤ ∫⁻ g : GaugeTransformation G (QTorus N), ∫⁻ U, b U * χ (gaugeAction (pin g) U)
            ∂(haarConfigG G (Site := QTorus N)) ∂(Measure.pi fun _ => haarG G) :=
          lintegral_mono hlow
      _ = ∫⁻ U, ∫⁻ g : GaugeTransformation G (QTorus N), b U * χ (gaugeAction (pin g) U)
            ∂(Measure.pi fun _ => haarG G) ∂(haarConfigG G (Site := QTorus N)) :=
          lintegral_lintegral_swap hjoint.aemeasurable
      _ ≤ ∫⁻ U, b U * ENNReal.ofReal (m G ((∑ μ, N μ : ℕ) * r)) ^ (X - 1)
            ∂(haarConfigG G (Site := QTorus N)) := by
          refine lintegral_mono fun U => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (gauge_volume_le hT hr hsep U) _
      _ = _ := by
          rw [lintegral_mul_const _ hbm, partitionG,
            ofReal_integral_eq_lintegral_ofReal (integrable_boltz hβ)
              (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le)]
  have hZ := partition_pos (G := G) (Site := QTorus N) hβ
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hmain
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hZ.le, ENNReal.toReal_ofReal (m_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_pos _).le, hE, mul_assoc] using this

end YangMills.TrackE
