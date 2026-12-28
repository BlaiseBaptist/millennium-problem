import Mathlib

/-! A boundary uniqueness theorem in one complex variable. A holomorphic function on the
upper half-plane whose vertical limit is zero at *every* real point is zero. No growth
or uniformity is assumed: Baire's theorem supplies a bound over some interval. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open Complex Set Filter MeasureTheory
open scoped Topology

/-- The open upper half-plane as a set. -/
def upperHalf : Set ℂ := {w | 0 < w.im}

theorem isOpen_upperHalf : IsOpen upperHalf := isOpen_lt continuous_const continuous_im

theorem convex_upperHalf : Convex ℝ upperHalf := convex_halfSpace_im_gt 0

/-- A holomorphic function vanishing linearly on one side of a square is constant. -/
theorem eventually_eq_of_side {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P upperHalf) {c : ℂ}
    {a κ K : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K)
    (h : ∀ w : ℂ, |w.re - a| < κ → 0 < w.im → w.im < 2 * κ → ‖P w - c‖ ≤ K * w.im) :
    ∀ᶠ w in 𝓝 (a + κ * I : ℂ), P w = c := by
  set p : ℂ := a + κ * I with hp
  have pre : p.re = a := by simp [hp]
  have pim : p.im = κ := by simp [hp]
  set f : ℂ → ℂ := fun u => P (p + u) - c with hf
  have fb : ∀ u : ℂ, |u.re| < κ → |u.im| < κ → ‖f u‖ ≤ K * (κ + u.im) := by
    intro u h1 h2
    have := h (p + u) (by simpa [pre] using h1) (by rw [add_im, pim]; linarith [(abs_lt.mp h2).1])
      (by rw [add_im, pim]; linarith [(abs_lt.mp h2).2])
    simpa [pim] using this
  have fd : ∀ u : ℂ, |u.im| < κ → DifferentiableAt ℂ f u := by
    intro u h2
    have hu : p + u ∈ upperHalf := by
      show 0 < (p + u).im
      rw [add_im, pim]; linarith [(abs_lt.mp h2).1]
    have h1 := (hP _ hu).differentiableAt (isOpen_upperHalf.mem_nhds hu)
    exact (h1.comp u (by fun_prop)).sub_const c
  set M : ℝ := K * (2 * κ) with hM
  have M0 : 0 ≤ M := by positivity
  have fM : ∀ u : ℂ, |u.re| < κ → |u.im| < κ → ‖f u‖ ≤ M := fun u h1 h2 =>
    (fb u h1 h2).trans (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp h2).2]) hK)
  set G : ℂ → ℂ := fun u => f u * f (I * u) * (f (-u) * f (-(I * u))) with hG
  have Gb : ∀ (δ : ℝ) (u : ℂ), 0 < δ → |u.re| ≤ κ - δ → |u.im| ≤ κ - δ →
      (|u.re| = κ - δ ∨ |u.im| = κ - δ) → ‖G u‖ ≤ (K * δ) * M ^ 3 := by
    intro δ u hδ h1 h2 h3
    have h1' : |u.re| < κ := by linarith
    have h2' : |u.im| < κ := by linarith
    have b1 := fM u h1' h2'
    have b2 := fM (I * u) (by simpa using h2') (by simpa using h1')
    have b3 := fM (-u) (by simpa using h1') (by simpa using h2')
    have b4 := fM (-(I * u)) (by simpa using h2') (by simpa using h1')
    have c1 := fb u h1' h2'
    have c2 := fb (I * u) (by simpa using h2') (by simpa using h1')
    have c3 := fb (-u) (by simpa using h1') (by simpa using h2')
    have c4 := fb (-(I * u)) (by simpa using h2') (by simpa using h1')
    simp only [neg_im, I_mul_im] at c2 c3 c4
    have key : ∀ x y z t : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ t → x ≤ K * δ → y ≤ M → z ≤ M →
        t ≤ M → x * y * z * t ≤ K * δ * M ^ 3 := by
      intro x y z t hx hy hz ht h1 h2 h3 h4
      calc x * y * z * t ≤ (K * δ) * M * M * M := by gcongr
        _ = _ := by ring
    have e : ‖G u‖ = ‖f u‖ * ‖f (I * u)‖ * (‖f (-u)‖ * ‖f (-(I * u))‖) := by simp [hG]
    rw [e]
    have n1 := norm_nonneg (f u)
    have n2 := norm_nonneg (f (I * u))
    have n3 := norm_nonneg (f (-u))
    have n4 := norm_nonneg (f (-(I * u)))
    rcases h3 with h3 | h3
    · rcases abs_choice u.re with h4 | h4
      · have := key _ _ _ _ n4 n1 n2 n3 (c4.trans_eq (by rw [← h4, h3]; ring)) b1 b2 b3
        linarith
      · have h5 : u.re = -(κ - δ) := by rw [← h3, h4]; ring
        have := key _ _ _ _ n2 n1 n3 n4 (c2.trans_eq (by rw [h5]; ring)) b1 b3 b4
        linarith
    · rcases abs_choice u.im with h4 | h4
      · have := key _ _ _ _ n3 n1 n2 n4 (c3.trans_eq (by rw [← h4, h3]; ring)) b1 b2 b4
        linarith
      · have h5 : u.im = -(κ - δ) := by rw [← h3, h4]; ring
        have := key _ _ _ _ n1 n2 n3 n4 (c1.trans_eq (by rw [h5]; ring)) b2 b3 b4
        linarith
  have Gz : ∀ u : ℂ, |u.re| < κ / 2 → |u.im| < κ / 2 → G u = 0 := by
    intro u h1 h2
    have bound : ∀ δ : ℝ, 0 < δ → δ < κ / 2 → ‖G u‖ ≤ (K * δ) * M ^ 3 := by
      intro δ hδ hδ'
      have hne : -(κ - δ) ≠ κ - δ := by intro h; linarith
      have hlt : -(κ - δ) < κ - δ := by linarith
      set U : Set ℂ := Ioo (-(κ - δ)) (κ - δ) ×ℂ Ioo (-(κ - δ)) (κ - δ) with hU
      have bdd : Bornology.IsBounded U :=
        (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
      have cl : ∀ z ∈ closure U, |z.re| ≤ κ - δ ∧ |z.im| ≤ κ - δ := by
        intro z hz
        rw [hU, closure_reProdIm, closure_Ioo hne] at hz
        exact ⟨abs_le.mpr hz.1, abs_le.mpr hz.2⟩
      refine Complex.norm_le_of_forall_mem_frontier_norm_le bdd ?_ ?_ (z := u) ?_
      · refine DifferentiableOn.diffContOnCl fun z hz => ?_
        obtain ⟨h3, h4⟩ := cl z hz
        have h3' : |z.re| < κ := by linarith
        have h4' : |z.im| < κ := by linarith
        have d2 : DifferentiableAt ℂ (fun v => f (I * v)) z :=
          DifferentiableAt.comp z (g := f) (f := fun v => I * v) (fd (I * z) (by simpa using h3')) (by fun_prop)
        have d3 : DifferentiableAt ℂ (fun v => f (-v)) z :=
          DifferentiableAt.comp z (g := f) (f := fun v => -v) (fd (-z) (by simpa using h4')) (by fun_prop)
        have d4 : DifferentiableAt ℂ (fun v => f (-(I * v))) z :=
          DifferentiableAt.comp z (g := f) (f := fun v => -(I * v))
            (fd (-(I * z)) (by simpa using h3')) (by fun_prop)
        exact (((fd z h4').mul d2).mul (d3.mul d4)).differentiableWithinAt
      · intro z hz
        obtain ⟨h3, h4⟩ := cl z (frontier_subset_closure hz)
        refine Gb δ z hδ h3 h4 ?_
        rw [hU, frontier_reProdIm, frontier_Ioo hlt] at hz
        have hh : |κ - δ| = κ - δ := abs_of_pos (by linarith)
        rcases hz with hz | hz
        · right
          rcases hz.2 with h5 | h5 <;> rw [show z.im = _ from h5] <;> simp only [abs_neg, hh]
        · left
          rcases hz.1 with h5 | h5 <;> rw [show z.re = _ from h5] <;> simp only [abs_neg, hh]
      · refine subset_closure ⟨abs_lt.mp ?_, abs_lt.mp ?_⟩ <;> linarith
    have lim : Tendsto (fun δ : ℝ => (K * δ) * M ^ 3) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun δ : ℝ => (K * δ) * M ^ 3 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have : ‖G u‖ ≤ 0 := by
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < κ / 2 by linarith)] with δ hδ
      exact bound δ hδ.1 hδ.2
    exact norm_le_zero_iff.mp this
  -- `f` is analytic at `0`; if it were not locally zero, `G` would not vanish nearby.
  have ball0 : ∀ᶠ u : ℂ in 𝓝 0, |u.re| < κ / 2 ∧ |u.im| < κ / 2 := by
    have c1 : Continuous fun u : ℂ => |u.re| := by fun_prop
    have c2 : Continuous fun u : ℂ => |u.im| := by fun_prop
    exact (c1.tendsto' 0 0 (by simp) |>.eventually_lt_const (by linarith)).and
      (c2.tendsto' 0 0 (by simp) |>.eventually_lt_const (by linarith))
  have an : AnalyticAt ℂ f 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [ball0] with u hu using fd u (by linarith [hu.2])
  have fz : ∀ᶠ u in 𝓝 (0:ℂ), f u = 0 := by
    rcases an.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · exact h0
    · exfalso
      have rot : ∀ ζ : ℂ, ζ ≠ 0 → ∀ᶠ u in 𝓝[≠] (0:ℂ), f (ζ * u) ≠ 0 := by
        intro ζ hζ
        have t : Tendsto (fun u : ℂ => ζ * u) (𝓝[≠] 0) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have : Continuous fun u : ℂ => ζ * u := by fun_prop
            exact (this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u hu using mul_ne_zero hζ hu
        exact t.eventually h0
      have all := ((rot 1 one_ne_zero).and (rot I I_ne_zero)).and
        ((rot (-1) (by simp)).and ((rot (-I) (by simp)).and
          (ball0.filter_mono nhdsWithin_le_nhds)))
      obtain ⟨u, ⟨h1, h2⟩, h3, h4, h5⟩ := all.exists
      refine absurd (Gz u h5.1 h5.2) ?_
      rw [one_mul] at h1
      rw [neg_one_mul] at h3
      rw [neg_mul] at h4
      exact mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)
  have t : Tendsto (fun w : ℂ => w - p) (𝓝 p) (𝓝 0) := by
    have : Continuous fun w : ℂ => w - p := by fun_prop
    exact this.tendsto' _ _ (by simp)
  filter_upwards [t.eventually fz] with w hw
  have : P (p + (w - p)) - c = 0 := hw
  simpa [sub_eq_zero] using this

/-- **Radial uniqueness.** Zero vertical limits at every real point force a holomorphic
function on the upper half-plane to vanish. -/
theorem eq_zero_of_vertical_limits {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ upperHalf)
    (lim : ∀ a : ℝ, Tendsto (fun r : ℝ => Φ (a + r * I)) (𝓝[>] 0) (𝓝 0)) :
    ∀ w ∈ upperHalf, Φ w = 0 := by
  have mem : ∀ (a : ℝ) {r : ℝ}, 0 < r → (a + r * I : ℂ) ∈ upperHalf := by
    intro a r hr; show 0 < (a + r * I : ℂ).im; simpa using hr
  -- Baire: a uniform bound over an interval
  let E : ℕ → Set ℝ := fun m => {a | ∀ r : ℝ, r ∈ Ioc (0:ℝ) 1 → ‖Φ (a + r * I)‖ ≤ m}
  have Ec : ∀ m, IsClosed (E m) := by
    intro m
    have : E m = ⋂ (r : ℝ) (_ : r ∈ Ioc (0:ℝ) 1), {a : ℝ | ‖Φ (a + r * I)‖ ≤ m} := by
      ext a; simp [E]
    rw [this]
    refine isClosed_iInter fun r => isClosed_iInter fun hr => isClosed_le ?_ continuous_const
    exact (hΦ.continuousOn.comp_continuous (by fun_prop) fun a => mem a hr.1).norm
  have Eu : ⋃ m, E m = univ := by
    refine eq_univ_of_forall fun a => mem_iUnion.mpr ?_
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖Φ (a + r * I)‖ < 1 :=
      (lim a).norm.eventually_lt_const (by simp)
    obtain ⟨d, hd, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h1
    have hd0 : (0:ℝ) < d := hd
    have cont : ContinuousOn (fun r : ℝ => Φ (a + r * I)) (Icc (d / 2) 1) :=
      hΦ.continuousOn.comp (by fun_prop) fun r hr => mem a (by linarith [hr.1])
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
    obtain ⟨m, hm⟩ := exists_nat_ge (max 1 B)
    refine ⟨m, fun r hr => ?_⟩
    by_cases h : r < d
    · exact (h1 ⟨hr.1, h⟩).le.trans ((le_max_left _ _).trans hm)
    · exact (hB r ⟨by linarith, hr.2⟩).trans ((le_max_right _ _).trans hm)
  obtain ⟨m, a₀, ha₀⟩ := nonempty_interior_of_iUnion_of_closed Ec Eu
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp isOpen_interior a₀ ha₀
  set κ : ℝ := min η 1 / 2 with hκ
  have κ0 : 0 < κ := by positivity
  have κη : κ < η := by have := min_le_left η 1; have : 0 < min η 1 := by positivity
                        linarith
  have κ1 : 2 * κ ≤ 1 := by have := min_le_right η 1; linarith
  have bd : ∀ w : ℂ, |w.re - a₀| < κ → 0 < w.im → w.im ≤ 1 → ‖Φ w‖ ≤ m := by
    intro w h1 h2 h3
    have : w.re ∈ E m := interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq]; linarith))
    have := this w.im ⟨h2, h3⟩
    rwa [re_add_im] at this
  -- primitive
  obtain ⟨P, hP⟩ := convex_upperHalf.exists_forall_hasDerivWithinAt hΦ
  have hP' : ∀ w ∈ upperHalf, HasDerivAt P (Φ w) w := fun w hw =>
    (hP w hw).hasDerivAt (isOpen_upperHalf.mem_nhds hw)
  set R : Set ℂ := Ioo (a₀ - κ) (a₀ + κ) ×ℂ Ioc 0 1 with hR
  have Rm : ∀ w : ℂ, |w.re - a₀| < κ → 0 < w.im → w.im ≤ 1 → w ∈ R := by
    intro w h1 h2 h3
    have := abs_lt.mp h1
    exact ⟨⟨by linarith, by linarith⟩, h2, h3⟩
  have Rc : Convex ℝ R := by
    have h1 := (convex_Ioo (a₀ - κ) (a₀ + κ)).linear_preimage Complex.reLm
    have h2 := (convex_Ioc (0:ℝ) 1).linear_preimage Complex.imLm
    exact h1.inter h2
  have lip : ∀ x ∈ R, ∀ y ∈ R, ‖P y - P x‖ ≤ m * ‖y - x‖ := by
    intro x hx y hy
    refine Rc.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := Φ)
      (fun z hz => (hP' z hz.2.1).hasDerivWithinAt) (fun z hz => bd z ?_ hz.2.1 hz.2.2) hx hy
    have := hz.1
    exact abs_lt.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
  -- boundary value of the primitive is one constant
  let ρ : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have ρ0 : ∀ n, 0 < ρ n := fun n => by positivity
  have ρ1 : ∀ n, ρ n ≤ 1 := fun n => by
    simp only [ρ]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have ρl : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ρl' : Tendsto ρ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ρl, Eventually.of_forall ρ0⟩
  have pm : ∀ {a r : ℝ}, |a - a₀| < κ → 0 < r → r ≤ 1 → (a + r * I : ℂ) ∈ R := by
    intro a r h1 h2 h3
    exact Rm _ (by simpa using h1) (by simpa using h2) (by simpa using h3)
  have hc : CauchySeq fun n => P (a₀ + ρ n * I) := by
    have c1 : CauchySeq fun n => (m:ℝ) * ρ n := (ρl.const_mul _).cauchySeq
    rw [Metric.cauchySeq_iff] at c1 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := c1 ε hε
    refine ⟨N, fun i hi j hj => lt_of_le_of_lt ?_ (hN i hi j hj)⟩
    have := lip _ (pm (a := a₀) (by simpa using κ0) (ρ0 j) (ρ1 j)) _
      (pm (a := a₀) (by simpa using κ0) (ρ0 i) (ρ1 i))
    rw [dist_eq_norm, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    refine this.trans_eq ?_
    congr 1
    rw [show (a₀ + ρ i * I - (a₀ + ρ j * I) : ℂ) = ((ρ i - ρ j : ℝ) : ℂ) * I by push_cast; ring,
      norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hc
  have hor : ∀ a : ℝ, |a - a₀| < κ → Tendsto (fun n => P (a + ρ n * I)) atTop (𝓝 c) := by
    intro a ha
    have ftc : ∀ n, ∫ x in a₀..a, Φ (x + ρ n * I) = P (a + ρ n * I) - P (a₀ + ρ n * I) := by
      intro n
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => P (x + ρ n * I)) (fun x _ => ?_) ?_
      · have h1 := (hP' _ (mem x (ρ0 n)))
        have h2 : HasDerivAt (fun z : ℂ => z + ρ n * I) 1 (x : ℂ) :=
          (hasDerivAt_id _).add_const _
        simpa using (HasDerivAt.comp (x : ℂ) h1 h2).comp_ofReal
      · exact (hΦ.continuousOn.comp_continuous (by fun_prop)
          fun x => mem x (ρ0 n)).intervalIntegrable _ _
    have dct : Tendsto (fun n => ∫ x in a₀..a, Φ (x + ρ n * I)) atTop
        (𝓝 (∫ x in a₀..a, (0:ℂ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => (m:ℝ)) ?_ ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun n => (hΦ.continuousOn.comp_continuous (by fun_prop)
          fun x => mem x (ρ0 n)).aestronglyMeasurable
      · refine Eventually.of_forall fun n => ae_of_all _ fun x hx => ?_
        refine bd _ ?_ (by simpa using ρ0 n) (by simpa using ρ1 n)
        have h1 : |x - a₀| ≤ |a - a₀| := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hx)
        simpa using h1.trans_lt ha
      · exact ae_of_all _ fun x _ => (lim x).comp ρl'
    have := dct.add hc
    simpa [ftc] using this
  have side : ∀ w : ℂ, |w.re - a₀| < κ → 0 < w.im → w.im < 2 * κ → ‖P w - c‖ ≤ m * w.im := by
    intro w h1 h2 h3
    have t1 := ((hor w.re h1).const_sub (P w)).norm
    have t2 : Tendsto (fun n => (m:ℝ) * ‖w - (w.re + ρ n * I)‖) atTop (𝓝 (m * w.im)) := by
      have : Continuous fun r : ℝ => (m:ℝ) * ‖w - (w.re + r * I)‖ := by fun_prop
      refine (this.tendsto' 0 _ ?_).comp ρl
      have : w - (w.re + (0:ℝ) * I) = w.im * I := by
        apply Complex.ext <;> simp
      rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg h2.le]
    exact le_of_tendsto_of_tendsto' t1 t2 fun n =>
      lip _ (pm h1 (ρ0 n) (ρ1 n)) _ (Rm w h1 h2 (by linarith))
  have ev := eventually_eq_of_side (fun w hw => (hP' w hw).differentiableAt.differentiableWithinAt)
    κ0 (Nat.cast_nonneg m) side
  have p0 := mem a₀ κ0
  have Φz : Φ =ᶠ[𝓝 (a₀ + κ * I : ℂ)] 0 := by
    filter_upwards [ev.eventually_nhds, isOpen_upperHalf.mem_nhds p0] with w hw hw'
    have : HasDerivAt P 0 w := (hasDerivAt_const w c).congr_of_eventuallyEq hw
    exact (hP' w hw').unique this
  exact (hΦ.analyticOnNhd isOpen_upperHalf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    convex_upperHalf.isPreconnected p0 Φz

end YangMills

#print axioms YangMills.eq_zero_of_vertical_limits
