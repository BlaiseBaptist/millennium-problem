import MassGap.FluxCoverWall
import MassGap.FluxReachRef

/-! # The references of all fluxes, for any finite central cover

As `FluxReachRef.lean`: for each `φ : Directions → Z` a configuration with values in the torus, whose plaquettes are near central elements
and whose flux is `φ`. All links commute, so the plaquettes are sums in the torus. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxCover
open Function Finset Filter
open YangMills.LocalBox YangMills.FluxCover.Cochain
open YangMills.FluxReach.Cochain (plane)
open YangMills.FluxReach (Cube mid ramp step_ne step_same side_eq mid_le ramp_step)
open scoped Topology

attribute [local instance] imageMetric

variable {g : GaugeGroup} (κ : YangMills.FluxCover g)

/-! ## Clean cubes -/

/-- The cover used for the rule. -/
def cov : Cover g := coverAt κ (sep κ)

/-- **A cube is clean if all plaquettes of a lift are near central elements over `1`.** -/
theorem clean_of_near {δ : ℝ} (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ l : ℕ+, 2 ≤ l.val → ∀ (U : Configuration g l)
    (u : Site l × Axis → κ.H.image), (∀ e, κ.π (u e) = U e) → ∀ c, (∀ p ∈ faces c, ∃ z, dist (coverPlaq u p) (κ.ι z) < ε) →
      U ∈ clean (coverAt κ δ) c := by
  haveI := (round κ hδ).compact
  obtain ⟨t, ht, hcl⟩ := clean_of_small (coverAt κ δ) (round κ hδ).one (round κ hδ).conj
  let f : κ.H.image → ℝ := fun a => LocalBox.act (κ.π a)
  have hf : Continuous f := continuous_act.comp κ.continuous
  have h1 : ∀ z, ∃ ε : ℝ, 0 < ε ∧ ∀ a, dist a (κ.ι z) < ε → f a < t := fun z => by
    have h2 : f (κ.ι z) < t := by
      show LocalBox.act (κ.π (κ.ι z)) < t
      rw [(κ.kernel _).2 ⟨z, rfl⟩]
      have : ((1 : g.image).val.val.trace).re = ((g.n + 1 : ℕ) : ℝ) := by
        change ((1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ).trace).re = _
        rw [Matrix.trace_one, Fintype.card_fin]; simp
      rw [LocalBox.act, this, div_self (by positivity), sub_self]; exact ht
    have h3 : ∀ᶠ a in 𝓝 (κ.ι z), f a < t := hf.continuousAt.eventually_lt continuousAt_const h2
    exact Metric.eventually_nhds_iff.1 h3
  choose ε hε hε' using h1
  refine ⟨(univ : Finset κ.Z).inf' ⟨0, mem_univ _⟩ ε, (lt_inf'_iff _).2 fun z _ => hε z, fun l hl U u hu c hc => hcl l hl U c fun p hp => ?_⟩
  obtain ⟨z, hz⟩ := hc p hp
  have h1 : κ.π (coverPlaq u p) = plaquette U p.1 p.2.val.1 p.2.val.2 := by
    simp only [coverPlaq, map_mul, map_inv, hu, plaquette]
  have h3 : LocalBox.act (κ.π (coverPlaq u p)) < t := hε' z _ (hz.trans_le (inf'_le _ (mem_univ z)))
  rw [h1] at h3; exact h3

/-! ## Logarithms of the central elements -/

theorem torus_zero : κ.torus 0 = 1 := by
  have h := κ.torus_add 0 0
  rw [add_zero] at h; exact mul_eq_left.1 h.symm

theorem torus_neg (t : Fin κ.rank → ℝ) : κ.torus (-t) = (κ.torus t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← κ.torus_add, neg_add_cancel, torus_zero]

/-- A logarithm of a central element in the torus. -/
def lgz (z : κ.Z) : Fin κ.rank → ℝ := by classical exact if z = 0 then 0 else (κ.torus_mem z).choose
theorem lgz_zero : lgz κ 0 = 0 := if_pos rfl
theorem torus_lgz (z : κ.Z) : κ.torus (lgz κ z) = κ.ι z := by
  unfold lgz; split_ifs with h
  · rw [h, torus_zero, ι_zero]
  · exact (κ.torus_mem z).choose_spec

/-! ## The references -/

section Ref
variable (P D : ℕ+)

def angle (φ : Directions → κ.Z) (x : Site (P * D)) (a : Axis) : Fin κ.rank → ℝ :=
  if (x a).val = mid P D then ∑ p : Directions, if p.val.1 = a then ramp P D (x p.val.2) • lgz κ (φ p) else 0 else 0

def vref (φ : Directions → κ.Z) (e : Site (P * D) × Axis) : κ.H.image := κ.torus (angle κ P D φ e.1 e.2)

variable {P D}

theorem plaq_ref (φ : Directions → κ.Z) (x : Site (P * D)) (p : Directions) :
    coverPlaq (vref κ P D φ) (x, p) = κ.torus (if (x p.val.1).val = mid P D then
      (ramp P D (x p.val.2) - ramp P D (x p.val.2 + 1)) • lgz κ (φ p) else 0) := by
  have hab := p.2
  have h1 : angle κ P D φ (x + Pi.single p.val.1 1) p.val.2 = angle κ P D φ x p.val.2 := by
    unfold angle
    rw [step_ne x hab.ne']
    congr 1
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : q.val.1 = p.val.2
    · rw [step_ne x (hab.trans (hq ▸ q.2)).ne']
    · simp [hq]
  have h2 : angle κ P D φ (x + Pi.single p.val.2 1) p.val.1 = angle κ P D φ x p.val.1 -
      (if (x p.val.1).val = mid P D then (ramp P D (x p.val.2) - ramp P D (x p.val.2 + 1)) • lgz κ (φ p) else 0) := by
    unfold angle
    rw [step_ne x hab.ne]
    by_cases hx : (x p.val.1).val = mid P D
    · rw [if_pos hx, if_pos hx, if_pos hx, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← sum_sub_distrib]
      rw [sum_eq_single p]
      · rw [if_pos rfl, if_pos rfl, step_same, sub_smul]
      · intro q _ hq
        by_cases hq1 : q.val.1 = p.val.1
        · have : q.val.2 ≠ p.val.2 := fun h => hq (Subtype.ext (Prod.ext hq1 h))
          rw [step_ne x this, sub_self]
        · simp [hq1]
      · exact fun h => absurd (mem_univ _) h
    · rw [if_neg hx, if_neg hx, if_neg hx, sub_zero]
  simp only [coverPlaq, vref, h1, h2]
  rw [← torus_neg, ← torus_neg, ← κ.torus_add, ← κ.torus_add, ← κ.torus_add]
  congr 1; abel

/-- The central element next to a plaquette of a reference. -/
def refSign (φ : Directions → κ.Z) (x : Site (P * D)) (p : Directions) : κ.Z :=
  if (x p.val.1).val = mid P D ∧ (x p.val.2).val + 1 = (P * D : ℕ+).val then φ p else 0

/-- **All plaquettes are near central elements**, if the spacing is small. -/
theorem ref_small {ε : ℝ} (hε : 0 < ε) : ∃ D₀ : ℕ, ∀ P D : ℕ+, 4 ≤ (P : ℕ) → D₀ ≤ (D : ℕ) → ∀ (φ : Directions → κ.Z)
    (x : Site (P * D)) (p : Directions), dist (coverPlaq (vref κ P D φ) (x, p)) (κ.ι (refSign κ φ x p)) < ε := by
  have h1 : ∀ᶠ t in 𝓝 (0 : Fin κ.rank → ℝ), dist (κ.torus t) 1 < ε := by
    have h2 : Tendsto κ.torus (𝓝 0) (𝓝 1) := by have := κ.torus_continuous.tendsto 0; rwa [torus_zero] at this
    exact h2 (Metric.ball_mem_nhds _ hε)
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z, ‖lgz κ z‖ ≤ B := ⟨(univ : Finset κ.Z).sup' ⟨0, mem_univ _⟩ fun z => ‖lgz κ z‖,
    fun z => le_sup' (fun z => ‖lgz κ z‖) (mem_univ z)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (B / ρ)
  refine ⟨N, fun P D hP hND φ x p => ?_⟩
  have hD : (0 : ℝ) < ((D : ℕ) : ℝ) := by exact_mod_cast D.pos
  have hND' : (N : ℝ) ≤ ((D : ℕ) : ℝ) := by exact_mod_cast hND
  have h0 : dist (κ.torus 0) (κ.ι 0) < ε := by rw [torus_zero, ι_zero, dist_self]; exact hε
  rw [plaq_ref, refSign]
  by_cases h2 : (x p.val.1).val = mid P D
  · rw [if_pos h2]
    rcases ramp_step hP (x p.val.2) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [if_pos ⟨h2, h3⟩, h4, one_smul, torus_lgz, dist_self]; exact hε
    · rw [if_neg fun h => h3 h.2, ι_zero]
      refine h1 ?_
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul h4 (hB _) (norm_nonneg _) (by positivity)).trans_lt ?_
      rw [div_lt_iff₀ hρ] at hN
      rw [one_div, inv_mul_eq_div, div_lt_iff₀ hD]; nlinarith
  · rw [if_neg h2, if_neg fun h => h2 h.1]; exact h0

theorem ref_sgn (φ : Directions → κ.Z) (hs : ∀ x p, dist (coverPlaq (vref κ P D φ) (x, p)) (κ.ι (refSign κ φ x p)) < sep κ)
    (x : Site (P * D)) (p : Directions) : sgn κ (vref κ P D φ) x {p.val.1, p.val.2} = refSign κ φ x p := by
  rw [sgn_pair]; exact cls_eq κ (hs x p)

/-- **The flux of a reference.** -/
theorem ref_period (hP : 4 ≤ (P : ℕ)) (φ : Directions → κ.Z)
    (hs : ∀ x p, dist (coverPlaq (vref κ P D φ) (x, p)) (κ.ι (refSign κ φ x p)) < sep κ) (p : Directions) :
    period (n := (P * D : ℕ+).val) (sgn κ (vref κ P D φ)) {p.val.1, p.val.2} = φ p := by
  have hm := mid_le (D := D) hP
  have hDp := D.pos
  have hv1 : ((mid P D : ℕ) : ZMod (P * D : ℕ+).val).val = mid P D := ZMod.val_natCast_of_lt (by omega)
  have hv2 : (((P * D : ℕ+).val - 1 : ℕ) : ZMod (P * D : ℕ+).val).val = (P * D : ℕ+).val - 1 :=
    ZMod.val_natCast_of_lt (by omega)
  let x0 : Site (P * D) := fun c => if c = p.val.1 then ((mid P D : ℕ) : ZMod (P * D : ℕ+).val) else
    if c = p.val.2 then (((P * D : ℕ+).val - 1 : ℕ) : ZMod (P * D : ℕ+).val) else 0
  have x1 : x0 p.val.1 = ((mid P D : ℕ) : ZMod (P * D : ℕ+).val) := if_pos rfl
  have x2 : x0 p.val.2 = (((P * D : ℕ+).val - 1 : ℕ) : ZMod (P * D : ℕ+).val) := by
    exact (if_neg p.2.ne').trans (if_pos rfl)
  unfold period
  rw [sum_congr rfl fun x _ => ref_sgn κ φ hs x p, sum_eq_single x0]
  · rw [refSign, x1, x2, hv1, hv2, if_pos ⟨rfl, by omega⟩]
  · intro x hx hne
    rw [refSign, if_neg]
    rintro ⟨h1, h2⟩
    refine hne (funext fun c => ?_)
    have hx' : ∀ c ∉ ({p.val.1, p.val.2} : Finset Axis), x c = 0 := by
      simp only [plane, mem_filter, mem_univ, true_and] at hx; exact hx
    by_cases c1 : c = p.val.1
    · rw [c1, x1]; exact ZMod.val_injective _ (h1.trans hv1.symm)
    · by_cases c2 : c = p.val.2
      · rw [c2, x2]; exact ZMod.val_injective _ (by rw [hv2]; omega)
      · rw [hx' c (by simp [c1, c2])]; simp [x0, c1, c2]
  · intro h
    refine absurd ?_ h
    simp only [plane, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    exact fun c hc => by simp [x0, hc.1, hc.2]

/-- **The references agree near the origin.** -/
theorem ref_agree (hP : 4 ≤ (P : ℕ)) (φ : Directions → κ.Z) (e : Site (P * D) × Axis)
    (he : linkCell P D e ∈ ball 0 ((P : ℕ) / 4)) : vref κ P D φ e = 1 := by
  rw [vref, angle, if_neg, torus_zero]
  intro h
  have h1 := mem_ball.1 he e.2
  have h2 : linkCell P D e e.2 = (((P : ℕ) / 2 : ℕ) : ZMod P.val) := by
    show ((((e.1 e.2).val / (D : ℕ) : ℕ)) : ZMod P.val) = _
    rw [h, mid, Nat.mul_div_cancel _ D.pos]
  rw [h2, cdist, Pi.zero_apply, sub_zero, ZMod.valMinAbs_natCast_of_le_half (le_refl _), Int.natAbs_natCast] at h1
  have : (P : ℕ) / 2 ≤ (P : ℕ) / 4 := h1
  omega

end Ref

/-! ## Short paths to `1` -/

/-- **Every element is joined to `1` by a bounded number of small steps.** -/
theorem exists_path {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, ∀ u : κ.H.image, ∃ c : ℕ → κ.H.image, c 0 = 1 ∧ c m = u ∧ ∀ j < m, dist (c (j + 1)) (c j) ≤ ε := by
  classical
  haveI := compactM κ.H
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ x y : κ.H.image, dist x y ≤ n := by
    obtain ⟨m, hm⟩ := exists_nat_ge (Metric.diam (Set.univ : Set κ.H.image))
    exact ⟨m, fun x y => (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ y)).trans hm⟩
  obtain ⟨L, hL⟩ := fill (exists_local κ.H) κ.ext n
  obtain ⟨m, hm⟩ := exists_nat_gt ((L : ℝ) / ε)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hm1 : 0 < m := by exact_mod_cast hm0
  refine ⟨m, fun u => ?_⟩
  let q : ℕ → Axis → ℕ := fun j => Pi.single 0 j
  have hq0 : ∀ j, q j 0 = j := fun j => by simp [q]
  have hbox : ∀ j ≤ m, q j ∈ FluxReach.Box {0} (fun _ => m) := fun j hj a => by
    by_cases ha : a = 0
    · subst ha; simp [q, hj]
    · simp [q, ha]
  obtain ⟨F, F1, F2⟩ := hL m hm1 {0} (by simp) (fun _ => m) (fun _ _ => le_rfl) (fun _ => by omega) (fun i => if i 0 = 0 then 1 else u) (by
    rintro i ⟨hi, a, ha, hia⟩ j ⟨hj, b, hb, hjb⟩
    rw [mem_singleton] at ha hb; subst ha; subst hb
    by_cases hij : i 0 = j 0
    · simp only [hij, dist_self]; positivity
    · have h1 : (m : ℝ) ≤ dist i j := by
        refine le_trans ?_ (dist_le_pi_dist i j 0)
        rw [Nat.dist_eq]
        rcases hia with h | h <;> rcases hjb with h' | h' <;> rw [h, h'] at hij ⊢
        · exact absurd rfl hij
        · simp
        · simp
        · exact absurd rfl hij
      refine (hn _ _).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
  refine ⟨fun j => F (q j), ?_, ?_, fun j hj => ?_⟩
  · show F (q 0) = 1
    rw [F1 _ ⟨hbox 0 (Nat.zero_le _), 0, by simp, Or.inl (hq0 0)⟩, if_pos (hq0 0)]
  · show F (q m) = u
    rw [F1 _ ⟨hbox m le_rfl, 0, by simp, Or.inr (hq0 m)⟩, if_neg (by rw [hq0]; omega)]
  · refine (F2 _ (hbox (j + 1) hj) _ (hbox j hj.le)).trans ?_
    have h1 : dist (q (j + 1)) (q j) ≤ 1 := (dist_pi_le_iff zero_le_one).2 fun a => by
      by_cases ha : a = 0
      · subst ha; rw [hq0, hq0, Nat.dist_eq]; simp
      · simp [q, ha]
    refine (mul_le_of_le_one_right (by positivity) h1).trans ?_
    rw [div_lt_iff₀ hε] at hm; rw [div_le_iff₀ hm0]; linarith

end YangMills.FluxCover

#print axioms YangMills.FluxCover.ref_period
#print axioms YangMills.FluxCover.exists_path
