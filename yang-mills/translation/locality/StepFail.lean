import StepCover
import YM.Work.H03

/-! # The published set of live states is too large for `lift_dist`

`lift_dist` in `MassGap/Winding.lean` says that the transplants of two live states determine their distance, up to a
small error. The published live states have norm at most `1/8`. One label with a large support already
gives a state of norm exactly `1/8` with nothing on small labels (`big_state`), so its transplant is zero
(`lift_dist_false`). The error in `lift_dist` would have to be at least `1/8` at every level.

This is for the whole space of states of the source, `Show`, not for its symmetric subspace `Home`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Step
open YM YM.Lattice YM.RG YM.Wilson YM.FullVolume.Urns YM.AnalyticBridge.VerifiedReset
open YM.AnalyticBridge.VerifiedReset.Collection YM.Progress.DirectedRecipe YM.Ovens
open scoped Classical

variable {n N : Side} {G : Gauge} {p : BudgetPoint}

/-- The state with the value `1` on one large-field label. -/
def lone (G : Gauge) (n : Side) (p : BudgetPoint) (i : ℕ) : MatrixP G n :=
  (0, fun j U => if j = i ∧ ((layout G n p).hard j).eligible p.threshold U then 1 else 0)

theorem lone_cash (i : ℕ) : ∃ u v, Cash p (lone G n p i) u v := by
  have h0 := ticket0 G n p
  let m := Real.exp (p.supportExponent * coverNumber p.B ((layout G n p).hard i).support)
  let b : ℕ → ℝ := fun j => if j = i then 1 else 0
  have hb (j) : 0 ≤ b j := by simp only [b]; split; exacts [zero_le_one, le_rfl]
  refine ⟨0, m, ⟨h0.1.smooth, h0.1.at_flat, h0.1.vanish⟩, ⟨fun j k U => ?_, h0.2.1.symtest, fun j => ?_, h0.2.1.meas_test, fun j U V h1 h2 => ?_,
    h0.2.1.reads_test, fun j U hU => ?_⟩, h0.2.2.1, b, fun j => ⟨hb j, fun U => ?_⟩, fun x => ?_⟩
  · have e : ((layout G n p).hard j).eligible p.threshold (Lattice.gauge k U) ↔
        ((layout G n p).hard j).eligible p.threshold U := by
      unfold ForcedAddress.eligible; rw [gauge_flags]
      exact and_congr_right fun _ => h0.2.1.symtest j k U
    change (if _ then _ else _) = if _ then _ else _
    simp only [e]
  · change Measurable fun U => if j = i ∧ ((layout G n p).hard j).eligible p.threshold U then (1 : ℝ) else 0
    refine Measurable.ite ?_ measurable_const measurable_const
    by_cases hj : j = i
    · simp only [hj, true_and]
      exact Work.H03.eligible_measurable _ _ (h0.2.1.meas_test i)
    · simp only [hj, false_and, Set.setOf_false, MeasurableSet.empty]
  · have e := Work.H03.eligible_reads p.threshold ((layout G n p).hard j) (h0.2.1.reads_test j) U V h1 h2
    change (if _ then _ else _) = if _ then _ else _
    rw [e]
  · change (if j = i ∧ ((layout G n p).hard j).eligible p.threshold U then (1 : ℝ) else 0) ≠ 0 at hU
    by_contra h
    exact hU (if_neg fun h' => h h'.2)
  · change ‖(if j = i ∧ ((layout G n p).hard j).eligible p.threshold U then (1 : ℝ) else 0)‖ ≤ if j = i then 1 else 0
    by_cases hj : j = i
    · rw [if_pos hj]; split <;> simp
    · rw [if_neg hj, if_neg fun h => hj h.1, norm_zero]
  · have hz : ∀ j, j ≠ i → (if x ∈ ((layout G n p).hard j).support then
        p.mass ((layout G n p).hard j).support (b j) else 0) = 0 := fun j hj => by
      simp only [b, if_neg hj, BudgetPoint.mass, mul_zero, ite_self]
    refine ⟨fun j => ?_, (hasSum_single i hz).summable, ?_⟩
    · dsimp only
      split
      · exact mul_nonneg (Real.exp_pos _).le (hb j)
      · exact le_rfl
    · refine (tsum_eq_single i hz).trans_le ?_
      change (if x ∈ ((layout G n p).hard i).support then
        p.mass ((layout G n p).hard i).support (b i) else 0) ≤ m
      simp only [b, if_true, BudgetPoint.mass, mul_one]
      split
      · exact le_rfl
      · exact (Real.exp_pos _).le

/-- The label with support the whole torus and flags `F`. -/
def fullLabel (G : Gauge) {n : Side} (F : Support n) (hF : F.Nonempty) : ℕ :=
  (folio G n).symm ⟨{.inl ((hardKeys n).symm (⟨Finset.univ, F, hF, Finset.subset_univ _⟩, .inl 0))}, by
    refine ⟨⟨(hardKeys n).symm (⟨Finset.univ, F, hF, Finset.subset_univ _⟩, .inl 0), by simp [lefts]⟩, ⟨Finset.singleton_nonempty _, fun a ha b hb => ?_⟩, fun a ha b hb hab => ?_⟩
    · rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]; exact .refl
    · simp [lefts] at ha hb; exact absurd (ha.trans hb.symm) hab⟩

theorem full_support (F : Support n) (hF : F.Nonempty) :
    ((layout G n p).hard (fullLabel G F hF)).support = Finset.univ := by
  change (drawer G n).skin ((folio G n) _).val = _
  unfold fullLabel
  rw [Equiv.apply_symm_apply]
  simp [Pipes.skin, Pipes.patch, drawer, bareFoot]

theorem full_eligible (U : Config G n) (hF : (flags p.threshold U).Nonempty) :
    ((layout G n p).hard (fullLabel G _ hF)).eligible p.threshold U := by
  have key : ∀ l ∈ lefts ((folio G n) (fullLabel G (flags p.threshold U) hF)).val,
      l = (hardKeys n).symm (⟨Finset.univ, flags p.threshold U, hF, Finset.subset_univ _⟩, .inl 0) := by
    unfold fullLabel
    rw [Equiv.apply_symm_apply]
    intro l hl; simpa [lefts] using hl
  refine ⟨?_, fun l hl => ?_⟩
  · rw [full_support, Finset.univ_inter]
    change _ = (drawer G n).plot ((folio G n) _).val
    unfold fullLabel
    rw [Equiv.apply_symm_apply]
    ext z
    simp [Pipes.plot, lefts, drawer, bareFoot]
  · rw [key l hl]
    simp [ForcedAddress.eligible, drawer, bareFoot]

theorem zero_e (s j : ℕ) {w : Code G n} : (cutV p s (layout G n p) (0, w)).1 j = fun _ => 0 := by
  by_cases hj : coverNumber p.B ((layout G n p).reg j).support < s
  · exact cutV_e hj
  · exact cutV_e0 hj

variable {b k : ℝ} {b0 : 0 < b} {k0 : 0 < k}

/-- **A live state of norm `1/8` without small labels.** It exists on every torus with a field that has a flag. -/
theorem big_state {s : ℕ} (hs : s ≤ coverNumber p.B (Finset.univ : Support n)) (U : Config G n)
    (hF : (flags p.threshold U).Nonempty) :
    ∃ f : Show (priceAt G n p b0 k0), ‖f‖ = 1 / 8 ∧ cutS s f = 0 := by
  set i := fullLabel G _ hF
  let f : Show (priceAt G n p b0 k0) := Show.peek.symm ⟨lone G n p i, lone_cash i⟩
  have hc : cutS s f = 0 := by
    apply Show.peek.injective
    apply Subtype.ext
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact zero_e s j
    · change (cutV p s (layout G n p) (lone G n p i)).2 j = fun _ => 0
      by_cases hj : coverNumber p.B ((layout G n p).hard j).support < s
      · rw [cutV_k hj]
        funext V
        refine if_neg fun h => ?_
        rw [h.1, full_support] at hj
        omega
      · exact cutV_k0 hj
  have hn : 0 < ‖f‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    obtain ⟨u, hu, hv⟩ := ((Show.budget f 0).1 h.ge).2.2.2
    rw [zero_mul] at hv
    have h1 := (hu i).2 U
    have h2 : (1 : ℝ) ≤ u i := by
      refine le_trans (le_of_eq ?_) h1
      change 1 = ‖(if i = i ∧ ((layout G n p).hard i).eligible p.threshold U then (1 : ℝ) else 0)‖
      rw [if_pos ⟨rfl, full_eligible U hF⟩, norm_one]
    have h3 := (hv 0).2.1.le_tsum i fun j _ => (hv 0).1 j
    have h4 : (0 : Site n) ∈ ((layout G n p).hard i).support := by rw [full_support]; exact Finset.mem_univ _
    have h5 := h3.trans (hv 0).2.2
    change (if (0 : Site n) ∈ ((layout G n p).hard i).support then _ else _) ≤ (0 : ℝ) at h5
    rw [if_pos h4] at h5
    have h6 := p.loMass ((layout G n p).hard i).support (u i) (hu i).1
    change p.mass ((layout G n p).hard i).support (u i) ≤ 0 at h5
    linarith
  refine ⟨(1 / 8 / ‖f‖) • f, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
  · have e : cutS s ((1 / 8 / ‖f‖) • f) = (1 / 8 / ‖f‖) • cutS s f := by
      apply Show.peek.injective
      apply Subtype.ext
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · change (cutV p s (layout G n p) ((1 / 8 / ‖f‖) • val f)).1 j =
          (1 / 8 / ‖f‖) • (cutV p s (layout G n p) (val f)).1 j
        by_cases hj : coverNumber p.B ((layout G n p).reg j).support < s
        · rw [cutV_e hj, cutV_e hj]; rfl
        · rw [cutV_e0 hj, cutV_e0 hj]; funext V; exact (mul_zero (1 / 8 / ‖f‖)).symm
      · change (cutV p s (layout G n p) ((1 / 8 / ‖f‖) • val f)).2 j =
          (1 / 8 / ‖f‖) • (cutV p s (layout G n p) (val f)).2 j
        by_cases hj : coverNumber p.B ((layout G n p).hard j).support < s
        · rw [cutV_k hj, cutV_k hj]; rfl
        · rw [cutV_k0 hj, cutV_k0 hj]; funext V; exact (mul_zero (1 / 8 / ‖f‖)).symm
    rw [e, hc, smul_zero]

/-- **`lift_dist` is false for the published live states**, for the transplant to any multiple of the period: two
states of norm at most `1/8` have the same transplant and distance `1/8`. -/
theorem lift_dist_false (hd : n.val ∣ N.val) (h : n.val ≤ N.val) {s : ℕ} (hr : Room p s n)
    (hs : s ≤ coverNumber p.B (Finset.univ : Support n)) (U : Config G n)
    (hF : (flags p.threshold U).Nonempty) :
    ∃ f g : Show (priceAt G n p b0 k0), ‖f‖ ≤ 1 / 8 ∧ ‖g‖ ≤ 1 / 8 ∧
      dist (raise hd h hr f) (raise hd h hr g) = 0 ∧ dist f g = 1 / 8 := by
  obtain ⟨f, h1, h2⟩ := big_state (b0 := b0) (k0 := k0) hs U hF
  refine ⟨f, 0, h1.le, by rw [norm_zero]; norm_num, ?_, by rw [dist_zero_right, h1]⟩
  rw [dist_raise, h2]
  have h3 : cutS s (0 : Show (priceAt G n p b0 k0)) = 0 := by
    apply Show.peek.injective
    apply Subtype.ext
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact zero_e s j
    · change (cutV p s (layout G n p) 0).2 j = fun _ => 0
      by_cases hj : coverNumber p.B ((layout G n p).hard j).support < s
      · exact cutV_k hj
      · exact cutV_k0 hj
  rw [h3, dist_self]

end YangMills.Locality.Step

#print axioms YangMills.Locality.Step.lift_dist_false
