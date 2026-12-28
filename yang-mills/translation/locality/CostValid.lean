import CostInput
import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Pane.Null

/-! # The transplanted input is lawful, with the same constants -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM YM.Lattice YM.RG YM.Wilson Finset Function YM.AnalyticBridge
open scoped Classical ContDiff Topology

variable {G : Gauge} {m N : Side} {r : ℕ} {A : Activities G m} {p : BudgetPoint}

/-! ## Derivatives -/

/-- Reading directions in the window. -/
def foldL (G : Gauge) (m : Side) (y : Site N) : Directions G N →L[ℝ] Directions G m :=
  ContinuousLinearMap.pi fun e => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Edge (Site N) => G.Color)
    (slide y e.1, e.2)

lemma foldL_eq (y : Site N) (u : Directions G N) : foldL G m y u = fold m y u := rfl

lemma fold_increment (y : Site N) (U : Config G N) (u : Directions G N) :
    fold m y (increment U u) = increment (fold m y U) (fold m y u) := rfl

lemma derivs_fold (y : Site N) (E : Config G m → ℝ) : ∀ (l : List (Directions G N)) (U : Config G N),
    leftDerivs (fun U => E (fold m y U)) l U = leftDerivs E (l.map (fold m y)) (fold m y U)
  | [], _ => rfl
  | a :: l, U => by
    change deriv (fun t : ℝ => leftDerivs (fun U => E (fold m y U)) l (increment U (t • a))) 0 =
      deriv (fun t : ℝ => leftDerivs E (l.map (fold m y)) (increment (fold m y U) (t • fold m y a))) 0
    congr 1
    funext t
    rw [derivs_fold y E l]; rfl

lemma fold_measurable (y : Site N) : Measurable (fold m y : Config G N → Config G m) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma pdist_site {v : Site m} : separation v 0 = pdist v := by unfold separation; rw [sub_zero]

lemma affine_fold (hN : m.val ≤ N.val) (y : Site N) {u : Directions G N} (h : IsAffineDirection y u) :
    IsAffineDirection (0 : Site m) (fold m y u) := by
  obtain ⟨a, d, h⟩ := h
  refine ⟨a, d, fun e => ?_⟩
  unfold fold
  rw [h, lift_slide hN, sub_zero]

lemma hessian_fold (y : Site N) {E : Config G m → ℝ}
    (hE : ContDiffAt ℝ 2 (fun v : Directions G m => E (increment 1 v)) 0) (u v : Directions G N) :
    logHessian (fun U => E (fold m y U)) u v = logHessian E (fold m y u) (fold m y v) := by
  unfold logHessian
  obtain ⟨s, hs, h1⟩ := hE.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨t, ht, h2, h3⟩ := mem_nhds_iff.1 (by simpa using hs)
  have h4 := h1.mono ht
  have h5 : IsOpen (foldL (N := N) G m y ⁻¹' t) := h2.preimage (foldL G m y).continuous
  have h6 : (0 : Directions G N) ∈ foldL (N := N) G m y ⁻¹' t := by
    change foldL G m y 0 ∈ t; rw [map_zero]; exact h3
  have h7 := (foldL (N := N) G m y).iteratedFDerivWithin_comp_right h4 h2.uniqueDiffOn h5.uniqueDiffOn
    (x := 0) (by rwa [map_zero]) (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 h5 h6, map_zero, iteratedFDerivWithin_of_isOpen 2 h2 h3] at h7
  change iteratedFDeriv ℝ 2 ((fun w : Directions G m => E (increment 1 w)) ∘ foldL G m y) 0 ![u, v] = _
  rw [h7]
  change iteratedFDeriv ℝ 2 _ 0 (foldL G m y ∘ ![u, v]) = _
  congr 1
  funext i; fin_cases i <;> rfl

/-! ## The regular part -/

lemma regular_label (F : Fit m N r) (h : A.RegularFamily p) (x : RegularLabel A N r ⊕ (ℕ × Site N)) :
    p.Regular (regularAt A x).support (regularValue A x) := by
  rcases x with ⟨⟨i, y⟩, h0, hP⟩ | j
  · have hi := h.smooth i
    have hs : LocalOn ((A.reg i).support.image (slide y) : Set (Site N)) (fun U : Config G N => A.E i (fold m y U)) :=
      fun U V hU => hi.sites _ _ (agrees_fold hP F y hU)
    refine ⟨hs, hi.borel.comp (fold_measurable y), fun k U => ?_, fun U hU => ?_, fun U hU a l hl => ?_⟩
    · exact (hi.sites _ _ (fold_gauge hP F y k U)).trans (hi.symmetry _ _)
    · have h1 := hi.smooth _ (healthy_fold hP F y hU)
      have h2 : ContDiffAt ℝ (p.order : ℕ∞) (fun v => A.E i (increment (fold m y U) v)) (foldL (N := N) G m y 0) := by
        rw [map_zero]; exact h1
      exact h2.comp 0 (foldL G m y).contDiff.contDiffAt
    · have h1 := hi.hasDerivs _ (healthy_fold hP F y hU) (fold m y a) (l.map (fold m y)) (by simpa using hl)
      have h2 := derivs_fold (m := m) y (A.E i) (a :: l) U
      have h3 : (fun t : ℝ => leftDerivs (fun U => A.E i (fold m y U)) l (increment U (t • a))) =
          fun t : ℝ => leftDerivs (A.E i) (l.map (fold m y)) (increment (fold m y U) (t • fold m y a)) :=
        funext fun t => derivs_fold y (A.E i) l _
      change HasDerivAt (fun t : ℝ => leftDerivs (fun U => A.E i (fold m y U)) l (increment U (t • a))) _ 0
      rw [h3]
      exact h1.congr_deriv h2.symm
  · exact CouplingShape.reg_const 0

lemma flags_one {n : Side} (t : ℝ) (ht : 0 ≤ t) : flags t (1 : Config G n) = ∅ := by
  ext v
  simp only [notMem_empty, iff_false]
  intro h
  obtain ⟨q, -, hk⟩ := (flags_spec ..).mp h
  unfold faceValue at hk
  rw [ConnectedActivityE6.SliceRows.trivial, G.chord_one] at hk
  exact hk.not_ge ht

lemma regular_family (F : Fit m N r) (h : A.RegularFamily p) : (moved N r A).RegularFamily p := by
  refine ⟨fun i => regular_label F h _, fun i => ?_, fun i => ?_⟩
  · change regularValue A (regularName N r A i) 1 = 0
    rcases regularName N r A i with ⟨⟨i, y⟩, h0, hP⟩ | j
    · exact h.at_flat i
    · rfl
  · change Nonwrapping (regularAt A (regularName N r A i)).support (regularAt A (regularName N r A i)).site →
      ∀ u v, IsAffineDirection (regularAt A (regularName N r A i)).site u →
      IsAffineDirection (regularAt A (regularName N r A i)).site v →
      logHessian (regularValue A (regularName N r A i)) u v = 0
    rcases regularName N r A i with ⟨⟨i, y⟩, h0, hP⟩ | j
    · intro _ u v hu hv
      have h1 : ContDiffAt ℝ 2 (fun v : Directions G m => A.E i (increment 1 v)) 0 :=
        ((h.smooth i).smooth 1 (by unfold Healthy; rw [flags_one _ p.threshold_pos.le]; exact disjoint_empty_right _)).of_le
          (WithTop.coe_le_coe.2 (show ((2 : ℕ) : ℕ∞) ≤ (p.order : ℕ∞) from by
            have := p.order_ge; exact_mod_cast (by omega : 2 ≤ p.order)))
      change logHessian (fun U => A.E i (fold m y U)) u v = 0
      rw [hessian_fold y h1]
      have h0 : (A.reg i).site = 0 := h0
      have hu : IsAffineDirection y u := hu
      have hv : IsAffineDirection y v := hv
      refine h.vanish i (fun v hv => ?_) _ _ (h0 ▸ affine_fold F.le y hu) (h0 ▸ affine_fold F.le y hv)
      rw [h0, pdist_site]
      have := hP v hv
      have := F.small
      omega
    · intro _ u v _ _
      unfold logHessian
      change iteratedFDeriv ℝ 2 (fun _ : Directions G N => (0 : ℝ)) 0 _ = _
      simp

/-! ## The forced part -/

lemma forced_family (F : Fit m N r) (h : A.ForcedFamily p) : (moved N r A).ForcedFamily p := by
  have key : ∀ x : ForcedLabel A N r ⊕ (ℕ × Site N), GaugeInvariant (forcedValue A x) ∧
      (∀ k U, (forcedAt A x).extraTest (Lattice.gauge k U) ↔ (forcedAt A x).extraTest U) ∧ Measurable (forcedValue A x) ∧
      MeasurableSet {U | (forcedAt A x).extraTest U} ∧
      UsesFinal p.threshold (forcedAt A x).support (forcedValue A x) ∧
      UsesFinal p.threshold (forcedAt A x).support (forcedAt A x).extraTest ∧
      ∀ U, forcedValue A x U ≠ 0 → (forcedAt A x).eligible p.threshold U := by
    rintro (⟨⟨i, y⟩, h0, hP⟩ | j)
    · have hP : ∀ v ∈ (A.forced i).support, pdist v ≤ r := hP
      have hg : ∀ (k : Site N → G.El) U, (A.forced i).support ∩ flags p.threshold (fold m y (Lattice.gauge k U)) =
          (A.forced i).support ∩ flags p.threshold (Lattice.gauge (fun v => k (slide y v)) (fold m y U)) := fun k U => by
        rw [gauge_flags]; exact flags_same hP F y (by rw [gauge_flags])
      refine ⟨fun k U => ?_, fun k U => ?_, (h.meas i).comp (fold_measurable y), fold_measurable y (h.meas_test i),
        fun U V h1 h2 => ?_, fun U V h1 h2 => ?_, fun U hU => ⟨?_, ?_⟩⟩
      · exact (h.reads i _ _ (fold_gauge hP F y k U) (hg k U)).trans (h.sym i _ _)
      · exact (iff_of_eq (h.reads_test i _ _ (fold_gauge hP F y k U) (hg k U))).trans (h.symtest i _ _)
      · exact h.reads i _ _ (agrees_fold hP F y h1) (flags_same hP F y h2)
      · exact h.reads_test i _ _ (agrees_fold hP F y h1) (flags_same hP F y h2)
      · change (A.forced i).support.image (slide y) ∩ _ = (A.forced i).inventory.image (slide y)
        rw [window_flags hP F, (h.permit i _ hU).1]
      · exact (h.permit i _ hU).2
    · exact ⟨fun _ _ => rfl, fun _ _ => Iff.rfl, measurable_const, MeasurableSet.univ, fun _ _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun U hU => (hU rfl).elim⟩
  exact ⟨fun i => (key _).1, fun i => (key _).2.1, fun i => (key _).2.2.1, fun i => (key _).2.2.2.1,
    fun i => (key _).2.2.2.2.1, fun i => (key _).2.2.2.2.2.1, fun i => (key _).2.2.2.2.2.2⟩

end YangMills.Locality.Source
#print axioms YangMills.Locality.Source.regular_family
#print axioms YangMills.Locality.Source.forced_family
