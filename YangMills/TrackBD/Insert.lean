import YangMillsMassGap.R5_Wilson

/-!
# Track BD, part 1: one insertion between two neighbouring slices

`gker β g` is the transfer kernel with a function `g(V, V', W)` of two neighbouring slices and the
temporal links between them inserted. `integral_insert`: the unnormalised expectation of such a `g`
on the torus of time extent `k + 2` is `∫∫ gker(a, b) K⁽ᵏ⁾(b, a)`, that is `Tr (T_g T^{k+1})`.

The slicing follows `partition_eq_cyclic` and `chain_open_eq` of the vendored corridor
(José Cláudio da Silva Junior, MIT).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackBD

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

variable (G S) in
/-- Two neighbouring slices and the temporal links between them. -/
abbrev Slab := (SConfigG G S × SConfigG G S) × TConfigG G S

/-- The transfer kernel with `g` inserted. -/
def gker (β : ℝ) (g : Slab G S → ℝ) (V V' : SConfigG G S) : ℝ :=
  Real.exp (-(β / 2) * sActionG G V) * Real.exp (-(β / 2) * sActionG G V') *
    ∫ W, Real.exp (-β * tAction V V' W) * g ((V, V'), W) ∂(tHaarG G (S := S))

theorem gker_one (β : ℝ) (V V' : SConfigG G S) : gker β (fun _ => 1) V V' = kernel β V V' := by
  simp [gker, kernel]

theorem integrable_gker {β : ℝ} (hβ : 0 ≤ β) {g : Slab G S → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ z, |g z| ≤ C) (V V' : SConfigG G S) :
    Integrable (fun W => Real.exp (-β * tAction V V' W) * g ((V, V'), W)) (tHaarG G (S := S)) := by
  have hc : Continuous fun W : TConfigG G S => g ((V, V'), W) :=
    hg.comp (continuous_const.prodMk continuous_id)
  refine Integrable.of_bound ((Real.continuous_exp.comp (continuous_const.mul
    (continuous_tAction V V'))).mul hc).aestronglyMeasurable (1 * C)
    (Filter.Eventually.of_forall fun W => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_one_iff.2 (by nlinarith [tAction_nonneg V V' W])) (hC _)
    (abs_nonneg _) zero_le_one

/-- `|g| ≤ C` gives `|gker g| ≤ C · K`. -/
theorem abs_gker_le {β : ℝ} (hβ : 0 ≤ β) {g : Slab G S → ℝ} {C : ℝ} (hC : ∀ z, |g z| ≤ C)
    (V V' : SConfigG G S) : |gker β g V V'| ≤ C * kernel β V V' := by
  unfold gker kernel
  rw [abs_mul, abs_of_pos (by positivity)]
  have h1 : |∫ W, Real.exp (-β * tAction V V' W) * g ((V, V'), W) ∂(tHaarG G (S := S))| ≤
      C * ∫ W, Real.exp (-β * tAction V V' W) ∂(tHaarG G (S := S)) := by
    rw [← integral_const_mul]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_temporal hβ V V').const_mul C)
      (Filter.Eventually.of_forall fun W => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le
  calc _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

theorem abs_gker_le' {β : ℝ} (hβ : 0 ≤ β) {g : Slab G S → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ z, |g z| ≤ C) (V V' : SConfigG G S) : |gker β g V V'| ≤ C :=
  (abs_gker_le hβ hC V V').trans (mul_le_of_le_one_right hC0 (kernel_le_one hβ V V'))

theorem measurable_gker (β : ℝ) {g : Slab G S → ℝ} (hg : Continuous g) :
    Measurable fun p : SConfigG G S × SConfigG G S => gker β g p.1 p.2 := by
  have hT : Continuous fun q : Slab G S => Real.exp (-β * tAction q.1.1 q.1.2 q.2) * g q :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_tAction_full)).mul hg
  have hI : StronglyMeasurable fun p : SConfigG G S × SConfigG G S =>
      ∫ W, Real.exp (-β * tAction p.1 p.2 W) * g ((p.1, p.2), W) ∂(tHaarG G (S := S)) :=
    hT.measurable.stronglyMeasurable.integral_prod_right'
  have h1 : Continuous fun p : SConfigG G S × SConfigG G S => Real.exp (-(β / 2) * sActionG G p.1) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_sAction.comp continuous_fst))
  have h2 : Continuous fun p : SConfigG G S × SConfigG G S => Real.exp (-(β / 2) * sActionG G p.2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_sAction.comp continuous_snd))
  exact (h1.measurable.mul h2.measurable).mul hI.measurable

/-! ## Integrating the temporal links -/

section Cyclic

variable {n : ℕ} [NeZero n]

theorem prod_gker (β : ℝ) (g : ZMod n → Slab G S → ℝ) (V : ZMod n → SConfigG G S) :
    ∏ t, gker β (g t) (V t) (V (t + 1)) = (∏ t, Real.exp (-β * sActionG G (V t))) *
      ∏ t, ∫ W, Real.exp (-β * tAction (V t) (V (t + 1)) W) * g t ((V t, V (t + 1)), W)
        ∂(tHaarG G (S := S)) := by
  unfold gker
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hshift : ∏ t : ZMod n, Real.exp (-(β / 2) * sActionG G (V (t + 1))) =
      ∏ t, Real.exp (-(β / 2) * sActionG G (V t)) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun t => rfl
  rw [hshift, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem integral_sliceWeight_prod (β : ℝ) (g : ZMod n → Slab G S → ℝ) (V : ZMod n → SConfigG G S) :
    ∫ W, sliceWeightG G β (V, W) * ∏ t, g t ((V t, V (t + 1)), W t)
        ∂(Measure.pi fun _ : ZMod n => tHaarG G (S := S)) =
      ∏ t, gker β (g t) (V t) (V (t + 1)) := by
  have hsplit : ∀ W : ZMod n → TConfigG G S,
      sliceWeightG G β (V, W) * ∏ t, g t ((V t, V (t + 1)), W t) =
      (∏ t, Real.exp (-β * sActionG G (V t))) *
        ∏ t, (Real.exp (-β * tAction (V t) (V (t + 1)) (W t)) * g t ((V t, V (t + 1)), W t)) := by
    intro W
    unfold sliceWeightG
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    simp_rw [← Real.exp_add]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit), integral_const_mul,
    integral_fintype_prod_eq_prod
      (fun t w => Real.exp (-β * tAction (V t) (V (t + 1)) w) * g t ((V t, V (t + 1)), w)),
    prod_gker]

/-- The slab at time `t`. -/
def slabAt (U : GaugeConfig G (RTorus n S)) (t : ZMod n) : Slab G S :=
  ((sliceV U t, sliceV U (t + 1)), sliceW U t)

/-- A product of slab functions integrates to the cyclic product of the inserted kernels. -/
theorem integral_slabs {β : ℝ} (hβ : 0 ≤ β) {g : ZMod n → Slab G S → ℝ}
    (hg : ∀ t, Continuous (g t)) {C : ℝ} (hC : ∀ z : ZMod n → Slab G S, |∏ t, g t (z t)| ≤ C) :
    ∫ U, boltz β U * ∏ t, g t (slabAt U t) ∂(haarConfigG G (Site := RTorus n S)) =
      ∫ V, ∏ t, gker β (g t) (V t) (V (t + 1)) ∂(Measure.pi fun _ : ZMod n => sHaarG G (S := S)) := by
  set H : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) → ℝ := fun z =>
    sliceWeightG G β z * ∏ t, g t ((z.1 t, z.1 (t + 1)), z.2 t) with hH
  have hHc : Continuous H := by
    refine (continuous_sliceWeight β).mul (continuous_finsetProd _ fun t _ => (hg t).comp ?_)
    exact (((continuous_apply t).comp continuous_fst).prodMk
      ((continuous_apply (t + 1)).comp continuous_fst)).prodMk
      ((continuous_apply t).comp continuous_snd)
  have hint : Integrable H ((Measure.pi fun _ : ZMod n => sHaarG G (S := S)).prod
      (Measure.pi fun _ : ZMod n => tHaarG G (S := S))) := by
    refine Integrable.of_bound hHc.measurable.aestronglyMeasurable (1 * C)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, hH, abs_mul]
    refine mul_le_mul ?_ (hC fun t => ((z.1 t, z.1 (t + 1)), z.2 t)) (abs_nonneg _) zero_le_one
    unfold sliceWeightG
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (Finset.sum_nonneg fun t _ =>
      add_nonneg (sAction_nonneg _) (tAction_nonneg _ _ _))))
  have h := integral_map (μ := haarConfigG G (Site := RTorus n S)) measurable_slices.aemeasurable
    hHc.measurable.aestronglyMeasurable
  rw [haarConfig_map_slices] at h
  calc _ = ∫ U, H (slicesG G U) ∂(haarConfigG G (Site := RTorus n S)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun U => by
          simp only [hH, boltz_eq_sliceWeight]; rfl)
    _ = _ := h.symm
    _ = _ := integral_prod _ hint
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (integral_sliceWeight_prod β g))

end Cyclic

/-! ## One insertion -/

theorem cyclic_one (β : ℝ) (k : ℕ) (g : Slab G S → ℝ) (a b : SConfigG G S)
    (v : Fin k → SConfigG G S) :
    ∏ t : Fin (k + 2), gker β (if t = 0 then g else fun _ => 1)
        ((Fin.cons a (Fin.cons b v : Fin (k + 1) → SConfigG G S) : Fin (k + 2) → SConfigG G S) t)
        ((Fin.cons a (Fin.cons b v : Fin (k + 1) → SConfigG G S) : Fin (k + 2) → SConfigG G S) (t + 1)) =
      gker β g a b * chain β k (fun _ _ => 1) b v a := by
  set w : Fin (k + 1) → SConfigG G S := Fin.cons b v with hw
  rw [Fin.prod_univ_succ]
  have h0 : ((0 : Fin (k + 2)) + 1) = Fin.succ 0 := by simp
  rw [if_pos rfl, h0, Fin.cons_zero, Fin.cons_succ]
  have hw0 : w 0 = b := by simp [hw]
  have htail : Fin.tail w = v := by simp [hw]
  rw [hw0]
  congr 1
  have h1 : ∀ i : Fin (k + 1), gker β (if i.succ = 0 then g else fun _ => 1)
      ((Fin.cons a w : Fin (k + 2) → SConfigG G S) i.succ)
      ((Fin.cons a w : Fin (k + 2) → SConfigG G S) (i.succ + 1)) =
      kernel β (w i) ((Fin.cons a w : Fin (k + 2) → SConfigG G S) (i.succ + 1)) := fun i => by
    rw [if_neg (Fin.succ_ne_zero i), gker_one, Fin.cons_succ]
  rw [Finset.prod_congr rfl fun i _ => h1 i, Fin.prod_univ_castSucc]
  have h2 : ∀ j : Fin k, ((Fin.cons a w : Fin (k + 2) → SConfigG G S) (j.castSucc.succ + 1)) =
      w j.succ := fun j => by
    rw [Fin.succ_castSucc, Fin.coeSucc_eq_succ, Fin.cons_succ]
  have h3 : ((Fin.cons a w : Fin (k + 2) → SConfigG G S) ((Fin.last k).succ + 1)) = a := by
    rw [Fin.succ_last, Fin.last_add_one, Fin.cons_zero]
  rw [h3, Finset.prod_congr rfl fun j _ => by rw [h2 j]]
  have h4 := chain_open_eq β k (fun _ _ => 1) w a
  simp only [one_mul] at h4
  rw [h4, hw0, htail]
  rfl

omit [∀ k, NeZero (S k)] in
theorem slot0 {k : ℕ} (a : SConfigG G S) (w : Fin (k + 1) → SConfigG G S) :
    (Fin.cons a w : Fin (k + 2) → SConfigG G S) 0 = a := Fin.cons_zero _ _

omit [∀ k, NeZero (S k)] in
theorem slot1 {k : ℕ} (a : SConfigG G S) (w : Fin (k + 1) → SConfigG G S) :
    (Fin.cons a w : Fin (k + 2) → SConfigG G S) (Fin.succ 0) = w 0 := Fin.cons_succ _ _ _

omit [∀ k, NeZero (S k)] in
theorem slot2 {k : ℕ} (a : SConfigG G S) (w : Fin (k + 1) → SConfigG G S) :
    Fin.tail (Fin.cons a w : Fin (k + 2) → SConfigG G S) = w := Fin.tail_cons _ _

/-- The cyclic product as a function of all slices. -/
theorem cyclic_one' (β : ℝ) (k : ℕ) (g : Slab G S → ℝ) (V : Fin (k + 2) → SConfigG G S) :
    ∏ t : Fin (k + 2), gker β (if t = 0 then g else fun _ => 1) (V t) (V (t + 1)) =
      gker β g (V 0) (V (Fin.succ 0)) *
        chain β k (fun _ _ => 1) (V (Fin.succ 0)) (Fin.tail (Fin.tail V)) (V 0) := by
  obtain ⟨a, w, rfl⟩ : ∃ a w, V = Fin.cons a w := ⟨V 0, Fin.tail V, (Fin.cons_self_tail V).symm⟩
  obtain ⟨b, v, rfl⟩ : ∃ b v, w = Fin.cons b v := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
  rw [cyclic_one, slot0, slot1, slot2, Fin.cons_zero, Fin.tail_cons]

theorem measurable_chain_swap (β : ℝ) (k : ℕ) :
    Measurable fun p : SConfigG G S × SConfigG G S × (Fin k → SConfigG G S) =>
      chain β k (fun _ _ => 1) p.2.1 p.2.2 p.1 := by
  have hp : Measurable fun p : SConfigG G S × SConfigG G S × (Fin k → SConfigG G S) =>
      (p.2.1, p.2.2, p.1) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
  have h := (measurable_chain (G := G) (S := S) β k (fun _ _ => (1 : ℝ))
    fun _ => measurable_const).comp hp
  exact h

theorem measurable_gker_fst {k : ℕ} (β : ℝ) {g : Slab G S → ℝ} (hg : Continuous g) :
    Measurable fun p : SConfigG G S × SConfigG G S × (Fin k → SConfigG G S) =>
      gker β g p.1 p.2.1 := by
  have hp : Measurable fun p : SConfigG G S × SConfigG G S × (Fin k → SConfigG G S) =>
      (p.1, p.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h := (measurable_gker β hg).comp hp
  exact h

/-- The cyclic integral with one inserted kernel, slice by slice. -/
theorem integral_cyclic_one {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) {g : Slab G S → ℝ} (hg : Continuous g)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z, |g z| ≤ C) :
    ∫ V : Fin (k + 2) → SConfigG G S, ∏ t : Fin (k + 2),
      gker β (if t = 0 then g else fun _ => 1) (V t) (V (t + 1))
      ∂(Measure.pi fun _ : Fin (k + 2) => sHaarG G (S := S)) =
      ∫ a, ∫ b, gker β g a b * kpowG G β k (b, a) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) := by
  have hch := measurable_chain_swap (G := G) (S := S) β k
  have hgk := measurable_gker_fst (k := k) β hg
  have hbd : ∀ (a b : SConfigG G S) (v : Fin k → SConfigG G S),
      ‖gker β g a b * chain β k (fun _ _ => 1) b v a‖ ≤ C * 1 := fun a b v => by
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (abs_gker_le' hβ hC0 hC a b) ?_ (abs_nonneg _) hC0
    simpa using abs_chain_le hβ zero_le_one k (fun _ _ => (1 : ℝ)) (fun _ _ => by simp) b v a
  rw [integral_congr_ae (Filter.Eventually.of_forall (cyclic_one' β k g)), integral_fin_cons]
  simp only [slot0, slot1, slot2]
  have hint : Integrable (fun p : SConfigG G S × (Fin (k + 1) → SConfigG G S) =>
      gker β g p.1 (p.2 0) * chain β k (fun _ _ => 1) (p.2 0) (Fin.tail p.2) p.1)
      ((sHaarG G (S := S)).prod (Measure.pi fun _ : Fin (k + 1) => sHaarG G (S := S))) := by
    have ht : Measurable fun w : Fin (k + 1) → SConfigG G S => Fin.tail w :=
      measurable_pi_lambda _ fun j => measurable_pi_apply j.succ
    have hm : Measurable fun p : SConfigG G S × (Fin (k + 1) → SConfigG G S) =>
        (p.1, p.2 0, Fin.tail p.2) :=
      measurable_fst.prodMk (((measurable_pi_apply 0).comp measurable_snd).prodMk
        (ht.comp measurable_snd))
    exact Integrable.of_bound ((hgk.mul hch).comp hm).aestronglyMeasurable (C * 1)
      (Filter.Eventually.of_forall fun p => hbd _ _ _)
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  show ∫ w : Fin (k + 1) → SConfigG G S,
    gker β g a (w 0) * chain β k (fun _ _ => 1) (w 0) (Fin.tail w) a
      ∂(Measure.pi fun _ : Fin (k + 1) => sHaarG G (S := S)) = _
  rw [integral_fin_cons]
  have e3 : ∀ p : SConfigG G S × (Fin k → SConfigG G S),
      gker β g a ((Fin.cons p.1 p.2 : Fin (k + 1) → SConfigG G S) 0) *
        chain β k (fun _ _ => 1) ((Fin.cons p.1 p.2 : Fin (k + 1) → SConfigG G S) 0)
          (Fin.tail (Fin.cons p.1 p.2 : Fin (k + 1) → SConfigG G S)) a =
      gker β g a p.1 * chain β k (fun _ _ => 1) p.1 p.2 a := fun p => by
    simp only [Fin.cons_zero, Fin.tail_cons]
  simp only [e3]
  have hint2 : Integrable (fun p : SConfigG G S × (Fin k → SConfigG G S) =>
      gker β g a p.1 * chain β k (fun _ _ => 1) p.1 p.2 a)
      ((sHaarG G (S := S)).prod (Measure.pi fun _ : Fin k => sHaarG G (S := S))) :=
    Integrable.of_bound ((hgk.mul hch).comp measurable_prodMk_left).aestronglyMeasurable (C * 1)
      (Filter.Eventually.of_forall fun p => hbd _ _ _)
  rw [integral_prod _ hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  show ∫ v : Fin k → SConfigG G S, gker β g a b * chain β k (fun _ _ => 1) b v a
    ∂(Measure.pi fun _ : Fin k => sHaarG G (S := S)) = _
  rw [integral_const_mul,
    integral_chain hβ zero_le_one k _ (fun _ => measurable_const) (fun _ _ => by simp), wk_one]

/-- **One insertion as a trace.** -/
theorem integral_insert {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) {g : Slab G S → ℝ} (hg : Continuous g)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z, |g z| ≤ C) :
    ∫ U, boltz β U * g (slabAt U 0) ∂(haarConfigG G (Site := RTorus (k + 2) S)) =
      ∫ a, ∫ b, gker β g a b * kpowG G β k (b, a) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) := by
  have hprod : ∀ z : ZMod (k + 2) → Slab G S,
      ∏ t, (if t = 0 then g else fun _ => 1) (z t) = g (z 0) := fun z => by
    rw [Finset.prod_eq_single 0 (fun t _ ht => by rw [if_neg ht]) (fun h => absurd (Finset.mem_univ _) h),
      if_pos rfl]
  have h := integral_slabs (n := k + 2) hβ (g := fun t => if t = 0 then g else fun _ => 1)
    (fun t => by split_ifs <;> [exact hg; exact continuous_const]) (C := C)
    (fun z => by rw [hprod]; exact hC _)
  simp only [hprod] at h
  rw [h]
  exact integral_cyclic_one hβ k hg hC0 hC

end YangMills.TrackBD

#print axioms YangMills.TrackBD.integral_insert
