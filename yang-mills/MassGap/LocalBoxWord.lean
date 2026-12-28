import MassGap.LocalBoxTorus

/-! # Words of insertions in unit cells

A smeared word with a test of compact support reads only links in a fixed number of unit cells
around the origin, at every spacing and period (`word_reads`). Its reflection and its translate by
`s` physical units read the cells around the origin and around time `s`. The Wilson law is
invariant under the time reflection (`integral_mirror`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset Filter Function
open YangMills.Transfer
open scoped ComplexConjugate

variable {g : GaugeGroup}

/-! ## Reading sets under reflection and translation -/

section Move
variable {P D : ℕ+}

/-- `F` depends only on the links of the cells in `Y`. -/
def ReadsCells {β : Type*} (P D : ℕ+) (Y : Finset (Site P)) (F : Configuration g (P * D) → β) :
    Prop := ∀ U V : Configuration g (P * D), (∀ e, linkCell P D e ∈ Y → U e = V e) → F U = F V

theorem valInt (x : Site (P * D)) (a : Axis) :
    x a = (((x a).valMinAbs : ℤ) : ZMod (P * D : ℕ+).val) := (ZMod.coe_valMinAbs _).symm

theorem cast_shift {n : ℕ} (z : ZMod n) (d s : ℕ) :
    z + ((s * d : ℕ) : ZMod n) = ((z.valMinAbs + d * s : ℤ) : ZMod n) := by
  push_cast [ZMod.coe_valMinAbs]; ring

theorem cast_neg_sub {n : ℕ} (z : ZMod n) (ε : ℤ) :
    -z - (ε : ZMod n) = ((-z.valMinAbs - ε : ℤ) : ZMod n) := by
  push_cast [ZMod.coe_valMinAbs]; ring

theorem cell_translate (x : Site (P * D)) (s : ℕ) :
    cellOf P D (x + timeStep _ ((s * D : ℕ) : ZMod (P * D : ℕ+).val)) =
      cellOf P D x + timeCell P s := by
  funext a
  have hD : ((D : ℕ) : ℤ) ≠ 0 := by exact_mod_cast D.ne_zero
  rw [Pi.add_apply, cell_intCast x a (valInt x a)]
  by_cases ha : a = timeAxis
  · subst ha
    rw [cell_intCast _ timeAxis (t := (x timeAxis).valMinAbs + (D : ℕ) * s) (by
      rw [Pi.add_apply, timeStep, Pi.single_eq_same]; exact cast_shift _ _ _), Int.add_mul_ediv_left _ _ hD, timeCell,
      Pi.single_eq_same]
    push_cast; rfl
  · rw [cell_intCast _ a (t := (x a).valMinAbs) (by
      rw [Pi.add_apply, timeStep, Pi.single_eq_of_ne ha, add_zero, ZMod.coe_valMinAbs]), timeCell,
      Pi.single_eq_of_ne ha, add_zero]

theorem reads_translate {β : Type*} {F : Configuration g (P * D) → β} {r : ℕ}
    (hF : ReadsCells P D (ball 0 r) F) (s : ℕ) :
    ReadsCells P D (ball (timeCell P s) r) fun U =>
      F (translate (timeStep _ ((s * D : ℕ) : ZMod (P * D : ℕ+).val)) U) := fun U V h =>
  hF _ _ fun e he => h (e.1 + _, e.2) (by
    show cellOf P D _ ∈ _
    rw [cell_translate]
    refine mem_ball.2 fun a => ?_
    have := mem_ball.1 he a
    unfold cdist at this ⊢
    rw [Pi.add_apply, add_sub_cancel_right]
    rwa [Pi.zero_apply, sub_zero] at this)

/-- Reflection moves cells to within one cell of the reflected one. -/
theorem reads_mirror {β : Type*} {F : Configuration g (P * D) → β} {r : ℕ}
    (hF : ReadsCells P D (ball 0 r) F) :
    ReadsCells P D (ball 0 (r + 2)) fun U => F (timeMirrorLinks U) := fun U V h => by
  have hD : (0 : ℤ) < (D : ℕ) := by exact_mod_cast D.pos
  have key : ∀ (x y : Site (P * D)) (a : Axis) (t : ℤ) (ε : ℤ), 0 ≤ ε → ε ≤ 1 →
      x a = (t : ZMod (P * D : ℕ+).val) → y a = ((-t - ε : ℤ) : ZMod (P * D : ℕ+).val) →
      cdist (cellOf P D x a) 0 ≤ r → cdist (cellOf P D y a) 0 ≤ r + 2 := by
    intro x y a t ε h0 h1 hx hy hr
    have c1 : cellOf P D y a - -(cellOf P D x a) =
        (((-t - ε) / (D : ℕ) + t / (D : ℕ) : ℤ) : ZMod P.val) := by
      rw [cell_intCast y a hy, cell_intCast x a hx]; push_cast; ring
    have b1 := Int.mul_ediv_add_emod t (D : ℕ)
    have b2 := Int.mul_ediv_add_emod (-t - ε) (D : ℕ)
    have b3 := Int.emod_nonneg t hD.ne'
    have b4 := Int.emod_lt_of_pos t hD
    have b5 := Int.emod_nonneg (-t - ε) hD.ne'
    have b6 := Int.emod_lt_of_pos (-t - ε) hD
    set q := (-t - ε) / (D : ℕ) + t / (D : ℕ) with hq
    have b7 : ((D : ℕ) : ℤ) * q = -ε - t % (D : ℕ) - (-t - ε) % (D : ℕ) := by
      rw [hq, mul_add]; linarith
    have b8 : -3 < q := by nlinarith
    have b9 : q ≤ 0 := by nlinarith
    have c2 := (cdist_le_of_eq c1).trans (by omega : q.natAbs ≤ 2)
    have c3 : cdist (-(cellOf P D x a)) 0 = cdist (cellOf P D x a) 0 := by
      unfold cdist; rw [sub_zero, sub_zero, ZMod.natAbs_valMinAbs_neg]
    have := cdist_triangle (cellOf P D y a) (-(cellOf P D x a)) 0
    omega
  refine hF _ _ fun e he => ?_
  have he' := fun a => mem_ball.1 he a
  unfold timeMirrorLinks
  by_cases h3 : e.2 = timeAxis
  · rw [if_pos h3, if_pos h3]
    congr 1
    refine h _ (mem_ball.2 fun a => ?_)
    by_cases ha : a = timeAxis
    · refine key e.1 _ a _ 1 (by norm_num) le_rfl (valInt _ _) ?_ (he' a)
      simp only [timeMirror, Pi.sub_apply, ha, if_true, h3, Pi.single_eq_same]
      exact (by rw [Int.cast_one] : _ = -e.1 timeAxis - ((1 : ℤ) : ZMod _)).trans (cast_neg_sub _ 1)
    · have : cellOf P D (timeMirror e.1 - Pi.single e.2 1) a = cellOf P D e.1 a := by
        unfold cellOf
        rw [Pi.sub_apply, h3, Pi.single_eq_of_ne ha, sub_zero, timeMirror, if_neg ha]
      show cdist (cellOf P D _ a) _ ≤ _
      rw [this]; exact (he' a).trans (by omega)
  · rw [if_neg h3, if_neg h3]
    refine h _ (mem_ball.2 fun a => ?_)
    by_cases ha : a = timeAxis
    · refine key e.1 _ a _ 0 le_rfl zero_le_one (valInt _ _) ?_ (he' a)
      simp only [timeMirror, ha, if_true]
      exact (by rw [Int.cast_zero, sub_zero] : _ = -e.1 timeAxis - ((0 : ℤ) : ZMod _)).trans
        (cast_neg_sub _ 0)
    · have : cellOf P D (timeMirror e.1) a = cellOf P D e.1 a := by simp [cellOf, timeMirror, ha]
      show cdist (cellOf P D _ a) _ ≤ _
      rw [this]; exact (he' a).trans (by omega)

end Move

/-! ## Words -/

variable {C : WilsonFamily g}

theorem exists_coord_bound {n : ℕ} (f : WilsonFamily.SeparatedTest n) :
    ∃ R : ℕ, ∀ z, f z ≠ 0 → ∀ i a, |z i a| < R := by
  have h : ∀ i : Fin n, ∀ a : Axis, ∃ R : ℝ, ∀ z ∈ tsupport f, |z i a| ≤ R := fun i a => by
    have hc : Continuous fun z : Points n => z i a :=
      (PiLp.continuous_apply 2 _ a).comp (PiLp.continuous_apply 2 _ i)
    exact f.hasCompactSupport.isCompact.exists_bound_of_continuousOn hc.continuousOn
  choose R hR using h
  obtain ⟨M, hM⟩ := (Set.finite_range fun q : Fin n × Axis => R q.1 q.2).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt M
  exact ⟨m, fun z hz i a => ((hR i a z (subset_tsupport _ hz)).trans (hM ⟨(i, a), rfl⟩)).trans_lt hm⟩

/-- One stencil bound in every direction for finitely many tokens. -/
theorem exists_box_stencil (reg : WilsonRegularity C) {n : ℕ} (v : Fin n → C.Token) :
    ∃ k : ℕ, ∀ i, ∀ N p (x : Site (side C N p)) (U V : Configuration g (side C N p)),
      (∀ e : Site (side C N p) × Axis, (∀ a, ∃ z : ℤ, |z| ≤ k ∧ e.1 a = (z : ZMod _) + x a) →
        U e = V e) → C.insertion N p (v i) x U = C.insertion N p (v i) x V := by
  choose st hst using fun i => reg.localSupport (v i)
  refine ⟨Finset.univ.sup fun i => (st i).sup fun z => Finset.univ.sup fun a => (z a).natAbs,
    fun i N p x U V h => ?_⟩
  refine hst i N p x U V fun e he _ => h e fun a => ?_
  obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 he
  refine ⟨z a, ?_, by rw [← hze]; rfl⟩
  rw [Int.abs_eq_natAbs]
  have h1 : (z a).natAbs ≤ Finset.univ.sup fun a => (z a).natAbs :=
    Finset.le_sup (f := fun a => (z a).natAbs) (Finset.mem_univ a)
  have h2 := Finset.le_sup (f := fun z : Axis → ℤ => Finset.univ.sup fun a => (z a).natAbs) hz
  have h3 := Finset.le_sup (f := fun i => (st i).sup fun z => Finset.univ.sup fun a => (z a).natAbs)
    (Finset.mem_univ i)
  exact_mod_cast h1.trans (h2.trans h3)

/-- **A word reads finitely many unit cells**, the same ones at every small spacing. -/
theorem word_reads (reg : WilsonRegularity C) {n : ℕ} (v : Fin n → C.Token)
    (f : WilsonFamily.SeparatedTest n) : ∃ r : ℕ, ∀ᶠ N : ℕ in atTop, ∀ p,
      ReadsCells (C.period p) (C.denominator N) (ball 0 r) (word C N p v f) := by
  obtain ⟨R, hR⟩ := exists_coord_bound f
  obtain ⟨k, hk⟩ := exists_box_stencil reg v
  refine ⟨R + 2, ?_⟩
  filter_upwards [C.denominatorStrict.tendsto_atTop.eventually_ge_atTop k] with N hN p U V h
  have hD : (0 : ℤ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
  have hDr : (0 : ℝ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
  unfold word
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f (pts C N p x) = 0
  · rw [hx, zero_mul, zero_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ => hk i N p (x i) U V fun e he => h e ?_
  refine mem_ball.2 fun a => ?_
  obtain ⟨z, hz, hze⟩ := he a
  have h1 := hR _ hx i a
  have h2 : (pts C N p x i) a = C.mesh N * ((x i a).valMinAbs : ℝ) := rfl
  rw [h2, WilsonFamily.mesh, inv_mul_eq_div, abs_div, abs_of_pos hDr, div_lt_iff₀ hDr] at h1
  set τ := (x i a).valMinAbs with hτ
  have h3 : |τ| < R * (C.denominator N : ℕ) := by
    rw [← Int.cast_abs] at h1; exact_mod_cast h1
  have h4 : e.1 a = ((z + τ : ℤ) : ZMod (C.period p * C.denominator N : ℕ+).val) := by
    rw [hze, Int.cast_add, hτ, ZMod.coe_valMinAbs]
  show cdist (cellOf _ _ e.1 a) ((0 : Site (C.period p)) a) ≤ _
  rw [cell_intCast e.1 a h4]
  refine (cdist_le_of_eq (sub_zero _)).trans ?_
  have hz' : |z| ≤ (C.denominator N : ℕ) := hz.trans (by exact_mod_cast hN)
  obtain ⟨z1, z2⟩ := abs_le.1 hz'
  obtain ⟨t1, t2⟩ := abs_lt.1 h3
  have u1 : -((R : ℤ) + 2) ≤ (z + τ) / (C.denominator N : ℕ) := by
    rw [Int.le_ediv_iff_mul_le hD]; nlinarith
  have u2 : (z + τ) / (C.denominator N : ℕ) < (R : ℤ) + 2 := by
    rw [Int.ediv_lt_iff_lt_mul hD]; nlinarith
  omega

/-! ## Reflection invariance of the Wilson law -/

section Mirror
variable {l : ℕ+}

theorem timeMirror_timeMirror (x : Site l) : timeMirror (timeMirror x) = x := by
  funext i; by_cases h : i = timeAxis <;> simp [timeMirror, h]

/-- The link whose variable, or its inverse, the reflection reads. -/
def mirrorLink (l : ℕ+) : (Site l × Axis) ≃ (Site l × Axis) where
  toFun e := if e.2 = timeAxis then (timeMirror e.1 - Pi.single e.2 1, e.2) else (timeMirror e.1, e.2)
  invFun e := if e.2 = timeAxis then (timeMirror e.1 - Pi.single e.2 1, e.2) else (timeMirror e.1, e.2)
  left_inv e := by
    obtain ⟨x, i⟩ := e
    by_cases h : i = timeAxis
    · subst h
      simp only [if_true]
      refine Prod.ext (funext fun a => ?_) rfl
      by_cases ha : a = timeAxis
      · subst ha; simp [timeMirror]
      · simp [timeMirror, ha]
    · simp only [if_neg h, timeMirror_timeMirror]
  right_inv e := by
    obtain ⟨x, i⟩ := e
    by_cases h : i = timeAxis
    · subst h
      simp only [if_true]
      refine Prod.ext (funext fun a => ?_) rfl
      by_cases ha : a = timeAxis
      · subst ha; simp [timeMirror]
      · simp [timeMirror, ha]
    · simp only [if_neg h, timeMirror_timeMirror]

theorem timeMirrorLinks_eq (U : Configuration g l) (e : Site l × Axis) :
    timeMirrorLinks U e = if e.2 = timeAxis then (U (mirrorLink l e))⁻¹ else U (mirrorLink l e) := by
  unfold timeMirrorLinks mirrorLink
  by_cases h : e.2 = timeAxis <;> simp [h]

/-- Haar probability on a compact group is invariant under inversion. -/
theorem isInvInvariant_of_compact {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] (h : Measure G)
    [IsProbabilityMeasure h] [h.IsHaarMeasure] : h.IsInvInvariant := by
  haveI r : h.IsMulRightInvariant := ⟨fun x => by
    haveI : IsProbabilityMeasure (h.map (· * x)) :=
      Measure.isProbabilityMeasure_map (measurable_mul_const x).aemeasurable
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  haveI : IsProbabilityMeasure h.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  haveI : h.inv.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior _ Set.univ
    isCompact_univ (by simp) (by simp) (by simp)
  exact ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

theorem measurePreserving_mirror (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] : MeasurePreserving (timeMirrorLinks (g := g) (l := l))
      (Measure.pi fun _ : Site l × Axis => haar) (Measure.pi fun _ : Site l × Axis => haar) := by
  haveI := secondCountable_image g
  haveI := compactSpace_image g
  haveI : haar.IsInvInvariant := isInvInvariant_of_compact haar
  have h1 := measurePreserving_piCongrLeft (fun _ : Site l × Axis => haar) (mirrorLink l).symm
  have h2 : MeasurePreserving (fun (U : Configuration g l) e =>
      (if e.2 = timeAxis then (fun x : g.image => x⁻¹) else id) (U e))
      (Measure.pi fun _ : Site l × Axis => haar) (Measure.pi fun _ : Site l × Axis => haar) := by
    refine measurePreserving_pi _ _ fun e => ?_
    split_ifs
    · exact Measure.measurePreserving_inv haar
    · exact MeasurePreserving.id _
  have h3 := h2.comp h1
  have e : timeMirrorLinks (g := g) (l := l) = (fun (U : Configuration g l) (e : Site l × Axis) =>
      (if e.2 = timeAxis then (fun x : g.image => x⁻¹) else id) (U e)) ∘
        ⇑(MeasurableEquiv.piCongrLeft (fun _ => g.image) (mirrorLink l).symm) := by
    funext U e
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => g.image) (mirrorLink l).symm U
      (mirrorLink l e)
    rw [Equiv.symm_apply_apply] at h
    rw [timeMirrorLinks_eq, Function.comp_apply, h]
    split_ifs <;> rfl
  rw [e]; exact h3

/-- Real part of the trace, as a function on the group. -/
def reTr (x : g.image) : ℝ := x.val.val.trace.re

theorem reTr_mul_comm (x y : g.image) : reTr (x * y) = reTr (y * x) := by
  show (Matrix.trace (x.val.val * y.val.val)).re = (Matrix.trace (y.val.val * x.val.val)).re
  rw [Matrix.trace_mul_comm]

theorem reTr_inv (x : g.image) : reTr x⁻¹ = reTr x := by
  show (Matrix.trace (star x.val.val)).re = (Matrix.trace x.val.val).re
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem plaqTerm_eq (p : Site l × Directions) (U : Configuration g l) :
    plaqTerm p U = 1 - reTr (plaquette U p.1 p.2.val.1 p.2.val.2) / ((g.n + 1 : ℕ) : ℝ) := rfl

theorem energy_mirror (U : Configuration g l) : wilsonEnergy (timeMirrorLinks U) = wilsonEnergy U := by
  let σ : (Site l × Directions) ≃ (Site l × Directions) :=
    { toFun := fun p => if p.2.val.2 = timeAxis then (timeMirror p.1 - Pi.single timeAxis 1, p.2)
        else (timeMirror p.1, p.2)
      invFun := fun p => if p.2.val.2 = timeAxis then (timeMirror p.1 - Pi.single timeAxis 1, p.2)
        else (timeMirror p.1, p.2)
      left_inv := fun p => by
        by_cases h : p.2.val.2 = timeAxis
        · simp only [h, if_true]
          refine Prod.ext (funext fun a => ?_) rfl
          by_cases ha : a = timeAxis
          · subst ha; simp [timeMirror]
          · simp [timeMirror, ha]
        · simp only [if_neg h, timeMirror_timeMirror]
      right_inv := fun p => by
        by_cases h : p.2.val.2 = timeAxis
        · simp only [h, if_true]
          refine Prod.ext (funext fun a => ?_) rfl
          by_cases ha : a = timeAxis
          · subst ha; simp [timeMirror]
          · simp [timeMirror, ha]
        · simp only [if_neg h, timeMirror_timeMirror] }
  rw [energy_eq, energy_eq]
  refine Fintype.sum_equiv σ _ _ fun p => ?_
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  dsimp only at hij
  have hi : i ≠ timeAxis := fun h => by
    rw [h] at hij; exact absurd hij (not_lt.2 (Fin.le_last j))
  have mi : ∀ y : Site l, timeMirror (y + Pi.single i 1) = timeMirror y + Pi.single i 1 := fun y => by
    funext a
    by_cases ha : a = timeAxis
    · subst ha; simp [timeMirror, Pi.single_eq_of_ne (Ne.symm hi)]
    · simp [timeMirror, ha]
  rw [plaqTerm_eq, plaqTerm_eq]
  congr 2
  by_cases hj : j = timeAxis
  · subst hj
    have eσ : σ (x, ⟨⟨i, timeAxis⟩, hij⟩) =
        (timeMirror x - Pi.single timeAxis 1, ⟨⟨i, timeAxis⟩, hij⟩) := by
      simp only [σ, Equiv.coe_fn_mk, if_true]
    rw [eσ]
    set y := timeMirror x - Pi.single timeAxis 1 with hy
    have e1 : timeMirror x = y + Pi.single timeAxis 1 := by rw [hy, sub_add_cancel]
    have e2 : timeMirror (x + Pi.single timeAxis 1) = y := by
      funext a
      by_cases ha : a = timeAxis
      · subst ha; simp [timeMirror, hy]; ring
      · simp [timeMirror, hy, ha]
    have e3 : timeMirror (x + Pi.single i 1) - Pi.single timeAxis 1 = y + Pi.single i 1 := by
      rw [mi, hy]; abel
    have L : plaquette (timeMirrorLinks U) x i timeAxis =
        U (y + Pi.single timeAxis 1, i) * ((U (y + Pi.single i 1, timeAxis))⁻¹ *
          ((U (y, i))⁻¹ * U (y, timeAxis))) := by
      unfold plaquette timeMirrorLinks
      simp only [if_neg hi, if_true, inv_inv, e2, e3]
      rw [e1]
      simp only [add_sub_cancel_right]
    show reTr (plaquette (timeMirrorLinks U) x i timeAxis) = reTr (plaquette U y i timeAxis)
    rw [L, ← reTr_inv (plaquette U y i timeAxis)]
    unfold plaquette
    simp only [mul_inv_rev, inv_inv]
    rw [show U (y, timeAxis) * U (y + Pi.single timeAxis 1, i) * (U (y + Pi.single i 1, timeAxis))⁻¹ *
      (U (y, i))⁻¹ = U (y, timeAxis) * (U (y + Pi.single timeAxis 1, i) *
        ((U (y + Pi.single i 1, timeAxis))⁻¹ * (U (y, i))⁻¹)) by simp only [mul_assoc],
      reTr_mul_comm (U (y, timeAxis))]
    simp only [mul_assoc]
  · have eσ : σ (x, ⟨⟨i, j⟩, hij⟩) = (timeMirror x, ⟨⟨i, j⟩, hij⟩) := by
      simp only [σ, Equiv.coe_fn_mk, if_neg hj]
    rw [eσ]
    have mj : timeMirror (x + Pi.single j 1) = timeMirror x + Pi.single j 1 := by
      funext a
      by_cases ha : a = timeAxis
      · subst ha; simp [timeMirror, Pi.single_eq_of_ne (Ne.symm hj)]
      · simp [timeMirror, ha]
    show reTr (plaquette (timeMirrorLinks U) x i j) = reTr (plaquette U (timeMirror x) i j)
    unfold plaquette timeMirrorLinks
    simp only [if_neg hi, if_neg hj, mi, mj]

end Mirror

end YangMills.LocalBox
