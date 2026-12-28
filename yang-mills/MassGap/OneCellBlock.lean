import MassGap.OneCell
import MassGap.AnyUnitTiles
import MassGap.GradedDefectMix

/-! # One label: the path clause in cells of any size

**The mass gap is not proved.** The clause (`StepsDown`, `Joins`) is asked for one weight per label: the sum of the densities of the sectors with that
label (`labelWeight`). Sectors with the same label are not compared.

* `slabs_of_steps`: two far slabs are nearly independent in total variation, for any weight on a torus of `Q` cells;
* `labelWeight`, `labelSplit`: the weight of a label and its Markov property;
* `block_tv_of_paths`: two opposite slices are nearly independent in the block of a label. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.OneCell
open MeasureTheory Filter Finset BoxBridge
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox YangMills.Ultra YangMills.Defect
open scoped Topology

/-! ## Two far slabs -/

section Slab
variable {T X : Type*} [Fintype T] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {Q : ℕ+} {cell : T → Site Q}

/-- The number of single updates. -/
def updates (Q R q : ℕ) : ℕ := Q ^ 4 * sweeps R q

/-- The error for typical boundary conditions. -/
def pathError (Q R : ℕ) (δ K : ℝ) (q : ℕ) : ℝ := (4 * (Q : ℝ) ^ 4 + 2 * K * Real.exp δ) * Real.exp (-(boxRate R δ * q))

/-- The factor of the probability of a bad path. It does not depend on the density bound. -/
def slipFactor (Q R : ℕ) (K : ℝ) (q : ℕ) : ℝ := 2 * updates Q R q * K + 4

theorem slipFactor_nonneg (Q R : ℕ) {K : ℝ} (hK : 0 ≤ K) (q : ℕ) : 0 ≤ slipFactor Q R K q := by unfold slipFactor; positivity

/-- The factor of the probability of an exceptional boundary condition. It depends on the torus in cells and on the density bound, not on the spacing. -/
def rareFactor (Q R : ℕ) (M : ℝ) (q : ℕ) : ℝ := 4 * M * updates Q R q * (2 * M) ^ updates Q R q

theorem rareFactor_nonneg (Q R : ℕ) {M : ℝ} (hM : 1 ≤ M) (q : ℕ) : 0 ≤ rareFactor Q R M q := by
  have : 0 ≤ M := by linarith
  unfold rareFactor; positivity

/-- **Two far slabs are nearly independent in total variation**, from the path clause for typical boundary conditions. -/
theorem slabs_of_steps {w : Weight T μ} {G : Set (T → X)} (hG : MeasurableSet G) {R : ℕ}
    (s : ∀ i : Site Q, Split cell w.toFun (ball i R) (thick (ball i R))) {c : (T → X) → (T → X) → ℝ} (hc : Charge c) {δ M τ η K : ℝ} (hδ : 0 < δ)
    (hM : 1 ≤ M) (hτ : 0 ≤ τ) (hK : 0 ≤ K) (h : StepsDown μ cell w.toFun (fun i : Site Q => ball i R) G c δ M τ)
    (hq : w.meanR (Gᶜ.indicator fun _ => 1) ≤ η) {q t : ℕ} (qt : q ≤ t) (J : Joins cell w {e | cdist (cell e timeAxis) 0 ≤ q} c K M τ)
    {H : (T → X) → (T → X) → ℂ} (j : Joint H) {A : Finset (Site Q)} (far : ∀ z ∈ A, t ≤ cdist (z timeAxis) 0)
    (hA : ∀ U U' V : T → X, (∀ e, cell e ∈ A → U e = U' e) → H U V = H U' V)
    (hY : ∀ U V V' : T → X, (∀ e, cell e ∈ timeSlab Q 0 0 → V e = V' e) → H U V = H U V') :
    ‖(w.mean fun U => H U U) - w.mean fun U => w.mean (H U)‖ ≤ pathError Q R δ K q + slipFactor Q R K q * τ + rareFactor Q R M q * η := by
  have hn : (0 : ℝ) < Fintype.card (Site Q) := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Site Q) : ℝ) = (Q : ℝ) ^ 4 := by rw [cells_card]; push_cast; rfl
  have hk : Fintype.card (Site Q) * sweeps R q = updates Q R q := by rw [cells_card]; rfl
  set n : ℝ := (Fintype.card (Site Q) : ℝ) with hndef
  set m := sweeps R q with hmdef
  set k := Fintype.card (Site Q) * m with hkdef
  have hsub : ∀ i : Site Q, ball i R ⊆ thick (ball i R) := fun i => subset_thick _
  obtain ⟨b1, b2⟩ := sweeps_bounds R q hδ
  have e1 : Real.exp (-(δ / n)) ^ k = Real.exp (-(δ * m)) := by
    rw [← Real.exp_nat_mul]; congr 1; rw [hkdef, Nat.cast_mul, ← hndef]; field_simp
  have c1 : (1 : ℝ) ≤ (1 + growth R / n) ^ k := one_le_pow₀ (by linarith [div_nonneg (growth_pos R).le hn.le])
  have e2 : (1 + growth R / n) ^ k ≤ Real.exp (growth R * m) := by
    calc _ ≤ Real.exp (growth R / n) ^ k := by
          refine pow_le_pow_left₀ (by have := growth_pos R; positivity) ?_ _
          linarith [Real.add_one_le_exp (growth R / n)]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; rw [hkdef, Nat.cast_mul, ← hndef]; field_simp
  have ψ0 : ∀ (r : ℕ) (z : Site Q), 0 ≤ ψslab r z := fun r z => (Real.exp_pos _).le
  have hsum : ∀ r : ℕ, q ≤ r → ∑ z ∈ timeSlab Q 0 0, ψslab r z ≤ (Q : ℝ) ^ 4 * Real.exp (-q) := fun r hr => by
    have h2 : ∀ z ∈ timeSlab Q 0 0, ψslab r z ≤ Real.exp (-q) := fun z hz => Real.exp_le_exp.2 (by
      have h' : cdist (z timeAxis) 0 = 0 := by simpa using mem_timeSlab.1 hz
      have : (q : ℝ) ≤ r := by exact_mod_cast hr
      rw [h', Nat.cast_zero]; linarith)
    calc _ ≤ ∑ _z ∈ timeSlab Q 0 0, Real.exp (-(q : ℝ)) := sum_le_sum h2
      _ = #(timeSlab Q 0 0) * Real.exp (-(q : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have := card_le_univ (timeSlab Q 0 0); rw [cells_card] at this; exact_mod_cast this) (Real.exp_pos _).le
  -- both cones
  have both : ∀ r : ℕ, q ≤ r → (∑ z ∈ timeSlab Q 0 0, ψslab r z) * (1 + growth R / n) ^ k ≤ (Q : ℝ) ^ 4 * Real.exp (-(boxRate R δ * q)) := fun r hr => by
    calc _ ≤ (Q : ℝ) ^ 4 * Real.exp (-q) * Real.exp (growth R * m) := mul_le_mul (hsum r hr) e2 (by linarith) (by positivity)
      _ = (Q : ℝ) ^ 4 * (Real.exp (-q) * Real.exp (growth R * m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by positivity)
  have p1 := diag_cone hsub s (ψ0 t) (growth_pos R).le (step_of_slow (ψ0 t) (ψslab_slow t)) (fun z hz => Real.one_le_exp (by
    have : (t : ℝ) ≤ cdist (z timeAxis) 0 := by exact_mod_cast far z hz
    linarith)) k _ j hA hY
  have p1' : ‖(w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U) - w.mean fun U => H U U‖ ≤
      2 * ((Q : ℝ) ^ 4 * Real.exp (-(boxRate R δ * q))) := by
    refine p1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (both t qt)) (by norm_num)
    exact mul_le_mul_of_nonneg_left (by linarith) (sum_nonneg fun z _ => ψ0 t z)
  have p2 := joint_of_paths s hsub hG hc hM hτ h hq J j k (b := 2 * ((Q : ℝ) ^ 4 * Real.exp (-(boxRate R δ * q)))) fun W U V hUV => by
    refine (cone_value hsub s (U := U) (V := V) (Z := univ.filter fun z : Site Q => cdist (z timeAxis) 0 ≤ q)
      (fun e he => hUV e (mem_filter.1 he).2) (ψ0 q) (fun z hz => Real.one_le_exp (by
        have : q < cdist (z timeAxis) 0 := by simpa using hz
        have : (q : ℝ) ≤ cdist (z timeAxis) 0 := by exact_mod_cast this.le
        linarith)) (growth_pos R).le (step_of_slow (ψ0 q) (ψslab_slow q)) zero_le_one k (timeSlab Q 0 0) (j.obs w W) (hY W) (j.le W)).trans ?_
    rw [mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (both q le_rfl) (by norm_num)
  have l1 : lip (Fintype.card (Site Q)) δ τ k ≤ 2 * (Real.exp δ * Real.exp (-(boxRate R δ * q))) + 2 * τ * k := by
    refine (lip_le (Fintype.card (Site Q)) hδ.le hτ k).trans ?_
    rw [← hndef, e1]; linarith
  have l2 := mul_le_mul_of_nonneg_right l1 hK
  have fin : pathError Q R δ K q + slipFactor Q R K q * τ + rareFactor Q R M q * η = 2 * ((Q : ℝ) ^ 4 * Real.exp (-(boxRate R δ * q))) +
      ((2 * (Real.exp δ * Real.exp (-(boxRate R δ * q))) + 2 * τ * k) * K + 2 * (M * (2 * η * k * (2 * M) ^ k)) + 4 * τ +
        2 * ((Q : ℝ) ^ 4 * Real.exp (-(boxRate R δ * q)))) := by
    unfold pathError slipFactor rareFactor; rw [← hk]; ring
  rw [fin]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (w.mean fun U => ((avg fun i => (s i).map w) ^ k) (j.obs w U) U) _).trans ?_
  rw [norm_sub_rev]
  linarith

end Slab

/-! ## The weight of one label -/

/-- A sum of weights with the same inner factor has the Markov property. -/
def splitSum {T X Q K : Type*} [DecidableEq Q] [MeasurableSpace X] {cell : T → Q} {D D' : Finset Q} (I : Finset K) {w : K → (T → X) → ℝ}
    (s : ∀ k, Split cell (w k) D D') (k₀ : K) (same : ∀ k, (s k).inner = (s k₀).inner) : Split cell (fun U => ∑ k ∈ I, w k U) D D' where
  inner := (s k₀).inner
  outer U := ∑ k ∈ I, (s k).outer U
  inner_meas := (s k₀).inner_meas
  outer_meas := Finset.measurable_sum _ fun k _ => (s k).outer_meas
  inner_nonneg := (s k₀).inner_nonneg
  outer_nonneg U := sum_nonneg fun k _ => (s k).outer_nonneg U
  inner_bdd := (s k₀).inner_bdd
  outer_bdd := by
    choose M hM using fun k => (s k).outer_bdd
    exact ⟨∑ k ∈ I, M k, fun U => sum_le_sum fun k _ => hM k U⟩
  eq U := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [(s k).eq U, same k]
  inner_local := (s k₀).inner_local
  outer_local U V h := sum_congr rfl fun k _ => (s k).outer_local U V h

variable {g : GaugeGroup} {C : WilsonFamily g} {N p : ℕ} {M : Type} [DecidableEq M]

/-- **The weight of a label**: the sum of the densities of its sectors. -/
def labelWeight (S : LocalSectors C N p) (lab : S.J → M) (m : M) (h : ∃ j, lab j = m) : Weight (Site (side C N p) × Axis) C.haar where
  toFun U := ∑ j with lab j = m, (S.sector j).density U
  meas := Finset.measurable_sum _ fun j _ => (S.sector j).weight.meas
  nonneg U := sum_nonneg fun j _ => (S.sector j).weight.nonneg U
  bdd := by
    choose B hB using fun j => (S.sector j).weight.bdd
    exact ⟨∑ j with lab j = m, B j, fun U => sum_le_sum fun j _ => hB j U⟩
  pos := by
    haveI := C.probability
    show 0 < ∫ U, ∑ j with lab j = m, (S.sector j).weight.toFun U ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar)
    rw [integral_finsetSum _ fun j _ => (S.sector j).weight.integrable_self]
    obtain ⟨j, hj⟩ := h
    exact sum_pos (fun j _ => (S.sector j).weight.pos) ⟨j, mem_filter.2 ⟨mem_univ j, hj⟩⟩

/-- The Markov property of the weight of a label, in cells of any size. -/
def labelSplit {S : LocalSectors C N p} {Q : ℕ+} (T : S.Tiled Q) (hQ : (Q : ℕ) ≤ (C.period p : ℕ)) (lab : S.J → M) (m : M) (h : ∃ j, lab j = m)
    (c : Site Q) {r : ℕ} (hr : 2 * r + 4 ≤ (Q : ℕ)) :
    Split (tile (C.period p) (C.denominator N) Q) (labelWeight S lab m h).toFun (ball c r) (thick (ball c r)) :=
  splitSum _ (fun j => T.splits hQ j c hr) h.choose fun k => by
    show (fun U => (T.split k c r hr).inner U * _) = fun U => (T.split h.choose c r hr).inner U * _
    rw [T.alike k h.choose c r hr]

theorem labelWeight_mean (S : LocalSectors C N p) (lab : S.J → M) (m : M) (h : ∃ j, lab j = m) {f : Configuration g (side C N p) → ℂ}
    (hf : f ∈ bounded _ g.image) : ((∑ j with lab j = m, (S.sector j).share : ℝ) : ℂ) * (labelWeight S lab m h).mean f =
      ∑ j with lab j = m, ((S.sector j).share : ℂ) * (S.sector j).weight.mean f := by
  haveI := C.probability
  set Z := ∫ U, boltzmann (C.beta N p) U ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar) with hZdef
  have e1 : ∀ j, ((S.sector j).share : ℂ) * (S.sector j).weight.mean f =
      (∫ U, f U * ((S.sector j).density U : ℂ) ∂(Measure.pi fun _ => C.haar)) / Z := fun j => by
    have hS : ((∫ U, (S.sector j).density U ∂(Measure.pi fun _ => C.haar) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (S.sector j).pos.ne'
    unfold LocalSector.share Weight.mean
    show _ * (_ / ((∫ U, (S.sector j).density U ∂(Measure.pi fun _ => C.haar) : ℝ) : ℂ)) = _
    rw [Complex.ofReal_div, mul_comm, div_mul_div_cancel₀ hS]
    rfl
  have i1 : ∀ j, Integrable (fun U => f U * ((S.sector j).density U : ℂ)) (Measure.pi fun _ : Site (side C N p) × Axis => C.haar) := fun j =>
    (S.sector j).weight.integrable hf
  have e2 : ∑ j with lab j = m, (S.sector j).share = (∫ U, (labelWeight S lab m h).toFun U ∂(Measure.pi fun _ => C.haar)) / Z := by
    show _ = (∫ U, ∑ j with lab j = m, (S.sector j).weight.toFun U ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar)) / Z
    rw [integral_finsetSum _ fun j _ => (S.sector j).weight.integrable_self, sum_div]
    rfl
  have e3 : ∫ U, f U * ((labelWeight S lab m h).toFun U : ℂ) ∂(Measure.pi fun _ => C.haar) =
      ∑ j with lab j = m, ∫ U, f U * ((S.sector j).density U : ℂ) ∂(Measure.pi fun _ => C.haar) := by
    rw [← integral_finsetSum _ fun j _ => i1 j]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show f U * ((∑ j with lab j = m, (S.sector j).density U : ℝ) : ℂ) = _
    rw [Complex.ofReal_sum, mul_sum]
  have hw : ((∫ U, (labelWeight S lab m h).toFun U ∂(Measure.pi fun _ => C.haar) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (labelWeight S lab m h).pos.ne'
  simp_rw [e1]
  rw [← sum_div, ← e3, e2]
  unfold Weight.mean
  rw [Complex.ofReal_div, mul_comm, div_mul_div_cancel₀ hw]

/-! ## One block -/

/-- **OPEN at weak coupling. The path clause for one weight**, in `Q` cells: typical boundary conditions `G`, a charge, contraction, and joining. `τ` is
the probability of a bad path, `η` that of an exceptional boundary condition. -/
def PathClause (w : Weight (Site (side C N p) × Axis) C.haar) (Q : ℕ+) (R : ℕ) (δ K A τ η : ℝ) : Prop :=
  ∃ (G : Set (Configuration g (side C N p))) (c : Configuration g (side C N p) → Configuration g (side C N p) → ℝ),
    MeasurableSet G ∧ w.meanR (Gᶜ.indicator fun _ => 1) ≤ η ∧ Charge c ∧
      StepsDown C.haar (tile (C.period p) (C.denominator N) Q) w.toFun (fun i : Site Q => ball i R) G c δ A τ ∧
        Joins (tile (C.period p) (C.denominator N) Q) w {e | cdist (tile (C.period p) (C.denominator N) Q e timeAxis) 0 ≤ (Q : ℕ) / 4} c K A τ

/-- **Two opposite slices are nearly independent in the block of a label**, from the path clause for its weight. -/
theorem block_tv_of_paths {S : LocalSectors C N p} {G : Set (Configuration g (side C N p))} (Λ : SliceLabels S G M) (hG : MeasurableSet G)
    (cov : ∀ U ∈ G, ∃ j, 0 < (S.sector j).density U) {Q : ℕ+} (T : S.Tiled Q) (hQ : (Q : ℕ) ≤ (C.period p : ℕ)) {R : ℕ} (hR : 2 * R + 4 ≤ (Q : ℕ))
    {δ K A τ η : ℝ} (hδ : 0 < δ) (hA : 1 ≤ A) (hτ : 0 ≤ τ) (hη : 0 ≤ η) (hK : 0 ≤ K) {s : ℕ} (hs : (C.period p : ℕ) = 2 * s) (m : M) (hm : ∃ j, Λ.lab j = m)
    (path : PathClause (labelWeight S Λ.lab m hm) Q R δ K A τ η) (pm : 0 < mass C.haar (C.beta N p) (Λ.A m))
    (om : offCore C N p G ≤ mass C.haar (C.beta N p) (Λ.A m))
    {F : SConfigG (toUGroup g) (Sl (side C N p)) × SConfigG (toUGroup g) (Sl (side C N p)) → ℝ} (mF : Measurable F) (hF : ∀ q, |F q| ≤ 1) :
    |(∫ V, F (slice ((s * C.denominator N : ℕ) : ZMod (side C N p).val) V, slice 0 V) ∂blockLaw C.haar (C.beta N p) (Λ.A m)) -
      ∫ U, (∫ V, F (slice ((s * C.denominator N : ℕ) : ZMod (side C N p).val) U, slice 0 V) ∂blockLaw C.haar (C.beta N p) (Λ.A m))
        ∂blockLaw C.haar (C.beta N p) (Λ.A m)| ≤
      4 * (pathError Q R δ K ((Q : ℕ) / 4) + slipFactor Q R K ((Q : ℕ) / 4) * τ + rareFactor Q R A ((Q : ℕ) / 4) * η) + 6 * (offCore C N p G / mass C.haar (C.beta N p) (Λ.A m)) := by
  classical
  haveI := C.probability
  haveI := YangMills.Sanity.wilsonLaw_isProbability (side C N p) (C.beta N p) C.haar
  let c : ZMod (side C N p).val := ((s * C.denominator N : ℕ) : ZMod (side C N p).val)
  let H : Configuration g (side C N p) → Configuration g (side C N p) → ℂ := fun U V => ((F (slice c U, slice 0 V) : ℝ) : ℂ)
  have j : Joint H := ⟨Complex.measurable_ofReal.comp (mF.comp
    (((measurable_slice c).comp measurable_fst).prodMk ((measurable_slice 0).comp measurable_snd))), fun U V => by
      show ‖((F _ : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real]; exact hF _⟩
  have n0 := (C.denominator N).pos
  have s0 : 0 < s := by have := (C.period p).pos; omega
  have cval : c.val = s * C.denominator N := by
    refine ZMod.val_natCast_of_lt ?_
    show _ < ((side C N p : ℕ+) : ℕ)
    rw [PNat.mul_coe, hs]
    exact Nat.mul_lt_mul_of_pos_right (by omega) n0
  have cell : ∀ (x : SSite (Sl (side C N p))) (i : Axis), linkCell (C.period p) (C.denominator N) (at' (side C N p) c x, i) timeAxis = (s : ℕ) := fun x i => by
    show ((((at' (side C N p) c x) timeAxis).val / (C.denominator N : ℕ) : ℕ) : ZMod (C.period p).val) = _
    rw [show at' (side C N p) c x timeAxis = c from by simp [at', timeAxis], cval, Nat.mul_div_cancel _ n0]
  have cell' : ∀ (x : SSite (Sl (side C N p))) (i : Axis), linkCell (C.period p) (C.denominator N) (at' (side C N p) 0 x, i) timeAxis = 0 := fun x i => by
    show ((((at' (side C N p) 0 x) timeAxis).val / (C.denominator N : ℕ) : ℕ) : ZMod (C.period p).val) = _
    rw [show at' (side C N p) 0 x timeAxis = 0 from by simp [at', timeAxis], ZMod.val_zero, Nat.zero_div, Nat.cast_zero]
  have tl : ∀ (x : SSite (Sl (side C N p))) (i : Axis), tile (C.period p) (C.denominator N) Q (at' (side C N p) c x, i) timeAxis =
      (((Q : ℕ) / 2 : ℕ) : ZMod Q.val) := fun x i => by
    show share (C.period p) Q (linkCell (C.period p) (C.denominator N) (at' (side C N p) c x, i) timeAxis) = _
    rw [cell, share_half s0 hs]
  have tl' : ∀ (x : SSite (Sl (side C N p))) (i : Axis), tile (C.period p) (C.denominator N) Q (at' (side C N p) 0 x, i) timeAxis = 0 := fun x i => by
    show share (C.period p) Q (linkCell (C.period p) (C.denominator N) (at' (side C N p) 0 x, i) timeAxis) = _
    rw [cell', share_zero]
  have r1 : ∀ U U' : Configuration g (side C N p), (∀ e, tile (C.period p) (C.denominator N) Q e ∈ timeSlab Q 0 0 → U e = U' e) →
      slice 0 U = slice 0 U' := fun U U' h => funext fun e => congrArg (imageEquiv g) (h _ (mem_timeSlab.2 (by rw [tl']; simp [cdist])))
  have r2 : ∀ V V' : Configuration g (side C N p), (∀ e, tile (C.period p) (C.denominator N) Q e ∈ timeSlab Q ((Q : ℕ) / 2) 0 → V e = V' e) →
      slice c V = slice c V' := fun U U' h => funext fun e => congrArg (imageEquiv g) (h _ (mem_timeSlab.2 (by rw [tl]; simp [cdist])))
  have far : ∀ z ∈ timeSlab Q ((Q : ℕ) / 2) 0, (Q : ℕ) / 2 ≤ cdist (z timeAxis) 0 := fun z hz => by
    have := far_of_timeSlab (by omega : 2 * ((Q : ℕ) / 2) ≤ (Q : ℕ)) hz
    simpa using this
  set ma := mass C.haar (C.beta N p) (Λ.A m) with hma
  have h0 : wilsonLaw g (side C N p) (C.beta N p) C.haar (allIn (Λ.A m)) ≠ 0 := fun h => by
    simp [hma, mass, Measure.real, h] at pm
  haveI : IsProbabilityMeasure (blockLaw C.haar (C.beta N p) (Λ.A m)) := ProbabilityTheory.cond_isProbabilityMeasure h0
  have bl : ∀ f : Configuration g (side C N p) → ℂ, (ma : ℂ) * ∫ U, f U ∂blockLaw C.haar (C.beta N p) (Λ.A m) =
      ∫ U in allIn (Λ.A m), f U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := fun f => by
    unfold blockLaw ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul, ← mul_assoc]
    have : ((wilsonLaw g (side C N p) (C.beta N p) C.haar) (allIn (Λ.A m))).toReal = ma := rfl
    rw [this, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 pm.ne'), one_mul]
  have o0 : 0 ≤ offCore C N p G := by rw [offCore_eq C N p hG]; exact measureReal_nonneg
  have E0 : 0 ≤ pathError Q R δ K ((Q : ℕ) / 4) + slipFactor Q R K ((Q : ℕ) / 4) * τ + rareFactor Q R A ((Q : ℕ) / 4) * η :=
    add_nonneg (add_nonneg (by unfold pathError; positivity) (mul_nonneg (slipFactor_nonneg _ _ hK _) hτ)) (mul_nonneg (rareFactor_nonneg _ _ hA _) hη)
  obtain ⟨G', ch, mG', rare, hch, down, join⟩ := path
  have key := mixture_tv ({()} : Finset Unit) (w := fun _ => labelWeight S Λ.lab m hm) (P := blockLaw C.haar (C.beta N p) (Λ.A m))
    (s := fun _ => ∑ j with Λ.lab j = m, (S.sector j).share) (fun _ _ => sum_nonneg fun k _ => (S.sector k).share_pos.le) pm o0 om E0 le_rfl
    (fun f mf hf => by
      rw [bl, sum_singleton, labelWeight_mean S Λ.lab m hm ⟨mf, 1, hf⟩]
      exact Λ.block_approx hG cov m mf hf) j
    (fun _ _ => slabs_of_steps mG' (fun i => labelSplit T hQ Λ.lab m hm i hR) hch hδ hA hτ hK down rare (by omega : (Q : ℕ) / 4 ≤ (Q : ℕ) / 2) join j far
      (fun U U' V h => by show ((F (slice c U, _) : ℝ) : ℂ) = ((F (slice c U', _) : ℝ) : ℂ); rw [r2 U U' h])
      (fun U V V' h => by show ((F (_, slice 0 V) : ℝ) : ℂ) = ((F (_, slice 0 V') : ℝ) : ℂ); rw [r1 V V' h]))
    (fun _ _ _ _ => by rw [sub_self, norm_zero])
  have m1 : (∫ U, H U U ∂blockLaw C.haar (C.beta N p) (Λ.A m)) = ((∫ V, F (slice c V, slice 0 V) ∂blockLaw C.haar (C.beta N p) (Λ.A m) : ℝ) : ℂ) :=
    integral_complex_ofReal
  have m3 : (∫ U, ∫ V, H U V ∂blockLaw C.haar (C.beta N p) (Λ.A m) ∂blockLaw C.haar (C.beta N p) (Λ.A m)) =
      ((∫ U, (∫ V, F (slice c U, slice 0 V) ∂blockLaw C.haar (C.beta N p) (Λ.A m)) ∂blockLaw C.haar (C.beta N p) (Λ.A m) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun U => integral_complex_ofReal)
  rw [m1, m3, ← Complex.ofReal_sub, Complex.norm_real, add_zero] at key
  exact key

end YangMills.OneCell

#print axioms YangMills.OneCell.slabs_of_steps
#print axioms YangMills.OneCell.block_tv_of_paths
