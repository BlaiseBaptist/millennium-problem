import MassGap.AveragedSector

/-! # A box does not see the flux class

**The mass gap is not proved, and nothing here refutes it.**

A sector clause compares only boundary conditions in one class. But a box sees the boundary only near itself. Suppose that every allowed
configuration agrees, near any given cell, with one in the class `v` (`Reglue`), and that the influences are local (`ContractsNear`).
Then contraction and healing in the class `v` give the same for all allowed configurations together (`contracts_all`, `heals_all`).
By `AveragedSector.lean` this leaves only one class of substantial probability:

* `not_sector_graded`: with no exceptions, two classes are impossible;
* `share_le`: with exceptional boundary conditions of probability `q`, every class has a share `s` with `s (1 - s)` at most an error that
  is linear in `q`;
* `shares_trivial`: at a fixed period this error tends to zero with `q`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset
open scoped Topology

/-! ## Regluing -/

section Glue
variable {T X : Type*} [Fintype T] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {P : ℕ+} {cell : T → Site P}

/-- `ContractsOn` with influences `k i y z` only from the cells `y` that the block `i` reads. -/
def ContractsNear (μ : Measure X) (cell : T → Site P) (w : (T → X) → ℝ) (G : Set (T → X)) (R : ℕ)
    (h : Site P → (T → X) → ℝ) (δ φ₀ : ℝ) : Prop :=
  ∃ (k φ : Site P → Site P → Site P → ℝ), (∀ i y z, 0 ≤ k i y z) ∧ (∀ i j z, 0 ≤ φ i j z) ∧
    (∀ i y z, k i y z ≠ 0 → y ∈ thick (ball i R)) ∧
    (∀ i U V, U ∈ G → V ∈ G → 0 < w U → 0 < w V → (∃ d, cell d ∈ thick (ball i R) ∧ cell d ∉ ball i R ∧ U d ≠ V d) →
      ∃ γ, Coupling μ cell w (ball i R) U V γ ∧ ∀ z ∈ ball i R, ∫ q, dis cell z q.1 q.2 ∂γ ≤
        ∑ y, k i y z * dis cell y U V + ∑ j ∈ ball i (R + 2), φ i j z * (h j U + h j V)) ∧
    (∀ z, ∑ i with z ∈ ball i R, ∑ y, k i y z ≤ (1 - δ) * #{i | z ∈ ball i R}) ∧
    ∀ z, ∑ i with z ∈ ball i R, ∑ j ∈ ball i (R + 2), φ i j z ≤ φ₀ * #{i | z ∈ ball i R}

/-- Near any cell, every configuration of `G` allowed by `w` agrees with one of `G` allowed by `v`. Only the part far away changes. -/
def Reglue (cell : T → Site P) (v w : (T → X) → ℝ) (G : Set (T → X)) (ρ : ℕ) : Prop :=
  ∀ U ∈ G, 0 < w U → ∀ c, ∃ U' ∈ G, 0 < v U' ∧ ∀ e, cell e ∈ ball c ρ → U e = U' e

variable {w : Weight T μ} {v : (T → X) → ℝ} {G : Set (T → X)} {R ρ : ℕ} {h : Site P → (T → X) → ℝ}

theorem ball_trans {x y z : Site P} {r r' t : ℕ} (hx : x ∈ ball y r) (hy : y ∈ ball z r') (h : r + r' ≤ t) : x ∈ ball z t :=
  mem_ball.2 fun a => by
    have := cdist_triangle (x a) (y a) (z a)
    have := mem_ball.1 hx a
    have := mem_ball.1 hy a
    omega

/-- The heat bath of a block reads only the cells near it. -/
theorem heat_local {D : Finset (Site P)} (s : Split cell w.toFun D (thick D)) {U U' : T → X} (hU : 0 < w.toFun U) (hU' : 0 < w.toFun U')
    (hZ : 0 < s.Z μ U) (near : ∀ e, cell e ∈ thick D → U e = U' e) {f f' : (T → X) → ℂ}
    (hf : ∀ W, f (glue cell D U W) = f' (glue cell D U' W)) :
    heat μ cell w.toFun D f U = heat μ cell w.toFun D f' U' := by
  classical
  have e : ∀ W, s.inner (glue cell D U W) = s.inner (glue cell D U' W) := fun W => s.inner_local _ _ fun e he => by
    unfold glue; split_ifs
    · rfl
    · exact near e he
  have z : s.Z μ U = s.Z μ U' := by unfold Split.Z; simp_rw [e]
  rw [s.heat_eq _ hU, s.heat_eq _ hU']
  unfold Split.bath
  rw [if_neg hZ.ne', if_neg (z ▸ hZ.ne'), ← z]
  congr 1
  unfold Split.num
  simp_rw [e, hf]

/-- **A coupling in the class `v` gives one for the original pair.** -/
theorem coupling_glue [MeasurableSingletonClass X] {D : Finset (Site P)} (s : Split cell w.toFun D (thick D)) (hZ : ∀ U, 0 < w.toFun U → 0 < s.Z μ U)
    (vw : ∀ U, 0 < v U → 0 < w.toFun U) (same : ∀ U f, 0 < v U → heat μ cell v D f U = heat μ cell w.toFun D f U)
    {U V U' V' : T → X} (hU : 0 < w.toFun U) (hV : 0 < w.toFun V) (hU' : 0 < v U') (hV' : 0 < v V')
    (nU : ∀ e, cell e ∈ thick D → U e = U' e) (nV : ∀ e, cell e ∈ thick D → V e = V' e)
    {γ : Measure ((T → X) × (T → X))} (c : Coupling μ cell v D U' V' γ) :
    Coupling μ cell w.toFun D U V (γ.map fun q => (glue cell D U q.1, glue cell D V q.2)) := by
  classical
  haveI := c.prob
  have mU : ∀ U : T → X, Measurable (glue cell D U) := fun U => (measurable_glue cell D).comp measurable_prodMk_left
  have m : Measurable fun q : (T → X) × (T → X) => (glue cell D U q.1, glue cell D V q.2) :=
    ((mU U).comp measurable_fst).prodMk ((mU V).comp measurable_snd)
  have mem : ∀ (U : T → X) {f}, f ∈ bounded T X → (fun W => f (glue cell D U W)) ∈ bounded T X := fun U f ⟨h1, K, h2⟩ =>
    ⟨h1.comp (mU U), K, fun W => h2 _⟩
  have ht : ∀ (U U' : T → X), 0 < w.toFun U → 0 < v U' → (∀ e, cell e ∈ thick D → U e = U' e) → ∀ f,
      heat μ cell v D (fun W => f (glue cell D U W)) U' = heat μ cell w.toFun D f U := fun U U' hU hU' n f => by
    rw [same _ _ hU']
    refine (heat_local s hU (vw _ hU') (hZ U hU) n fun W => ?_).symm
    congr 1; funext e; unfold glue; split_ifs <;> rfl
  have ps : ∀ (U U' W : T → X), 0 < w.toFun U → (∀ e, cell e ∈ thick D → U e = U' e) → (∀ e, cell e ∉ D → W e = U' e) → 0 < v W →
      0 < w.toFun (glue cell D U W) := fun U U' W hU n o hW => by
    have hW := vw W hW
    rw [s.eq] at hW ⊢
    have o1 : 0 < s.outer U := by
      refine lt_of_le_of_ne (s.outer_nonneg U) fun h => ?_
      rw [s.eq, ← h, mul_zero] at hU; exact lt_irrefl _ hU
    have i1 : 0 < s.inner W := by
      refine lt_of_le_of_ne (s.inner_nonneg W) fun h => ?_
      rw [← h, zero_mul] at hW; exact lt_irrefl _ hW
    rw [s.outer_glue, s.inner_local (glue cell D U W) W fun e he => by
      unfold glue; split_ifs with h
      · rfl
      · exact (n e he).trans (o e h).symm]
    exact mul_pos i1 o1
  refine ⟨Measure.isProbabilityMeasure_map m.aemeasurable, fun f hf => ?_, fun f hf => ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_map (f := fun q : (T → X) × (T → X) => f q.1) m.aemeasurable (hf.1.comp measurable_fst).aestronglyMeasurable]
    exact (c.left _ (mem U hf)).trans (ht U U' hU hU' nU f)
  · rw [integral_map (f := fun q : (T → X) × (T → X) => f q.2) m.aemeasurable (hf.1.comp measurable_snd).aestronglyMeasurable]
    exact (c.right _ (mem V hf)).trans (ht V V' hV hV' nV f)
  · refine eventually_all.2 fun e => (ae_map_iff (p := fun q : (T → X) × (T → X) => cell e ∉ D → q.1 e = U e) m.aemeasurable ?_).2
      (Eventually.of_forall fun q he => by simp [glue, he])
    by_cases he : cell e ∈ D
    · simp [he]
    · have e1 : {q : (T → X) × (T → X) | cell e ∉ D → q.1 e = U e} = (fun q : (T → X) × (T → X) => q.1 e) ⁻¹' {U e} := by ext q; simp [he]
      rw [e1]
      exact ((measurable_pi_apply e).comp measurable_fst : Measurable fun q : (T → X) × (T → X) => q.1 e) (measurableSet_singleton (U e))
  · refine eventually_all.2 fun e => (ae_map_iff (p := fun q : (T → X) × (T → X) => cell e ∉ D → q.2 e = V e) m.aemeasurable ?_).2
      (Eventually.of_forall fun q he => by simp [glue, he])
    by_cases he : cell e ∈ D
    · simp [he]
    · have e1 : {q : (T → X) × (T → X) | cell e ∉ D → q.2 e = V e} = (fun q : (T → X) × (T → X) => q.2 e) ⁻¹' {V e} := by ext q; simp [he]
      rw [e1]
      exact ((measurable_pi_apply e).comp measurable_snd : Measurable fun q : (T → X) × (T → X) => q.2 e) (measurableSet_singleton (V e))
  · refine (ae_map_iff m.aemeasurable (measurableSet_lt measurable_const (w.meas.comp measurable_fst))).2 ?_
    filter_upwards [c.left_out, c.left_pos] with q h1 h2
    exact ps U U' q.1 hU nU h1 h2
  · refine (ae_map_iff m.aemeasurable (measurableSet_lt measurable_const (w.meas.comp measurable_snd))).2 ?_
    filter_upwards [c.right_out, c.right_pos] with q h1 h2
    exact ps V V' q.2 hV nV h1 h2

/-- **Contraction in one class is contraction for all allowed boundary conditions.** -/
theorem contracts_all [MeasurableEq X] (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U) (vw : ∀ U, 0 < v U → 0 < w.toFun U)
    (same : ∀ (i : Site P) U f, 0 < v U → heat μ cell v (ball i R) f U = heat μ cell w.toFun (ball i R) f U)
    (near : ReadsNear cell h) (hρ : R + 3 ≤ ρ) (re : Reglue cell v w.toFun G ρ) {δ φ₀ : ℝ} (c : ContractsNear μ cell v G R h δ φ₀) :
    ContractsOn μ cell w.toFun G (fun i : Site P => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h δ φ₀ := by
  classical
  obtain ⟨k, φ, k0, φ0, kn, k1, k2, k3⟩ := c
  refine ⟨k, φ, k0, φ0, fun i U V gU gV hU hV hd => ?_, k2, k3⟩
  obtain ⟨U', gU', hU', nU⟩ := re U gU hU i
  obtain ⟨V', gV', hV', nV⟩ := re V gV hV i
  have tk : ∀ {z}, z ∈ thick (ball i R) → z ∈ ball i ρ := fun hz => ball_mono (by omega) (thick_ball _ _ hz)
  have hj : ∀ {W W' : T → X}, (∀ e, cell e ∈ ball i ρ → W e = W' e) → ∀ j ∈ ball i (R + 2), h j W = h j W' := fun {W W'} n j hj =>
    near j W W' fun e he => n e (ball_trans he hj (by omega))
  obtain ⟨γ, cp, hγ⟩ := k1 i U' V' gU' gV' hU' hV' (by
    obtain ⟨d, h1, h2, h3⟩ := hd
    exact ⟨d, h1, h2, by rwa [← nU d (tk h1), ← nV d (tk h1)]⟩)
  haveI := cp.prob
  refine ⟨_, coupling_glue (s i) (hZ i) vw (same i) hU hV hU' hV' (fun e he => nU e (tk he)) (fun e he => nV e (tk he)) cp, fun z hz => ?_⟩
  have mU : ∀ U : T → X, Measurable (glue cell (ball i R) U) := fun U => (measurable_glue cell _).comp measurable_prodMk_left
  have mm : Measurable fun q : (T → X) × (T → X) => (glue cell (ball i R) U q.1, glue cell (ball i R) V q.2) :=
    ((mU U).comp measurable_fst).prodMk ((mU V).comp measurable_snd)
  rw [integral_map (f := fun q : (T → X) × (T → X) => dis cell z q.1 q.2) mm.aemeasurable measurable_dis.aestronglyMeasurable]
  have e1 : ∀ q : (T → X) × (T → X), dis cell z (glue cell (ball i R) U q.1) (glue cell (ball i R) V q.2) = dis cell z q.1 q.2 := fun q =>
    dis_congr (fun e he => by simp [glue, he, hz]) fun e he => by simp [glue, he, hz]
  simp_rw [e1]
  refine (hγ z hz).trans (le_of_eq (congrArg₂ _ (sum_congr rfl fun y _ => ?_) (sum_congr rfl fun j hj' => ?_)))
  · by_cases h0 : k i y z = 0
    · rw [h0, zero_mul, zero_mul]
    · have hy := tk (kn i y z h0)
      rw [dis_congr (fun e he => (nU e (by rw [he]; exact hy)).symm) fun e he => (nV e (by rw [he]; exact hy)).symm]
  · rw [hj nU j hj', hj nV j hj']

/-- **Healing in one class is healing for all allowed boundary conditions.** -/
theorem heals_all (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U) (vw : ∀ U, 0 < v U → 0 < w.toFun U)
    (same : ∀ (i : Site P) U f, 0 < v U → heat μ cell v (ball i R) f U = heat μ cell w.toFun (ball i R) f U)
    (near : ReadsNear cell h) (hρ : 2 * R + 4 ≤ ρ) (re : Reglue cell v w.toFun G ρ) {B c₀ : ℝ}
    (c : HealsOn μ cell v G (fun i : Site P => ball i R) (touching R) (Reaches R) h B c₀) :
    HealsOn μ cell w.toFun G (fun i : Site P => ball i R) (touching R) (Reaches R) h B c₀ := by
  classical
  obtain ⟨c, c0, c1, c2, c3⟩ := c
  refine ⟨c, c0, c1, c2, fun y U gU hU => ?_⟩
  obtain ⟨U', gU', hU', n⟩ := re U gU hU y
  have e1 : ∀ i ∈ touching R y, heatR μ cell w.toFun (ball i R) (h y) U = heatR μ cell v (ball i R) (h y) U' := fun i hi => by
    unfold heatR
    rw [same i U' _ hU', heat_local (s i) hU (vw _ hU') (hZ i U hU) (fun e he => n e (ball_trans (thick_ball _ _ he) hi (by omega))) fun W => ?_]
    exact congrArg _ (near y _ _ fun e he => by
      unfold glue; split_ifs
      · rfl
      · exact n e (ball_mono (by omega) he))
  have e2 : ∀ j, c y j * h j U = c y j * h j U' := fun j => by
    by_cases h0 : c y j = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [near j U U' fun e he => n e (ball_trans he (c1 y j h0) (by omega))]
  rw [sum_congr rfl e1, sum_congr rfl fun j _ => e2 j]
  exact c3 y U' gU' hU'

/-! ## The share of a class -/

theorem split_mean (w : Weight T μ) {χ r : (T → X) → ℝ} (hχ : Rough χ) (hr : Rough r) {c : ℝ}
    (H : ∀ U V, 0 < w.toFun U → 0 < w.toFun V → χ U * (1 - χ V) ≤ c + r U + r V) :
    w.meanR χ * (1 - w.meanR χ) ≤ c + 2 * w.meanR r := by
  have k : ∀ c : ℝ, 0 ≤ c → Rough fun _ : T → X => c := fun c h => ⟨measurable_const, fun _ => h, c, fun _ => le_rfl⟩
  have mk : ∀ c : ℝ, w.meanR (fun _ => c) = c := fun c => by simp [Weight.meanR, w.mean_const]
  have int : ∀ (a b : ℝ) {f : (T → X) → ℝ}, Rough f → Integrable (fun U => (a * f U + b) * w.toFun U) (Measure.pi fun _ : T => μ) := fun a b f hf => by
    obtain ⟨M, hM⟩ := hf.abs_le
    refine w.intR ((hf.meas.const_mul a).add_const b) (H := |a| * M + |b|) fun U => (abs_add_le _ _).trans ?_
    rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (hM U) (abs_nonneg _)) le_rfl
  have lin : ∀ (a b : ℝ) {f : (T → X) → ℝ}, Rough f → w.meanR (fun U => a * f U + b) = a * w.meanR f + b := fun a b f hf => by
    rcases le_total 0 b with hb | hb
    · rw [w.meanR_lin hf (k b hb), mk]
    · have h1 := w.meanR_lin hf (k (-b) (by linarith)) a
      have i1 := int a 0 hf
      rw [w.meanR_eq, w.meanR_eq]
      obtain ⟨M, hM⟩ := hf.abs_le
      have i2 := w.intR hf.meas hM
      simp_rw [add_mul, mul_assoc]
      rw [integral_add (i2.const_mul a) (w.integrable_self.const_mul b), integral_const_mul, integral_const_mul, add_div,
        mul_div_assoc, mul_div_assoc, div_self w.pos.ne', mul_one]
  have one : ∀ V, 0 < w.toFun V → (1 - χ V) * w.meanR χ ≤ w.meanR r + (c + r V) := fun V hV => by
    have := w.meanR_mono (int (1 - χ V) 0 hχ) (int 1 (c + r V) hr) fun U hU => by have := H U V hU hV; linarith
    rw [lin _ _ hχ, lin _ _ hr] at this
    linarith
  have := w.meanR_mono (int (-w.meanR χ) (w.meanR χ) hχ) (int 1 (w.meanR r + c) hr) fun V hV => by have := one V hV; linarith
  rw [lin _ _ hχ, lin _ _ hr] at this
  linarith

/-- **An event that no box can change is trivial**, up to an error linear in the probability `q` of the exceptions. -/
theorem share_le [MeasurableEq X] (hG : MeasurableSet G) (hP : 2 * R + 3 ≤ (P : ℕ))
    (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    (pos : ∀ i U, 0 < w.toFun U → 0 < ∫ W, w.toFun (glue cell (ball i R) U W) ∂(Measure.pi fun _ : T => μ))
    (rough : ∀ y, Rough (h y)) (near : ReadsNear cell h) {B δ φ₀ c₀ H q : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify R c₀ * B * φ₀ ≤ δ) (hH0 : 0 ≤ H) (hH : ∀ y, ∀ U ∈ G, h y U ≤ H)
    (hq : w.meanR (Gᶜ.indicator fun _ => 1) ≤ q)
    (g1 : ContractsOn μ cell w.toFun G (fun i : Site P => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h δ φ₀)
    (g2 : HealsOn μ cell w.toFun G (fun i : Site P => ball i R) (touching R) (Reaches R) h B c₀)
    {A : Set (T → X)} (mA : MeasurableSet A)
    (inv : ∀ (i : Site P) U V, 0 < w.toFun U → 0 < w.toFun V → (∀ e, cell e ∉ ball i R → U e = V e) → (U ∈ A ↔ V ∈ A)) (m : ℕ) :
    w.meanR (A.indicator fun _ => 1) * (1 - w.meanR (A.indicator fun _ => 1)) ≤
      2 * (P : ℝ) ^ 4 * Real.exp (-(healRate δ c₀ / (P : ℝ) ^ 4)) ^ m * (1 + 2 * (P : ℝ) ^ 4 * ((B + H * q) / (1 - c₀) / B)) + 4 * m * q := by
  classical
  have hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U := fun i U hU => (s i).Z_pos (pos i U hU)
  have hcard : (Fintype.card (Site P) : ℝ) = (P : ℝ) ^ 4 := by rw [cells_card]; push_cast; rfl
  set h' : Site P → (T → X) → ℝ := fun y U => min (h y U) H with hh
  have rough' : ∀ y, Rough (h' y) := fun y => (rough y).cut hH0
  have g1' := ContractsOn.cut (w := w) hH g1
  have g2' := HealsOn.cut (w := w) s hZ rough hH0 hH g2
  have ne : ∀ y : Site P, (touching R y).Nonempty := fun y => ⟨y, mem_ball.2 fun a => by simp [cdist]⟩
  have hM := HealsOn.mean_le (w := w) s (fun i => subset_thick _) hG rough' hc1 hB.le hH0 (fun _ _ => min_le_right _ _) ne hq g2'
  let f : Obs w := ⟨A.indicator fun _ => 1, measurable_const.indicator mA, 1, fun U => by by_cases h : U ∈ A <;> simp [h]⟩
  have key := fun U V hU hV => fixed_osc hG hP s pos rough' (fun y U V e => by simp only [hh]; rw [near y U V e]) hδ hc hc1 hB hφ small g1' g2' f
    (fun U => by show ‖A.indicator (fun _ => (1 : ℂ)) U‖ ≤ 1; by_cases h : U ∈ A <;> simp [h])
    (fun i U V hU hV e => by
      show A.indicator (fun _ => (1 : ℂ)) U = A.indicator (fun _ => 1) V
      simp only [Set.indicator, inv i U V hU hV e]) m (U := U) (V := V) hU hV
  rw [hcard] at key
  set E := 2 * (P : ℝ) ^ 4 * Real.exp (-(healRate δ c₀ / (P : ℝ) ^ 4)) ^ m with hE
  have E0 : 0 ≤ E := by positivity
  have D := drift_rough s hG m
  have rS : Rough fun U => ∑ y, h' y U := by
    choose K hK using fun y => (rough' y).bdd
    exact ⟨Finset.measurable_sum _ fun y _ => (rough' y).meas, fun U => sum_nonneg fun y _ => (rough' y).nonneg U,
      ∑ y, K y, fun U => sum_le_sum fun y _ => hK y U⟩
  have rr : Rough fun U => E / B * (∑ y, h' y U) + drift s G m U := by
    obtain ⟨K, hK⟩ := rS.bdd
    obtain ⟨K', hK'⟩ := D.bdd
    exact ⟨(rS.meas.const_mul _).add D.meas, fun U => add_nonneg (mul_nonneg (by positivity) (rS.nonneg U)) (D.nonneg U), E / B * K + K', fun U =>
      add_le_add (mul_le_mul_of_nonneg_left (hK U) (by positivity)) (hK' U)⟩
  have rA : Rough (A.indicator fun _ : T → X => (1 : ℝ)) := ⟨measurable_const.indicator mA,
    Set.indicator_nonneg fun _ _ => zero_le_one, 1, Set.indicator_le_self' fun _ _ => zero_le_one⟩
  have res := split_mean w rA rr fun U V hU hV => by
    have t := key U V hU hV
    have e : E * (1 + (∑ y, h' y U + ∑ y, h' y V) / B) + (drift s G m U + drift s G m V) =
        E + (E / B * (∑ y, h' y U) + drift s G m U) + (E / B * (∑ y, h' y V) + drift s G m V) := by field_simp; ring
    rw [e] at t
    refine le_trans ?_ t
    show _ ≤ ‖A.indicator (fun _ => (1 : ℂ)) U - A.indicator (fun _ => 1) V‖
    by_cases h1 : U ∈ A <;> by_cases h2 : V ∈ A <;> simp [h1, h2]
  refine res.trans ?_
  rw [w.meanR_lin rS D, w.meanR_sum univ rough', meanR_drift s (fun i => subset_thick _) hG]
  have b1 : ∑ y, w.meanR (h' y) ≤ (P : ℝ) ^ 4 * ((B + H * q) / (1 - c₀)) := by
    refine (sum_le_sum fun y _ => hM y).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, hcard]
  have b2 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ E / B by positivity)
  have b3 := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 2 * m by positivity)
  have e : E / B * ((P : ℝ) ^ 4 * ((B + H * q) / (1 - c₀))) = E * ((P : ℝ) ^ 4 * ((B + H * q) / (1 - c₀) / B)) := by ring
  rw [e] at b2
  have e2 : ∀ x : ℝ, E * (1 + 2 * (P : ℝ) ^ 4 * x) = E + 2 * (E * ((P : ℝ) ^ 4 * x)) := fun x => by ring
  rw [e2]
  linarith

end Glue
end YangMills.LocalBox

/-! ## The flux sectors of a rule -/

namespace YangMills.LocalBox
open MeasureTheory Filter Finset
open YangMills.Transfer YangMills.FluxReach.RefereeGraded
open scoped Topology

section Family
variable {g : GaugeGroup} {C : WilsonFamily g}

/-- The two hypotheses in one sector, on one torus, for boundary conditions in `G`. The roughness is at most `H` on `G`. No mean. -/
def LocalSector.CalmBoxes {N p : ℕ} (S : LocalSector C N p) (r : ℕ) (δ c₀ B φ₀ H : ℝ) (G : Set (Configuration g (side C N p))) : Prop :=
  ∃ h : Site (C.period p) → Configuration g (side C N p) → ℝ,
    (∀ y, Rough (h y)) ∧ ReadsNear (linkCell (C.period p) (C.denominator N)) h ∧ (∀ y, ∀ U ∈ G, h y U ≤ H) ∧
      ContractsNear C.haar (linkCell (C.period p) (C.denominator N)) S.density G r h δ φ₀ ∧
      HealsOn C.haar (linkCell (C.period p) (C.denominator N)) S.density G (fun i : Site (C.period p) => ball i r)
        (touching r) (Reaches r) h B c₀

section One
variable {N p : ℕ} {R : CellRule g (C.period p) (C.denominator N)} {G₀ G : Set (Configuration g (side C N p))}

/-- **Without exceptions, one sector with the graded criterion leaves one class**, if it can be reglued. -/
theorem one_class_of_sector {r : ℕ} (hr : 2 * r + 4 ≤ (C.period p : ℕ)) {δ c₀ B φ₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify r c₀ * B * φ₀ ≤ δ) (j : (R.sectors G₀).J)
    {h : Site (C.period p) → Configuration g (side C N p) → ℝ} (rough : ∀ y, Rough (h y))
    (near : ReadsNear (linkCell (C.period p) (C.denominator N)) h)
    (h1 : ContractsNear C.haar (linkCell (C.period p) (C.denominator N)) ((R.sectors G₀).sector j).density Set.univ r h δ φ₀)
    (h2 : HealsOn C.haar (linkCell (C.period p) (C.denominator N)) ((R.sectors G₀).sector j).density Set.univ
      (fun i : Site (C.period p) => ball i r) (touching r) (Reaches r) h B c₀)
    (re : Reglue (linkCell (C.period p) (C.denominator N)) ((R.sectors G₀).sector j).density (ruleDensity R) Set.univ (2 * r + 4))
    {U V : Configuration g (side C N p)} (hU : U ∈ R.good) (hV : V ∈ R.good) : Quot.mk R.Step U = Quot.mk R.Step V := by
  classical
  haveI := C.probability
  haveI := measurableEq_image g
  have h4 : 4 ≤ (C.period p : ℕ) := by omega
  have ne : R.good.Nonempty := ⟨U, hU⟩
  have hZ : ∀ i U, 0 < (R.weight h4 ne).toFun U → 0 < (R.splits h4 ne r i).Z C.haar U := fun i U hU =>
    (R.splits h4 ne r i).Z_pos (R.boxes_pos h4 ne r i U hU)
  have a1 := contracts_all (w := R.weight h4 ne) (R.splits h4 ne r) hZ (fun U hU => rule_pos j hU) (fun i U f hU => heat_eq_rule j hr hU f)
    near (by omega) re h1
  have a2 := heals_all (w := R.weight h4 ne) (R.splits h4 ne r) hZ (fun U hU => rule_pos j hU) (fun i U f hU => heat_eq_rule j hr hU f)
    near le_rfl re h2
  refine one_class_of_ruleGraded R hr hδ hc hc1 hB hφ small ⟨rough, near, ?_, ?_⟩ hU hV
  · obtain ⟨k, φ, k0, φ0, k1, k2⟩ := a1
    exact ⟨k, φ, k0, φ0, fun i U V => k1 i U V trivial trivial, k2⟩
  · obtain ⟨c, c0, c1, c2, c3⟩ := a2
    exact ⟨c, c0, c1, c2, fun y U => c3 y U trivial⟩

/-- **Two classes cannot both have substantial weight**, if one of them has calm boxes and can be reglued. -/
theorem shares_le {r : ℕ} (hr : 2 * r + 4 ≤ (C.period p : ℕ)) {δ c₀ B φ₀ H : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hB : 0 < B) (hφ : 0 ≤ φ₀) (small : amplify r c₀ * B * φ₀ ≤ δ) (hH0 : 0 ≤ H) (hG : MeasurableSet G) (cov : G ⊆ R.good)
    (half : offCore C N p G ≤ 1 / 2) {i j : (R.sectors G₀).J} (hij : i ≠ j) (b : ((R.sectors G₀).sector j).CalmBoxes r δ c₀ B φ₀ H G)
    (re : Reglue (linkCell (C.period p) (C.denominator N)) ((R.sectors G₀).sector j).density (ruleDensity R) G (2 * r + 4)) (m : ℕ) :
    ((R.sectors G₀).sector j).share * ((R.sectors G₀).sector i).share ≤
      2 * ((C.period p : ℕ) : ℝ) ^ 4 * Real.exp (-(healRate δ c₀ / ((C.period p : ℕ) : ℝ) ^ 4)) ^ m *
        (1 + 2 * ((C.period p : ℕ) : ℝ) ^ 4 * ((B + H * (2 * offCore C N p G)) / (1 - c₀) / B)) + 4 * m * (2 * offCore C N p G) := by
  classical
  haveI := C.probability
  haveI := measurableEq_image g
  haveI := borel_configuration (g := g) (side C N p)
  have h4 : 4 ≤ (C.period p : ℕ) := by omega
  have ne : R.good.Nonempty := by
    obtain ⟨U, -, hU⟩ := j.2.2.1; exact ⟨U, hU.1⟩
  set w := R.weight h4 ne with hw
  set ν : Measure (Configuration g (side C N p)) := Measure.pi fun _ => C.haar with hν
  obtain ⟨h, rough, near, hH, h1, h2⟩ := b
  have pos := R.boxes_pos h4 ne r
  have hZ : ∀ i U, 0 < w.toFun U → 0 < (R.splits h4 ne r i).Z C.haar U := fun i U hU => (R.splits h4 ne r i).Z_pos (pos i U hU)
  have a1 := contracts_all (w := w) (R.splits h4 ne r) hZ (fun U hU => rule_pos j hU) (fun i U f hU => heat_eq_rule j hr hU f)
    near (by omega) re h1
  have a2 := heals_all (w := w) (R.splits h4 ne r) hZ (fun U hU => rule_pos j hU) (fun i U f hU => heat_eq_rule j hr hU f)
    near le_rfl re h2
  -- the three partition functions
  set W := (wholeSector C N p).weight with hWd
  have eW : ∀ U, W.toFun U = boltzmann (C.beta N p) U := fun U => one_mul _
  have wle : ∀ U, w.toFun U ≤ W.toFun U := fun U =>
    mul_le_mul_of_nonneg_right (Set.indicator_le_self' (fun _ _ => zero_le_one) U) (Real.exp_pos _).le
  have wgood : ∀ U ∈ G, w.toFun U = W.toFun U := fun U hU => by
    show R.good.indicator (fun _ => (1 : ℝ)) U * _ = 1 * _
    rw [Set.indicator_of_mem (cov hU)]
  set Zw := ∫ U, w.toFun U ∂ν with hZw
  set Zt := ∫ U, W.toFun U ∂ν with hZt
  have pw : 0 < Zw := w.pos
  have pt : 0 < Zt := W.pos
  have wt : Zw ≤ Zt := integral_mono w.integrable_self W.integrable_self wle
  set o := offCore C N p G with ho
  have oe : ∫ U, Gᶜ.indicator W.toFun U ∂ν = o * Zt := (div_mul_cancel₀ _ pt.ne').symm
  have iG := W.integrable_self.indicator hG.compl
  have low : Zt - o * Zt ≤ Zw := by
    rw [← oe, ← integral_sub W.integrable_self iG]
    refine integral_mono (W.integrable_self.sub iG) w.integrable_self fun U => ?_
    by_cases hU : U ∈ G
    · simp [hU, wgood U hU]
    · simp [hU, w.nonneg U]
  have o0 : 0 ≤ o := W.gap_nonneg
  have hq : w.meanR (Gᶜ.indicator fun _ => 1) ≤ 2 * o := by
    rw [w.meanR_eq, div_le_iff₀ w.pos]
    have s1 : ∫ U, Gᶜ.indicator (fun _ => (1 : ℝ)) U * w.toFun U ∂ν ≤ o * Zt := by
      rw [← oe]
      refine integral_mono (w.intR (measurable_const.indicator hG.compl) (H := 1) fun U => ?_) iG fun U => ?_
      · by_cases hU : U ∈ G <;> simp [hU]
      · by_cases hU : U ∈ G <;> simp [hU, wle U]
    refine s1.trans ?_
    show o * Zt ≤ 2 * o * Zw
    nlinarith
  have mA : MeasurableSet (R.cls j.1) := (R.isOpen_cls h4 j.1).measurableSet
  have key := share_le (w := w) hG (by omega) (R.splits h4 ne r) pos rough near hδ hc hc1 hB hφ small hH0 hH hq a1 a2 mA
    (fun c U V hU hV e => by
      have gU := (ruleDensity_pos_iff R).1 hU
      have gV := (ruleDensity_pos_iff R).1 hV
      have e : Quot.mk R.Step U = Quot.mk R.Step V := Quot.sound ⟨gU, gV, c, r, hr, e⟩
      exact ⟨fun h => ⟨gV, e ▸ h.2⟩, fun h => ⟨gU, e.symm ▸ h.2⟩⟩) m
  refine le_trans ?_ key
  -- the shares
  have dens : ∀ (k : (R.sectors G₀).J) U, ((R.sectors G₀).sector k).density U = (R.cls k.1).indicator (fun _ => (1 : ℝ)) U * w.toFun U := fun k U => by
    show (R.cls k.1).indicator (fun _ => (1 : ℝ)) U * _ = _ * (R.good.indicator (fun _ => (1 : ℝ)) U * _)
    by_cases hU : U ∈ R.cls k.1
    · simp [hU, hU.1]
    · simp [hU]
  have ik : ∀ k : (R.sectors G₀).J, Integrable (((R.sectors G₀).sector k).density) ν := fun k => ((R.sectors G₀).sector k).weight.integrable_self
  have sk : ∀ k : (R.sectors G₀).J, 0 ≤ ((R.sectors G₀).sector k).share ∧
      ((R.sectors G₀).sector k).share ≤ (∫ U, ((R.sectors G₀).sector k).density U ∂ν) / Zw := fun k => by
    have p0 := ((R.sectors G₀).sector k).pos
    have e : ((R.sectors G₀).sector k).share = (∫ U, ((R.sectors G₀).sector k).density U ∂ν) / Zt := by
      rw [hZt]; simp_rw [eW]; rfl
    rw [e]
    have p1 : 0 ≤ ∫ U, ((R.sectors G₀).sector k).density U ∂ν := p0.le
    exact ⟨div_nonneg p1 pt.le, div_le_div_of_nonneg_left p1 pw wt⟩
  have sj : w.meanR ((R.cls j.1).indicator fun _ => 1) = (∫ U, ((R.sectors G₀).sector j).density U ∂ν) / Zw := by
    rw [w.meanR_eq]; simp_rw [dens j]; rfl
  have si : (∫ U, ((R.sectors G₀).sector i).density U ∂ν) / Zw ≤ 1 - w.meanR ((R.cls j.1).indicator fun _ => 1) := by
    rw [sj, le_sub_iff_add_le, ← add_div, div_le_one pw, ← integral_add (ik i) (ik j)]
    refine integral_mono ((ik i).add (ik j)) w.integrable_self fun U => ?_
    simp only [dens]
    rw [← add_mul]
    refine mul_le_of_le_one_left (w.nonneg U) ?_
    by_cases h1 : U ∈ R.cls i.1 <;> by_cases h2 : U ∈ R.cls j.1
    · exact absurd (Subtype.ext (h1.2.symm.trans h2.2)) hij
    all_goals simp [h1, h2]
  exact mul_le_mul ((sk j).2.trans_eq sj.symm) ((sk i).2.trans si) (sk i).1 (((sk j).1.trans (sk j).2).trans_eq sj.symm)

end One

/-- **The calm form of the sector clause**: in every sector, boxes contract and heal for boundary conditions in `G`. The roughness is at most a
power of the inverse spacing on `G`. -/
def GradedCoreCalm (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p) (G : ∀ N p, Set (Configuration g (side C N p))) : Prop :=
  ∃ (r a : ℕ) (δ c₀ B φ₀ : ℝ), 0 < δ ∧ 0 ≤ c₀ ∧ c₀ < 1 ∧ 0 < B ∧ 0 ≤ φ₀ ∧ amplify r c₀ * B * φ₀ ≤ δ ∧
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∀ j, ((S N p).sector j).CalmBoxes r δ c₀ B φ₀ (((C.denominator N : ℕ) : ℝ) ^ a) (G N p)

/-- Every allowed configuration of `G` agrees near any cell with one of `G` in any given sector. **Not proved** for the flux sectors. -/
def Reglues (C : WilsonFamily g) (R : ∀ N p, CellRule g (C.period p) (C.denominator N)) (G₀ G : ∀ N p, Set (Configuration g (side C N p))) : Prop :=
  ∀ ρ : ℕ, ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ j, Reglue (linkCell (C.period p) (C.denominator N))
    ((((R N p).sectors (G₀ N p))).sector j).density (ruleDensity (R N p)) (G N p) ρ

variable {R : ∀ N p, CellRule g (C.period p) (C.denominator N)} {G₀ G : ∀ N p, Set (Configuration g (side C N p))}

/-- **The calm sector clause leaves only one sector with weight.** At every large period the product of any two shares gets as small as one likes,
at arbitrarily small spacings. -/
theorem shares_trivial (hG : ∀ N p, MeasurableSet (G N p)) (cov : ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, G N p ⊆ (R N p).good)
    (rare : PowerRare C G) (re : Reglues C R G₀ G) (h : GradedCoreCalm C (fun N p => (R N p).sectors (G₀ N p)) G) :
    ∀ᶠ p : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, ∀ i j : ((R N p).sectors (G₀ N p)).J, i ≠ j →
      (((R N p).sectors (G₀ N p)).sector j).share * (((R N p).sectors (G₀ N p)).sector i).share ≤ ε := by
  obtain ⟨r, a, δ, c₀, B, φ₀, hδ, hc, hc1, hB, hφ, small, h⟩ := h
  have u : 0 < 1 - c₀ := by linarith
  filter_upwards [h, cov, rare, re (2 * r + 4), C.periodStrict.tendsto_atTop.eventually_ge_atTop (2 * r + 4)] with p hp cov rare re hr ε hε
  have hr : 2 * r + 4 ≤ (C.period p : ℕ) := hr
  set Q : ℝ := ((C.period p : ℕ) : ℝ) ^ 4 with hQ
  have Q0 : 0 < Q := by have := (C.period p).pos; positivity
  set K : ℝ := 1 + 2 * Q * ((B + 1) / (1 - c₀) / B) with hK
  have K0 : 0 < K := by positivity
  have t1 : Tendsto (fun m : ℕ => 2 * Q * Real.exp (-(healRate δ c₀ / Q)) ^ m * K) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_lt_zero.2
      (div_pos (healRate_pos hδ hc1) Q0)))).const_mul (2 * Q)).mul_const K
    rwa [mul_zero, zero_mul] at this
  obtain ⟨m, hm⟩ := (t1.eventually_le_const (half_pos hε)).exists
  have r0 : Tendsto (fun N => offCore C N p (G N p)) atTop (𝓝 0) := by simpa using rare 0
  have t2 : Tendsto (fun N => 4 * (m : ℝ) * (2 * offCore C N p (G N p))) atTop (𝓝 0) := by simpa using (r0.const_mul 2).const_mul (4 * (m : ℝ))
  refine (hp.and_eventually (cov.and (re.and ((r0.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and
    ((t2.eventually_le_const (half_pos hε)).and ((rare a).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))))))).mono ?_
  rintro N ⟨b, cov, re, half, e2, e3⟩ i j hij
  have t := shares_le hr hδ hc hc1 hB hφ small (by positivity) (hG N p) cov half hij (b j) (re j) m
  refine t.trans ?_
  have e4 : (B + ((C.denominator N : ℕ) : ℝ) ^ a * (2 * offCore C N p (G N p))) / (1 - c₀) / B ≤ (B + 1) / (1 - c₀) / B :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) u.le) hB.le
  have e5 : 2 * Q * Real.exp (-(healRate δ c₀ / Q)) ^ m *
      (1 + 2 * Q * ((B + ((C.denominator N : ℕ) : ℝ) ^ a * (2 * offCore C N p (G N p))) / (1 - c₀) / B)) ≤
      2 * Q * Real.exp (-(healRate δ c₀ / Q)) ^ m * K :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left e4 (by positivity))) (by positivity)
  linarith

/-- At arbitrarily large periods, two sectors keep their weight as the spacing tends to zero. **Not proved**; expected for the flux sectors. -/
def TwoWeights (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p) : Prop :=
  ∃ᶠ p : ℕ in atTop, ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, ∃ i j, i ≠ j ∧ η ≤ ((S N p).sector i).share ∧ η ≤ ((S N p).sector j).share

/-- **The calm sector clause is false** if sectors can be reglued and two of them keep their weight. -/
theorem not_gradedCoreCalm (hG : ∀ N p, MeasurableSet (G N p)) (cov : ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, G N p ⊆ (R N p).good)
    (rare : PowerRare C G) (re : Reglues C R G₀ G) (two : TwoWeights C fun N p => (R N p).sectors (G₀ N p)) :
    ¬ GradedCoreCalm C (fun N p => (R N p).sectors (G₀ N p)) G := fun h => by
  obtain ⟨p, ⟨η, hη, w⟩, H⟩ := (two.and_eventually (shares_trivial hG cov rare re h)).exists
  obtain ⟨N, s, i, j, hij, hi, hj⟩ := ((H (η * η / 2) (by positivity)).and_eventually w).exists
  have := s i j hij
  nlinarith [mul_le_mul hj hi hη.le (hη.le.trans hj), mul_pos hη hη]

end Family
end YangMills.LocalBox

#print axioms YangMills.LocalBox.contracts_all
#print axioms YangMills.LocalBox.heals_all
#print axioms YangMills.LocalBox.one_class_of_sector
#print axioms YangMills.LocalBox.shares_le
#print axioms YangMills.LocalBox.shares_trivial
#print axioms YangMills.LocalBox.not_gradedCoreCalm
