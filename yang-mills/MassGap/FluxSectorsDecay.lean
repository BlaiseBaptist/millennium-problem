import MassGap.FluxSectorsCore

/-! # Proof of `LocalDecay` from the clauses of `FluxSectorsCore`

`torus_estimate` is the statement on one torus, `localDecay_of_core` the result. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset Function
open YangMills.Transfer
open scoped ComplexConjugate InnerProductSpace Topology

variable {g : GaugeGroup}

section Generic
variable {T X Q : Type*} [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {cell : T → Q}

theorem norm_sq_bath (w : Weight T μ) {Y Y' : Finset Q} (σ : Split cell w.toFun Y Y') (F : Obs w) :
    ‖σ.map w F‖ ^ 2 = meanSq μ w.toFun (heat μ cell w.toFun Y F.1) := by
  have h := Obs.norm_sq w (σ.map w F)
  have e : (w.mean fun U => ((‖σ.map w F U‖ ^ 2 : ℝ) : ℂ)) =
      ((meanSq μ w.toFun (heat μ cell w.toFun Y F.1) : ℝ) : ℂ) := by
    unfold Weight.mean meanSq
    rw [Complex.ofReal_div]
    congr 1
    refine Eq.trans ?_ integral_complex_ofReal
    congr 1; funext U
    rcases (w.nonneg U).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [σ.heat_eq F.1 h0]; push_cast; rfl
  rw [e] at h
  exact_mod_cast h

theorem mean_bath (w : Weight T μ) {Y Y' : Finset Q} (hY : Y ⊆ Y') (σ : Split cell w.toFun Y Y')
    (F : Obs w) : w.mean (σ.map w F) = w.mean F := by
  have loc := local_bath cell w (fun _ : Unit => Y) (fun _ => Y') (fun _ => hY) fun _ => σ
  have one : σ.map w (Obs.one w) = Obs.one w :=
    loc.fix () ∅ _ (fun _ _ _ => rfl) (disjoint_empty_left _)
  rw [← Obs.one_inner, ← Obs.one_inner]
  calc ⟪Obs.one w, σ.map w F⟫_ℂ = ⟪σ.map w (Obs.one w), F⟫_ℂ := (loc.sym () _ _).symm
    _ = _ := by rw [one]

theorem norm_mean_sq_le (w : Weight T μ) (F : Obs w) : ‖w.mean F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (Obs.one w) F
  rw [Obs.norm_one, one_mul, Obs.one_inner] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end Generic

/-! ## One sector -/

section Sector
variable {C : WilsonFamily g} {N p : ℕ}

/-- **Decay in one sector with a core.** -/
theorem LocalSector.connected_le (S : LocalSector C N p) {G : Set (Configuration g (side C N p))}
    {M : ℕ} {o : Configuration g (side C N p)}
    (c : Core (linkCell (C.period p) (C.denominator N)) S.weight G M o) {R : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : BlockContracts C.haar (linkCell (C.period p) (C.denominator N)) S.density
      (fun i : Site (C.period p) => ball i R) δ)
    {W : Configuration g (side C N p) → ℂ} (hW : W ∈ bounded _ g.image) {b : ℝ} (hb1 : 1 ≤ b)
    (hb : ∀ U, ‖W U‖ ≤ b) {r s l : ℕ}
    (hs : 2 * r + 1 < s) (hp : 2 * s ≤ (C.period p : ℕ)) (hR : 2 * R + 4 ≤ (C.period p : ℕ))
    (hA : ReadsCells (C.period p) (C.denominator N) (ball 0 r) (early C N p W))
    (hB : ReadsCells (C.period p) (C.denominator N) (ball (timeCell _ s) r) (late C N p s W))
    (hl : 16 * M * b * Fintype.card (Site (C.period p)) ≤ 2 ^ (l + 1))
    (hγ : 16 * b ^ 2 * S.weight.gap G ≤ Real.exp (-(δ * sweeps R s)) ^ (2 * (l + 1))) :
    ‖(S.weight.mean fun U => conj (early C N p W U) * late C N p s W U) -
        conj (S.weight.mean (early C N p W)) * S.weight.mean (late C N p s W)‖ ≤
      (3 * (meanSq C.haar S.density (S.average (ball 0 r) (early C N p W)) +
        meanSq C.haar S.density (S.average (ball (timeCell _ s) r) (late C N p s W))) + 1) *
      ((Real.exp δ + (2 * (r + 1 : ℕ) + 1) ^ 4 * Real.exp (2 * (r + 1 : ℕ))) *
        Real.exp (-(boxRate R δ * s))) := by
  haveI := C.probability
  let w := S.weight
  let A : Obs w := ⟨early C N p W, early_mem hW⟩
  let B : Obs w := ⟨late C N p s W, late_mem hW s⟩
  have hr : 2 * r + 4 ≤ (C.period p : ℕ) := by omega
  let Λ : Bool → Finset (Site (C.period p)) := fun b => ball (if b then timeCell _ s else 0) r
  have loc := local_bath (linkCell (C.period p) (C.denominator N)) w Λ (fun b => thick (Λ b))
    (fun b => subset_thick _) fun b => S.splits _ hr
  let κ : Bool → Obs w →ₗ[ℂ] Obs w := fun b => (S.splits (if b then timeCell _ s else 0) hr).map w
  have mono : ∀ {Y Y' : Finset (Site (C.period p))} {F : Obs w}, Y ⊆ Y' →
      F ∈ reads (linkCell (C.period p) (C.denominator N)) w Y →
      F ∈ reads (linkCell (C.period p) (C.denominator N)) w Y' :=
    fun hY hF U V hUV => hF U V fun e he => hUV e (hY he)
  have dis := ball_disjoint hs hp
  have rA : A ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball 0 r) := hA
  have rB : B ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball (timeCell _ s) r) := hB
  have rA' : κ false A ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball 0 (r + 1)) :=
    mono (union_subset (ball_mono (Nat.le_succ r)) (thick_ball _ _)) (loc.grow false _ _ rA)
  have rB' : κ true B ∈ reads (linkCell (C.period p) (C.denominator N)) w
      (ball (timeCell _ s) (r + 1)) :=
    mono (union_subset (ball_mono (Nat.le_succ r)) (thick_ball _ _)) (loc.grow true _ _ rB)
  have f1 : κ false B = B := loc.fix false _ _ rB
    (disjoint_of_subset_left (ball_mono (Nat.le_succ r)) dis).symm
  have f2 : κ true (κ false A) = κ false A := loc.fix true _ _ rA' dis
  have pair : ⟪A, B⟫_ℂ = ⟪κ false A, κ true B⟫_ℂ := by
    calc ⟪A, B⟫_ℂ = ⟪A, κ false B⟫_ℂ := by rw [f1]
      _ = ⟪κ false A, B⟫_ℂ := (loc.sym false A B).symm
      _ = ⟪κ true (κ false A), B⟫_ℂ := by rw [f2]
      _ = _ := loc.sym true _ _
  have mean : ∀ b (F : Obs w), w.mean (κ b F) = w.mean F := fun b F =>
    mean_bath w (subset_thick _) _ F
  have key := core_mixing (w := w) (fun i => S.splits i hR) c (fun i => subset_thick _) hδ.le h
    (ψ := ψnear (r + 1)) (fun _ => (Real.exp_pos _).le) (growth_pos R).le
    (step_of_slow (fun _ => (Real.exp_pos _).le) (ψnear_slow (r + 1))) rA' rB'
    (fun z hz => Real.one_le_exp (by
      have : (cdist (z timeAxis) 0 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast mem_ball.1 hz timeAxis
      linarith)) hb1 (fun U => (S.splits _ hr).bath_le (fun V => hb _) U) (sweeps R s) l hl hγ
  have e : (S.weight.mean fun U => conj (early C N p W U) * late C N p s W U) -
        conj (S.weight.mean (early C N p W)) * S.weight.mean (late C N p s W) =
      (w.mean fun U => conj (κ false A U) * κ true B U) -
        conj (w.mean (κ false A)) * w.mean (κ true B) := by
    rw [mean, mean, ← Obs.inner_eq, ← pair]; rfl
  rw [e]
  have n1 : meanSq C.haar S.density (S.average (ball 0 r) (early C N p W)) = ‖κ false A‖ ^ 2 :=
    (norm_sq_bath w _ A).symm
  have n2 : meanSq C.haar S.density (S.average (ball (timeCell _ s) r) (late C N p s W)) =
      ‖κ true B‖ ^ 2 := (norm_sq_bath w _ B).symm
  rw [n1, n2]
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  obtain ⟨u1, u2⟩ := sweeps_bounds R s hδ
  have u3 := ψnear_sum (P := C.period p) (r + 1) s hp
  calc _ ≤ Real.exp δ * Real.exp (-(boxRate R δ * s)) +
        (2 * (r + 1 : ℕ) + 1) ^ 4 * Real.exp (2 * (r + 1 : ℕ)) * Real.exp (-s) *
          Real.exp (growth R * sweeps R s) :=
        add_le_add u1 (mul_le_mul_of_nonneg_right u3 (Real.exp_pos _).le)
    _ ≤ Real.exp δ * Real.exp (-(boxRate R δ * s)) +
        (2 * (r + 1 : ℕ) + 1) ^ 4 * Real.exp (2 * (r + 1 : ℕ)) * Real.exp (-(boxRate R δ * s)) := by
        rw [mul_assoc (((2 : ℝ) * (r + 1 : ℕ) + 1) ^ 4 * Real.exp (2 * (r + 1 : ℕ)))]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left u2 (by positivity))
    _ = _ := by ring

theorem LocalSector.share_pos (S : LocalSector C N p) : 0 < S.share :=
  div_pos S.pos (integral_boltzmann_pos C N p)

theorem integrable_boltzmann (C : WilsonFamily g) (N p : ℕ) :
    Integrable (boltzmann (g := g) (l := side C N p) (C.beta N p)) (Measure.pi fun _ => C.haar) := by
  haveI := C.probability
  refine (wholeSector C N p).weight.integrable_self.congr (Eventually.of_forall fun U => ?_)
  show (1 : ℝ) * _ = _
  rw [one_mul]

theorem LocalSector.integrable (S : LocalSector C N p) :
    Integrable S.density (Measure.pi fun _ => C.haar) := by
  haveI := C.probability
  exact S.weight.integrable_self

theorem offCore_def (C : WilsonFamily g) (N p : ℕ) (G : Set (Configuration g (side C N p))) :
    offCore C N p G = (∫ U, Gᶜ.indicator (boltzmann (C.beta N p)) U ∂(Measure.pi fun _ => C.haar)) /
      ∫ U, boltzmann (C.beta N p) U ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar) := by
  have : (wholeSector C N p).weight.toFun = boltzmann (C.beta N p) := funext fun U => one_mul _
  unfold offCore Weight.gap
  rw [this]

theorem LocalSector.gap_mul_share (S : LocalSector C N p) {G : Set (Configuration g (side C N p))}
    (hG : MeasurableSet G) : S.weight.gap G * S.share ≤ offCore C N p G := by
  haveI := C.probability
  have hZ := integral_boltzmann_pos C N p
  have hS : 0 < ∫ U, S.density U ∂(Measure.pi fun _ => C.haar) := S.pos
  have e : S.weight.gap G * S.share = (∫ U, Gᶜ.indicator S.density U
      ∂(Measure.pi fun _ => C.haar)) / ∫ U, boltzmann (C.beta N p) U
        ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar) := by
    unfold Weight.gap LocalSector.share
    show _ / (∫ U, S.density U ∂(Measure.pi fun _ => C.haar)) * _ = _
    rw [div_mul_div_cancel₀ hS.ne']
    rfl
  rw [e, offCore_def]
  refine div_le_div_of_nonneg_right (integral_mono (S.integrable.indicator hG.compl)
    ((integrable_boltzmann C N p).indicator hG.compl) fun U => ?_) hZ.le
  refine Set.indicator_le_indicator ?_
  calc S.chi U * boltzmann (C.beta N p) U ≤ 1 * boltzmann (C.beta N p) U :=
        mul_le_mul_of_nonneg_right (S.chi_le_one U) (Real.exp_pos _).le
    _ = _ := one_mul _

end Sector

/-! ## All sectors of one torus -/

section Torus
variable {C : WilsonFamily g} {N p : ℕ} (S : LocalSectors C N p)

/-- The Boltzmann weight not in the sectors of `A`. -/
def LocalSectors.rest (A : Finset S.J) (U : Configuration g (side C N p)) : ℝ :=
  boltzmann (C.beta N p) U - ∑ j ∈ A, (S.sector j).density U

theorem LocalSectors.rest_eq (A : Finset S.J) (U : Configuration g (side C N p)) :
    S.rest A U = (1 - ∑ j ∈ A, (S.sector j).chi U) * boltzmann (C.beta N p) U := by
  unfold LocalSectors.rest LocalSector.density; rw [← sum_mul]; ring

theorem LocalSectors.rest_nonneg (A : Finset S.J) (U : Configuration g (side C N p)) :
    0 ≤ S.rest A U := by
  rw [S.rest_eq]
  refine mul_nonneg (sub_nonneg.2 (le_trans ?_ (S.disjoint U))) (Real.exp_pos _).le
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (S.sector j).chi_nonneg U

theorem LocalSectors.integral_rest (A : Finset S.J) :
    (∫ U, S.rest A U ∂(Measure.pi fun _ => C.haar)) / (∫ U, boltzmann (C.beta N p) U
      ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar)) =
        1 - ∑ j ∈ A, (S.sector j).share := by
  have hZ := integral_boltzmann_pos C N p
  unfold LocalSectors.rest
  rw [integral_sub (integrable_boltzmann C N p) (integrable_finsetSum _ fun j _ =>
    (S.sector j).integrable), integral_finsetSum _ fun j _ => (S.sector j).integrable, sub_div,
    div_self hZ.ne', sum_div]
  rfl

/-- The Wilson mean is the mixture of the sector means, up to the weight left out. -/
theorem LocalSectors.leftover (A : Finset S.J) {F : Configuration g (side C N p) → ℂ}
    (hF : F ∈ bounded _ g.image) {b : ℝ} (hb : ∀ U, ‖F U‖ ≤ b) :
    ‖(wholeSector C N p).weight.mean F -
      ∑ j ∈ A, ((S.sector j).share : ℂ) * (S.sector j).weight.mean F‖ ≤
        b * (1 - ∑ j ∈ A, (S.sector j).share) := by
  haveI := C.probability
  have hZ := integral_boltzmann_pos C N p
  set Z := ∫ U, boltzmann (C.beta N p) U ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar)
    with hZdef
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZ.ne'
  have e0 : (wholeSector C N p).weight.mean F =
      (∫ U, F U * (boltzmann (C.beta N p) U : ℂ) ∂(Measure.pi fun _ => C.haar)) / Z := by
    have : (wholeSector C N p).weight.toFun = boltzmann (C.beta N p) := funext fun U => one_mul _
    unfold Weight.mean; rw [this]
  have i0 : Integrable (fun U => F U * (boltzmann (C.beta N p) U : ℂ))
      (Measure.pi fun _ : Site (side C N p) × Axis => C.haar) := by
    have h := (wholeSector C N p).weight.integrable hF
    have : (wholeSector C N p).weight.toFun = boltzmann (C.beta N p) := funext fun U => one_mul _
    rwa [this] at h
  have e1 : ∀ j, ((S.sector j).share : ℂ) * (S.sector j).weight.mean F =
      (∫ U, F U * ((S.sector j).density U : ℂ) ∂(Measure.pi fun _ => C.haar)) / Z := fun j => by
    have hS : ((∫ U, (S.sector j).density U ∂(Measure.pi fun _ => C.haar) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (S.sector j).pos.ne'
    unfold LocalSector.share Weight.mean
    show _ * (_ / ((∫ U, (S.sector j).density U ∂(Measure.pi fun _ => C.haar) : ℝ) : ℂ)) = _
    rw [Complex.ofReal_div, mul_comm, div_mul_div_cancel₀ hS]
    rfl
  have i1 : ∀ j, Integrable (fun U => F U * ((S.sector j).density U : ℂ))
      (Measure.pi fun _ : Site (side C N p) × Axis => C.haar) := fun j =>
    (S.sector j).weight.integrable hF
  have e2 : (wholeSector C N p).weight.mean F -
      ∑ j ∈ A, ((S.sector j).share : ℂ) * (S.sector j).weight.mean F =
        (∫ U, F U * (S.rest A U : ℂ) ∂(Measure.pi fun _ => C.haar)) / Z := by
    rw [e0]
    simp_rw [e1]
    rw [← sum_div, ← sub_div, ← integral_finsetSum _ fun j _ => i1 j,
      ← integral_sub i0 (integrable_finsetSum _ fun j _ => i1 j)]
    congr 2; funext U
    unfold LocalSectors.rest
    push_cast
    rw [mul_sub, mul_sum]
  have i2 : Integrable (S.rest A) (Measure.pi fun _ : Site (side C N p) × Axis => C.haar) :=
    (integrable_boltzmann C N p).sub (integrable_finsetSum _ fun j _ => (S.sector j).integrable)
  rw [e2, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, ← S.integral_rest A, ← hZdef,
    ← mul_div_assoc, ← integral_const_mul]
  refine div_le_div_of_nonneg_right (norm_integral_le_of_norm_le (i2.const_mul b)
    (Eventually.of_forall fun U => ?_)) hZ.le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (S.rest_nonneg A U)]
  exact mul_le_mul_of_nonneg_right (hb U) (S.rest_nonneg A U)

theorem LocalSectors.sum_share_le (A : Finset S.J) : ∑ j ∈ A, (S.sector j).share ≤ 1 := by
  have h := S.integral_rest A
  have : 0 ≤ 1 - ∑ j ∈ A, (S.sector j).share := by
    rw [← h]
    exact div_nonneg (integral_nonneg fun U => S.rest_nonneg A U) (integral_boltzmann_pos C N p).le
  linarith

variable {S} {G : Set (Configuration g (side C N p))}

/-- If the core lies in the sectors, what they leave out is outside the core. -/
theorem LocalSectors.uncovered (hG : MeasurableSet G)
    (cov : ∀ U ∈ G, ∃ j, 0 < (S.sector j).density U) :
    1 - ∑ j, (S.sector j).share ≤ offCore C N p G := by
  rw [← S.integral_rest univ, offCore_def]
  refine div_le_div_of_nonneg_right (integral_mono ((integrable_boltzmann C N p).sub
    (integrable_finsetSum _ fun j _ => (S.sector j).integrable))
    ((integrable_boltzmann C N p).indicator hG.compl) fun U => ?_) (integral_boltzmann_pos C N p).le
  show S.rest univ U ≤ _
  by_cases hU : U ∈ G
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hU), S.rest_eq]
    obtain ⟨j, hj⟩ := cov U hU
    have h1 : (S.sector j).chi U = 1 := by
      rcases (S.sector j).sharp U with h | h
      · unfold LocalSector.density at hj; rw [h, zero_mul] at hj; exact absurd hj (lt_irrefl _)
      · exact h
    have h2 : 1 ≤ ∑ j, (S.sector j).chi U := h1.symm.le.trans
      (single_le_sum (f := fun j => (S.sector j).chi U) (fun j _ => (S.sector j).chi_nonneg U)
        (mem_univ j))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  · rw [Set.indicator_of_mem (Set.mem_compl hU), S.rest_eq]
    have h2 : 0 ≤ ∑ j, (S.sector j).chi U := sum_nonneg fun j _ => (S.sector j).chi_nonneg U
    calc _ ≤ 1 * boltzmann (C.beta N p) U :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := one_mul _

/-- **One torus.** `ε` is the probability of leaving the core. -/
theorem torus_estimate (hG : MeasurableSet G) (cov : ∀ U ∈ G, ∃ j, 0 < (S.sector j).density U)
    {κ M : ℕ} (hκ : Fintype.card S.J ≤ κ) (ref : S.J → Configuration g (side C N p)) {q : ℕ}
    (hq : ∀ i j e, linkCell (C.period p) (C.denominator N) e ∈ ball 0 q → ref i e = ref j e)
    (link : ∀ j, ∀ U ∈ G, 0 < (S.sector j).density U →
      Linked (linkCell (C.period p) (C.denominator N)) {U | 0 < (S.sector j).density U} M U (ref j))
    {R : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (box : ∀ j, BlockContracts C.haar (linkCell (C.period p) (C.denominator N)) (S.sector j).density
      (fun i : Site (C.period p) => ball i R) δ)
    {W : Configuration g (side C N p) → ℂ} (hW : W ∈ bounded _ g.image) {b : ℝ} (hb1 : 1 ≤ b)
    (hb : ∀ U, ‖W U‖ ≤ b) {r s l m : ℕ}
    (hs : 2 * r + 1 < s) (hp : 2 * s ≤ (C.period p : ℕ)) (hR : 2 * R + 4 ≤ (C.period p : ℕ))
    (hA : ReadsCells (C.period p) (C.denominator N) (ball 0 r) (early C N p W))
    (hB : ReadsCells (C.period p) (C.denominator N) (ball (timeCell _ s) r) (late C N p s W))
    {ε : ℝ} (hε : offCore C N p G = ε)
    (hl : 16 * M * b * Fintype.card (Site (C.period p)) ≤ 2 ^ (l + 1))
    (hγ : 16 * b ^ 2 * √ε ≤ Real.exp (-(δ * sweeps R s)) ^ (2 * (l + 1)))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ : 4 * M * Fintype.card (Site (C.period p)) * Real.exp (-(δ * m)) +
      4 * √ε + 2 * (∑ z ∈ ball (0 : Site (C.period p)) (s + r + 1), ψfar q z) *
        Real.exp (growth R * m) ≤ τ)
    {e : ℝ} (he : b ^ 2 * (ε + κ * √ε) ≤ e) (he1 : e ≤ 1) {B : ℝ}
    (s1 : ∑ j, (S.sector j).share * meanSq C.haar (S.sector j).density
      ((S.sector j).average (ball 0 r) (early C N p W)) ≤ B)
    (s2 : ∑ j, (S.sector j).share * meanSq C.haar (S.sector j).density
      ((S.sector j).average (ball (timeCell _ s) r) (late C N p s W)) ≤ B) {x : ℂ}
    (x1 : (wholeSector C N p).weight.mean (early C N p W) = x)
    (x2 : (wholeSector C N p).weight.mean (late C N p s W) = x) :
    ‖((wholeSector C N p).weight.mean fun U => conj (early C N p W U) * late C N p s W U) -
        conj x * x‖ ≤
      (6 * B + 1) * ((Real.exp δ + (2 * (r + 1 : ℕ) + 1) ^ 4 * Real.exp (2 * (r + 1 : ℕ))) *
        Real.exp (-(boxRate R δ * s))) + e * (4 + 3 * B) + 4 * τ * B := by
  classical
  haveI := C.probability
  have hε0 : 0 ≤ ε := by rw [← hε]; exact Weight.gap_nonneg _
  have hr : 2 * r + 4 ≤ (C.period p : ℕ) := by omega
  set A : Finset S.J := {j | √ε ≤ (S.sector j).share} with hAdef
  have gapA : ∀ j ∈ A, (S.sector j).weight.gap G ≤ √ε := fun j hj => by
    have h1 := (S.sector j).gap_mul_share hG
    rw [hε] at h1
    have h2 : √ε ≤ (S.sector j).share := (mem_filter.1 hj).2
    refine le_of_mul_le_mul_right (h1.trans ?_) (S.sector j).share_pos
    calc ε = √ε * √ε := (Real.mul_self_sqrt hε0).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  -- the weight left out
  set ζ := 1 - ∑ j ∈ A, (S.sector j).share with hζ
  have hζ0 : 0 ≤ ζ := sub_nonneg.2 (S.sum_share_le A)
  have hζ1 : ζ ≤ ε + κ * √ε := by
    have h1 := LocalSectors.uncovered hG cov
    rw [hε, ← sum_filter_add_sum_filter_not univ fun j => √ε ≤ (S.sector j).share] at h1
    have h2 : ∑ j with ¬ √ε ≤ (S.sector j).share, (S.sector j).share ≤ κ * √ε := by
      refine (sum_le_sum fun j hj => (not_le.1 (mem_filter.1 hj).2).le).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact_mod_cast (card_le_univ _).trans hκ
    rw [hζ]; linarith
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
  have hbb : b ≤ b ^ 2 := by nlinarith
  have hbζ : b ^ 2 * ζ ≤ e := (mul_le_mul_of_nonneg_left hζ1 (by positivity)).trans he
  have mX := early_mem (C := C) (N := N) (p := p) hW
  have mY := late_mem (C := C) (N := N) (p := p) hW s
  have hbX : ∀ U, ‖early C N p W U‖ ≤ b := fun U => hb _
  have hbY : ∀ U, ‖late C N p s W U‖ ≤ b := fun U => hb _
  have hP := S.leftover A (conj_mul_mem mX mY) (b := b ^ 2) fun U => by
    rw [norm_mul, RCLike.norm_conj, sq]
    exact mul_le_mul (hbX U) (hbY U) (norm_nonneg _) (zero_le_one.trans hb1)
  have hXa := S.leftover A mX hbX
  have hXb := S.leftover A mY hbY
  rw [x1] at hXa; rw [x2] at hXb
  have hbζ' : b * ζ ≤ e := (mul_le_mul_of_nonneg_right hbb hζ0).trans hbζ
  -- averaged observables
  let κA : ∀ j, Obs (S.sector j).weight := fun j =>
    ((S.sector j).splits 0 hr).map (S.sector j).weight ⟨early C N p W, mX⟩
  let κB : ∀ j, Obs (S.sector j).weight := fun j =>
    ((S.sector j).splits (timeCell _ s) hr).map (S.sector j).weight ⟨late C N p s W, mY⟩
  have nA : ∀ j, ‖κA j‖ ^ 2 = meanSq C.haar (S.sector j).density
      ((S.sector j).average (ball 0 r) (early C N p W)) := fun j => norm_sq_bath _ _ _
  have nB : ∀ j, ‖κB j‖ ^ 2 = meanSq C.haar (S.sector j).density
      ((S.sector j).average (ball (timeCell _ s) r) (late C N p s W)) := fun j => norm_sq_bath _ _ _
  have eA : ∀ j, (S.sector j).weight.mean (κA j) = (S.sector j).weight.mean (early C N p W) :=
    fun j => mean_bath _ (subset_thick _) _ _
  have eB : ∀ j, (S.sector j).weight.mean (κB j) = (S.sector j).weight.mean (late C N p s W) :=
    fun j => mean_bath _ (subset_thick _) _ _
  have same : ∀ i j c (ρ : ℕ) (h : 2 * ρ + 4 ≤ (C.period p : ℕ)),
      ((S.sector i).splits c h).inner = ((S.sector j).splits c h).inner := fun i j c ρ h => by
    show (fun U => ((S.sector i).split c ρ h).inner U * _) =
      fun U => ((S.sector j).split c ρ h).inner U * _
    rw [S.alike i j c ρ h]
  have core : ∀ j, Core (linkCell (C.period p) (C.denominator N)) (S.sector j).weight G M (ref j) :=
    fun j => ⟨hG, link j⟩
  -- local means agree
  have agree : ∀ i ∈ A, ∀ j ∈ A, ∀ H : Configuration g (side C N p) → ℂ, Measurable H →
      (∀ U, ‖H U‖ ≤ 1) → (∀ U V : Configuration g (side C N p),
        (∀ e, linkCell (C.period p) (C.denominator N) e ∈ ball 0 (s + r + 1) → U e = V e) →
          H U = H V) → ‖(S.sector i).weight.mean H - (S.sector j).weight.mean H‖ ≤ τ :=
    fun i hi j hj H h1 h2 h3 => by
      have h := means_agree (core i) (core j) (fun i => subset_thick _)
        (fun c => (S.sector i).splits c hR) (fun c => (S.sector j).splits c hR)
        (fun c => same i j c R hR) (box i) (box j) (hq i j) (ψ := ψfar q)
        (fun z => sum_nonneg fun _ _ => (Real.exp_pos _).le) (fun z hz => one_le_ψfar hz)
        (growth_pos R).le (step_of_slow (fun z => sum_nonneg fun _ _ => (Real.exp_pos _).le)
          (ψfar_slow q)) h1 h2 h3 m
      have g1 := gapA i hi
      have g2 := gapA j hj
      linarith
  have grow : ∀ (c : Site (C.period p)) (K : Configuration g (side C N p) → ℂ) (hK : K ∈ bounded _ _),
      ReadsCells (C.period p) (C.denominator N) (ball c r) K → ball c (r + 1) ⊆ ball 0 (s + r + 1) →
      ∀ j, ((S.sector j).splits c hr).map (S.sector j).weight ⟨K, hK⟩ ∈
        reads (linkCell (C.period p) (C.denominator N)) (S.sector j).weight (ball 0 (s + r + 1)) :=
    fun c K hK hread hsub j U V hUV => by
      have loc := local_bath (linkCell (C.period p) (C.denominator N)) (S.sector j).weight
        (fun _ : Unit => ball c r) (fun _ => thick (ball c r)) (fun _ => subset_thick _)
        fun _ => (S.sector j).splits c hr
      exact loc.grow () (ball c r) ⟨K, hK⟩ hread U V fun e he => hUV e (hsub
        (union_subset (ball_mono (Nat.le_succ r)) (thick_ball _ _) he))
  have sub1 : ball (0 : Site (C.period p)) (r + 1) ⊆ ball 0 (s + r + 1) := ball_mono (by omega)
  have sub2 : ball (timeCell (C.period p) s) (r + 1) ⊆ ball 0 (s + r + 1) := fun z hz =>
    mem_ball.2 fun a => by
      have a1 := mem_ball.1 hz a
      have a2 := cdist_triangle (z a) (timeCell (C.period p) s a) ((0 : Site (C.period p)) a)
      have a3 : cdist (timeCell (C.period p) s a) ((0 : Site (C.period p)) a) ≤ s := by
        by_cases ha : a = timeAxis
        · subst ha
          refine (cdist_le_of_eq (m := (s : ℤ)) ?_).trans (by simp)
          simp [timeCell]
        · simp [timeCell, Pi.single_eq_of_ne ha, cdist]
      omega
  have haa : ∀ i ∈ A, ∀ j ∈ A, ‖(S.sector i).weight.mean (early C N p W) -
      (S.sector j).weight.mean (early C N p W)‖ ^ 2 ≤ 4 * τ * (‖κA i‖ ^ 2 + ‖κA j‖ ^ 2) :=
    fun i hi j hj => by
      rw [← eA i, ← eA j]
      refine meanSq_agree hτ0 (agree i hi j hj) (κA i) (κA j) (fun U => ?_) (grow 0 _ mX hA sub1 i)
      exact congrFun (((S.sector i).splits 0 hr).bath_congr _ (same i j 0 r hr) _) U
  have hbb' : ∀ i ∈ A, ∀ j ∈ A, ‖(S.sector i).weight.mean (late C N p s W) -
      (S.sector j).weight.mean (late C N p s W)‖ ^ 2 ≤ 4 * τ * (‖κB i‖ ^ 2 + ‖κB j‖ ^ 2) :=
    fun i hi j hj => by
      rw [← eB i, ← eB j]
      refine meanSq_agree hτ0 (agree i hi j hj) (κB i) (κB j) (fun U => ?_)
        (grow (timeCell _ s) _ mY hB sub2 i)
      exact congrFun (((S.sector i).splits (timeCell _ s) hr).bath_congr _
        (same i j (timeCell _ s) r hr) _) U
  have sA : ∑ j ∈ A, (S.sector j).share * ‖κA j‖ ^ 2 ≤ B := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
      mul_nonneg (S.sector j).share_pos.le (sq_nonneg _)) ?_
    simp_rw [nA]; exact s1
  have sB : ∑ j ∈ A, (S.sector j).share * ‖κB j‖ ^ 2 ≤ B := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
      mul_nonneg (S.sector j).share_pos.le (sq_nonneg _)) ?_
    simp_rw [nB]; exact s2
  have main := mixture_error A (fun j _ => (S.sector j).share_pos.le)
    (by rw [hζ]; ring : ∑ j ∈ A, (S.sector j).share = 1 - ζ) hζ0
    ((le_mul_of_one_le_left hζ0 hb2).trans hbζ) he1 (by positivity : 0 ≤ 4 * τ)
    (hP.trans hbζ) (hXa.trans hbζ') (hXb.trans hbζ')
    (fun j _ => by rw [← eA j]; exact norm_mean_sq_le _ (κA j))
    (fun j _ => by rw [← eB j]; exact norm_mean_sq_le _ (κB j)) haa hbb' sA sB
  refine main.trans (add_le_add_left (add_le_add_left ?_ _) _)
  -- decay in each sector
  set E := (Real.exp δ + (2 * (r + 1 : ℕ) + 1) ^ 4 * Real.exp (2 * (r + 1 : ℕ))) *
    Real.exp (-(boxRate R δ * s)) with hE
  have hE0 : 0 ≤ E := by positivity
  have dec : ∀ j ∈ A, (S.sector j).share * ‖((S.sector j).weight.mean fun U =>
      conj (early C N p W U) * late C N p s W U) - conj ((S.sector j).weight.mean (early C N p W)) *
        (S.sector j).weight.mean (late C N p s W)‖ ≤
      (3 * ((S.sector j).share * ‖κA j‖ ^ 2 + (S.sector j).share * ‖κB j‖ ^ 2) +
        (S.sector j).share) * E := fun j hj => by
    have h := (S.sector j).connected_le (core j) hδ (box j) hW hb1 hb hs hp hR hA hB hl
      ((mul_le_mul_of_nonneg_left (gapA j hj) (by positivity)).trans hγ)
    rw [← nA, ← nB] at h
    exact (mul_le_mul_of_nonneg_left h (S.sector j).share_pos.le).trans_eq (by ring)
  refine (sum_le_sum dec).trans ?_
  rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_add_distrib]
  refine mul_le_mul_of_nonneg_right ?_ hE0
  linarith [S.sum_share_le A]

end Torus

/-! ## The limits -/

theorem tendsto_poly_exp (a : ℝ) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun P : ℕ => a * (P : ℝ) ^ n * Real.exp (-(ρ * (P / 4 : ℕ)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun P : ℕ => ρ / 4 * (P : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp h1).const_mul
    (|a| * (4 / ρ) ^ n * Real.exp ρ)
  rw [mul_zero] at h2
  refine squeeze_zero_norm (fun P => ?_) h2
  have h3 : (P : ℝ) ≤ 4 * (P / 4 : ℕ) + 4 := by exact_mod_cast (by omega : P ≤ 4 * (P / 4) + 4)
  have h4 : Real.exp (-(ρ * (P / 4 : ℕ))) ≤ Real.exp ρ * Real.exp (-(ρ / 4 * P)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (P : ℝ) ^ n),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ |a| * (P : ℝ) ^ n * (Real.exp ρ * Real.exp (-(ρ / 4 * P))) := by gcongr
    _ = _ := by
      simp only [Function.comp_apply, mul_pow, div_pow]
      field_simp

theorem card_site (P : ℕ+) : (Fintype.card (Site P) : ℝ) = (P : ℝ) ^ 4 := by
  rw [Fintype.card_fun, ZMod.card]; simp

/-- The two far errors, in terms of the period. -/
theorem far_bound (P : ℕ+) (R s r K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    4 * ((K * (P : ℕ) ^ K : ℕ) : ℝ) * ((P : ℕ) : ℝ) ^ 4 *
        Real.exp (-(δ * sweeps R ((P : ℕ) / 4))) +
      2 * (∑ z ∈ ball (0 : Site P) (s + r + 1), ψfar ((P : ℕ) / 4) z) *
        Real.exp (growth R * sweeps R ((P : ℕ) / 4)) ≤
    4 * K * Real.exp δ * ((P : ℕ) : ℝ) ^ (K + 4) *
        Real.exp (-(boxRate R δ * ((P : ℕ) / 4 : ℕ))) +
      2 * ((2 * (s + r + 1 : ℕ) + 1) ^ 4 * (4 * Real.exp (s + r + 1 : ℕ))) * ((P : ℕ) : ℝ) ^ 0 *
        Real.exp (-(boxRate R δ * ((P : ℕ) / 4 : ℕ))) := by
  obtain ⟨u1, u2⟩ := sweeps_bounds R ((P : ℕ) / 4) hδ
  have u3 := ψfar_sum (P := P) (s + r + 1) ((P : ℕ) / 4)
  refine add_le_add ?_ ?_
  · calc _ ≤ 4 * ((K * (P : ℕ) ^ K : ℕ) : ℝ) * ((P : ℕ) : ℝ) ^ 4 *
          (Real.exp δ * Real.exp (-(boxRate R δ * ((P : ℕ) / 4 : ℕ)))) := by gcongr
      _ = _ := by push_cast; ring
  · calc _ ≤ 2 * ((2 * (s + r + 1 : ℕ) + 1) ^ 4 * (4 * Real.exp (s + r + 1 : ℕ)) *
          Real.exp (-((P : ℕ) / 4 : ℕ))) * Real.exp (growth R * sweeps R ((P : ℕ) / 4)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u3 zero_le_two) (Real.exp_pos _).le
      _ = 2 * ((2 * (s + r + 1 : ℕ) + 1) ^ 4 * (4 * Real.exp (s + r + 1 : ℕ))) *
          (Real.exp (-((P : ℕ) / 4 : ℕ)) * Real.exp (growth R * sweeps R ((P : ℕ) / 4))) := by ring
      _ ≤ _ := by
          rw [pow_zero, mul_one]
          exact mul_le_mul_of_nonneg_left u2 (by positivity)

set_option maxHeartbeats 1000000 in
/-- **The clauses give `LocalDecay`**, at the rate `boxRate R δ` of the box condition. -/
theorem localDecay_of_core {C : WilsonFamily g} (real : Upstream.Realizes C)
    {S : ∀ N p, LocalSectors C N p} {G : ∀ N p, Set (Configuration g (side C N p))}
    (hG : ∀ N p, MeasurableSet (G N p)) (box : CoreBox C S) (smooth : CoreSmooth C S)
    (reached : CoreReached C S G) (rare : CoreRare C G) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨R, δ, hδ, box⟩ := box
  obtain ⟨κ, K, reached⟩ := reached
  have hm := boxRate_pos R hδ
  refine ⟨boxRate R δ, hm, fun star' tok n v f hf => ?_⟩
  have hmdef : boxRate R δ = boxRate R δ := rfl
  have reg := real.construction.1
  obtain ⟨r₁, hr₁⟩ := word_reads reg v f
  obtain ⟨r, hr, B', hB'⟩ := smooth n v f hf (r₁ + 2)
  choose b₂ hb₂ using fun s => exists_uniform_smear_bound real (pairTokens star' v) (pairTest f hf s)
  obtain ⟨b₁, hb₁⟩ := exists_uniform_smear_bound real v f
  set B := |B'| with hB
  have hB0 : 0 ≤ B := abs_nonneg _
  set Γ : ℝ := Real.exp δ + (2 * (r + 1 : ℕ) + 1) ^ 4 * Real.exp (2 * (r + 1 : ℕ)) with hΓ
  have hΓ0 : 0 ≤ Γ := by positivity
  set K₁ : ℝ := (6 * B + 1) * Γ with hK₁
  set K₂ : ℝ := ∑ s ∈ range (2 * r + 2), (|b₂ s| + b₁ ^ 2) * Real.exp (boxRate R δ * s) with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := sum_nonneg fun s _ => by positivity
  refine ⟨K₁ + K₂, fun s _ η hη => ?_⟩
  by_cases hsr : s < 2 * r + 2
  · filter_upwards [hb₂ s, hb₁] with p h1 h2
    refine Eventually.frequently ?_
    filter_upwards [h1, h2] with N h1 h2
    have h3 : (|b₂ s| + b₁ ^ 2) * Real.exp (boxRate R δ * s) ≤ K₂ :=
      single_le_sum (f := fun s : ℕ => (|b₂ s| + b₁ ^ 2) * Real.exp (boxRate R δ * s))
        (fun s _ => by positivity) (mem_range.2 hsr)
    have h4 : |b₂ s| + b₁ ^ 2 ≤ K₂ * Real.exp (-(boxRate R δ * s)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; exact h3
    have h5 : 0 ≤ K₁ * Real.exp (-(boxRate R δ * s)) := by positivity
    calc _ ≤ ‖C.smear N p (pairTokens star' v) (pairTest f hf s)‖ +
          ‖star (C.smear N p v f) * C.smear N p v f‖ := norm_sub_le _ _
      _ ≤ |b₂ s| + b₁ ^ 2 := by
          refine add_le_add (h1.trans (le_abs_self _)) ?_
          rw [norm_mul, norm_star, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ _ := by rw [add_mul]; linarith
  -- long times
  set τ := η / (8 * (B + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  -- how many powers of the sup norm the core must beat
  set ρ := Real.exp (-(δ * sweeps R s)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ρ ^ 2 by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨Rf, hRf⟩ := exists_time_bound f
  have hin : Inside f Rf := fun z hz => hRf z (subset_tsupport _ hz)
  have hper : ∀ᶠ p : ℕ in atTop, 2 * s + (2 * R + 4) + 2 * (Rf + s) ≤ (C.period p : ℕ) :=
    C.periodStrict.tendsto_atTop.eventually_ge_atTop _
  have hfar : ∀ᶠ p : ℕ in atTop,
      4 * K * Real.exp δ * ((C.period p : ℕ) : ℝ) ^ (K + 4) *
          Real.exp (-(boxRate R δ * ((C.period p : ℕ) / 4 : ℕ))) +
        2 * ((2 * (s + r + 1 : ℕ) + 1) ^ 4 * (4 * Real.exp (s + r + 1 : ℕ))) *
          ((C.period p : ℕ) : ℝ) ^ 0 *
            Real.exp (-(boxRate R δ * ((C.period p : ℕ) / 4 : ℕ))) < τ / 2 := by
    have h := ((tendsto_poly_exp (4 * K * Real.exp δ) (K + 4) hm).add (tendsto_poly_exp
      (2 * ((2 * (s + r + 1 : ℕ) + 1) ^ 4 * (4 * Real.exp (s + r + 1 : ℕ)))) 0 hm)).comp
        C.periodStrict.tendsto_atTop
    rw [add_zero] at h
    exact h.eventually_lt_const (half_pos hτ0)
  filter_upwards [box, hB' s, reached, rare n v f hf (2 * (2 + k)), hper, hfar] with
    p hbox hsm hre hra hp hfar
  set P : ℕ := (C.period p : ℕ) with hP
  set M : ℕ := K * P ^ K with hM
  set D : ℝ := 16 * M * (P : ℝ) ^ 4 + 1 with hD
  have hD1 : 1 ≤ D := by rw [hD]; have : (0:ℝ) ≤ 16 * M * (P : ℝ) ^ 4 := by positivity
                         linarith
  obtain ⟨ξ, hξ0, z1, z2, z3, z4⟩ : ∃ ξ : ℝ, 0 < ξ ∧ 16 * (2 * D) ^ k * ξ ≤ 1 ∧ (1 + κ) * ξ ≤ 1 ∧
      (1 + κ) * ξ * (4 + 3 * B) ≤ η / 2 ∧ 4 * ξ ≤ τ / 2 := by
    have a1 : 0 < 1 / (16 * (2 * D) ^ k) := by positivity
    have a2 : (0 : ℝ) < 1 / (1 + κ) := by positivity
    have a3 : 0 < η / 2 / ((1 + κ) * (4 + 3 * B)) := by positivity
    have a4 : 0 < τ / 2 / 4 := by positivity
    refine ⟨min (min (1 / (16 * (2 * D) ^ k)) (1 / (1 + κ)))
      (min (η / 2 / ((1 + κ) * (4 + 3 * B))) (τ / 2 / 4)), lt_min (lt_min a1 a2) (lt_min a3 a4),
      ?_, ?_, ?_, ?_⟩
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]
      exact (min_le_left _ _).trans (min_le_left _ _)
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]
      exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [mul_right_comm, mul_comm, ← le_div_iff₀ (by positivity)]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]
      exact (min_le_right _ _).trans (min_le_right _ _)
  refine (hbox.and_eventually (hsm.and (hre.and ((hra (ξ ^ 2) (by positivity)).and (hr₁.and
    (reg.eventually_beta_pos.and ((eventually_all.2 fun i => tok.translate (v i)).and
      (eventually_all.2 fun i => tok.reflection (v i))))))))).mono ?_
  rintro N ⟨hbox, ⟨s1, s2⟩, ⟨hκ, ref, hq, cov, link⟩, ⟨b, hb1, hb, hbε⟩, hrd, hβ, ht, hr'⟩
  haveI := C.probability; haveI := C.invariantHaar
  set ε := offCore C N p (G N p) with hε
  have hε0 : 0 ≤ ε := Weight.gap_nonneg _
  have hε1 : ε ≤ 1 := Weight.gap_le_one _ (hG N p)
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hεs : ε ≤ √ε := by
    calc ε = √ε * √ε := (Real.mul_self_sqrt hε0).symm
      _ ≤ √ε * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hε1) (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  have hx : b ^ (2 + k) * √ε ≤ ξ := by
    refine le_of_sq_le_sq ?_ hξ0.le
    rw [mul_pow, Real.sq_sqrt hε0, ← pow_mul, mul_comm (2 + k)]
    exact hbε
  have hx2 : b ^ 2 * √ε ≤ ξ := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hb1 (Nat.le_add_right 2 k)) (Real.sqrt_nonneg _)).trans hx
  have hx0 : √ε ≤ ξ := (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ hb1)).trans hx2
  -- the late time
  have hDb : 1 ≤ D * b := one_le_mul_of_one_le_of_one_le hD1 hb1
  obtain ⟨l, l1, l2⟩ := exists_nat_pow_near hDb (one_lt_two : (1 : ℝ) < 2)
  have hW : word C N p v f ∈ bounded _ g.image := mem_bounded_of_continuous (continuous_word reg v f)
  have rdA : ReadsCells (C.period p) (C.denominator N) (ball 0 r)
      (early C N p (word C N p v f)) := fun U V hUV =>
    reads_mirror (hrd p) U V fun e he => hUV e (ball_mono hr he)
  have rdB : ReadsCells (C.period p) (C.denominator N) (ball (timeCell _ s) r)
      (late C N p s (word C N p v f)) := fun U V hUV =>
    reads_translate (hrd p) s U V fun e he => hUV e (ball_mono (by omega) he)
  have hms : Measurable (word C N p v f) := hW.1
  have e1 : C.smear N p (pairTokens star' v) (pairTest f hf s) =
      (wholeSector C N p).weight.mean fun U =>
        conj (early C N p (word C N p v f) U) * late C N p s (word C N p v f) U := by
    rw [smear_eq_word reg (hβ p).le, mean_whole]
    congr 1; funext U
    exact word_pair (fun i => ht i p) (fun i => hr' i p) hin s (by exact_mod_cast (by omega :
      2 * (Rf + s) ≤ (C.period p : ℕ))) U
  have x1 : (wholeSector C N p).weight.mean (early C N p (word C N p v f)) = C.smear N p v f := by
    rw [mean_whole, integral_early C N p hms, smear_eq_word reg (hβ p).le v f]
  have x2 : (wholeSector C N p).weight.mean (late C N p s (word C N p v f)) = C.smear N p v f := by
    rw [mean_whole, integral_late C N p s, smear_eq_word reg (hβ p).le v f]
  have cardP : (Fintype.card (Site (C.period p)) : ℝ) = (P : ℝ) ^ 4 := card_site _
  have key := torus_estimate (hG N p) cov hκ ref hq link hδ hbox hW hb1 hb (r := r) (s := s) (l := l)
    (m := sweeps R (P / 4)) (by omega) (by omega) (by omega) rdA rdB hε.symm
    (by
      rw [cardP]
      refine le_trans ?_ l2.le
      rw [hD]
      have : 0 ≤ b := hb0.le
      nlinarith)
    (by
      have y1 : ((2 : ℝ) ^ (l + 1)) ≤ 2 * (D * b) := by rw [pow_succ]; linarith
      have y2 : (((2 : ℝ) ^ (l + 1)) ^ k)⁻¹ ≤ ρ ^ (2 * (l + 1)) := by
        calc (((2 : ℝ) ^ (l + 1)) ^ k)⁻¹ = ((1 / 2 : ℝ) ^ k) ^ (l + 1) := by
              rw [← pow_mul, ← pow_mul, mul_comm (l + 1) k, one_div, inv_pow]
          _ ≤ (ρ ^ 2) ^ (l + 1) := pow_le_pow_left₀ (by positivity) hk.le _
          _ = _ := by rw [← pow_mul]
      refine le_trans ?_ y2
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      calc 16 * b ^ 2 * √ε * ((2 : ℝ) ^ (l + 1)) ^ k ≤ 16 * b ^ 2 * √ε * (2 * (D * b)) ^ k := by
            gcongr
        _ = 16 * (2 * D) ^ k * (b ^ (2 + k) * √ε) := by rw [pow_add, mul_pow, mul_pow, mul_pow]; ring
        _ ≤ 16 * (2 * D) ^ k * ξ := by gcongr
        _ ≤ 1 := z1)
    hτ0
    (by
      have h := far_bound (C.period p) R s r K hδ
      have h' : 4 * (M : ℝ) * (P : ℝ) ^ 4 * Real.exp (-(δ * sweeps R (P / 4))) +
          2 * (∑ z ∈ ball (0 : Site (C.period p)) (s + r + 1), ψfar ((C.period p : ℕ) / 4) z) *
            Real.exp (growth R * sweeps R (P / 4)) ≤ τ / 2 := h.trans hfar.le
      rw [cardP]
      linarith)
    (e := (1 + κ) * ξ)
    (by
      calc b ^ 2 * (ε + κ * √ε) ≤ b ^ 2 * (√ε + κ * √ε) := by gcongr
        _ = (1 + κ) * (b ^ 2 * √ε) := by ring
        _ ≤ _ := by gcongr) z2 (B := B) (s1.trans (le_abs_self _)) (s2.trans (le_abs_self _)) x1 x2
  rw [e1, Complex.star_def]
  refine key.trans ?_
  have h6 : 0 ≤ K₂ * Real.exp (-(boxRate R δ * s)) := by positivity
  have h7 : 4 * τ * B ≤ η / 2 := by
    rw [hτ, show 4 * (η / (8 * (B + 1))) * B = η / 2 * (B / (B + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  rw [add_mul, hK₁, mul_assoc]
  linarith

end YangMills.LocalBox

#print axioms YangMills.LocalBox.localDecay_of_core
