import MassGap.LocalBoxInfluence
import MassGap.TransferClustering

/-! # Unit cells on the periodic Wilson lattice

The torus of the construction has side `P * D` lattice steps, `P` in physical units. `linkCell` sends
a link to the physical unit cube that contains its base point, a site of `(ℤ/P)⁴`. `ball c r` is the
cube of `2r + 1` cells around `c`.

* `splitWilson`: the Wilson weight has the Markov property for every set of cells;
* `torus_mixing`: the finite-box condition for cubes of side `2R + 1` gives decay of correlations at a
  rate that depends only on `R` and the margin, uniformly in `P` and `D`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset
open scoped ComplexConjugate

/-! ## Cells -/

section Cells
variable {P D : ℕ+}

/-- The unit cell of a site. -/
def cellOf (P D : ℕ+) (x : Site (P * D)) : Site P := fun a => (((x a).val / (D : ℕ) : ℕ) : ZMod P.val)

/-- The unit cell of the base point of a link. -/
def linkCell (P D : ℕ+) (e : Site (P * D) × Axis) : Site P := cellOf P D e.1

theorem cell_intCast (x : Site (P * D)) (a : Axis) {t : ℤ} (h : x a = (t : ZMod (P * D : ℕ+).val)) :
    cellOf P D x a = ((t / (D : ℕ) : ℤ) : ZMod P.val) := by
  have hD : ((D : ℕ) : ℤ) ≠ 0 := by exact_mod_cast D.ne_zero
  have h1 : (((x a).val : ℕ) : ℤ) = t % ((P : ℕ) * (D : ℕ) : ℕ) := by
    rw [h, ZMod.val_intCast]; rfl
  have h2 : (((x a).val / (D : ℕ) : ℕ) : ℤ) = t / (D : ℕ) - (P : ℕ) * (t / ((P : ℕ) * (D : ℕ) : ℕ)) := by
    rw [Int.natCast_div, h1, Int.emod_def]
    push_cast
    rw [show t - (P : ℕ) * (D : ℕ) * (t / ((P : ℕ) * (D : ℕ))) =
      t + (D : ℕ) * (-((P : ℕ) * (t / ((P : ℕ) * (D : ℕ))))) by ring, Int.add_mul_ediv_left _ _ hD]
    ring
  show (((x a).val / (D : ℕ) : ℕ) : ZMod P.val) = _
  rw [← Int.cast_natCast (R := ZMod P.val), h2]
  push_cast
  rw [show ((P : ℕ) : ZMod P.val) = 0 from ZMod.natCast_self _]
  ring

/-- Circular distance. -/
def cdist (a b : ZMod P.val) : ℕ := (a - b).valMinAbs.natAbs

theorem cdist_comm (a b : ZMod P.val) : cdist a b = cdist b a := by
  unfold cdist; rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

theorem cdist_triangle (a b c : ZMod P.val) : cdist a c ≤ cdist a b + cdist b c := by
  unfold cdist
  rw [← sub_add_sub_cancel a b c]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

theorem cdist_le_of_eq {a b : ZMod P.val} {m : ℤ} (h : a - b = (m : ZMod P.val)) :
    cdist a b ≤ m.natAbs :=
  ZMod.natAbs_min_of_le_div_two _ _ _ (by rw [ZMod.coe_valMinAbs, h]) (ZMod.natAbs_valMinAbs_le _)

/-- The cube of `2r + 1` cells around `c`. -/
def ball (c : Site P) (r : ℕ) : Finset (Site P) := {z | ∀ a, cdist (z a) (c a) ≤ r}

/-- A set of cells and its neighbours. -/
def thick (Y : Finset (Site P)) : Finset (Site P) := {z | ∃ y ∈ Y, z ∈ ball y 1}

theorem mem_ball {c z : Site P} {r : ℕ} : z ∈ ball c r ↔ ∀ a, cdist (z a) (c a) ≤ r := by
  simp [ball]

theorem mem_thick {Y : Finset (Site P)} {z : Site P} : z ∈ thick Y ↔ ∃ y ∈ Y, z ∈ ball y 1 := by
  simp [thick]

theorem subset_thick (Y : Finset (Site P)) : Y ⊆ thick Y := fun y hy =>
  mem_thick.2 ⟨y, hy, mem_ball.2 fun a => by simp [cdist]⟩

theorem ball_mono {c : Site P} {r r' : ℕ} (h : r ≤ r') : ball c r ⊆ ball c r' := fun _ hz =>
  mem_ball.2 fun a => (mem_ball.1 hz a).trans h

theorem thick_ball (c : Site P) (r : ℕ) : thick (ball c r) ⊆ ball c (r + 1) := fun z hz => by
  obtain ⟨y, hy, hzy⟩ := mem_thick.1 hz
  refine mem_ball.2 fun a => (cdist_triangle _ (y a) _).trans ?_
  have := mem_ball.1 hy a; have := mem_ball.1 hzy a; omega

theorem card_ball (c : Site P) (r : ℕ) : (ball c r).card ≤ (2 * r + 1) ^ 4 := by
  have h : (ball c r).card ≤ (Fintype.piFinset fun _ : Axis => Finset.Icc (-(r : ℤ)) r).card := by
    refine card_le_card_of_injOn (fun z a => (z a - c a).valMinAbs) (fun z hz => ?_) ?_
    · refine Fintype.mem_piFinset.2 fun a => ?_
      have := mem_ball.1 hz a
      unfold cdist at this
      show (z a - c a).valMinAbs ∈ _
      rw [Finset.mem_Icc]; omega
    · intro z _ z' _ h
      funext a
      exact sub_left_injective (ZMod.injective_valMinAbs (congrFun h a))
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  congr 1; omega

end Cells

/-! ## The Wilson weight -/

section Wilson
variable {g : GaugeGroup} {P D : ℕ+}

/-- The energy of one plaquette. -/
def plaqTerm {l : ℕ+} (p : Site l × Directions) (U : Configuration g l) : ℝ :=
  1 - ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ)

/-- The corners of the base points of the links of a plaquette. -/
def corners {l : ℕ+} (p : Site l × Directions) : Finset (Site l) :=
  {p.1, p.1 + Pi.single p.2.val.1 1, p.1 + Pi.single p.2.val.2 1}

theorem plaqTerm_congr {l : ℕ+} (p : Site l × Directions) {U V : Configuration g l}
    (h : ∀ e : Site l × Axis, e.1 ∈ corners p → U e = V e) : plaqTerm p U = plaqTerm p V := by
  unfold plaqTerm plaquette
  rw [h (p.1, _) (by simp [corners]), h (p.1 + _, _) (by simp [corners]),
    h (p.1 + Pi.single p.2.val.2 1, _) (by simp [corners]), h (p.1, p.2.val.2) (by simp [corners])]

theorem continuous_plaqTerm {l : ℕ+} (p : Site l × Directions) :
    Continuous (plaqTerm (g := g) p) := by
  unfold plaqTerm plaquette
  have h : Continuous fun U : Configuration g l => U (p.1, p.2.val.1) *
      (U (p.1 + Pi.single p.2.val.1 1, p.2.val.2) *
        ((U (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ * (U (p.1, p.2.val.2))⁻¹)) := by fun_prop
  have h2 : Continuous fun x : g.image => x.val.val.trace.re :=
    Complex.continuous_re.comp ((continuous_subtype_val.comp continuous_subtype_val).matrix_trace)
  exact continuous_const.sub ((h2.comp h).div_const _)

/-- Base points of links of one plaquette lie in equal or neighbouring cells. -/
theorem corners_close (p : Site (P * D) × Directions) {x y : Site (P * D)} (hx : x ∈ corners p)
    (hy : y ∈ corners p) : cellOf P D x ∈ ball (cellOf P D y) 1 := by
  have key : ∀ z ∈ corners p, ∀ a, ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧
      z a = (((p.1 a).val + ε : ℤ) : ZMod (P * D : ℕ+).val) := fun z hz a => by
    have h0 : p.1 a = (((p.1 a).val : ℤ) : ZMod (P * D : ℕ+).val) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [corners, mem_insert, mem_singleton] at hz
    have one : ∀ i : Axis, ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧ (p.1 + Pi.single i 1 : Site (P * D)) a =
        (((p.1 a).val + ε : ℤ) : ZMod (P * D : ℕ+).val) := fun i => by
      by_cases hi : a = i
      · subst hi
        refine ⟨1, Or.inr rfl, ?_⟩
        rw [Int.cast_add, ← h0, Pi.add_apply, Pi.single_eq_same, Int.cast_one]
      · refine ⟨0, Or.inl rfl, ?_⟩
        rw [add_zero, ← h0, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
    rcases hz with rfl | rfl | rfl
    · exact ⟨0, Or.inl rfl, by rw [add_zero]; exact h0⟩
    · exact one _
    · exact one _
  refine mem_ball.2 fun a => ?_
  obtain ⟨ε, hε, h1⟩ := key x hx a
  obtain ⟨ε', hε', h2⟩ := key y hy a
  rw [cell_intCast x a h1, cell_intCast y a h2]
  refine (cdist_le_of_eq (Int.cast_sub _ _).symm).trans ?_
  set t : ℤ := ((p.1 a).val : ℤ)
  have hD : (0 : ℤ) < (D : ℕ) := by exact_mod_cast D.pos
  have m1 : t / (D : ℕ) ≤ (t + ε) / (D : ℕ) := Int.ediv_le_ediv hD (by omega)
  have m2 : t / (D : ℕ) ≤ (t + ε') / (D : ℕ) := Int.ediv_le_ediv hD (by omega)
  have u : (t + 1) / (D : ℕ) ≤ t / (D : ℕ) + 1 := by
    have : (t + 1) / (D : ℕ) ≤ (t + (D : ℕ) * 1) / (D : ℕ) := Int.ediv_le_ediv hD (by omega)
    rwa [Int.add_mul_ediv_left _ _ hD.ne'] at this
  have m3 : (t + ε) / (D : ℕ) ≤ (t + 1) / (D : ℕ) := Int.ediv_le_ediv hD (by omega)
  have m4 : (t + ε') / (D : ℕ) ≤ (t + 1) / (D : ℕ) := Int.ediv_le_ediv hD (by omega)
  omega

/-- The unnormalized Wilson density. -/
def boltzmann (β : ℝ) {l : ℕ+} (U : Configuration g l) : ℝ := Real.exp (-β * wilsonEnergy U)

theorem energy_eq {l : ℕ+} (U : Configuration g l) : wilsonEnergy U = ∑ p, plaqTerm p U := rfl

/-- The part of the density with plaquettes in a set `A`. -/
def partDensity (β : ℝ) {l : ℕ+} (A : Set (Site l × Directions)) (U : Configuration g l) : ℝ :=
  Real.exp (-β * ∑ p, A.indicator (fun p => plaqTerm p U) p)

theorem continuous_partDensity (β : ℝ) {l : ℕ+} (A : Set (Site l × Directions)) :
    Continuous (partDensity (g := g) β A) := by
  unfold partDensity
  refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_))
  by_cases hp : p ∈ A
  · simpa only [Set.indicator_of_mem hp] using continuous_plaqTerm p
  · simpa only [Set.indicator_of_notMem hp] using continuous_const

theorem borel_configuration (l : ℕ+) : BorelSpace (Configuration g l) := by
  haveI := Transfer.secondCountable_image g
  exact Pi.borelSpace

theorem bdd_of_continuous {l : ℕ+} {F : Configuration g l → ℝ} (hF : Continuous F) :
    ∃ M : ℝ, ∀ U, F U ≤ M := by
  haveI := Transfer.compactSpace_configuration (g := g) l
  obtain ⟨M, hM⟩ := (isCompact_range hF).bddAbove
  exact ⟨M, fun U => hM ⟨U, rfl⟩⟩

/-- **The Markov property of the Wilson weight** at any set `Y` of cells. -/
def splitWilson (P D : ℕ+) (β : ℝ) (Y : Finset (Site P)) :
    Split (linkCell P D) (boltzmann (g := g) (l := P * D) β) Y (thick Y) := by
  let A : Set (Site (P * D) × Directions) := {p | ∃ x ∈ corners p, cellOf P D x ∈ Y}
  exact
  { inner := partDensity β A
    outer := partDensity β Aᶜ
    inner_meas := haveI := borel_configuration (g := g) (P * D)
      (continuous_partDensity β A).measurable
    outer_meas := haveI := borel_configuration (g := g) (P * D)
      (continuous_partDensity β Aᶜ).measurable
    inner_nonneg := fun _ => (Real.exp_pos _).le
    outer_nonneg := fun _ => (Real.exp_pos _).le
    inner_bdd := bdd_of_continuous (continuous_partDensity β A)
    outer_bdd := bdd_of_continuous (continuous_partDensity β Aᶜ)
    eq := fun U => by
      unfold boltzmann partDensity
      rw [← Real.exp_add, ← mul_add, energy_eq, ← sum_add_distrib]
      congr 2
      exact sum_congr rfl fun p _ => (Set.indicator_self_add_compl_apply A
        (fun p => plaqTerm p U) p).symm
    inner_local := fun U V h => by
      unfold partDensity
      congr 2
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : p ∈ A
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        obtain ⟨x, hx, hxY⟩ := hp
        exact plaqTerm_congr p fun e he => h e
          (mem_thick.2 ⟨_, hxY, corners_close p he hx⟩)
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
    outer_local := fun U V h => by
      unfold partDensity
      congr 2
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : p ∈ Aᶜ
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        exact plaqTerm_congr p fun e he => h e fun hY => hp ⟨e.1, he, hY⟩
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp] }

/-- Products of weights with the Markov property have it. -/
def Split.mul {T X Q : Type*} [MeasurableSpace X] {cell : T → Q} {w w' : (T → X) → ℝ}
    {Y Y' : Finset Q} (s : Split cell w Y Y') (s' : Split cell w' Y Y') :
    Split cell (fun U => w U * w' U) Y Y' where
  inner U := s.inner U * s'.inner U
  outer U := s.outer U * s'.outer U
  inner_meas := s.inner_meas.mul s'.inner_meas
  outer_meas := s.outer_meas.mul s'.outer_meas
  inner_nonneg U := mul_nonneg (s.inner_nonneg U) (s'.inner_nonneg U)
  outer_nonneg U := mul_nonneg (s.outer_nonneg U) (s'.outer_nonneg U)
  inner_bdd := by
    obtain ⟨M, hM⟩ := s.inner_bdd
    obtain ⟨M', hM'⟩ := s'.inner_bdd
    exact ⟨M * M', fun U => mul_le_mul (hM U) (hM' U) (s'.inner_nonneg U)
      ((s.inner_nonneg U).trans (hM U))⟩
  outer_bdd := by
    obtain ⟨M, hM⟩ := s.outer_bdd
    obtain ⟨M', hM'⟩ := s'.outer_bdd
    exact ⟨M * M', fun U => mul_le_mul (hM U) (hM' U) (s'.outer_nonneg U)
      ((s.outer_nonneg U).trans (hM U))⟩
  eq U := by rw [s.eq, s'.eq]; ring
  inner_local U V h := by rw [s.inner_local U V h, s'.inner_local U V h]
  outer_local U V h := by rw [s.outer_local U V h, s'.outer_local U V h]

end Wilson

/-! ## Mixing on the torus -/

/-- Growth constant of the supports for cubes of side `2R + 1`. -/
def growth (R : ℕ) : ℝ := (2 * R + 1) ^ 4 * (2 * R + 3) ^ 4 * Real.exp (2 * R + 1)

/-- **The rate**, in inverse physical units. It depends on the box `R` and the margin `δ` only. -/
def boxRate (R : ℕ) (δ : ℝ) : ℝ := min (δ / (2 * ⌈growth R⌉₊)) (1 / 2)

theorem growth_pos (R : ℕ) : 0 < growth R := by unfold growth; positivity

theorem boxRate_pos (R : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < boxRate R δ := by
  have : 0 < ⌈growth R⌉₊ := Nat.ceil_pos.2 (growth_pos R)
  exact lt_min (by positivity) (by norm_num)

/-- The cell at time `s` on the time axis. -/
def timeCell (P : ℕ+) (s : ℕ) : Site P := Pi.single timeAxis (s : ZMod P.val)

section Mixing
variable {T X : Type*} [Fintype T] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {P : ℕ+} {cell : T → Site P} {w : Weight T μ}

theorem torus_mixing {R : ℕ} (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    {δ : ℝ} (hδ : 0 < δ) (h : BlockContracts μ cell w.toFun (fun i : Site P => ball i R) δ)
    (J : Joined cell w.toFun) {A B : Obs w} {r t : ℕ} (ht : 2 * t ≤ (P : ℕ))
    (hA : A ∈ reads cell w (ball 0 r)) (hB : B ∈ reads cell w (ball (timeCell P t) r)) :
    ‖(w.mean fun U => conj (A U) * B U) - conj (w.mean A) * w.mean B‖ ≤
      2 * ‖A‖ * ‖B‖ * ((Real.exp δ + (2 * r + 1) ^ 4 * Real.exp (2 * r)) *
        Real.exp (-(boxRate R δ * t))) := by
  let ψ : Site P → ℝ := fun z => Real.exp ((r : ℝ) - cdist (z timeAxis) 0)
  have hψ : ∀ z, 0 ≤ ψ z := fun z => (Real.exp_pos _).le
  have hstep : ∀ z, ∑ i with z ∈ ball i R, ∑ z' ∈ thick (ball i R), ψ z' ≤ growth R * ψ z := by
    intro z
    have c1 : (#{i | z ∈ ball i R} : ℝ) ≤ (2 * R + 1) ^ 4 := by
      have e : ({i | z ∈ ball i R} : Finset (Site P)) = ball z R := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_ball]
        exact forall_congr' fun a => by rw [cdist_comm]
      rw [e]; exact_mod_cast card_ball z R
    have c2 : ∀ i, z ∈ ball i R → ∑ z' ∈ thick (ball i R), ψ z' ≤
        (2 * R + 3) ^ 4 * (Real.exp (2 * R + 1) * ψ z) := fun i hi => by
      have h1 : ∀ z' ∈ thick (ball i R), ψ z' ≤ Real.exp (2 * R + 1) * ψ z := fun z' hz' => by
        have a1 := mem_ball.1 (thick_ball i R hz') timeAxis
        have a2 := mem_ball.1 hi timeAxis
        have a3 := cdist_triangle (z timeAxis) (i timeAxis) 0
        have a4 := cdist_triangle (i timeAxis) (z' timeAxis) 0
        rw [cdist_comm (i timeAxis) (z' timeAxis)] at a4
        have a5 : (cdist (z timeAxis) 0 : ℝ) ≤ 2 * R + 1 + cdist (z' timeAxis) 0 := by
          exact_mod_cast (by omega : cdist (z timeAxis) 0 ≤ 2 * R + 1 + cdist (z' timeAxis) 0)
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have h2 : ((thick (ball i R)).card : ℝ) ≤ (2 * R + 3) ^ 4 := by
        have := (card_le_card (thick_ball i R)).trans (card_ball i (R + 1))
        calc ((thick (ball i R)).card : ℝ) ≤ ((2 * (R + 1) + 1) ^ 4 : ℕ) := by exact_mod_cast this
          _ = _ := by push_cast; ring
      calc _ ≤ ∑ _z' ∈ thick (ball i R), Real.exp (2 * R + 1) * ψ z := sum_le_sum h1
        _ = (thick (ball i R)).card * (Real.exp (2 * R + 1) * ψ z) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.exp_pos _).le (hψ z))
    calc _ ≤ ∑ i with z ∈ ball i R, (2 * R + 3) ^ 4 * (Real.exp (2 * R + 1) * ψ z) :=
          sum_le_sum fun i hi => c2 i (mem_filter.1 hi).2
      _ = #{i | z ∈ ball i R} * ((2 * R + 3) ^ 4 * (Real.exp (2 * R + 1) * ψ z)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * R + 1) ^ 4 * ((2 * R + 3) ^ 4 * (Real.exp (2 * R + 1) * ψ z)) :=
          mul_le_mul_of_nonneg_right c1 (by have := hψ z; positivity)
      _ = _ := by unfold growth; ring
  have h1 : ∀ z ∈ ball (0 : Site P) r, 1 ≤ ψ z := fun z hz => Real.one_le_exp (by
    have := mem_ball.1 hz timeAxis
    have h' : (cdist (z timeAxis) 0 : ℝ) ≤ r := by exact_mod_cast this
    linarith)
  have hsum : ∑ z ∈ ball (timeCell P t) r, ψ z ≤
      (2 * r + 1) ^ 4 * Real.exp (2 * r) * Real.exp (-t) := by
    have h2 : ∀ z ∈ ball (timeCell P t) r, ψ z ≤ Real.exp (2 * r) * Real.exp (-t) := fun z hz => by
      have a1 := mem_ball.1 hz timeAxis
      have a2 := cdist_triangle ((t : ℕ) : ZMod P.val) (z timeAxis) 0
      have e1 : timeCell P t timeAxis = ((t : ℕ) : ZMod P.val) := by simp [timeCell]
      have e2 : cdist ((t : ℕ) : ZMod P.val) 0 = t := by
        unfold cdist
        rw [sub_zero, ZMod.valMinAbs_natCast_of_le_half (show t ≤ P.val / 2 by omega)]
        rfl
      rw [e1, cdist_comm] at a1
      rw [e2] at a2
      have a3 : (t : ℝ) ≤ r + cdist (z timeAxis) 0 := by
        exact_mod_cast (by omega : t ≤ r + cdist (z timeAxis) 0)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ ∑ _z ∈ ball (timeCell P t) r, Real.exp (2 * r) * Real.exp (-t) := sum_le_sum h2
      _ = (ball (timeCell P t) r).card * (Real.exp (2 * r) * Real.exp (-t)) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * r + 1) ^ 4 * (Real.exp (2 * r) * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_ball _ r) (by positivity)
      _ = _ := by ring
  -- number of sweeps
  set c : ℕ := ⌈growth R⌉₊ with hc
  have hc0 : 0 < c := Nat.ceil_pos.2 (growth_pos R)
  have hcg : growth R ≤ c := Nat.le_ceil _
  set m : ℕ := t / (2 * c) with hm
  have m1 : (m : ℝ) * (2 * c) ≤ t := by
    exact_mod_cast Nat.div_mul_le_self t (2 * c)
  have m2 : (t : ℝ) ≤ (m + 1) * (2 * c) := by
    exact_mod_cast (Nat.lt_div_mul_add (a := t) (b := 2 * c) (by omega)).le.trans_eq
      (by rw [hm]; ring)
  have key := weight_mixing (fun i => subset_thick _) s h J hψ
    (growth_pos R).le hstep hA hB h1 m
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
  have b1 : Real.exp (-(δ * m)) ≤ Real.exp δ * Real.exp (-(boxRate R δ * t)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have r1 : boxRate R δ * t ≤ δ / (2 * c) * t :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    have r2 : δ / (2 * c) * t ≤ δ * (m + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left m2 hδ.le
    linarith
  have b2 : (∑ z ∈ ball (timeCell P t) r, ψ z) * Real.exp (growth R * m) ≤
      (2 * r + 1) ^ 4 * Real.exp (2 * r) * Real.exp (-(boxRate R δ * t)) := by
    calc _ ≤ (2 * r + 1) ^ 4 * Real.exp (2 * r) * Real.exp (-t) * Real.exp (growth R * m) :=
          mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
      _ = (2 * r + 1) ^ 4 * Real.exp (2 * r) * Real.exp (-t + growth R * m) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have r1 : boxRate R δ * t ≤ 1 / 2 * t :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
        have r2 : growth R * m ≤ c * m := mul_le_mul_of_nonneg_right hcg (Nat.cast_nonneg _)
        linarith
  linarith [add_mul (Real.exp δ) ((2 * (r : ℝ) + 1) ^ 4 * Real.exp (2 * r))
    (Real.exp (-(boxRate R δ * t)))]

end Mixing

end YangMills.LocalBox
