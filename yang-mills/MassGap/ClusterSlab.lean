import MassGap.RefereeBox
import MassGap.ClusterConvex

/-! # Decay between two time slabs of any thickness

**The mass gap is not proved.** The bound of `connected_le_of_relaxes` has the size of the box in its constant. Here the
observables are averaged over **any** sets of cells `Y`, `Y'` inside two disjoint time slabs. The constant grows only like the
number of cells of the torus, and the rate is per unit of the distance between the slabs.

* `slab_mixing`: the bound for a weight on a torus of cells;
* `whole_connected_le`: the bound for a reflected and a translated word in the Wilson law;
* `meanSq_translate`: the mean square of an averaged observable does not change under translation. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset Function
open YangMills.Transfer
open scoped ComplexConjugate InnerProductSpace Topology

/-- The cells within time distance `h` of the time `s`. -/
def timeSlab (P : ℕ+) (s h : ℕ) : Finset (Site P) := {z | cdist (z timeAxis) (s : ZMod P.val) ≤ h}

section Slab
variable {P : ℕ+}

theorem mem_timeSlab {s h : ℕ} {z : Site P} : z ∈ timeSlab P s h ↔ cdist (z timeAxis) (s : ZMod P.val) ≤ h := by
  simp [timeSlab]

theorem timeSlab_mono {s h h' : ℕ} (hh : h ≤ h') : timeSlab P s h ⊆ timeSlab P s h' := fun _ hz =>
  mem_timeSlab.2 ((mem_timeSlab.1 hz).trans hh)

theorem thick_timeSlab {s h : ℕ} {Y : Finset (Site P)} (hY : Y ⊆ timeSlab P s h) : thick Y ⊆ timeSlab P s (h + 1) :=
  fun z hz => by
    obtain ⟨y, hy, hzy⟩ := mem_thick.1 hz
    have h1 := mem_timeSlab.1 (hY hy)
    have h2 := mem_ball.1 hzy timeAxis
    have h3 := cdist_triangle (z timeAxis) (y timeAxis) (s : ZMod P.val)
    exact mem_timeSlab.2 (by omega)

theorem ball_timeSlab (s h : ℕ) : ball (timeCell P s) h ⊆ timeSlab P s h := fun z hz => by
  have := mem_ball.1 hz timeAxis
  rw [timeCell, Pi.single_eq_same] at this
  exact mem_timeSlab.2 this

theorem ball_timeSlab_zero (h : ℕ) : ball (0 : Site P) h ⊆ timeSlab P 0 h := fun z hz =>
  mem_timeSlab.2 (by simpa using mem_ball.1 hz timeAxis)

/-- Cells of the slab at time `s` are far from time `0`. -/
theorem far_of_timeSlab {s h : ℕ} (hs : 2 * s ≤ (P : ℕ)) {z : Site P} (hz : z ∈ timeSlab P s h) :
    s ≤ h + cdist (z timeAxis) 0 := by
  have a1 := mem_timeSlab.1 hz
  have a2 := cdist_triangle ((s : ℕ) : ZMod P.val) (z timeAxis) 0
  have e2 : cdist ((s : ℕ) : ZMod P.val) 0 = s := by
    unfold cdist
    rw [sub_zero, ZMod.valMinAbs_natCast_of_le_half (show s ≤ P.val / 2 by omega)]
    rfl
  rw [e2, cdist_comm] at a2
  omega

theorem timeSlab_disjoint {s h h' : ℕ} (hs : 2 * s ≤ (P : ℕ)) (hh : h + h' < s) :
    Disjoint (timeSlab P 0 h) (timeSlab P s h') := by
  rw [disjoint_left]
  intro z h1 h2
  have a1 : cdist (z timeAxis) 0 ≤ h := by simpa using mem_timeSlab.1 h1
  have := far_of_timeSlab hs h2
  omega

theorem cells_card : Fintype.card (Site P) = (P : ℕ) ^ 4 := by
  show Fintype.card (Axis → ZMod P.val) = _
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

end Slab

section Mixing
variable {T X : Type*} [Fintype T] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- **Decay between two slabs**, with the mean-square norms and the number of cells as constants. -/
theorem slab_mixing {P : ℕ+} {cell : T → Site P} {w : Weight T μ} {R : ℕ}
    (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R))) {δ : ℝ} (hδ : 0 < δ) (h : Relaxes w s δ)
    {A B : Obs w} {a t d : ℕ} (ht : 2 * t ≤ (P : ℕ)) (hd : t = 2 * a + d) {YA YB : Finset (Site P)}
    (hYA : YA ⊆ timeSlab P 0 a) (hYB : YB ⊆ timeSlab P t a) (hA : A ∈ reads cell w YA) (hB : B ∈ reads cell w YB) :
    ‖(w.mean fun U => conj (A U) * B U) - conj (w.mean A) * w.mean B‖ ≤
      2 * ‖A‖ * ‖B‖ * ((Real.exp δ + (P : ℕ) ^ 4) * Real.exp (-(boxRate R δ * d))) := by
  have h1 : ∀ z ∈ YA, 1 ≤ ψnear a z := fun z hz => Real.one_le_exp (by
    have h' : (cdist (z timeAxis) 0 : ℝ) ≤ a := by exact_mod_cast (by simpa using mem_timeSlab.1 (hYA hz))
    linarith)
  have hψ : ∀ z : Site P, 0 ≤ ψnear a z := fun z => (Real.exp_pos _).le
  have hsum : ∑ z ∈ YB, ψnear a z ≤ (P : ℕ) ^ 4 * Real.exp (-d) := by
    have h2 : ∀ z ∈ YB, ψnear a z ≤ Real.exp (-d) := fun z hz => Real.exp_le_exp.2 (by
      have h' : (t : ℝ) ≤ a + cdist (z timeAxis) 0 := by exact_mod_cast far_of_timeSlab ht (hYB hz)
      have h'' : (t : ℝ) = 2 * a + d := by exact_mod_cast hd
      linarith)
    calc _ ≤ ∑ _z ∈ YB, Real.exp (-(d : ℝ)) := sum_le_sum h2
      _ = #YB * Real.exp (-(d : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have := card_le_univ YB; rw [cells_card] at this; exact_mod_cast this) (Real.exp_pos _).le
  have hn : (0 : ℝ) < Fintype.card (Site P) := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card (Site P) : ℝ) with hndef
  set m := sweeps R d with hm
  have key := abstract_mixing (local_bath cell w _ _ (fun i => subset_thick _) s) (Obs.norm_one w)
    (bath_one s fun i => subset_thick _) (Real.exp_pos _) h hψ (growth_pos R).le
    (step_of_slow hψ (ψnear_slow a)) hA hB h1 (Fintype.card (Site P) * m)
  rw [Obs.inner_one, Obs.one_inner, Obs.inner_eq] at key
  obtain ⟨b1, b2⟩ := sweeps_bounds R d hδ
  have e1 : Real.exp (-(δ / n)) ^ (Fintype.card (Site P) * m) = Real.exp (-(δ * m)) := by
    rw [← Real.exp_nat_mul]; congr 1; rw [Nat.cast_mul, ← hndef]; field_simp
  have e2 : (1 + growth R / n) ^ (Fintype.card (Site P) * m) ≤ Real.exp (growth R * m) := by
    calc _ ≤ Real.exp (growth R / n) ^ (Fintype.card (Site P) * m) := by
          refine pow_le_pow_left₀ (by have := growth_pos R; positivity) ?_ _
          linarith [Real.add_one_le_exp (growth R / n)]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; rw [Nat.cast_mul, ← hndef]; field_simp
  have e3 : (∑ z ∈ YB, ψnear a z) * (1 + growth R / n) ^ (Fintype.card (Site P) * m) ≤
      (P : ℕ) ^ 4 * Real.exp (-(boxRate R δ * d)) := by
    calc _ ≤ (P : ℕ) ^ 4 * Real.exp (-d) * Real.exp (growth R * m) :=
          mul_le_mul hsum e2 (by have := growth_pos R; positivity) (by positivity)
      _ = (P : ℕ) ^ 4 * (Real.exp (-d) * Real.exp (growth R * m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by positivity)
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [e1, add_mul]
  exact add_le_add b1 e3

/-! ## Relabelling the links -/

variable {Q : Type*} [DecidableEq Q]

theorem integral_relabel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (σ : T ≃ T) (G : (T → X) → E) :
    ∫ V, G (fun e => V (σ e)) ∂(Measure.pi fun _ : T => μ) = ∫ V, G V ∂(Measure.pi fun _ : T => μ) := by
  rw [← (measurePreserving_piCongrLeft (fun _ : T => μ) σ.symm).integral_comp' (g := G)]
  congr 1; funext V; congr 1; funext e
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => X) σ.symm V (σ e)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

theorem heat_relabel {cell : T → Q} {w : (T → X) → ℝ} {D D' : Finset Q} (σ : T ≃ T)
    (hw : ∀ U : T → X, w (fun e => U (σ e)) = w U) (hD : ∀ e, cell (σ e) ∈ D' ↔ cell e ∈ D) (F : (T → X) → ℂ) (U : T → X) :
    heat μ cell w D' (fun U => F fun e => U (σ e)) U = heat μ cell w D F fun e => U (σ e) := by
  have e : ∀ V, (fun e => glue cell D' U V (σ e)) = glue cell D (fun e => U (σ e)) fun e => V (σ e) := fun V => by
    funext e; unfold glue; simp only [hD]
  have w1 : ∀ V, w (glue cell D' U V) = w (glue cell D (fun e => U (σ e)) fun e => V (σ e)) := fun V => by
    rw [← e, hw]
  unfold heat
  simp_rw [e, w1]
  rw [integral_relabel σ fun V => w (glue cell D (fun e => U (σ e)) V),
    integral_relabel σ fun V => F (glue cell D (fun e => U (σ e)) V) * (w (glue cell D (fun e => U (σ e)) V) : ℂ)]

theorem meanSq_relabel {cell : T → Q} {w : (T → X) → ℝ} {D D' : Finset Q} (σ : T ≃ T)
    (hw : ∀ U : T → X, w (fun e => U (σ e)) = w U) (hD : ∀ e, cell (σ e) ∈ D' ↔ cell e ∈ D) (F : (T → X) → ℂ) :
    meanSq μ w (heat μ cell w D' fun U => F fun e => U (σ e)) = meanSq μ w (heat μ cell w D F) := by
  unfold meanSq
  congr 1
  rw [← integral_relabel σ fun U => ‖heat μ cell w D F U‖ ^ 2 * w U]
  congr 1; funext U
  rw [heat_relabel σ hw hD, hw]

end Mixing

/-! ## The Wilson law -/

section Wilson
variable {g : GaugeGroup} {C : WilsonFamily g} {N p : ℕ}

/-- The Markov property of the whole Wilson law at any set of cells. -/
def splitWhole (C : WilsonFamily g) (N p : ℕ) (Y : Finset (Site (C.period p))) :
    Split (linkCell (C.period p) (C.denominator N)) (wholeSector C N p).weight.toFun Y (thick Y) :=
  (splitOne _ _ _).mul (splitWilson (C.period p) (C.denominator N) (C.beta N p) Y)

/-- **Translation does not change the mean square of an averaged observable.** -/
theorem meanSq_translate (s : ℕ) (Y : Finset (Site (C.period p))) (W : Configuration g (side C N p) → ℂ) :
    meanSq C.haar (wholeSector C N p).density ((wholeSector C N p).average (Y.image (· + timeCell _ s)) (late C N p s W)) =
      meanSq C.haar (wholeSector C N p).density ((wholeSector C N p).average Y W) := by
  haveI := C.probability
  let b := timeStep (side C N p) ((s * C.denominator N : ℕ) : ZMod (side C N p).val)
  refine meanSq_relabel (μ := C.haar) (cell := linkCell (C.period p) (C.denominator N))
    ((Equiv.addRight b).prodCongr (Equiv.refl Axis)) (fun U => ?_) (fun e => ?_) W
  · show 1 * Real.exp (-C.beta N p * wilsonEnergy (translate b U)) = 1 * Real.exp (-C.beta N p * wilsonEnergy U)
    rw [wilsonEnergy_translate]
  · show cellOf _ _ (e.1 + b) ∈ _ ↔ _
    rw [cell_translate]
    exact (add_left_injective (timeCell (C.period p) s)).mem_finset_image

/-- **Decay of a reflected and a translated observable**, averaged over any sets of cells in two disjoint slabs. -/
theorem whole_connected_le {R : ℕ} {δ : ℝ} (hδ : 0 < δ) (hR : 2 * R + 4 ≤ (C.period p : ℕ))
    (h : (wholeSector C N p).Relaxing R δ) {W : Configuration g (side C N p) → ℂ} (hW : W ∈ bounded _ g.image)
    {a s d : ℕ} (hd : s = 2 * (a + 1) + d) (hp : 2 * s ≤ (C.period p : ℕ)) {YA YB Y Y' : Finset (Site (C.period p))}
    (sA : YA ⊆ timeSlab _ 0 a) (sB : YB ⊆ timeSlab _ s a) (sY : Y ⊆ timeSlab _ 0 a) (sY' : Y' ⊆ timeSlab _ s a)
    (hA : ReadsCells (C.period p) (C.denominator N) YA (early C N p W))
    (hB : ReadsCells (C.period p) (C.denominator N) YB (late C N p s W)) :
    ‖(wholeSector C N p).connected s W‖ ≤
      (meanSq C.haar (wholeSector C N p).density ((wholeSector C N p).average Y (early C N p W)) +
        meanSq C.haar (wholeSector C N p).density ((wholeSector C N p).average Y' (late C N p s W))) *
      ((Real.exp δ + (C.period p : ℕ) ^ 4) * Real.exp (-(boxRate R δ * d))) := by
  haveI := C.probability
  let S := wholeSector C N p
  let w := S.weight
  let A : Obs w := ⟨early C N p W, early_mem hW⟩
  let B : Obs w := ⟨late C N p s W, late_mem hW s⟩
  let Λ : Bool → Finset (Site (C.period p)) := fun b => if b then Y' else Y
  have loc := local_bath (linkCell (C.period p) (C.denominator N)) w Λ (fun b => thick (Λ b))
    (fun b => subset_thick _) fun b => splitWhole C N p (Λ b)
  let κ : Bool → Obs w →ₗ[ℂ] Obs w := fun b => (splitWhole C N p (Λ b)).map w
  have sm : ∀ t, timeSlab (C.period p) t a ⊆ timeSlab (C.period p) t (a + 1) := fun t => timeSlab_mono (Nat.le_succ a)
  have rA : A ∈ reads (linkCell (C.period p) (C.denominator N)) w YA := hA
  have rB : B ∈ reads (linkCell (C.period p) (C.denominator N)) w YB := hB
  have rA' : κ false A ∈ reads (linkCell (C.period p) (C.denominator N)) w (YA ∪ thick Y) := loc.grow false _ _ rA
  have rB' : κ true B ∈ reads (linkCell (C.period p) (C.denominator N)) w (YB ∪ thick Y') := loc.grow true _ _ rB
  have uA : YA ∪ thick Y ⊆ timeSlab _ 0 (a + 1) := union_subset (sA.trans (sm 0)) (thick_timeSlab sY)
  have uB : YB ∪ thick Y' ⊆ timeSlab _ s (a + 1) := union_subset (sB.trans (sm s)) (thick_timeSlab sY')
  have f1 : κ false B = B := loc.fix false _ _ rB
    (disjoint_of_subset_left sB (disjoint_of_subset_right sY (timeSlab_disjoint hp (by omega)).symm))
  have f2 : κ true (κ false A) = κ false A := loc.fix true _ _ rA'
    (disjoint_of_subset_left uA (disjoint_of_subset_right sY' (timeSlab_disjoint hp (by omega))))
  have pair : ⟪A, B⟫_ℂ = ⟪κ false A, κ true B⟫_ℂ := by
    calc ⟪A, B⟫_ℂ = ⟪A, κ false B⟫_ℂ := by rw [f1]
      _ = ⟪κ false A, B⟫_ℂ := (loc.sym false A B).symm
      _ = ⟪κ true (κ false A), B⟫_ℂ := by rw [f2]
      _ = _ := loc.sym true _ _
  have one : ∀ b, κ b (Obs.one w) = Obs.one w := fun b =>
    loc.fix b ∅ _ (fun _ _ _ => rfl) (disjoint_empty_left _)
  have mean : ∀ b (F : Obs w), w.mean (κ b F) = w.mean F := fun b F => by
    rw [← Obs.one_inner, ← Obs.one_inner]
    calc ⟪Obs.one w, κ b F⟫_ℂ = ⟪κ b (Obs.one w), F⟫_ℂ := (loc.sym b _ _).symm
      _ = _ := by rw [one]
  have key := slab_mixing (w := w) (fun i => S.splits i hR) hδ (h hR) hp hd uA uB rA' rB'
  have e : S.connected s W = (w.mean fun U => conj (κ false A U) * κ true B U) -
      conj (w.mean (κ false A)) * w.mean (κ true B) := by
    rw [mean, mean, ← Obs.inner_eq, ← pair]; rfl
  show ‖S.connected s W‖ ≤ _
  rw [e]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show meanSq C.haar (wholeSector C N p).density ((wholeSector C N p).average Y (early C N p W)) = ‖κ false A‖ ^ 2 from
      (norm_sq_average S _ A).symm,
    show meanSq C.haar (wholeSector C N p).density ((wholeSector C N p).average Y' (late C N p s W)) = ‖κ true B‖ ^ 2 from
      (norm_sq_average S _ B).symm]
  nlinarith [sq_nonneg (‖κ false A‖ - ‖κ true B‖)]

end Wilson

end YangMills.LocalBox
