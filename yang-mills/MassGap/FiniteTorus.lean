import MassGap.UltraSlab
import MassGap.Averaged

/-! # Cells on the torus of the box test

The torus has time length `P * D` and cross-section `(P * E)³` in lattice steps. A cell has time side `D` and space side `E`. So there are
`P` cells in every direction and the cells are the sites of `(ℤ/P)⁴`, although the torus is not a cube.

* `boxCell`: the cell of a link. Time is counted from a given slice `o`;
* `splitBox`: the Wilson weight of this torus has the Markov property for every set of cells;
* `slabMean_eq`: `slabMean` is the mean of this weight. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Finite
open MeasureTheory Finset YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.LocalBox YangMills.UltraSlab

/-! ## One coordinate -/

section Coordinate
variable {P : ℕ+} {n D : ℕ}

/-- The cell of a coordinate. -/
def cell1 (P : ℕ+) (D : ℕ) {n : ℕ} (x : ZMod n) : ZMod P.val := ((x.val / D : ℕ) : ZMod P.val)

theorem cell1_intCast [NeZero n] (hn : n = (P : ℕ) * D) {x : ZMod n} {t : ℤ} (h : x = (t : ZMod n)) :
    cell1 P D x = ((t / (D : ℤ) : ℤ) : ZMod P.val) := by
  have hD : (D : ℤ) ≠ 0 := by
    have := NeZero.ne n
    intro h0; apply this; rw [hn, show D = 0 by exact_mod_cast h0, mul_zero]
  have h1 : ((x.val : ℕ) : ℤ) = t % ((P : ℕ) * D : ℕ) := by rw [h, ZMod.val_intCast, hn]
  have h2 : ((x.val / D : ℕ) : ℤ) = t / D - (P : ℕ) * (t / ((P : ℕ) * D : ℕ)) := by
    rw [Int.natCast_div, h1, Int.emod_def]
    push_cast
    rw [show t - (P : ℕ) * (D : ℤ) * (t / ((P : ℕ) * (D : ℤ))) = t + (D : ℤ) * (-((P : ℕ) * (t / ((P : ℕ) * (D : ℤ))))) by ring,
      Int.add_mul_ediv_left _ _ hD]
    ring
  unfold cell1
  rw [← Int.cast_natCast (R := ZMod P.val), h2]
  push_cast
  rw [show ((P : ℕ) : ZMod P.val) = 0 from ZMod.natCast_self _]
  ring

/-- Two coordinates that are at most one step after a common one lie in equal or neighbouring cells. -/
theorem cell1_close [NeZero n] (hn : n = (P : ℕ) * D) {x y z : ZMod n} (hx : x = z ∨ x = z + 1) (hy : y = z ∨ y = z + 1) :
    cdist (cell1 P D x) (cell1 P D y) ≤ 1 := by
  have hD : (0 : ℤ) < D := by
    have := NeZero.ne n
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · exact absurd (by rw [hn, h0, mul_zero]) this
    · exact_mod_cast h0
  have hz : z = ((z.val : ℤ) : ZMod n) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have key : ∀ u : ZMod n, u = z ∨ u = z + 1 → ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧ u = ((z.val + ε : ℤ) : ZMod n) := by
    rintro u (h | h)
    · exact ⟨0, Or.inl rfl, by rw [add_zero, h]; exact hz⟩
    · exact ⟨1, Or.inr rfl, by rw [h, Int.cast_add, ← hz, Int.cast_one]⟩
  obtain ⟨ε, hε, h1⟩ := key x hx
  obtain ⟨ε', hε', h2⟩ := key y hy
  rw [cell1_intCast hn h1, cell1_intCast hn h2]
  refine (cdist_le_of_eq (Int.cast_sub _ _).symm).trans ?_
  set t : ℤ := (z.val : ℤ)
  have m1 : t / D ≤ (t + ε) / D := Int.ediv_le_ediv hD (by omega)
  have m2 : t / D ≤ (t + ε') / D := Int.ediv_le_ediv hD (by omega)
  have u : (t + 1) / D ≤ t / D + 1 := by
    have : (t + 1) / D ≤ (t + D * 1) / D := Int.ediv_le_ediv hD (by omega)
    rwa [Int.add_mul_ediv_left _ _ hD.ne'] at this
  have m3 : (t + ε) / D ≤ (t + 1) / D := Int.ediv_le_ediv hD (by omega)
  have m4 : (t + ε') / D ≤ (t + 1) / D := Int.ediv_le_ediv hD (by omega)
  omega

end Coordinate

/-! ## The cells -/

section Cells
variable {P : ℕ+} {n D E : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- The cell of a site. Time is counted from the slice `o`. -/
def siteCell (P : ℕ+) (D E : ℕ) (o : ZMod n) (x : RTorus n S) : Site P :=
  Fin.lastCases (motive := fun _ => ZMod P.val) (cell1 P D (x.1 - o)) fun k => cell1 P E (x.2 k)

/-- The cell of the base point of a link. -/
def boxCell (P : ℕ+) (D E : ℕ) (o : ZMod n) (e : Link (RTorus n S)) : Site P := siteCell P D E o e.site

theorem siteCell_time (o : ZMod n) (x : RTorus n S) : siteCell P D E o x timeAxis = cell1 P D (x.1 - o) := Fin.lastCases_last

theorem siteCell_space (o : ZMod n) (x : RTorus n S) (k : Fin 3) : siteCell P D E o x k.castSucc = cell1 P E (x.2 k) :=
  Fin.lastCases_castSucc k

/-- The base points of the links of a plaquette. -/
def corners (p : Plaquette (RTorus n S)) : Set (RTorus n S) := {p.site, rshift p.site p.dir1, rshift p.site p.dir2}

/-- Base points of links of one plaquette lie in equal or neighbouring cells. -/
theorem corners_close (hn : n = (P : ℕ) * D) (hS : ∀ k, S k = (P : ℕ) * E) (o : ZMod n) (p : Plaquette (RTorus n S))
    {x y : RTorus n S} (hx : x ∈ corners p) (hy : y ∈ corners p) : siteCell P D E o x ∈ ball (siteCell P D E o y) 1 := by
  have key : ∀ z ∈ corners p, (z.1 = p.site.1 ∨ z.1 = p.site.1 + 1) ∧ ∀ k, z.2 k = p.site.2 k ∨ z.2 k = p.site.2 k + 1 := by
    have one : ∀ i : Fin 4, ((rshift p.site i).1 = p.site.1 ∨ (rshift p.site i).1 = p.site.1 + 1) ∧
        ∀ k, (rshift p.site i).2 k = p.site.2 k ∨ (rshift p.site i).2 k = p.site.2 k + 1 := fun i => by
      induction i using Fin.cases with
      | zero => exact ⟨Or.inr rfl, fun k => Or.inl rfl⟩
      | succ j =>
        refine ⟨Or.inl rfl, fun k => ?_⟩
        show sshift p.site.2 j k = _ ∨ sshift p.site.2 j k = _
        unfold sshift
        by_cases h : k = j
        · right; subst h; simp
        · left; simp [h]
    rintro z (rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, fun k => Or.inl rfl⟩
    · exact one _
    · exact one _
  obtain ⟨x1, x2⟩ := key x hx
  obtain ⟨y1, y2⟩ := key y hy
  refine mem_ball.2 fun a => ?_
  induction a using Fin.lastCases with
  | last =>
    rw [siteCell_time, siteCell_time]
    exact cell1_close hn (z := p.site.1 - o) (x1.imp (fun h => by rw [h]) fun h => by rw [h]; ring)
      (y1.imp (fun h => by rw [h]) fun h => by rw [h]; ring)
  | cast k =>
    rw [siteCell_space, siteCell_space]
    exact cell1_close (hS k) (x2 k) (y2 k)

end Cells

/-! ## The weight -/

section Wilson
variable {d : ℕ} {G : UGroup d} {P : ℕ+} {n D E : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem plaqTerm_congr (p : Plaquette (RTorus n S)) {U V : GaugeConfig G (RTorus n S)}
    (h : ∀ e : Link (RTorus n S), e.site ∈ corners p → U e = V e) :
    YangMillsMassGap.G5B.plaqTerm U p = YangMillsMassGap.G5B.plaqTerm V p := by
  unfold YangMillsMassGap.G5B.plaqTerm plaquetteHolonomy
  dsimp only
  rw [h ⟨p.site, _⟩ (Or.inl rfl), h ⟨Lattice4D.shift p.site p.dir1, _⟩ (Or.inr (Or.inl rfl)),
    h ⟨Lattice4D.shift p.site p.dir2, _⟩ (Or.inr (Or.inr rfl)), h ⟨p.site, p.dir2⟩ (Or.inl rfl)]

/-- The part of the density with plaquettes in a set `A`. -/
def part (β : ℝ) (A : Set (Plaquette (RTorus n S))) (U : GaugeConfig G (RTorus n S)) : ℝ :=
  Real.exp (-(β * ∑ p, A.indicator (fun p => YangMillsMassGap.G5B.plaqTerm U p) p))

theorem measurable_part (β : ℝ) (A : Set (Plaquette (RTorus n S))) : Measurable (part (G := G) β A) := by
  refine Continuous.measurable ?_
  unfold part
  refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)).neg
  by_cases hp : p ∈ A
  · simpa only [Set.indicator_of_mem hp] using YangMillsMassGap.G5B.continuous_plaqTerm p
  · simpa only [Set.indicator_of_notMem hp] using continuous_const

theorem part_le_one {β : ℝ} (hβ : 0 ≤ β) (A : Set (Plaquette (RTorus n S))) (U : GaugeConfig G (RTorus n S)) : part β A U ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (sum_nonneg fun p _ => Set.indicator_nonneg (fun p _ => plaqTerm_nonneg U p) p)))

theorem part_mul (β : ℝ) (A : Set (Plaquette (RTorus n S))) (U : GaugeConfig G (RTorus n S)) :
    boltz β U = part β A U * part β Aᶜ U := by
  have h : ∑ p, YangMillsMassGap.G5B.plaqTerm U p = ∑ p, A.indicator (fun p => YangMillsMassGap.G5B.plaqTerm U p) p +
      ∑ p, Aᶜ.indicator (fun p => YangMillsMassGap.G5B.plaqTerm U p) p := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => (Set.indicator_self_add_compl_apply A _ p).symm
  unfold boltz wilsonAction part
  rw [h, ← Real.exp_add, mul_add, neg_add]

theorem part_congr (β : ℝ) (A : Set (Plaquette (RTorus n S))) {U V : GaugeConfig G (RTorus n S)}
    (h : ∀ p ∈ A, ∀ e : Link (RTorus n S), e.site ∈ corners p → U e = V e) : part β A U = part β A V := by
  have e : ∀ p, A.indicator (fun p => YangMillsMassGap.G5B.plaqTerm U p) p =
      A.indicator (fun p => YangMillsMassGap.G5B.plaqTerm V p) p := fun p => by
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]; exact plaqTerm_congr p (h p hp)
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
  unfold part
  simp_rw [e]

/-- The plaquettes that touch a set `Y` of cells. -/
def near (P : ℕ+) (D E : ℕ) (o : ZMod n) (Y : Finset (Site P)) : Set (Plaquette (RTorus n S)) :=
  {p | ∃ x ∈ corners p, siteCell P D E o x ∈ Y}

/-- **The Markov property of the Wilson weight** of this torus at any set `Y` of cells. -/
def splitBox {β : ℝ} (hβ : 0 ≤ β) (hn : n = (P : ℕ) * D) (hS : ∀ k, S k = (P : ℕ) * E) (o : ZMod n) (Y : Finset (Site P)) :
    Split (boxCell P D E o) (fun U : GaugeConfig G (RTorus n S) => boltz β U) Y (thick Y) where
  inner := part β (near P D E o Y)
  outer := part β (near P D E o Y)ᶜ
  inner_meas := measurable_part β _
  outer_meas := measurable_part β _
  inner_nonneg _ := (Real.exp_pos _).le
  outer_nonneg _ := (Real.exp_pos _).le
  inner_bdd := ⟨1, part_le_one hβ _⟩
  outer_bdd := ⟨1, part_le_one hβ _⟩
  eq := part_mul β _
  inner_local U V h := part_congr β _ fun p hp e he => by
    obtain ⟨x, hx, hxY⟩ := hp
    exact h e (mem_thick.2 ⟨_, hxY, corners_close hn hS o p he hx⟩)
  outer_local U V h := part_congr β _ fun p hp e he => h e fun hY => hp ⟨e.site, he, hY⟩

/-- The Wilson weight of this torus. -/
def boxWeight (G : UGroup d) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    Weight (Link (RTorus n S)) (haarG G) where
  toFun U := boltz β U
  meas := (continuous_boltz β).measurable
  nonneg _ := (Real.exp_pos _).le
  bdd := ⟨1, fun U => boltz_le_one hβ U⟩
  pos := partition_pos (G := G) (Site := RTorus n S) hβ

/-- `slabMean` is the mean of the weight. -/
theorem slabMean_eq {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (f : Conf G S m → ℝ) :
    (boxWeight G S (m + (m + 2)) hβ).mean (fun U => (f U : ℂ)) = (slabMean β f : ℂ) := by
  have e : ∫ U : Conf G S m, (f U : ℂ) * (boltz β U : ℂ) ∂(haarConfigG G (Site := RTorus (m + (m + 2)) S)) =
      ((∫ U : Conf G S m, f U * boltz β U ∂(haarConfigG G (Site := RTorus (m + (m + 2)) S)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1; funext U; rw [Complex.ofReal_mul]
  unfold slabMean
  rw [Complex.ofReal_div, ← e]
  rfl

end Wilson

end YangMills.Finite

#print axioms YangMills.Finite.splitBox
#print axioms YangMills.Finite.slabMean_eq
