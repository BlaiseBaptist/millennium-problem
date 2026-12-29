import MassGap.FiniteCriterion

/-! # Second reading of the finite criterion: it can hold, and what it costs

**The mass gap is not proved.** `FiniteCriterion` is open at weak coupling.

* `blocksGood_of_tiny`: `BlocksGood` holds for every gauge group at tiny coupling, with an explicit bound for `β`, for every block radius `R`,
  every cell side `D`, margin `1/2`, every configuration allowed as a boundary and exceptional probability `0`. So the condition is not contradictory;
* `boxIndep_of_tiny`: the theorem of the finite criterion then applies, with its own numbers;
* `influence_count`: the price. The influences of single boundary cells **add up**, also if they are never felt together. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FiniteReferee
open MeasureTheory Finset YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.LocalBox YangMills.UltraSlab YangMills.Ultra YangMills.Finite

/-! ## The price of a single cell -/

section Count
variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [MeasurableSpace X]
  {μ : Measure X} {cell : T → Q} {w : (T → X) → ℝ} {G : ι → Set (T → X)} {Λ Λ' : ι → Finset Q} {δ : ℝ}

/-- The cell `y` of the boundary of block `i` **steers** the cell `z` with strength `t`: there are two good configurations that differ in the
cell `y` only, near the block, such that in every coupling the cell `z` differs with probability at least `t`. -/
def Steers (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (G : ι → Set (T → X)) (Λ Λ' : ι → Finset Q) (t : ℝ) (i : ι) (y z : Q) : Prop :=
  ∃ U V, U ∈ G i ∧ V ∈ G i ∧ 0 < w U ∧ 0 < w V ∧ (∃ d, cell d ∈ Λ' i ∧ cell d ∉ Λ i ∧ U d ≠ V d) ∧ (∀ e, cell e ≠ y → U e = V e) ∧
    ∀ γ, Coupling μ cell w (Λ i) U V γ → t ≤ ∫ q, dis cell z q.1 q.2 ∂γ

/-- **Influences of single cells add up.** If in every block over `z` the cells in `N i` steer `z` with strength `t`, then
`t · ∑ #(N i) ≤ (1 - δ) · #blocks`. The pairs may be different for each cell. They need not occur together. -/
theorem influence_count (h : ContractsAt μ cell w G Λ Λ' δ) (z : Q) {t : ℝ} (N : ι → Finset Q)
    (hN : ∀ i, z ∈ Λ i → ∀ y ∈ N i, Steers μ cell w G Λ Λ' t i y z) :
    t * ∑ i with z ∈ Λ i, (#(N i) : ℝ) ≤ (1 - δ) * #{i | z ∈ Λ i} := by
  obtain ⟨k, k0, k1, k2⟩ := h
  refine le_trans ?_ (k2 z)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hz := (mem_filter.1 hi).2
  have one : ∀ y ∈ N i, t ≤ k i y z := fun y hy => by
    obtain ⟨U, V, gU, gV, wU, wV, ne, off, low⟩ := hN i hz y hy
    obtain ⟨γ, c, hγ⟩ := k1 i U V gU gV wU wV ne
    refine (low γ c).trans ((hγ z hz).trans ?_)
    rw [sum_eq_single y (fun x _ hx => by rw [dis_eq_zero fun e he => off e fun h => hx (he.symm.trans h), mul_zero]) fun h => absurd (mem_univ y) h]
    exact mul_le_of_le_one_right (k0 i y z) dis_le_one
  calc t * #(N i) = ∑ _y ∈ N i, t := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ N i, k i y z := sum_le_sum one
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => k0 i y z

end Count

/-! ## Weak interaction, blocks of any size -/

section Close
variable {T X Q : Type*} [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X] [MeasurableEq X] {μ : Measure X}
  [IsProbabilityMeasure μ] {cell : T → Q} {w : (T → X) → ℝ}

/-- If the density of every block is at least `1 - ε`, every block contracts between **all** pairs of boundaries. -/
theorem contractsAt_of_close {ι : Type*} [Fintype ι] {Λ Λ' : ι → Finset Q} (hw : ∀ U, 0 < w U) (hm : Measurable w)
    (s : ∀ i, Split cell w (Λ i) (Λ' i)) {M ε δ : ℝ} (h1 : ∀ i U, 1 - ε ≤ (s i).inner U) (h2 : ∀ i U, (s i).inner U ≤ 1)
    (hM : ∀ i, (#(Λ' i) : ℝ) ≤ M) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (small : M * ε ≤ 1 - δ) :
    ContractsAt μ cell w (fun _ => Set.univ) Λ Λ' δ := by
  classical
  refine ⟨fun i y _ => if y ∈ Λ' i then ε else 0, fun i y z => by dsimp only; split_ifs <;> linarith,
    fun i U V _ _ hU hV ne => ?_, fun z => ?_⟩
  · have Zp : ∀ U, 0 < (s i).Z μ U := fun U => (s i).Z_pos (integral_glue_pos (s i) hw U)
    have den : ∀ U W, 1 - ε ≤ (s i).inner (glue cell (Λ i) U W) / (s i).Z μ U := fun U W => by
      have Z2 : (s i).Z μ U ≤ 1 := by
        have := integral_mono (μ := Measure.pi fun _ : T => μ) ((s i).integrable_inner U)
          (integrable_const (1 : ℝ)) fun V => h2 i _
        unfold Split.Z; simpa using this
      rw [le_div_iff₀ (Zp U)]
      exact (mul_le_of_le_one_right (by linarith) Z2).trans (h1 i _)
    obtain ⟨d, hd, -, hne⟩ := ne
    obtain ⟨γ, c, hγ⟩ := coupling_close (s i) hm hU hV (Zp U) (Zp V) ε0 ε1 (den U) (den V)
    refine ⟨γ, c, fun z hz => (hγ z hz).trans ?_⟩
    have := single_le_sum (f := fun y => (if y ∈ Λ' i then ε else 0) * dis cell y U V)
      (fun y _ => mul_nonneg (by split_ifs <;> linarith) dis_nonneg) (mem_univ (cell d))
    simpa only [if_pos hd, dis_eq_one hne, mul_one] using this
  · have b : ∀ i ∈ ({i | z ∈ Λ i} : Finset ι), ∑ y, (if y ∈ Λ' i then ε else 0) ≤ 1 - δ := fun i _ => by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ ε0.le) small
      simpa using hM i
    exact (sum_le_sum b).trans (le_of_eq (by rw [sum_const, nsmul_eq_mul, mul_comm]))

end Close

/-! ## Counting plaquettes -/

section Plaquettes
variable {P : ℕ+} {n D E : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem cell1_inj (hn : n = (P : ℕ) * D) {x y : ZMod n} (h : cell1 P D x = cell1 P D y) (hr : x.val % D = y.val % D) : x = y := by
  have lt : ∀ x : ZMod n, x.val / D < P.val := fun x => Nat.div_lt_of_lt_mul ((ZMod.val_lt x).trans_eq (by rw [hn, mul_comm]))
  have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [Nat.mod_eq_of_lt (lt x), Nat.mod_eq_of_lt (lt y)] at h3
  exact ZMod.val_injective _ (by rw [← Nat.div_add_mod x.val D, ← Nat.div_add_mod y.val D, h3, hr])

/-- A cell has at most `D E³` sites. -/
theorem card_siteCell (hn : n = (P : ℕ) * D) (hS : ∀ k, S k = (P : ℕ) * E) (o : ZMod n) (z : Site P) :
    #{x : RTorus n S | siteCell P D E o x = z} ≤ D * E ^ 3 := by
  have hD : 0 < D := Nat.pos_of_ne_zero fun h => NeZero.ne n (by rw [hn, h, mul_zero])
  have hE : 0 < E := Nat.pos_of_ne_zero fun h => NeZero.ne (S 0) (by rw [hS, h, mul_zero])
  have h : #{x : RTorus n S | siteCell P D E o x = z} ≤ #(range D ×ˢ Fintype.piFinset fun _ : Fin 3 => range E) := by
    refine card_le_card_of_injOn (fun x => ((x.1 - o).val % D, fun k => (x.2 k).val % E)) (fun x _ => ?_) ?_
    · exact mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ hD), Fintype.mem_piFinset.2 fun k => mem_range.2 (Nat.mod_lt _ hE)⟩
    · intro x hx y hy hxy
      have e : siteCell P D E o x = siteCell P D E o y := (by simpa using hx : _ = z).trans (by simpa using hy : _ = z).symm
      have r := Prod.ext_iff.1 hxy
      have t := congrFun e timeAxis
      rw [siteCell_time, siteCell_time] at t
      refine Prod.ext (sub_left_injective (cell1_inj hn t r.1)) (funext fun k => ?_)
      have t := congrFun e k.castSucc
      rw [siteCell_space, siteCell_space] at t
      exact cell1_inj (hS k) t (congrFun r.2 k)
  refine h.trans (le_of_eq ?_)
  rw [card_product, Fintype.card_piFinset]; simp

/-- The steps from the site of a plaquette to its corners. -/
def stepTo : Option (Fin 4) → RTorus n S := fun o => o.elim 0 fun a => Fin.cases (1, 0) (fun k => (0, fun j => if j = k then 1 else 0)) a

theorem rshift_eq (x : RTorus n S) (a : Fin 4) : rshift x a = x + stepTo (some a) := by
  induction a using Fin.cases with
  | zero => exact Prod.ext rfl (add_zero x.2).symm
  | succ k => exact Prod.ext (add_zero x.1).symm rfl

/-- The number of plaquettes that touch a set `Y` of cells. -/
theorem card_near (hn : n = (P : ℕ) * D) (hS : ∀ k, S k = (P : ℕ) * E) (o : ZMod n) (Y : Finset (Site P)) :
    Nat.card (near (S := S) P D E o Y) ≤ 80 * (#Y * (D * E ^ 3)) := by
  classical
  let A : Finset (RTorus n S) := {x | siteCell P D E o x ∈ Y}
  have cA : #A ≤ #Y * (D * E ^ 3) := by
    have : A ⊆ Y.biUnion fun z => ({x | siteCell P D E o x = z} : Finset (RTorus n S)) := fun x hx =>
      mem_biUnion.2 ⟨_, (mem_filter.1 hx).2, by simp⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ((sum_le_sum fun z _ => card_siteCell hn hS o z).trans ?_))
    rw [sum_const, smul_eq_mul]
  let f : near (S := S) P D E o Y → (Option (Fin 4) × (Fin 4 × Fin 4)) × A := fun p =>
    if h0 : siteCell P D E o p.1.site ∈ Y then ((none, (p.1.dir1, p.1.dir2)), ⟨p.1.site, by simpa [A] using h0⟩)
    else if h1 : siteCell P D E o (rshift p.1.site p.1.dir1) ∈ Y then
      ((some p.1.dir1, (p.1.dir1, p.1.dir2)), ⟨rshift p.1.site p.1.dir1, by simpa [A] using h1⟩)
    else ((some p.1.dir2, (p.1.dir1, p.1.dir2)), ⟨rshift p.1.site p.1.dir2, by
      obtain ⟨x, hx, hY⟩ := p.2
      rcases hx with rfl | rfl | rfl
      · exact absurd hY h0
      · exact absurd hY h1
      · simpa [A] using hY⟩)
  have key : ∀ p, (f p).1.2 = (p.1.dir1, p.1.dir2) ∧ ((f p).2 : RTorus n S) = p.1.site + stepTo (f p).1.1 := fun p => by
    by_cases h0 : siteCell P D E o p.1.site ∈ Y
    · simp only [f, dif_pos h0]; exact ⟨trivial, (add_zero _).symm⟩
    · by_cases h1 : siteCell P D E o (rshift p.1.site p.1.dir1) ∈ Y
      · simp only [f, dif_neg h0, dif_pos h1]; exact ⟨trivial, rshift_eq _ _⟩
      · simp only [f, dif_neg h0, dif_neg h1]; exact ⟨trivial, rshift_eq _ _⟩
  have inj : Function.Injective f := fun p q h => by
    obtain ⟨a1, a2⟩ := key p
    obtain ⟨b1, b2⟩ := key q
    rw [h] at a1 a2
    have d := Prod.ext_iff.1 (a1.symm.trans b1)
    have s := add_right_cancel (a2.symm.trans b2)
    obtain ⟨⟨x, i, j, l⟩, hp⟩ := p
    obtain ⟨⟨x', i', j', l'⟩, hq⟩ := q
    simp only at d s
    obtain ⟨rfl, rfl⟩ := d
    subst s; rfl
  refine (Nat.card_le_card_of_injective f inj).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe]
  have : Fintype.card (Option (Fin 4) × (Fin 4 × Fin 4)) = 80 := by simp
  rw [this]
  exact Nat.mul_le_mul_left _ cA

end Plaquettes

/-! ## The Wilson weight at tiny coupling -/

section Wilson
variable (g : GaugeGroup) (s D : ℕ+)

/-- **`BlocksGood` holds at tiny coupling**, for every group, every block radius and every number of cells. All boundaries are allowed. -/
theorem blocksGood_of_tiny {β : ℝ} (hβ : 0 ≤ β) (R : ℕ) (small : β * (2560 * (2 * R + 1) ^ 4 * (2 * R + 3) ^ 4 * (D : ℝ) ^ 4) ≤ 1) {q : ℝ}
    (hq : 0 ≤ q) : BlocksGood g s D β R (1 / 2) q := by
  classical
  refine blocksGood_of_global MeasurableSet.univ (by simpa [slabMean] using hq) ?_
  set M : ℝ := (2 * R + 3) ^ 4 with hM
  have M1 : 1 ≤ M := one_le_pow₀ (by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)])
  have M0 : 0 < M := by linarith
  set ε : ℝ := 1 / (2 * M) with hε
  have ε0 : 0 < ε := by positivity
  have low : ∀ (i : Site (2 * s)) (U : BoxConf g s D), 1 - ε ≤ (slabSplit hβ (ball i R)).inner U := fun i U => by
    let o : ZMod ((((s * D : ℕ+) : ℕ) - 1) + ((((s * D : ℕ+) : ℕ) - 1) + 2)) := ((((s * D : ℕ+) : ℕ) - 1 : ℕ) : ZMod _)
    let Y := near (S := Sl (2 * (2 * (s * D)))) (2 * s) D (2 * D) o (ball i R)
    show 1 - ε ≤ Real.exp (-(β * ∑ p, Y.indicator (fun p => YangMillsMassGap.G5B.plaqTerm U p) p))
    have c := card_near (S := Sl (2 * (2 * (s * D)))) time_eq space_eq o (ball i R)
    have c' : (Nat.card Y : ℝ) ≤ 640 * (2 * R + 1) ^ 4 * (D : ℝ) ^ 4 := by
      have b := card_ball i R
      calc (Nat.card Y : ℝ) ≤ ((80 * ((2 * R + 1) ^ 4 * ((D : ℕ) * (2 * (D : ℕ)) ^ 3)) : ℕ) : ℝ) := by
            exact_mod_cast c.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b))
        _ = _ := by push_cast; ring
    have e : ∑ p, Y.indicator (fun p => YangMillsMassGap.G5B.plaqTerm U p) p ≤ 2 * Nat.card Y := by
      calc _ ≤ ∑ p, Y.indicator (fun _ => (2 : ℝ)) p := sum_le_sum fun p _ => Set.indicator_le_indicator (plaqTerm_le_two U p)
        _ = _ := by
          simp only [Set.indicator_apply]
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have a : β * ∑ p, Y.indicator (fun p => YangMillsMassGap.G5B.plaqTerm U p) p ≤ ε := by
      refine (mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left c' zero_le_two)) hβ).trans ?_
      rw [hε, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) small
      rw [hM]; ring
    linarith [Real.add_one_le_exp (-(β * ∑ p, Y.indicator (fun p => YangMillsMassGap.G5B.plaqTerm U p) p))]
  refine contractsAt_of_close (M := M) (ε := ε) (fun U => Real.exp_pos _) (continuous_boltz β).measurable
    (fun i => slabSplit hβ (ball i R)) low (fun i U => part_le_one hβ _ U) (fun i => ?_) ε0 ?_ (le_of_eq ?_)
  · have := (card_le_card (thick_ball i R)).trans (card_ball i (R + 1))
    calc (#(thick (ball i R)) : ℝ) ≤ ((2 * (R + 1) + 1) ^ 4 : ℕ) := by exact_mod_cast this
      _ = _ := by rw [hM]; push_cast; ring
  · rw [hε, div_le_one (by positivity)]; linarith
  · rw [hε]; field_simp; norm_num

/-- The same with the numbers of `FiniteCriterion`, and what the theorem of the criterion says then. -/
theorem boxIndep_of_tiny {β : ℝ} (hβ : 0 ≤ β) (R : ℕ) (small : β * (2560 * (2 * R + 1) ^ 4 * (2 * R + 3) ^ 4 * (D : ℝ) ^ 4) ≤ 1) :
    BlocksGood g (cellsP R (1 / 2)) D β R (1 / 2) (badBlock R (1 / 2)) ∧ BoxIndep g β (cellsP R (1 / 2) * D) 0.0142 := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have good := blocksGood_of_tiny g (cellsP R (1 / 2)) D hβ R small (badBlock_pos R h0).le
  have es := cellsP_eq R h0
  refine ⟨good, fun F mF hF => (boxIndep_of_blocksGood hβ h0.le ?_ good (steps R (1 / 2)) F mF hF).trans ?_⟩
  · rw [es]; have := cells_large R h0; omega
  · rw [es]; exact localError_cells R h0 (by norm_num) le_rfl

end Wilson
end YangMills.FiniteReferee

#print axioms YangMills.FiniteReferee.influence_count
#print axioms YangMills.FiniteReferee.blocksGood_of_tiny
#print axioms YangMills.FiniteReferee.boxIndep_of_tiny
