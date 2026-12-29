import MassGap.ExcursionRelax

/-! # The constants on a torus

`torus_relaxes`: for cubes of `2R + 1` cells the two hypotheses give relaxation at the rate `healRate δ c₀`, if
`K ≥ healing R δ c₀ * C`. The threshold and the rate do not depend on the size of the torus. The threshold is a
polynomial in `R` for fixed `δ` and `c₀`. It is not optimized. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset

section Dist
variable {P : ℕ+}

/-- Distance between cells, summed over the axes. -/
def l1 (x y : Site P) : ℕ := ∑ a, cdist (x a) (y a)

theorem l1_comm (x y : Site P) : l1 x y = l1 y x := sum_congr rfl fun _ _ => cdist_comm _ _

theorem l1_triangle (x y z : Site P) : l1 x z ≤ l1 x y + l1 y z := by
  unfold l1; rw [← sum_add_distrib]; exact sum_le_sum fun a _ => cdist_triangle _ _ _

theorem l1_le {x y : Site P} {n : ℕ} (h : ∀ a, cdist (x a) (y a) ≤ n) : l1 x y ≤ 4 * n := by
  refine (sum_le_sum fun a _ => h a).trans ?_
  simp

theorem ball_near {i x y : Site P} {r r' : ℕ} (hx : x ∈ ball i r) (hy : y ∈ ball i r') (a : Axis) :
    cdist (x a) (y a) ≤ r + r' := by
  have h1 := mem_ball.1 hx a
  have h2 := mem_ball.1 hy a
  have h3 := cdist_triangle (x a) (i a) (y a)
  rw [cdist_comm (i a) (y a)] at h3
  omega

theorem mem_ball_comm {x y : Site P} {r : ℕ} : x ∈ ball y r ↔ y ∈ ball x r := by
  rw [mem_ball, mem_ball]; exact forall_congr' fun a => by rw [cdist_comm]

/-- A geometric sum around the circle. -/
theorem circle_sum {t : ℝ} (ht : 0 < t) (b : ZMod P.val) : ∑ a : ZMod P.val, Real.exp (-(t * cdist a b)) ≤ 2 + 2 / t := by
  classical
  let n := P.val
  let f : ℤ → ℝ := fun m => Real.exp (-(t * m.natAbs))
  have h1 : ∑ a : ZMod P.val, Real.exp (-(t * cdist a b)) ≤ ∑ m ∈ (Finset.range (n + 1)).image (fun k : ℕ => (k : ℤ)) ∪
      (Finset.range (n + 1)).image (fun k : ℕ => -(k : ℤ)), f m := by
    have inj : Function.Injective fun a : ZMod P.val => (a - b).valMinAbs := fun a a' h =>
      sub_left_injective (ZMod.injective_valMinAbs h)
    have e : ∑ a : ZMod P.val, Real.exp (-(t * cdist a b)) = ∑ m ∈ univ.image fun a : ZMod P.val => (a - b).valMinAbs, f m := by
      rw [sum_image fun a _ a' _ h => inj h]; rfl
    rw [e]
    refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => (Real.exp_pos _).le
    obtain ⟨a, -, rfl⟩ := mem_image.1 hm
    have h2 := ZMod.natAbs_valMinAbs_le (a - b)
    have h3 : (a - b).valMinAbs.natAbs < n + 1 := by
      have : P.val / 2 ≤ P.val := Nat.div_le_self _ _
      show _ < P.val + 1
      omega
    rcases Int.natAbs_eq (a - b).valMinAbs with h | h
    · exact mem_union_left _ (mem_image.2 ⟨_, mem_range.2 h3, h.symm⟩)
    · exact mem_union_right _ (mem_image.2 ⟨_, mem_range.2 h3, h.symm⟩)
  have geo : ∀ N : ℕ, ∑ k ∈ range N, Real.exp (-(t * k)) ≤ 1 + 1 / t := fun N => by
    have r0 := (Real.exp_pos (-t)).le
    have r1 : Real.exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have e : ∀ k : ℕ, Real.exp (-(t * k)) = Real.exp (-t) ^ k := fun k => by
      rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [e]
    refine ((summable_geometric_of_lt_one r0 r1).sum_le_tsum _ fun _ _ => pow_nonneg r0 _).trans ?_
    rw [tsum_geometric_of_lt_one r0 r1]
    have h2 : Real.exp (-t) ≤ 1 / (1 + t) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp t])
    have h3 : t / (1 + t) ≤ 1 - Real.exp (-t) := by
      have : t / (1 + t) = 1 - 1 / (1 + t) := by field_simp; ring
      linarith
    calc (1 - Real.exp (-t))⁻¹ ≤ (t / (1 + t))⁻¹ := inv_anti₀ (by positivity) h3
      _ = _ := by field_simp; ring
  have im : ∀ s : ℕ → ℤ, (∀ k, (s k).natAbs = k) → ∑ m ∈ (Finset.range (n + 1)).image s, f m ≤ 1 + 1 / t := fun s hs => by
    refine le_trans (le_of_eq ?_) (geo (n + 1))
    rw [sum_image fun a _ b _ h => by rw [← hs a, ← hs b]; exact congrArg _ h]
    exact sum_congr rfl fun k _ => by simp only [f, hs]
  refine h1.trans ((sum_union_inter (f := f) (s₁ := (Finset.range (n + 1)).image (fun k : ℕ => (k : ℤ)))
    (s₂ := (Finset.range (n + 1)).image (fun k : ℕ => -(k : ℤ))) ▸
      le_add_of_nonneg_right (sum_nonneg fun _ _ => (Real.exp_pos _).le)).trans ?_)
  have a1 := im (fun k => (k : ℤ)) fun k => Int.natAbs_natCast k
  have a2 := im (fun k => -(k : ℤ)) fun k => by simp
  have : 2 + 2 / t = (1 + 1 / t) + (1 + 1 / t) := by ring
  rw [this]
  exact add_le_add a1 a2

theorem torus_sum {t : ℝ} (ht : 0 < t) (y : Site P) : ∑ x : Site P, Real.exp (-(t * l1 x y)) ≤ (2 + 2 / t) ^ 4 := by
  have e : ∀ x : Site P, Real.exp (-(t * l1 x y)) = ∏ a, Real.exp (-(t * cdist (x a) (y a))) := fun x => by
    rw [← Real.exp_sum]; congr 1
    unfold l1; push_cast
    rw [mul_sum, sum_neg_distrib]
  simp_rw [e]
  have : ∑ x : Site P, ∏ a, Real.exp (-(t * cdist (x a) (y a))) =
      ∏ a : Axis, ∑ b : ZMod P.val, Real.exp (-(t * cdist b (y a))) := 
    (Fintype.prod_sum fun (a : Axis) (b : ZMod P.val) => Real.exp (-(t * cdist b (y a)))).symm
  rw [this]
  refine (prod_le_prod (fun a _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) fun a _ => circle_sum ht (y a)).trans ?_
  simp

end Dist

/-! ## Constants -/

/-- Growth of the set of differences in one sweep. -/
def spread (R : ℕ) : ℝ := (2 * R + 1) ^ 4 * Real.exp 1 * (2 * R + 3) ^ 4

/-- The small power. -/
def power (R : ℕ) (c₀ : ℝ) : ℝ := (1 - c₀) / (8 * (spread R + 1))

/-- Sum of the weights. -/
def tail (R : ℕ) (c₀ : ℝ) : ℝ := (2 + 2 / (power R c₀ * (8 * R + 12 : ℝ)⁻¹)) ^ 4

/-- **The threshold for `K / C`.** -/
def healing (R : ℕ) (δ c₀ : ℝ) : ℝ :=
  96 * (2 * R + 3) ^ 4 * tail R c₀ * ((2 * R + 1) ^ 4 * (2 * R + 5) ^ 4) / ((1 - c₀) * δ)

/-- **The rate** per sweep. -/
def healRate (δ c₀ : ℝ) : ℝ := min δ ((1 - c₀) / 2) / 2

theorem spread_nonneg (R : ℕ) : 0 ≤ spread R := by unfold spread; positivity

theorem power_pos (R : ℕ) {c₀ : ℝ} (h : c₀ < 1) : 0 < power R c₀ :=
  div_pos (by linarith) (by linarith [spread_nonneg R])

theorem tail_pos (R : ℕ) {c₀ : ℝ} (h : c₀ < 1) : 0 < tail R c₀ := by
  have := power_pos R h; unfold tail; positivity

theorem healing_pos (R : ℕ) {δ c₀ : ℝ} (hδ : 0 < δ) (h : c₀ < 1) : 0 < healing R δ c₀ := by
  have := tail_pos R h
  have h1 : 0 < 1 - c₀ := by linarith
  unfold healing; positivity

theorem healRate_pos {δ c₀ : ℝ} (hδ : 0 < δ) (h : c₀ < 1) : 0 < healRate δ c₀ :=
  half_pos (lt_min hδ (by linarith))

section Geo
variable {P : ℕ+}

/-- The blocks that can change the roughness at `y`. -/
def touching (R : ℕ) (y : Site P) : Finset (Site P) := ball y (R + 1)

/-- Cells that one block can connect with `y`. -/
def Reaches (R : ℕ) (y j : Site P) : Prop := j ∈ ball y (2 * R + 3)

theorem card_ball' (c : Site P) (r : ℕ) (b : ℝ) (h : 2 * (r : ℝ) + 1 = b) : ((ball c r).card : ℝ) ≤ b ^ 4 := by
  rw [← h]; exact_mod_cast card_ball c r

/-- The weight between cells on the torus. -/
def torusGeo (P : ℕ+) (R : ℕ) {c₀ : ℝ} (hc : 0 ≤ c₀) (h1 : c₀ < 1) :
    Geo (fun i : Site P => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) (touching R) (Reaches R) := by
  have hη : 0 < (8 * R + 12 : ℝ)⁻¹ := by positivity
  have slow : ∀ x z y : Site P, l1 x z ≤ 8 * R + 12 →
      Real.exp (-((8 * R + 12 : ℝ)⁻¹ * l1 z y)) ≤ Real.exp 1 * Real.exp (-((8 * R + 12 : ℝ)⁻¹ * l1 x y)) := fun x z y h => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have t : (l1 x y : ℝ) ≤ l1 x z + l1 z y := by exact_mod_cast l1_triangle x z y
    have u : (8 * R + 12 : ℝ)⁻¹ * l1 x z ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact_mod_cast h
    have := mul_le_mul_of_nonneg_left t hη.le
    linarith
  have ht : ∀ i : Site P, thick (ball i R) ⊆ ball i (R + 1) := fun i => thick_ball i R
  exact
  { G := fun x y => Real.exp (-((8 * R + 12 : ℝ)⁻¹ * l1 x y))
    α := power R c₀
    q := Real.exp 1
    W := tail R c₀
    m := (2 * R + 1) ^ 4
    B := (2 * R + 3) ^ 4
    A := (2 * R + 1) ^ 4 * (2 * R + 5) ^ 4
    M := (2 * R + 3) ^ 4
    G_pos := fun _ _ => Real.exp_pos _
    α_pos := power_pos R h1
    α_le := by
      unfold power
      rw [div_le_one (by linarith [spread_nonneg R])]
      linarith [spread_nonneg R]
    one_le_q := Real.one_le_exp zero_le_one
    m_nonneg := by positivity
    B_nonneg := by positivity
    A_nonneg := by positivity
    near := fun i x hx z hz y => slow x z y ((l1_le fun a => ball_near (ht i hx) hz a).trans (by omega))
    seen := fun i x hx j hj => by
      have h := slow x j j ((l1_le fun a => ball_near (ht i hx) hj a).trans (by omega))
      have e : l1 j j = 0 := by simp [l1, cdist]
      rw [e] at h
      simpa using h
    far := fun y j hj x => by
      have h := slow j y x ((l1_le fun a => mem_ball.1 hj a).trans (by omega))
      rw [l1_comm y x, l1_comm j x] at h
      exact h
    sum := fun y => by
      have e : ∀ x, Real.exp (-((8 * R + 12 : ℝ)⁻¹ * l1 x y)) ^ power R c₀ =
          Real.exp (-(power R c₀ * (8 * R + 12 : ℝ)⁻¹ * l1 x y)) := fun x => by
        rw [← Real.exp_mul]; congr 1; ring
      simp_rw [e]
      exact torus_sum (mul_pos (power_pos R h1) hη) y
    card_block := fun i => card_ball' i R _ rfl
    card_meet := fun x => by
      refine le_trans ?_ (card_ball' x (R + 1) _ (by push_cast; ring))
      exact_mod_cast card_le_card fun i hi => mem_ball_comm.1 (ht i (mem_filter.1 hi).2)
    card_seen := fun z => by
      have h5 : ∀ i : Site P, (#(ball i (R + 2)) : ℝ) ≤ (2 * R + 5) ^ 4 := fun i =>
        card_ball' i (R + 2) _ (by push_cast; ring)
      refine (sum_le_sum fun i _ => h5 i).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (card_ball' z R _ rfl)) (by positivity)
      exact_mod_cast card_le_card fun i hi => mem_ball_comm.1 (mem_filter.1 hi).2
    card_touch := fun y => card_ball' y (R + 1) _ (by push_cast; ring) }

end Geo

section Relax
variable {T X : Type*} [Fintype T] [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsProbabilityMeasure μ]
  {P : ℕ+} {cell : T → Site P} {w : Weight T μ} {h : Site P → (T → X) → ℝ}

/-- The roughness at `y` reads only the cells next to `y`. -/
def ReadsNear (cell : T → Site P) (h : Site P → (T → X) → ℝ) : Prop :=
  ∀ y (U V : T → X), (∀ e, cell e ∈ ball y 1 → U e = V e) → h y U = h y V

/-- **The two hypotheses give relaxation on a torus**, if `K ≥ healing R δ c₀ * C`. -/
theorem torus_relaxes {R : ℕ} (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R)))
    (pos : ∀ i U, 0 < w.toFun U → 0 < ∫ W, w.toFun (glue cell (ball i R) U W) ∂(Measure.pi fun _ : T => μ))
    (rough : ∀ y, Rough (h y)) (near : ReadsNear cell h) {K C δ c₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1)
    (hC : 0 < C) (hK : healing R δ c₀ * C ≤ K)
    (h1 : PairContracts μ cell w.toFun (fun i : Site P => ball i R) (fun i => ball i (R + 2)) h K δ)
    (h2 : Heals μ cell w.toFun (fun i : Site P => ball i R) (touching R) (Reaches R) h C c₀) :
    Relaxes w s (healRate δ c₀) := by
  have u : 0 < 1 - c₀ := by linarith
  have L0 := spread_nonneg R
  have W0 := tail_pos R hc1
  have H0 := healing_pos R hδ hc1
  have K0 : 0 < K := lt_of_lt_of_le (mul_pos H0 hC) hK
  let e := torusGeo P R hc hc1
  have eL : e.L = spread R := rfl
  have hαL : power R c₀ * (spread R + 1) = (1 - c₀) / 8 := by unfold power; field_simp
  have loss : e.loss ≤ 1 + (1 - c₀) / 4 := by
    have b1 : (1 + spread R) * Real.exp 1 ≤ Real.exp (spread R + 1) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (spread R)]) (Real.exp_pos _).le
    have b2 : e.loss ≤ Real.exp ((1 - c₀) / 8) := by
      show ((1 + spread R) * Real.exp 1) ^ power R c₀ ≤ _
      refine (Real.rpow_le_rpow (by positivity) b1 (power_pos R hc1).le).trans (le_of_eq ?_)
      rw [← Real.exp_mul, mul_comm, hαL]
    have b3 := Real.abs_exp_sub_one_le (x := (1 - c₀) / 8) (by rw [abs_of_pos (by linarith)]; linarith)
    rw [abs_of_pos (show 0 < (1 - c₀) / 8 by linarith)] at b3
    linarith [(abs_le.1 b3).2]
  have qα : e.q ^ e.α ≤ 3 := by
    show Real.exp 1 ^ power R c₀ ≤ 3
    refine (Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp zero_le_one) e.α_le).trans ?_
    rw [Real.rpow_one]; linarith [Real.exp_one_lt_d9]
  set lam : ℝ := 16 * C * (2 * R + 3) ^ 4 * tail R c₀ / (1 - c₀) with hlam
  have lam0 : 0 < lam := by positivity
  refine relaxes_of_excursion (σ := (1 - c₀) / 2) (lam := lam) e (fun i => subset_thick _) s
    (fun i U hU => (s i).Z_pos (pos i U hU)) rough K0 hC.le lam0 (fun y i hi W W' hW => near y W W' fun d hd => hW d
      fun hd' => hi ?_) h1 h2 (fun y => ?_) ?_ ?_
  · refine mem_ball.2 fun a => ?_
    have := ball_near (mem_ball_comm.1 hd') (mem_ball_comm.1 hd) a
    omega
  · have n1 : (1 : ℝ) ≤ #(touching R y) := by
      exact_mod_cast card_pos.2 ⟨y, mem_ball.2 fun a => by simp [cdist]⟩
    have a1 : e.α * e.L ≤ (1 - c₀) / 8 := by
      rw [← hαL]; exact mul_le_mul_of_nonneg_left (by rw [eL]; linarith) e.α_pos.le
    have a2 : 3 / 4 * (1 - c₀) ≤ 1 - e.loss * c₀ := by nlinarith
    have a3 : 3 / 4 * (1 - c₀) ≤ #(touching R y) * (1 - e.loss * c₀) := by nlinarith
    linarith
  · show lam * (e.q ^ e.α / K * ((2 * R + 1) ^ 4 * (2 * R + 5) ^ 4)) ≤ δ / 2
    set A : ℝ := (2 * R + 1) ^ 4 * (2 * R + 5) ^ 4 with hA
    have A0 : 0 < A := by positivity
    have e1 : healing R δ c₀ * C = 6 * lam * A / δ := by
      unfold healing; rw [hlam, ← hA]; field_simp; ring
    have e2 : 6 * lam * A ≤ δ * K := by
      rw [e1, div_le_iff₀ hδ] at hK; linarith
    calc _ ≤ lam * (3 / K * A) := by gcongr
      _ = 3 * lam * A / K := by ring
      _ ≤ _ := by rw [div_le_iff₀ K0]; linarith
  · show e.loss * (2 * C) * (2 * R + 3) ^ 4 * tail R c₀ ≤ lam * ((1 - c₀) / 2 / 2)
    have e1 : lam * ((1 - c₀) / 2 / 2) = 2 * (2 * C) * (2 * R + 3) ^ 4 * tail R c₀ := by
      rw [hlam]; field_simp; ring
    rw [e1]
    have : e.loss ≤ 2 := by linarith
    gcongr

end Relax

end YangMills.LocalBox
