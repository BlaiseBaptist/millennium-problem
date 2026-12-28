import Mathlib

/-! # Track IS: two copies against the connected double cover, for the Ising model on any finite graph

`Z2` is the partition function of two copies, `Ztw` the one with the two copies crossed along a set of seam edges
(on a torus: the torus of twice the length). `excess`: the difference is a sum of nonnegative weights over the bond sets
that cannot be coloured consistently. `upper` and `lower` bound the weight of one bond set. -/

open Finset

namespace YangMills.TrackIS

/-- Spin value of a Boolean. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- Weight of an edge for a pair of spins at each end. -/
noncomputable def wt (K : ℝ) (x y : Bool × Bool) : ℝ := Real.exp (K * (sg x.1 * sg y.1 + sg x.2 * sg y.2))

/-- Weight of an open bond: both ends carry the same pair of opposite spins. -/
noncomputable def lnk (K : ℝ) (x y : Bool × Bool) : ℝ := if x = y ∧ x.1 ≠ x.2 then 2 * Real.sinh (2 * K) else 0

/-- Weight of a closed bond. -/
noncomputable def bas (K : ℝ) (x y : Bool × Bool) : ℝ :=
  if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then Real.exp (-(2 * K)) else wt K x y

lemma wt_split (K : ℝ) (x y : Bool × Bool) : wt K x y = lnk K x y + bas K x y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> simp [wt, lnk, bas, sg, Real.sinh_eq] <;> ring_nf

lemma bas_swap_right (K : ℝ) (x y : Bool × Bool) : bas K x y.swap = bas K x y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> simp [wt, bas, sg]

lemma bas_swap_left (K : ℝ) (x y : Bool × Bool) : bas K x.swap y = bas K x y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> simp [wt, bas, sg]

lemma lnk_swap (K : ℝ) (x y : Bool × Bool) : lnk K x.swap y.swap = lnk K x y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> simp [lnk]

lemma lnk_ne {K : ℝ} {x y : Bool × Bool} (h : lnk K x y ≠ 0) : x = y ∧ x.1 ≠ x.2 := by
  by_contra hc; exact h (by simp only [lnk, if_neg hc])

lemma lnk_nonneg {K : ℝ} (hK : 0 ≤ K) (x y : Bool × Bool) : 0 ≤ lnk K x y := by
  unfold lnk; split_ifs
  · have := Real.sinh_nonneg_iff.2 (by linarith : 0 ≤ 2 * K); linarith
  · exact le_rfl

lemma wt_pos (K : ℝ) (x y : Bool × Bool) : 0 < wt K x y := Real.exp_pos _

lemma bas_nonneg (K : ℝ) (x y : Bool × Bool) : 0 ≤ bas K x y := by
  unfold bas; split_ifs <;> exact (Real.exp_pos _).le

lemma wt_le {K : ℝ} (hK : 0 ≤ K) (x y : Bool × Bool) : wt K x y ≤ Real.exp (2 * K) := by
  apply Real.exp_le_exp.2
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> simp [sg] <;> linarith

lemma le_wt {K : ℝ} (hK : 0 ≤ K) (x y : Bool × Bool) : Real.exp (-(2 * K)) ≤ wt K x y := by
  apply Real.exp_le_exp.2
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> simp [sg] <;> linarith

section Graph
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (tl hd : E → V) (seam : E → Bool) (K : ℝ)

/-- Two copies. -/
noncomputable def Z2 : ℝ := ∑ x : V → Bool × Bool, ∏ e, wt K (x (tl e)) (x (hd e))

/-- The copies crossed along the seam. -/
noncomputable def Ztw : ℝ :=
  ∑ x : V → Bool × Bool, ∏ e, wt K (x (tl e)) (if seam e then (x (hd e)).swap else x (hd e))

/-- Weight of the bond set `ω`. -/
noncomputable def W (ω : Finset E) (x : V → Bool × Bool) : ℝ :=
  (∏ e ∈ ω, lnk K (x (tl e)) (x (hd e))) * ∏ e ∈ univ \ ω, bas K (x (tl e)) (x (hd e))

noncomputable def Wtw (ω : Finset E) (x : V → Bool × Bool) : ℝ :=
  (∏ e ∈ ω, lnk K (x (tl e)) (if seam e then (x (hd e)).swap else x (hd e))) *
    ∏ e ∈ univ \ ω, bas K (x (tl e)) (x (hd e))

/-- `ω` can be coloured by sheets: constant along ordinary bonds, changing along seam bonds. -/
def Good (ω : Finset E) : Prop := ∃ g : V → Bool, ∀ e ∈ ω, g (hd e) = xor (g (tl e)) (seam e)

omit [Fintype V] [DecidableEq V] in
lemma prod_wt (x : V → Bool × Bool) :
    ∏ e, wt K (x (tl e)) (x (hd e)) = ∑ ω : Finset E, W tl hd K ω x := by
  simp only [wt_split, prod_add, powerset_univ, W]

omit [Fintype V] [DecidableEq V] in
lemma prod_wtw (x : V → Bool × Bool) :
    ∏ e, wt K (x (tl e)) (if seam e then (x (hd e)).swap else x (hd e)) = ∑ ω : Finset E, Wtw tl hd seam K ω x := by
  simp only [wt_split, prod_add, powerset_univ, Wtw]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  refine prod_congr rfl fun e _ => ?_
  split_ifs
  · exact bas_swap_right _ _ _
  · rfl

omit [Fintype V] [DecidableEq V] in
lemma W_nonneg (hK : 0 ≤ K) (ω : Finset E) (x : V → Bool × Bool) : 0 ≤ W tl hd K ω x :=
  mul_nonneg (prod_nonneg fun _ _ => lnk_nonneg hK _ _) (prod_nonneg fun _ _ => bas_nonneg _ _ _)

/-- Exchange the two copies where `g` is true. -/
def flip (g : V → Bool) (x : V → Bool × Bool) : V → Bool × Bool := fun v => if g v then (x v).swap else x v

omit [Fintype V] [DecidableEq V] in
lemma flip_flip (g : V → Bool) (x : V → Bool × Bool) : flip g (flip g x) = x := by
  funext v; unfold flip; split_ifs <;> simp

lemma sum_good {ω : Finset E} (h : Good tl hd seam ω) : ∑ x, Wtw tl hd seam K ω x = ∑ x, W tl hd K ω x := by
  obtain ⟨g, hg⟩ := h
  let T : (V → Bool × Bool) ≃ (V → Bool × Bool) := ⟨flip g, flip g, flip_flip g, flip_flip g⟩
  rw [← Equiv.sum_comp T]
  refine sum_congr rfl fun x _ => ?_
  change Wtw tl hd seam K ω (flip g x) = _
  unfold Wtw W
  congr 1
  · refine prod_congr rfl fun e he => ?_
    have := hg e he
    unfold flip
    cases h1 : g (tl e) <;> cases h2 : seam e <;> simp_all [lnk_swap]
  · refine prod_congr rfl fun e _ => ?_
    unfold flip
    split_ifs <;> simp [bas_swap_left, bas_swap_right]

omit [Fintype V] [DecidableEq V] in
lemma bad_zero {ω : Finset E} (h : ¬ Good tl hd seam ω) (x : V → Bool × Bool) : Wtw tl hd seam K ω x = 0 := by
  by_contra hne
  apply h
  refine ⟨fun v => (x v).1, fun e he => ?_⟩
  have h1 := lnk_ne (prod_ne_zero_iff.1 (left_ne_zero_of_mul hne) e he)
  cases hs : seam e
  · rw [hs] at h1; simp at h1; simp [h1.1]
  · rw [hs] at h1; simp only [if_true] at h1
    have h2 : x (hd e) = (x (tl e)).swap := by rw [h1.1]; simp
    change (x (hd e)).1 = xor (x (tl e)).1 true
    rw [h2]; have h3 := h1.2
    generalize x (tl e) = z at h3
    obtain ⟨a, b⟩ := z
    cases a <;> cases b <;> simp_all

open Classical in
/-- **The excess identity.** Every finite graph, every seam, every `K`. -/
theorem excess : Z2 tl hd K - Ztw tl hd seam K =
    ∑ ω ∈ univ.filter (fun ω : Finset E => ¬ Good tl hd seam ω), ∑ x, W tl hd K ω x := by
  unfold Z2 Ztw
  simp only [prod_wt, prod_wtw]
  rw [sum_comm, sum_comm (s := (univ : Finset (V → Bool × Bool))), ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs with h
  · rw [sum_good tl hd seam K h, sub_self]
  · simp [bad_zero tl hd seam K h]

/-- The connected cover never exceeds two copies. -/
theorem Ztw_le_Z2 (hK : 0 ≤ K) : Ztw tl hd seam K ≤ Z2 tl hd K := by
  classical
  have h := excess tl hd seam K
  have : 0 ≤ ∑ ω ∈ univ.filter (fun ω : Finset E => ¬ Good tl hd seam ω), ∑ x, W tl hd K ω x :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => W_nonneg tl hd K hK _ _
  linarith

/-- Total weight of the bond sets that contain `C`. -/
noncomputable def F (C : Finset E) (x : V → Bool × Bool) : ℝ :=
  ∏ e, if e ∈ C then lnk K (x (tl e)) (x (hd e)) else wt K (x (tl e)) (x (hd e))

omit [Fintype V] [DecidableEq V] in
lemma sum_superset (C : Finset E) (x : V → Bool × Bool) :
    ∑ ω : Finset E, (if C ⊆ ω then W tl hd K ω x else 0) = F tl hd K C x := by
  have h : F tl hd K C x = ∏ e, (lnk K (x (tl e)) (x (hd e)) +
      (if e ∈ C then 0 else bas K (x (tl e)) (x (hd e)))) := by
    refine prod_congr rfl fun e _ => ?_
    split_ifs
    · simp
    · exact wt_split _ _ _
  rw [h, prod_add, powerset_univ]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs with hC
  · unfold W; congr 1
    refine prod_congr rfl fun e he => ?_
    rw [if_neg (fun hc => (mem_sdiff.1 he).2 (hC hc))]
  · obtain ⟨e, he, hn⟩ := not_subset.1 hC
    rw [prod_eq_zero (i := e) (s := univ \ ω) (by simp [hn]) (by simp [he]), mul_zero]

omit [Fintype V] [DecidableEq V] in
/-- Changing the spins on `P` only. -/
lemma F_compare_up (hK : 0 ≤ K) {C T : Finset E} {P : Finset V} (hCT : C ⊆ T)
    (hT : ∀ e, e ∉ T → tl e ∉ P ∧ hd e ∉ P) {x y : V → Bool × Bool} (hxy : ∀ v, v ∉ P → x v = y v) :
    F tl hd K C x ≤ (2 * Real.sinh (2 * K)) ^ C.card * Real.exp (4 * K) ^ T.card *
      ∏ e, wt K (y (tl e)) (y (hd e)) := by
  have hs : 0 ≤ Real.sinh (2 * K) := Real.sinh_nonneg_iff.2 (by linarith)
  have e1 : (2 * Real.sinh (2 * K)) ^ C.card = ∏ e : E, if e ∈ C then 2 * Real.sinh (2 * K) else 1 := by
    rw [prod_ite_mem, univ_inter, prod_const]
  have e2 : Real.exp (4 * K) ^ T.card = ∏ e : E, if e ∈ T then Real.exp (4 * K) else 1 := by
    rw [prod_ite_mem, univ_inter, prod_const]
  rw [e1, e2, ← prod_mul_distrib, ← prod_mul_distrib]
  have h4 : ∀ a b : Bool × Bool, Real.exp (2 * K) ≤ Real.exp (4 * K) * wt K a b := fun a b => by
    calc Real.exp (2 * K) = Real.exp (4 * K) * Real.exp (-(2 * K)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_wt hK a b) (Real.exp_pos _).le
  refine prod_le_prod (fun e _ => ?_) fun e _ => ?_
  · split_ifs
    · exact lnk_nonneg hK _ _
    · exact (wt_pos _ _ _).le
  · by_cases hC : e ∈ C
    · rw [if_pos hC, if_pos hC, if_pos (hCT hC), mul_assoc]
      have h1 : 1 ≤ Real.exp (4 * K) * wt K (y (tl e)) (y (hd e)) :=
        (Real.one_le_exp (by linarith)).trans (h4 _ _)
      have h2 : lnk K (x (tl e)) (x (hd e)) ≤ 2 * Real.sinh (2 * K) := by
        unfold lnk; split_ifs <;> linarith
      nlinarith
    · rw [if_neg hC, if_neg hC, one_mul]
      by_cases hT' : e ∈ T
      · rw [if_pos hT']; exact (wt_le hK _ _).trans (h4 _ _)
      · rw [if_neg hT', one_mul, hxy _ (hT e hT').1, hxy _ (hT e hT').2]

omit [Fintype V] [DecidableEq V] in
lemma F_compare_low (hK : 0 ≤ K) {C T : Finset E} {P : Finset V} (hCT : C ⊆ T)
    (hT : ∀ e, e ∉ T → tl e ∉ P ∧ hd e ∉ P) {x y : V → Bool × Bool} (hxy : ∀ v, v ∉ P → x v = y v)
    (hx : ∀ e ∈ C, x (tl e) = x (hd e) ∧ (x (tl e)).1 ≠ (x (tl e)).2) :
    (2 * Real.sinh (2 * K)) ^ C.card * Real.exp (-(4 * K)) ^ T.card *
      ∏ e, wt K (y (tl e)) (y (hd e)) ≤ F tl hd K C x := by
  have hs : 0 ≤ Real.sinh (2 * K) := Real.sinh_nonneg_iff.2 (by linarith)
  have e1 : (2 * Real.sinh (2 * K)) ^ C.card = ∏ e : E, if e ∈ C then 2 * Real.sinh (2 * K) else 1 := by
    rw [prod_ite_mem, univ_inter, prod_const]
  have e2 : Real.exp (-(4 * K)) ^ T.card = ∏ e : E, if e ∈ T then Real.exp (-(4 * K)) else 1 := by
    rw [prod_ite_mem, univ_inter, prod_const]
  rw [e1, e2, ← prod_mul_distrib, ← prod_mul_distrib]
  have h4 : ∀ a b : Bool × Bool, Real.exp (-(4 * K)) * wt K a b ≤ Real.exp (-(2 * K)) := fun a b => by
    calc _ ≤ Real.exp (-(4 * K)) * Real.exp (2 * K) := mul_le_mul_of_nonneg_left (wt_le hK a b) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  refine prod_le_prod (fun e _ => ?_) fun e _ => ?_
  · have := (wt_pos K (y (tl e)) (y (hd e))).le
    have := (Real.exp_pos (-(4 * K))).le
    split_ifs <;> positivity
  · by_cases hC : e ∈ C
    · rw [if_pos hC, if_pos hC, if_pos (hCT hC), mul_assoc, lnk, if_pos (hx e hC)]
      have h1 : Real.exp (-(4 * K)) * wt K (y (tl e)) (y (hd e)) ≤ 1 :=
        (h4 _ _).trans (Real.exp_le_one_iff.2 (by linarith))
      nlinarith
    · rw [if_neg hC, if_neg hC, one_mul]
      by_cases hT' : e ∈ T
      · rw [if_pos hT']; exact (h4 _ _).trans (le_wt hK _ _)
      · rw [if_neg hT', one_mul, hxy _ (hT e hT').1, hxy _ (hT e hT').2]

/-- Configurations that agree with `y` off `P`. -/
def agree (P : Finset V) (y : V → Bool × Bool) : Finset (V → Bool × Bool) :=
  univ.filter fun x => ∀ v, v ∉ P → x v = y v

lemma card_agree (P : Finset V) (y : V → Bool × Bool) : (agree P y).card = 4 ^ P.card := by
  have : agree P y = Fintype.piFinset fun v => if v ∈ P then univ else {y v} := by
    ext x; simp only [agree, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun v => ?_
    split_ifs with h <;> simp [h]
  rw [this, Fintype.card_piFinset]
  have : ∀ v, (if v ∈ P then (univ : Finset (Bool × Bool)) else {y v}).card = if v ∈ P then 4 else 1 := by
    intro v; split_ifs <;> simp
  simp only [this]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- The configuration equal to `(b, !b)` on `P` and to `y` elsewhere. -/
def put (P : Finset V) (y : V → Bool × Bool) (b : Bool) : V → Bool × Bool := fun v => if v ∈ P then (b, !b) else y v

/-- **One bond set, upper bound.** -/
theorem upper (hK : 0 ≤ K) {C T : Finset E} {P : Finset V} (hCT : C ⊆ T)
    (hT : ∀ e, e ∉ T → tl e ∉ P ∧ hd e ∉ P) (hcard : T.card ≤ 4 * P.card) (hCP : C.card = P.card)
    (hc : ∀ x : V → Bool × Bool, (∀ e ∈ C, x (tl e) = x (hd e) ∧ (x (tl e)).1 ≠ (x (tl e)).2) →
      ∃ b : Bool, ∀ v ∈ P, x v = (b, !b)) :
    ∑ x, F tl hd K C x ≤ 2 * (Real.sinh (2 * K) / 2 * Real.exp (16 * K)) ^ P.card * Z2 tl hd K := by
  classical
  have hs : 0 ≤ Real.sinh (2 * K) := Real.sinh_nonneg_iff.2 (by linarith)
  set c := (2 * Real.sinh (2 * K)) ^ P.card * Real.exp (16 * K) ^ P.card with hcdef
  have hc0 : 0 ≤ c := by positivity
  let w : (V → Bool × Bool) → ℝ := fun y => ∏ e, wt K (y (tl e)) (y (hd e))
  have hw : ∀ y, 0 ≤ w y := fun y => prod_nonneg fun _ _ => (wt_pos _ _ _).le
  let con : (V → Bool × Bool) → Prop := fun x => ∃ b : Bool, ∀ v ∈ P, x v = (b, !b)
  have key : ∀ x y, (∀ v, v ∉ P → x v = y v) → F tl hd K C x ≤ if con x then c * w y else 0 := by
    intro x y hxy
    split_ifs with h
    · refine (F_compare_up tl hd K hK hCT hT hxy).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (hw y)
      rw [hCP, hcdef]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc Real.exp (4 * K) ^ T.card ≤ Real.exp (4 * K) ^ (4 * P.card) :=
            pow_le_pow_right₀ (Real.one_le_exp (by linarith)) hcard
        _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    · apply le_of_eq
      have : ∃ e ∈ C, ¬ (x (tl e) = x (hd e) ∧ (x (tl e)).1 ≠ (x (tl e)).2) := by
        by_contra hcon; push Not at hcon
        exact h (hc x fun e he => by simpa using hcon e he)
      obtain ⟨e, he, hne⟩ := this
      unfold F
      exact prod_eq_zero (mem_univ e) (by rw [if_pos he, lnk, if_neg hne])
  have h4 : (4 : ℝ) ^ P.card * ∑ x, F tl hd K C x ≤ 2 * c * Z2 tl hd K := by
    calc (4 : ℝ) ^ P.card * ∑ x, F tl hd K C x = ∑ x, ∑ y ∈ agree P x, F tl hd K C x := by
          rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
          rw [sum_const, card_agree, nsmul_eq_mul]; push_cast; rfl
      _ ≤ ∑ x, ∑ y, if (∀ v, v ∉ P → y v = x v) ∧ con x then c * w y else 0 := by
          refine sum_le_sum fun x _ => ?_
          rw [agree, sum_filter]
          refine sum_le_sum fun y _ => ?_
          by_cases h1 : ∀ v, v ∉ P → y v = x v
          · have := key x y fun v hv => (h1 v hv).symm
            rw [if_pos h1]
            by_cases h2 : con x
            · rw [if_pos ⟨h1, h2⟩]; rwa [if_pos h2] at this
            · rw [if_neg fun h => h2 h.2]; rwa [if_neg h2] at this
          · simp [h1]
      _ = ∑ y, ∑ x, if (∀ v, v ∉ P → y v = x v) ∧ con x then c * w y else 0 := sum_comm
      _ ≤ ∑ y, 2 * (c * w y) := by
          refine sum_le_sum fun y _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hc0 (hw y))
          have : (univ.filter fun x => (∀ v, v ∉ P → y v = x v) ∧ con x) ⊆ univ.image (put P y) := by
            intro x hx
            obtain ⟨-, h1, b, hb⟩ := mem_filter.1 hx
            refine mem_image.2 ⟨b, mem_univ _, ?_⟩
            funext v; unfold put; split_ifs with hv
            · exact (hb v hv).symm
            · exact h1 v hv
          have := (card_le_card this).trans card_image_le
          simp at this; exact_mod_cast this
      _ = 2 * c * Z2 tl hd K := by rw [← mul_sum, ← mul_sum]; unfold Z2; ring
  have h5 : (4 : ℝ) ^ P.card * (2 * (Real.sinh (2 * K) / 2 * Real.exp (16 * K)) ^ P.card * Z2 tl hd K) =
      2 * c * Z2 tl hd K := by
    have : (2 * Real.sinh (2 * K)) ^ P.card = 4 ^ P.card * (Real.sinh (2 * K) / 2) ^ P.card := by
      rw [← mul_pow]; ring_nf
    rw [hcdef, this, mul_pow]; ring
  exact le_of_mul_le_mul_left (h4.trans h5.ge) (by positivity)

/-- **One bond set, lower bound**, for a closed line. -/
theorem lower (hK : 0 ≤ K) {C T : Finset E} {P : Finset V} (hCT : C ⊆ T)
    (hT : ∀ e, e ∉ T → tl e ∉ P ∧ hd e ∉ P) (hcard : T.card ≤ 4 * P.card) (hCP : C.card = P.card)
    (hne : P.Nonempty) (hend : ∀ e ∈ C, tl e ∈ P ∧ hd e ∈ P) :
    2 * (Real.sinh (2 * K) / 2 * Real.exp (-(16 * K))) ^ P.card * Z2 tl hd K ≤ ∑ x, F tl hd K C x := by
  classical
  have hs : 0 ≤ Real.sinh (2 * K) := Real.sinh_nonneg_iff.2 (by linarith)
  set c := (2 * Real.sinh (2 * K)) ^ P.card * Real.exp (-(16 * K)) ^ P.card with hcdef
  have hc0 : 0 ≤ c := by positivity
  let w : (V → Bool × Bool) → ℝ := fun y => ∏ e, wt K (y (tl e)) (y (hd e))
  have hw : ∀ y, 0 ≤ w y := fun y => prod_nonneg fun _ _ => (wt_pos _ _ _).le
  have hF : ∀ x, 0 ≤ F tl hd K C x := fun x => prod_nonneg fun e _ => by
    split_ifs
    · exact lnk_nonneg hK _ _
    · exact (wt_pos _ _ _).le
  have key : ∀ y b, c * w y ≤ F tl hd K C (put P y b) := by
    intro y b
    refine le_trans ?_ (F_compare_low tl hd K hK hCT hT (x := put P y b) (y := y)
      (fun v hv => by simp [put, hv]) (fun e he => by
        obtain ⟨h1, h2⟩ := hend e he; simp [put, h1, h2]))
    refine mul_le_mul_of_nonneg_right ?_ (hw y)
    rw [hCP, hcdef]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc Real.exp (-(16 * K)) ^ P.card = Real.exp (-(4 * K)) ^ (4 * P.card) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)) hcard
  have hinj : ∀ y, Function.Injective (put P y) := by
    intro y a b hab
    obtain ⟨v, hv⟩ := hne
    have := congrFun hab v
    simp only [put, if_pos hv, Prod.mk.injEq] at this
    exact this.1
  have h4 : 2 * c * Z2 tl hd K ≤ (4 : ℝ) ^ P.card * ∑ x, F tl hd K C x := by
    calc 2 * c * Z2 tl hd K = ∑ y, 2 * (c * w y) := by rw [← mul_sum, ← mul_sum]; unfold Z2; ring
      _ ≤ ∑ y, ∑ x ∈ agree P y, F tl hd K C x := by
          refine sum_le_sum fun y _ => ?_
          calc 2 * (c * w y) = ∑ b : Bool, c * w y := by simp
            _ ≤ ∑ b : Bool, F tl hd K C (put P y b) := sum_le_sum fun b _ => key y b
            _ = ∑ x ∈ univ.image (put P y), F tl hd K C x := by
                rw [sum_image fun a _ b _ h => hinj y h]
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
                intro x hx; obtain ⟨b, -, rfl⟩ := mem_image.1 hx
                simp only [agree, mem_filter, mem_univ, true_and]
                intro v hv; simp [put, hv]) fun x _ _ => hF x
      _ = ∑ y : V → Bool × Bool, ∑ x : V → Bool × Bool, if ∀ v, v ∉ P → x v = y v then F tl hd K C x else 0 := by
          simp only [agree, sum_filter]
      _ = ∑ x, ∑ y ∈ agree P x, F tl hd K C x := by
          rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
          rw [agree, sum_filter]
          refine sum_congr rfl fun y _ => ?_
          simp only [eq_comm]
      _ = _ := by
          rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
          rw [sum_const, card_agree, nsmul_eq_mul]; push_cast; rfl
  have h5 : (4 : ℝ) ^ P.card * (2 * (Real.sinh (2 * K) / 2 * Real.exp (-(16 * K))) ^ P.card * Z2 tl hd K) =
      2 * c * Z2 tl hd K := by
    have : (2 * Real.sinh (2 * K)) ^ P.card = 4 ^ P.card * (Real.sinh (2 * K) / 2) ^ P.card := by
      rw [← mul_pow]; ring_nf
    rw [hcdef, this, mul_pow]; ring
  exact le_of_mul_le_mul_left (h5.le.trans h4) (by positivity)

end Graph
end YangMills.TrackIS
