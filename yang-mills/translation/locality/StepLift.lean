import StepLocal

/-! # The transplant of a state to a larger torus

`Match` pairs labels of the large torus with small labels (cover number below `s`) of the small torus. The
transplant `liftS` moves the value of each paired label and is zero on the others. Under the counting conditions
`Counts` it has the properties that `Pieces` (`StepGlue.lean`) asks for: it is a valid state, it keeps the
distance of the parts with small labels (`dist_lift`), and it commutes with cuts (`cut_lift`, `cut_lift_big`).

Two things are hypotheses here, since they concern the choice of label numbers in the published construction and not
analysis: the pairing itself, and that the result is in the symmetric subspace `Home`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Step
open YM YM.Lattice YM.RG YM.Wilson YM.FullVolume.Urns YM.AnalyticBridge.VerifiedReset
open YM.AnalyticBridge.VerifiedReset.Collection
open scoped Classical

/-! ## Counting -/

/-- A sum over some labels is bounded by a sum over other labels if there is an injection. -/
theorem budget_inj {f g : ℕ → ℝ} {c : ℝ} (h : SumBudget f c) (S : ℕ → Prop) (φ : ℕ → ℕ)
    (hφ : ∀ i, S i → ∀ j, S j → φ i = φ j → i = j) (h0 : ∀ i, 0 ≤ g i) (h1 : ∀ i, S i → g i ≤ f (φ i))
    (h2 : ∀ i, ¬ S i → g i = 0) : SumBudget g c := by
  have key (t : Finset ℕ) : ∑ i ∈ t, g i ≤ c := by
    rw [← Finset.sum_filter_of_ne (p := S) fun i _ hi => not_not.1 (mt (h2 i) hi)]
    calc _ ≤ ∑ i ∈ t.filter S, f (φ i) := Finset.sum_le_sum fun i hi => h1 i (Finset.mem_filter.1 hi).2
      _ = ∑ j ∈ (t.filter S).image φ, f j := (Finset.sum_image fun i hi j hj =>
          hφ i (Finset.mem_filter.1 hi).2 j (Finset.mem_filter.1 hj).2).symm
      _ ≤ ∑' j, f j := h.2.1.sum_le_tsum _ fun j _ => h.1 j
      _ ≤ c := h.2.2
  exact ⟨h0, summable_of_sum_le h0 key, (summable_of_sum_le h0 key).tsum_le_of_sum_le key⟩

section Least
variable {n : Side} {G : Gauge} {p : BudgetPoint}

/-- The least bound of a regular label. -/
def leastE (p : BudgetPoint) (o : Site n) (X : Support n) (f : Config G n → ℝ) : ℝ :=
  sInf {c | p.supBounds o X f c}

theorem leastE_le {o : Site n} {X : Support n} {f : Config G n → ℝ} {c : ℝ} (h : p.supBounds o X f c) :
    leastE p o X f ≤ c := csInf_le ⟨0, fun _ h => h.1⟩ h

theorem leastE_spec {o : Site n} {X : Support n} {f : Config G n → ℝ} {c : ℝ} (h : p.supBounds o X f c) :
    p.supBounds o X f (leastE p o X f) :=
  ⟨le_csInf ⟨c, h⟩ fun _ h => h.1, fun U hU l hl hA => le_csInf ⟨c, h⟩ fun _ h => h.2 U hU l hl hA⟩

/-- A bound for a large-field label. -/
def Bd (f : Config G n → ℝ) (c : ℝ) : Prop := 0 ≤ c ∧ ∀ U, ‖f U‖ ≤ c

/-- The least bound of a large-field label. -/
def leastK (f : Config G n → ℝ) : ℝ := sInf {c | Bd f c}

theorem leastK_le {f : Config G n → ℝ} {c : ℝ} (h : Bd f c) : leastK f ≤ c :=
  csInf_le ⟨0, fun _ h => h.1⟩ h

theorem leastK_spec {f : Config G n → ℝ} {c : ℝ} (h : Bd f c) : Bd f (leastK f) :=
  ⟨le_csInf ⟨c, h⟩ fun _ h => h.1, fun U => le_csInf ⟨c, h⟩ fun _ h => h.2 U⟩

end Least

/-! ## Pairing of labels -/

variable {n N : Side} {G : Gauge} {p : BudgetPoint}

/-- **A pairing of the labels of the large torus with small labels of the small one.** `e` pairs regular labels,
`k` large-field labels; `none` means that the label is not a moved one. A large-field label has no
distinguished site, so the pairing names a site `o` in it and the corresponding site `x`. -/
structure Match (p : BudgetPoint) (s : ℕ) (L : Listing G n) (L' : Listing G N) where
  e : ℕ → Option ℕ
  k : ℕ → Option ℕ
  o : ℕ → Site n
  x : ℕ → Site N
  e_small : ∀ {i j}, e i = some j → coverNumber p.B (L.reg j).support < s
  e_support : ∀ {i j}, e i = some j →
    (L'.reg i).support = (L.reg j).support.image (mv (L.reg j).site (L'.reg i).site)
  k_small : ∀ {i j}, k i = some j → coverNumber p.B (L.hard j).support < s
  k_root : ∀ {i j}, k i = some j → o i ∈ (L.hard j).support
  k_support : ∀ {i j}, k i = some j → (L'.hard i).support = (L.hard j).support.image (mv (o i) (x i))
  k_inventory : ∀ {i j}, k i = some j → (L'.hard i).inventory = (L.hard j).inventory.image (mv (o i) (x i))
  k_test : ∀ {i j}, k i = some j → ∀ U,
    (L'.hard i).extraTest U ↔ (L.hard j).extraTest (look (o i) (x i) U)

/-- The torus is large compared to the labels that are moved. -/
def Room (p : BudgetPoint) (s : ℕ) (n : Side) : Prop := 10 * (reach p.B s + 9) < n.val

namespace Match
variable {s : ℕ} {L : Listing G n} {L' : Listing G N} (M : Match p s L L')

/-- The moved values. -/
def values (v : MatrixP G n) : MatrixP G N :=
  (fun i => (M.e i).elim (fun _ => 0) fun j U => v.1 j (look (L.reg j).site (L'.reg i).site U),
   fun i => (M.k i).elim (fun _ => 0) fun j U => v.2 j (look (M.o i) (M.x i) U))

theorem values_e {v : MatrixP G n} {i j : ℕ} (h : M.e i = some j) :
    (M.values v).1 i = fun U => v.1 j (look (L.reg j).site (L'.reg i).site U) := by
  simp only [values, h, Option.elim]
theorem values_e0 {v : MatrixP G n} {i : ℕ} (h : M.e i = none) : (M.values v).1 i = fun _ => 0 := by
  simp only [values, h, Option.elim]
theorem values_k {v : MatrixP G n} {i j : ℕ} (h : M.k i = some j) :
    (M.values v).2 i = fun U => v.2 j (look (M.o i) (M.x i) U) := by
  simp only [values, h, Option.elim]
theorem values_k0 {v : MatrixP G n} {i : ℕ} (h : M.k i = none) : (M.values v).2 i = fun _ => 0 := by
  simp only [values, h, Option.elim]

/-- The activities below and above. -/
abbrev low (L : Listing G n) (v : MatrixP G n) : Activities G n := L.read ⟨v.1, v.2⟩
abbrev high (v : MatrixP G n) : Activities G N := L'.read ⟨(M.values v).1, (M.values v).2⟩

variable (hr : Room p s n) (h : n.val ≤ N.val)
include hr h

theorem near_e {i j : ℕ} (hi : M.e i = some j) :
    (∀ y ∈ (L.reg j).support, separation y (L.reg j).site ≤ reach p.B s) ∧
      2 * (reach p.B s + 9) < n.val ∧ 2 * (reach p.B s + 9) < N.val :=
  ⟨near_of_cover (L.reg j).anchor (M.e_small hi).le, by unfold Room at hr; omega, by unfold Room at hr; omega⟩

theorem near_k {i j : ℕ} (hi : M.k i = some j) :
    (∀ y ∈ (L.hard j).support, separation y (M.o i) ≤ reach p.B s) ∧
      2 * (reach p.B s + 9) < n.val ∧ 2 * (reach p.B s + 9) < N.val :=
  ⟨near_of_cover (M.k_root hi) (M.k_small hi).le, by unfold Room at hr; omega, by unfold Room at hr; omega⟩

/-- Moved labels have the size of the original. -/
theorem cover_e {i j : ℕ} (hi : M.e i = some j) :
    coverNumber p.B (L'.reg i).support = coverNumber p.B (L.reg j).support := by
  rw [M.e_support hi]
  exact cover_mv _ (L.reg j).anchor (M.e_small hi).le (by unfold Room at hr; omega) (by unfold Room at hr; omega)

theorem cover_k {i j : ℕ} (hi : M.k i = some j) :
    coverNumber p.B (L'.hard i).support = coverNumber p.B (L.hard j).support := by
  rw [M.k_support hi]
  exact cover_mv _ (M.k_root hi) (M.k_small hi).le (by unfold Room at hr; omega) (by unfold Room at hr; omega)

/-- **The regular part of the transplant is valid.** -/
theorem regular {v : MatrixP G n} (H : (low L v).RegularFamily p) : (M.high v).RegularFamily p := by
  refine ⟨fun i => ?_, fun i => ?_, fun i hi a b ha hb => ?_⟩
  · change p.Regular (L'.reg i).support ((M.values v).1 i)
    cases hi : M.e i with
    | none => rw [M.values_e0 hi]; exact reg_const 0
    | some j =>
      obtain ⟨h1, h2, h3⟩ := M.near_e hr h hi
      rw [M.values_e hi, M.e_support hi]
      exact regular_look h1 h2 h3 (H.smooth j)
  · change (M.values v).1 i 1 = 0
    cases hi : M.e i with
    | none => rw [M.values_e0 hi]
    | some j => rw [M.values_e hi]; exact H.at_flat j
  · change logHessian ((M.values v).1 i) a b = 0
    cases hi' : M.e i with
    | none => rw [M.values_e0 hi']; exact hessian_zero 0 a b
    | some j =>
      rw [M.values_e hi', hessian_look (f := v.1 j) (H.smooth j)]
      refine H.vanish j (fun y hy => ?_) _ _ (affine_look h ha) (affine_look h hb)
      have h1 := (M.near_e hr h hi').1 y hy
      change 10 * separation y (L.reg j).site < n.val
      unfold Room at hr; omega

/-- **The large-field part of the transplant is valid.** `h0`: the tests of the labels are admissible, which
does not depend on the values (`ticket0` in the source). -/
theorem forced {v : MatrixP G n} (h0 : (low L' (0 : MatrixP G N)).ForcedFamily p)
    (H : (low L v).ForcedFamily p) : (M.high v).ForcedFamily p := by
  refine ⟨fun i => ?_, h0.symtest, fun i => ?_, h0.meas_test, fun i => ?_, h0.reads_test, fun i U hU => ?_⟩
  · change GaugeInvariant ((M.values v).2 i)
    cases hi : M.k i with
    | none => rw [M.values_k0 hi]; exact fun _ _ => rfl
    | some j =>
      obtain ⟨h1, h2, h3⟩ := M.near_k hr h hi
      rw [M.values_k hi]
      exact gauge_look h1 h2 h3 (H.reads j) (H.sym j)
  · change Measurable ((M.values v).2 i)
    cases hi : M.k i with
    | none => rw [M.values_k0 hi]; exact measurable_const
    | some j => rw [M.values_k hi]; exact (H.meas j).comp (measurable_look _ _)
  · change UsesFinal p.threshold (L'.hard i).support ((M.values v).2 i)
    cases hi : M.k i with
    | none => rw [M.values_k0 hi]; exact fun _ _ _ _ => rfl
    | some j =>
      obtain ⟨h1, h2, h3⟩ := M.near_k hr h hi
      rw [M.values_k hi, M.k_support hi]
      exact uses_look h1 h2 h3 (H.reads j)
  · change (M.values v).2 i U ≠ 0 at hU
    change (L'.hard i).eligible p.threshold U
    cases hi : M.k i with
    | none => rw [M.values_k0 hi] at hU; exact absurd rfl hU
    | some j =>
      obtain ⟨h1, h2, h3⟩ := M.near_k hr h hi
      rw [M.values_k hi] at hU
      obtain ⟨e1, e2⟩ := H.permit j _ hU
      refine ⟨?_, (M.k_test hi U).2 e2⟩
      rw [M.k_support hi, M.k_inventory hi]
      change (L.hard j).support ∩ flags p.threshold (look (M.o i) (M.x i) U) = (L.hard j).inventory at e1
      rw [← e1]
      ext z
      simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hf⟩
        exact ⟨y, ⟨hy, (flag_iff (same_look _ _ _ U) h2 h3 (h1 y hy)).2 hf⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hf⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, (flag_iff (same_look _ _ _ U) h2 h3 (h1 y hy)).1 hf⟩

theorem sup_e {v : MatrixP G n} {i j : ℕ} (hi : M.e i = some j) (c : ℝ) :
    p.supBounds (L'.reg i).site (L'.reg i).support ((M.values v).1 i) c ↔
      p.supBounds (L.reg j).site (L.reg j).support (v.1 j) c := by
  obtain ⟨h1, h2, h3⟩ := M.near_e hr h hi
  rw [M.values_e hi, M.e_support hi]
  exact sup_look h1 h2 h3 h c

omit hr in
theorem bd_k {v : MatrixP G n} {i j : ℕ} (hi : M.k i = some j) (c : ℝ) :
    Bd ((M.values v).2 i) c ↔ Bd (v.2 j) c := by
  rw [M.values_k hi]
  refine and_congr_right fun _ => ⟨fun H U => ?_, fun H U => H _⟩
  have := H (look (M.x i) (M.o i) U)
  dsimp only at this
  rwa [look_look h] at this

end Match

/-! ## Counting conditions -/

/-- The label `j` is a copy of the label `j'` for the bounds: same size, and bounds of `j'` hold for `j`. Labels
related by a symmetry of a state are copies of each other. -/
def LikeE (p : BudgetPoint) (L : Listing G n) (v : MatrixP G n) (j j' : ℕ) : Prop :=
  coverNumber p.B (L.reg j').support = coverNumber p.B (L.reg j).support ∧
    ∀ c, p.supBounds (L.reg j').site (L.reg j').support (v.1 j') c →
      p.supBounds (L.reg j).site (L.reg j).support (v.1 j) c
def LikeK (p : BudgetPoint) (L : Listing G n) (v : MatrixP G n) (j j' : ℕ) : Prop :=
  coverNumber p.B (L.hard j').support = coverNumber p.B (L.hard j).support ∧ ∀ c, Bd (v.2 j') c → Bd (v.2 j) c

/-- **Counting conditions.** The moved labels at a site of the large torus inject into the labels at one site of
the small torus, and the small labels at a site of the small torus inject into the moved labels at one site of
the large one. For periods that divide each other the injection is the pairing itself; otherwise it is the pairing
followed by a translation. -/
structure Counts {s : ℕ} {L : Listing G n} {L' : Listing G N} (M : Match p s L L') (v : MatrixP G n) : Prop where
  e_down : ∀ x, ∃ (y : Site n) (φ : ℕ → ℕ),
    (∀ i j i' j', M.e i = some j → (L'.reg i).site = x → M.e i' = some j' → (L'.reg i').site = x →
      φ i = φ i' → i = i') ∧
    ∀ i j, M.e i = some j → (L'.reg i).site = x → (L.reg (φ i)).site = y ∧ LikeE p L v j (φ i)
  e_up : ∀ y, ∃ (x : Site N) (φ : ℕ → ℕ),
    (∀ j j', coverNumber p.B (L.reg j).support < s → (L.reg j).site = y →
      coverNumber p.B (L.reg j').support < s → (L.reg j').site = y → φ j = φ j' → j = j') ∧
    ∀ j, coverNumber p.B (L.reg j).support < s → (L.reg j).site = y →
      ∃ j', M.e (φ j) = some j' ∧ (L'.reg (φ j)).site = x ∧ LikeE p L v j j'
  k_down : ∀ x, ∃ (y : Site n) (φ : ℕ → ℕ),
    (∀ i j i' j', M.k i = some j → x ∈ (L'.hard i).support → M.k i' = some j' → x ∈ (L'.hard i').support →
      φ i = φ i' → i = i') ∧
    ∀ i j, M.k i = some j → x ∈ (L'.hard i).support → y ∈ (L.hard (φ i)).support ∧ LikeK p L v j (φ i)
  k_up : ∀ y, ∃ (x : Site N) (φ : ℕ → ℕ),
    (∀ j j', coverNumber p.B (L.hard j).support < s → y ∈ (L.hard j).support →
      coverNumber p.B (L.hard j').support < s → y ∈ (L.hard j').support → φ j = φ j' → j = j') ∧
    ∀ j, coverNumber p.B (L.hard j).support < s → y ∈ (L.hard j).support →
      ∃ j', M.k (φ j) = some j' ∧ x ∈ (L'.hard (φ j)).support ∧ LikeK p L v j j'

namespace Match
variable {s : ℕ} {L : Listing G n} {L' : Listing G N} (M : Match p s L L')
variable (hr : Room p s n) (h : n.val ≤ N.val) {v : MatrixP G n} (C : Counts M v)
include hr h C

/-- The part of a state with small labels. -/
abbrev small (p : BudgetPoint) (s : ℕ) (L : Listing G n) (v : MatrixP G n) : Activities G n :=
  pick (fun j => coverNumber p.B (L.reg j).support < s) (fun j => coverNumber p.B (L.hard j).support < s) (low L v)

/-- **The transplant does not raise the bound of the regular part.** -/
theorem bound_e {b : ℝ} (H : (low L v).EBound p b) : (M.high v).EBound p b := by
  obtain ⟨u, hu, hs⟩ := H
  let w : ℕ → ℝ := fun j => leastE p (L.reg j).site (L.reg j).support (v.1 j)
  have hw (j) : p.supBounds (L.reg j).site (L.reg j).support (v.1 j) (w j) := leastE_spec (hu j)
  let u' : ℕ → ℝ := fun i => (M.e i).elim 0 w
  have u1 {i j} (hi : M.e i = some j) : u' i = w j := by simp only [u', hi, Option.elim]
  have u0 {i} (hi : M.e i = none) : u' i = 0 := by simp only [u', hi, Option.elim]
  have un (i) : 0 ≤ u' i := by
    cases hi : M.e i with
    | none => rw [u0 hi]
    | some j => rw [u1 hi]; exact (hw j).1
  refine ⟨u', fun i => ?_, fun x => ?_⟩
  · change p.supBounds (L'.reg i).site (L'.reg i).support ((M.values v).1 i) (u' i)
    cases hi : M.e i with
    | none => rw [M.values_e0 hi, u0 hi]; exact sup_le (sup_const 0) abs_zero.le
    | some j => rw [u1 hi]; exact (M.sup_e hr h hi _).2 (hw j)
  · obtain ⟨y, φ, hφ, hl⟩ := C.e_down x
    refine budget_inj (hs y) (fun i => (∃ j, M.e i = some j) ∧ (L'.reg i).site = x) φ
      (fun i ⟨⟨j, hj⟩, hx⟩ i' ⟨⟨j', hj'⟩, hx'⟩ => hφ i j i' j' hj hx hj' hx') (fun i => ?_)
      (fun i ⟨⟨j, hj⟩, hx⟩ => ?_) fun i hi => ?_
    · split
      · exact mul_nonneg (Real.exp_pos _).le (un i)
      · exact le_rfl
    · obtain ⟨h1, h2, h3⟩ := hl i j hj hx
      change (if (L'.reg i).site = x then _ else _) ≤ (if (L.reg (φ i)).site = y then _ else _)
      rw [if_pos hx, if_pos h1, u1 hj]
      change _ ≤ Real.exp _ * _
      change Real.exp (_ * coverNumber p.B (L'.reg i).support) * _ ≤ _
      rw [M.cover_e hr h hj, ← h2]
      exact mul_le_mul_of_nonneg_left (leastE_le (h3 _ (hu (φ i)))) (Real.exp_pos _).le
    · change (if (L'.reg i).site = x then _ else _) = (0 : ℝ)
      split
      next hx =>
        have : M.e i = none := by
          rw [Option.eq_none_iff_forall_ne_some]; exact fun j hj => hi ⟨⟨j, hj⟩, hx⟩
        rw [u0 this]; exact mul_zero _
      next => rfl

/-- **The regular part of the transplant determines the small regular labels**, with the same bound. -/
theorem bound_e_back {b : ℝ} (H : (M.high v).EBound p b)
    (H0 : ∃ b, (low L v).EBound p b) : (small p s L v).EBound p b := by
  obtain ⟨u, hu, hs⟩ := H
  obtain ⟨_, u₀, hu₀, _⟩ := H0
  let w : ℕ → ℝ := fun j => leastE p (L.reg j).site (L.reg j).support (v.1 j)
  have hw (j) : p.supBounds (L.reg j).site (L.reg j).support (v.1 j) (w j) := leastE_spec (hu₀ j)
  let S : ℕ → Prop := fun j => coverNumber p.B (L.reg j).support < s
  let q : ℕ → ℝ := fun j => if S j then w j else 0
  have q1 {j} (hj : S j) : q j = w j := if_pos hj
  have q0 {j} (hj : ¬ S j) : q j = 0 := if_neg hj
  have qn (j) : 0 ≤ q j := by
    by_cases hj : S j
    · rw [q1 hj]; exact (hw j).1
    · rw [q0 hj]
  refine ⟨q, fun j => ?_, fun y => ?_⟩
  · by_cases hj : S j
    · rw [pick_E_pos hj]; rw [q1 hj]; exact hw j
    · rw [pick_E_neg hj]; rw [q0 hj]; exact sup_le (sup_const 0) abs_zero.le
  · obtain ⟨x, φ, hφ, hl⟩ := C.e_up y
    refine budget_inj (hs x) (fun j => S j ∧ (L.reg j).site = y) φ
      (fun j hj j' hj' => hφ j j' hj.1 hj.2 hj'.1 hj'.2) (fun j => ?_) (fun j hj => ?_) fun j hj => ?_
    · split
      · exact mul_nonneg (Real.exp_pos _).le (qn j)
      · exact le_rfl
    · obtain ⟨j', h1, h2, h3, h4⟩ := hl j hj.1 hj.2
      change (if (L.reg j).site = y then _ else _) ≤ (if (L'.reg (φ j)).site = x then _ else _)
      rw [if_pos hj.2, if_pos h2, q1 hj.1]
      change Real.exp (_ * coverNumber p.B (L.reg j).support) * _ ≤
        Real.exp (_ * coverNumber p.B (L'.reg (φ j)).support) * _
      rw [M.cover_e hr h h1, h3]
      exact mul_le_mul_of_nonneg_left (leastE_le (h4 _ ((M.sup_e hr h h1 _).1 (hu (φ j))))) (Real.exp_pos _).le
    · change (if (L.reg j).site = y then _ else _) = (0 : ℝ)
      split
      next hy => rw [q0 fun h' => hj ⟨h', hy⟩]; exact mul_zero _
      next => rfl

/-- **The transplant does not raise the bound of the large-field part.** -/
theorem bound_k {b : ℝ} (H : (low L v).KBound p b) : (M.high v).KBound p b := by
  obtain ⟨u, hu, hs⟩ := H
  have hw (j) : Bd (v.2 j) (leastK (v.2 j)) := leastK_spec (hu j)
  let u' : ℕ → ℝ := fun i => (M.k i).elim 0 fun j => leastK (v.2 j)
  have u1 {i j} (hi : M.k i = some j) : u' i = leastK (v.2 j) := by simp only [u', hi, Option.elim]
  have u0 {i} (hi : M.k i = none) : u' i = 0 := by simp only [u', hi, Option.elim]
  have un (i) : 0 ≤ u' i := by
    cases hi : M.k i with
    | none => rw [u0 hi]
    | some j => rw [u1 hi]; exact (hw j).1
  refine ⟨u', fun i => ?_, fun x => ?_⟩
  · change Bd ((M.values v).2 i) (u' i)
    cases hi : M.k i with
    | none => rw [M.values_k0 hi, u0 hi]; exact ⟨le_rfl, fun _ => norm_zero.le⟩
    | some j => rw [u1 hi]; exact (M.bd_k h hi _).2 (hw j)
  · obtain ⟨y, φ, hφ, hl⟩ := C.k_down x
    refine budget_inj (hs y) (fun i => (∃ j, M.k i = some j) ∧ x ∈ (L'.hard i).support) φ
      (fun i ⟨⟨j, hj⟩, hx⟩ i' ⟨⟨j', hj'⟩, hx'⟩ => hφ i j i' j' hj hx hj' hx') (fun i => ?_)
      (fun i ⟨⟨j, hj⟩, hx⟩ => ?_) fun i hi => ?_
    · split
      · exact mul_nonneg (Real.exp_pos _).le (un i)
      · exact le_rfl
    · obtain ⟨h1, h2, h3⟩ := hl i j hj hx
      change (if x ∈ (L'.hard i).support then _ else _) ≤ (if y ∈ (L.hard (φ i)).support then _ else _)
      rw [if_pos hx, if_pos h1, u1 hj]
      change Real.exp (_ * coverNumber p.B (L'.hard i).support) * _ ≤
        Real.exp (_ * coverNumber p.B (L.hard (φ i)).support) * _
      rw [M.cover_k hr h hj, ← h2]
      exact mul_le_mul_of_nonneg_left (leastK_le (h3 _ (hu (φ i)))) (Real.exp_pos _).le
    · change (if x ∈ (L'.hard i).support then _ else _) = (0 : ℝ)
      split
      next hx =>
        have : M.k i = none := by
          rw [Option.eq_none_iff_forall_ne_some]; exact fun j hj => hi ⟨⟨j, hj⟩, hx⟩
        rw [u0 this]; exact mul_zero _
      next => rfl

/-- **The large-field part of the transplant determines the small large-field labels**, with the same bound. -/
theorem bound_k_back {b : ℝ} (H : (M.high v).KBound p b)
    (H0 : ∃ b, (low L v).KBound p b) : (small p s L v).KBound p b := by
  obtain ⟨u, hu, hs⟩ := H
  obtain ⟨_, u₀, hu₀, _⟩ := H0
  have hw (j) : Bd (v.2 j) (leastK (v.2 j)) := leastK_spec (hu₀ j)
  let S : ℕ → Prop := fun j => coverNumber p.B (L.hard j).support < s
  let q : ℕ → ℝ := fun j => if S j then leastK (v.2 j) else 0
  have q1 {j} (hj : S j) : q j = leastK (v.2 j) := if_pos hj
  have q0 {j} (hj : ¬ S j) : q j = 0 := if_neg hj
  have qn (j) : 0 ≤ q j := by
    by_cases hj : S j
    · rw [q1 hj]; exact (hw j).1
    · rw [q0 hj]
  refine ⟨q, fun j => ?_, fun y => ?_⟩
  · by_cases hj : S j
    · rw [pick_K_pos hj]; rw [q1 hj]; exact hw j
    · rw [pick_K_neg hj]; rw [q0 hj]; exact ⟨le_rfl, fun _ => norm_zero.le⟩
  · obtain ⟨x, φ, hφ, hl⟩ := C.k_up y
    refine budget_inj (hs x) (fun j => S j ∧ y ∈ (L.hard j).support) φ
      (fun j hj j' hj' => hφ j j' hj.1 hj.2 hj'.1 hj'.2) (fun j => ?_) (fun j hj => ?_) fun j hj => ?_
    · split
      · exact mul_nonneg (Real.exp_pos _).le (qn j)
      · exact le_rfl
    · obtain ⟨j', h1, h2, h3, h4⟩ := hl j hj.1 hj.2
      change (if y ∈ (L.hard j).support then _ else _) ≤ (if x ∈ (L'.hard (φ j)).support then _ else _)
      rw [if_pos hj.2, if_pos h2, q1 hj.1]
      change Real.exp (_ * coverNumber p.B (L.hard j).support) * _ ≤
        Real.exp (_ * coverNumber p.B (L'.hard (φ j)).support) * _
      rw [M.cover_k hr h h1, h3]
      exact mul_le_mul_of_nonneg_left (leastK_le (h4 _ ((M.bd_k h h1 _).1 (hu (φ j))))) (Real.exp_pos _).le
    · change (if y ∈ (L.hard j).support then _ else _) = (0 : ℝ)
      split
      next hy => rw [q0 fun h' => hj ⟨h', hy⟩]; exact mul_zero _
      next => rfl

end Match

/-! ## Cuts -/

/-- The values of the labels of size below `r`. -/
def cutV (p : BudgetPoint) (r : ℕ) (L : Listing G n) (v : MatrixP G n) : MatrixP G n :=
  pickM (fun j => coverNumber p.B (L.reg j).support < r) (fun j => coverNumber p.B (L.hard j).support < r) v

section CutV
variable {r : ℕ} {L : Listing G n} {v : MatrixP G n} {j j' : ℕ}

theorem cutV_e (h : coverNumber p.B (L.reg j).support < r) : (cutV p r L v).1 j = v.1 j := if_pos h
theorem cutV_e0 (h : ¬ coverNumber p.B (L.reg j).support < r) : (cutV p r L v).1 j = fun _ => 0 := if_neg h
theorem cutV_k (h : coverNumber p.B (L.hard j).support < r) : (cutV p r L v).2 j = v.2 j := if_pos h
theorem cutV_k0 (h : ¬ coverNumber p.B (L.hard j).support < r) : (cutV p r L v).2 j = fun _ => 0 := if_neg h

theorem LikeE.cut (h : LikeE p L v j j') : LikeE p L (cutV p r L v) j j' := by
  refine ⟨h.1, fun c hc => ?_⟩
  by_cases hj : coverNumber p.B (L.reg j).support < r
  · rw [cutV_e hj]; rw [cutV_e (h.1 ▸ hj)] at hc; exact h.2 c hc
  · rw [cutV_e0 hj]; exact sup_le (sup_const 0) (abs_zero.le.trans hc.1)

theorem LikeK.cut (h : LikeK p L v j j') : LikeK p L (cutV p r L v) j j' := by
  refine ⟨h.1, fun c hc => ?_⟩
  by_cases hj : coverNumber p.B (L.hard j).support < r
  · rw [cutV_k hj]; rw [cutV_k (h.1 ▸ hj)] at hc; exact h.2 c hc
  · rw [cutV_k0 hj]; exact ⟨hc.1, fun _ => norm_zero.le.trans hc.1⟩

end CutV

section CutMatch
variable {s r : ℕ} {L : Listing G n} {L' : Listing G N} {M : Match p s L L'} {v : MatrixP G n}

/-- The counting conditions hold for a cut state too. -/
theorem Counts.cut (C : Counts M v) : Counts M (cutV p r L v) where
  e_down x := by
    obtain ⟨y, φ, h1, h2⟩ := C.e_down x
    exact ⟨y, φ, h1, fun i j a b => ⟨(h2 i j a b).1, (h2 i j a b).2.cut⟩⟩
  e_up y := by
    obtain ⟨x, φ, h1, h2⟩ := C.e_up y
    refine ⟨x, φ, h1, fun j a b => ?_⟩
    obtain ⟨j', h3, h4, h5⟩ := h2 j a b
    exact ⟨j', h3, h4, h5.cut⟩
  k_down x := by
    obtain ⟨y, φ, h1, h2⟩ := C.k_down x
    exact ⟨y, φ, h1, fun i j a b => ⟨(h2 i j a b).1, (h2 i j a b).2.cut⟩⟩
  k_up y := by
    obtain ⟨x, φ, h1, h2⟩ := C.k_up y
    refine ⟨x, φ, h1, fun j a b => ?_⟩
    obtain ⟨j', h3, h4, h5⟩ := h2 j a b
    exact ⟨j', h3, h4, h5.cut⟩

/-- **The transplant commutes with cuts.** -/
theorem Match.values_cut (M : Match p s L L') (hr : Room p s n) (h : n.val ≤ N.val) (r : ℕ)
    (v : MatrixP G n) : M.values (cutV p r L v) = cutV p r L' (M.values v) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · cases hi : M.e i with
    | none =>
      rw [M.values_e0 hi]
      by_cases hj : coverNumber p.B (L'.reg i).support < r
      · rw [cutV_e hj, M.values_e0 hi]
      · rw [cutV_e0 hj]
    | some j =>
      have e := M.cover_e hr h hi
      rw [M.values_e hi]
      by_cases hj : coverNumber p.B (L.reg j).support < r
      · rw [cutV_e hj, cutV_e (e ▸ hj), M.values_e hi]
      · rw [cutV_e0 hj, cutV_e0 (e ▸ hj)]
  · cases hi : M.k i with
    | none =>
      rw [M.values_k0 hi]
      by_cases hj : coverNumber p.B (L'.hard i).support < r
      · rw [cutV_k hj, M.values_k0 hi]
      · rw [cutV_k0 hj]
    | some j =>
      have e := M.cover_k hr h hi
      rw [M.values_k hi]
      by_cases hj : coverNumber p.B (L.hard j).support < r
      · rw [cutV_k hj, cutV_k (e ▸ hj), M.values_k hi]
      · rw [cutV_k0 hj, cutV_k0 (e ▸ hj)]

/-- The transplant only sees small labels. -/
theorem Match.values_small (M : Match p s L L') (hsr : s ≤ r) (v : MatrixP G n) :
    M.values (cutV p r L v) = M.values v := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · cases hi : M.e i with
    | none => rw [M.values_e0 hi, M.values_e0 hi]
    | some j => rw [M.values_e hi, M.values_e hi, cutV_e ((M.e_small hi).trans_le hsr)]
  · cases hi : M.k i with
    | none => rw [M.values_k0 hi, M.values_k0 hi]
    | some j => rw [M.values_k hi, M.values_k hi, cutV_k ((M.k_small hi).trans_le hsr)]

theorem Match.values_sub (M : Match p s L L') (v w : MatrixP G n) :
    M.values (v - w) = M.values v - M.values w := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [Prod.fst_sub, Pi.sub_apply]
    cases hi : M.e i with
    | none => rw [M.values_e0 hi, M.values_e0 hi, M.values_e0 hi]; funext U; exact (sub_zero 0).symm
    | some j => rw [M.values_e hi, M.values_e hi, M.values_e hi]; rfl
  · rw [Prod.snd_sub, Pi.sub_apply]
    cases hi : M.k i with
    | none => rw [M.values_k0 hi, M.values_k0 hi, M.values_k0 hi]; funext U; exact (sub_zero 0).symm
    | some j => rw [M.values_k hi, M.values_k hi, M.values_k hi]; rfl

end CutMatch

/-! ## States -/

section States
variable {b k : ℝ} (b0 : 0 < b) (k0 : 0 < k)

/-- The published price at one level; it is the same for all periods (`stageP`, `YM/FullVolume/Table/Vola.lean`). -/
abbrev priceAt (G : Gauge) (n : Side) (p : BudgetPoint) (b0 : 0 < b) (k0 : 0 < k) : Price G n := ⟨p, b, k, b0, k0⟩

variable {b0 k0} {s : ℕ} (M : Match p s (layout G n p) (layout G N p)) (hr : Room p s n) (h : n.val ≤ N.val)

/-- The values of a state. -/
abbrev val (f : Show (priceAt G n p b0 k0)) : MatrixP G n := (Show.peek f).val

/-- **The transplant of a state.** -/
def liftS (f : Show (priceAt G n p b0 k0)) (C : Counts M (val f)) : Show (priceAt G N p b0 k0) :=
  Show.peek.symm ⟨M.values (val f), by
    obtain ⟨u, v, H⟩ := (Show.peek f).property
    exact ⟨u, v, M.regular hr h H.1, M.forced hr h (ticket0 G N p).2.1 H.2.1, M.bound_e hr h C H.2.2.1,
      M.bound_k hr h C H.2.2.2⟩⟩

theorem val_lift (f : Show (priceAt G n p b0 k0)) (C : Counts M (val f)) :
    val (liftS M hr h f C) = M.values (val f) := rfl

/-- **The norm of the transplant is the norm of the part with small labels.** -/
theorem norm_lift (f : Show (priceAt G n p b0 k0)) (C : Counts M (val f)) :
    ‖liftS M hr h f C‖ = ‖cutS s f‖ := by
  have H := (Show.budget f ‖f‖).1 le_rfl
  apply le_antisymm
  · have H1 := (Show.budget (cutS s f) ‖cutS s f‖).1 le_rfl
    have h2 := M.bound_e hr h (C.cut (r := s)) H1.2.2.1
    have h3 := M.bound_k hr h (C.cut (r := s)) H1.2.2.2
    have e : M.values (cutV p s (layout G n p) (val f)) = M.values (val f) := M.values_small le_rfl _
    unfold Match.high at h2 h3
    rw [e] at h2 h3
    exact (Show.budget _ _).2 ⟨M.regular hr h H.1, M.forced hr h (ticket0 G N p).2.1 H.2.1, h2, h3⟩
  · have H1 := (Show.budget (liftS M hr h f C) ‖liftS M hr h f C‖).1 le_rfl
    exact (Show.budget _ _).2 ⟨pick_regular H.1, pick_forced H.2.1, M.bound_e_back hr h C H1.2.2.1 ⟨_, H.2.2.1⟩,
      M.bound_k_back hr h C H1.2.2.2 ⟨_, H.2.2.2⟩⟩

/-- **The transplant keeps the distance of the parts with small labels** (`lift_iso` in `Pieces`). -/
theorem dist_lift (f g : Show (priceAt G n p b0 k0)) (C : Counts M (val f)) (C' : Counts M (val g))
    (Cd : Counts M (val (f - g))) : dist (liftS M hr h f C) (liftS M hr h g C') = dist (cutS s f) (cutS s g) := by
  have e1 : liftS M hr h f C - liftS M hr h g C' = liftS M hr h (f - g) Cd := by
    apply Show.peek.injective
    apply Subtype.ext
    exact (M.values_sub (val f) (val g)).symm
  have e2 : cutS s f - cutS s g = cutS s (f - g) := by
    apply Show.peek.injective
    apply Subtype.ext
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change (cutV p s (layout G n p) (val f)).1 i - (cutV p s (layout G n p) (val g)).1 i =
        (cutV p s (layout G n p) (val f - val g)).1 i
      by_cases hi : coverNumber p.B ((layout G n p).reg i).support < s
      · rw [cutV_e hi, cutV_e hi, cutV_e hi]; rfl
      · rw [cutV_e0 hi, cutV_e0 hi, cutV_e0 hi]; funext U; exact sub_zero 0
    · change (cutV p s (layout G n p) (val f)).2 i - (cutV p s (layout G n p) (val g)).2 i =
        (cutV p s (layout G n p) (val f - val g)).2 i
      by_cases hi : coverNumber p.B ((layout G n p).hard i).support < s
      · rw [cutV_k hi, cutV_k hi, cutV_k hi]; rfl
      · rw [cutV_k0 hi, cutV_k0 hi, cutV_k0 hi]; funext U; exact sub_zero 0
  rw [dist_eq_norm, dist_eq_norm, e1, e2, norm_lift]

/-- The transplant is as small as the state (`lift_live` in `Pieces`). -/
theorem norm_lift_le (f : Show (priceAt G n p b0 k0)) (C : Counts M (val f)) : ‖liftS M hr h f C‖ ≤ ‖f‖ :=
  (norm_lift M hr h f C).trans_le (norm_cut_le s f)

/-- A cut of the transplant is the transplant of the cut (`lift_cut` in `Pieces`). -/
theorem cut_lift (r : ℕ) (f : Show (priceAt G n p b0 k0)) (C : Counts M (val f))
    (C' : Counts M (val (cutS r f))) : cutS r (liftS M hr h f C) = liftS M hr h (cutS r f) C' := by
  apply Show.peek.injective
  apply Subtype.ext
  exact (M.values_cut hr h r (val f)).symm

/-- The transplant has small labels only (`lift_small` in `Pieces`). -/
theorem cut_lift_big {r : ℕ} (hsr : s ≤ r) (f : Show (priceAt G n p b0 k0)) (C : Counts M (val f)) :
    cutS r (liftS M hr h f C) = liftS M hr h f C := by
  apply Show.peek.injective
  apply Subtype.ext
  exact (M.values_cut hr h r (val f)).symm.trans (M.values_small hsr _)

end States

end YangMills.Locality.Step

#print axioms YangMills.Locality.Step.dist_lift
#print axioms YangMills.Locality.Step.cut_lift_big
