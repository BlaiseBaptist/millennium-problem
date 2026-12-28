import YangMills.TrackSD.Tri

/-!
# Track SD (6): means of links are small, by symmetry

The energy is even under the change of sign of all links. So with the links in `S` frozen, the mean of
another link `c` is odd in the frozen values, and it is at most `|S| · 0.0465` for `β ≤ 0.45`
(`Tri.Ok.mean_small`). `pair_small` is the same for `⟨x_k, R x_l⟩`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSD

open TrackD Dob

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] {T : Tri I P}

theorem Tri.Ok.adjo_b (h : T.Ok) (v : I → ℝ) {i : I} (hi : ∃ p, T.b p = i) :
    T.adjo v i = ∑ p ∈ Finset.univ.filter (fun p => T.b p = i), v (T.c p) := by
  obtain ⟨p0, rfl⟩ := hi
  unfold Tri.adjo
  rw [Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_eq_zero (fun p _ => if_neg (h.bc p0 p).symm), add_zero]

theorem Tri.adjo_nb (T : Tri I P) (v : I → ℝ) {i : I} (hi : ∀ p, T.b p ≠ i) :
    T.adjo v i = ∑ p ∈ Finset.univ.filter (fun p => T.c p = i), v (T.b p) := by
  unfold Tri.adjo
  rw [Finset.sum_add_distrib, Finset.sum_eq_zero (fun p _ => if_neg (hi p)), zero_add,
    ← Finset.sum_filter]

theorem Tri.Ok.pot_ng (h : T.Ok) (β : ℝ) (q : P → ℍ[ℝ]) (x : I → S2) :
    T.pot β q (ng x) = T.pot β q x := by
  unfold Tri.pot ng
  simp only [qt_mI, (h.bil _).neg_l, inner_neg_neg]

theorem pw_ng (S : Finset I) (z x : I → S2) : pw S (ng z) (ng x) = ng (pw S z x) := by
  funext i
  by_cases h : i ∈ S
  · simp [pw_mem h, ng]
  · simp [pw_notMem h, ng]

theorem lip_inner (e : ℍ[ℝ]) (k : I) :
    LipBound dq (fun x : I → S2 => ⟪e, qt (x k)⟫_ℝ) fun i => if i = k then ‖e‖ else 0 := by
  intro x i s
  beta_reduce
  split_ifs with hi
  · subst hi
    rw [update_self, ← inner_sub_right]; exact abs_real_inner_le_norm _ _
  · rw [update_of_ne (Ne.symm hi)]; simp

/-- Bound for the mean of a link with one frozen link. -/
def vb : ℝ := 0.0465

/-- **The mean of a link is small**, with the links in `S` frozen. -/
theorem Tri.Ok.mean_small (h : T.Ok) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 9 / 20) {q : P → ℍ[ℝ]}
    (hq : ∀ p, ‖q p‖ ≤ 1) {S : Finset I} (hS : ∀ p, T.b p ∉ S) (z : I → S2) {k : I} (hk : k ∉ S)
    (hkb : ∀ p, T.b p ≠ k) (e : ℍ[ℝ]) :
    |Ex (T.potS β q S z) fun x => ⟪e, qt (x k)⟫_ℝ| ≤ S.card * vb * ‖e‖ := by
  have cq := continuous_qt
  have cF : Continuous fun x : I → S2 => ⟪e, qt (x k)⟫_ℝ := by fun_prop
  set V1 := T.potS β q S z with hV1
  set V2 := T.potS β q S (ng z) with hV2
  have s1 := h.sys hβ hq S z
  have s2 := h.sys hβ hq S (ng z)
  have hneg : Ex V2 (fun x => ⟪e, qt (x k)⟫_ℝ) = -Ex V1 fun x => ⟪e, qt (x k)⟫_ℝ := by
    rw [← Ex_neg s2.cV cF]
    have e1 : (fun x => T.potS β q S (ng z) (ng x)) = V1 := by
      funext x; unfold Tri.potS; rw [pw_ng, h.pot_ng]; rfl
    have e2 : (fun x : I → S2 => ⟪e, qt (ng x k)⟫_ℝ) = fun x => -1 * ⟪e, qt (x k)⟫_ℝ := by
      funext x; unfold ng; rw [qt_mI, inner_neg_right]; ring
    rw [e1, e2, Ex_smul]; ring
  let sg : I → ℝ := fun i => ((Finset.univ.filter fun p => T.b p = i ∧ T.c p ∈ S).card : ℝ)
  let ε : I → ℝ := fun i => if i ∈ S then 0 else β / 2 * sg i
  let w : ℝ := 2 * (S.card * vb)
  have hw : 0 ≤ w := by unfold w vb; positivity
  have hsg : ∀ i, 0 ≤ sg i := fun i => Nat.cast_nonneg _
  have hε0 : ∀ i, 0 ≤ ε i := fun i => by
    simp only [ε]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by linarith) (hsg i)
  let v : I → ℝ := fun i => if i ∈ S then 0 else if ∃ p, T.b p = i then ε i + β / 4 * (6 * w) else w
  have hε : ∀ i x, 1 / 4 * ‖T.fld β q S z i x - T.fld β q S (ng z) i x‖ ≤ ε i := by
    intro i x
    simp only [ε]
    unfold Tri.fld
    split_ifs with hi
    · simp
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hβ, add_sub_add_comm, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      have z2 : ∑ p, ((if T.c p = i then T.N' p (qt (pw S z x (T.b p))) (q p) else 0)
          - if T.c p = i then T.N' p (qt (pw S (ng z) x (T.b p))) (q p) else 0) = 0 :=
        Finset.sum_eq_zero fun p _ => by rw [pw_notMem (hS p), pw_notMem (hS p), sub_self]
      rw [z2, add_zero]
      have key : ‖∑ p, ((if T.b p = i then T.N p (qt (pw S z x (T.c p))) (q p) else 0)
          - if T.b p = i then T.N p (qt (pw S (ng z) x (T.c p))) (q p) else 0)‖ ≤ 2 * sg i := by
        simp only [sg]
        rw [← Finset.sum_boole, Finset.mul_sum]
        refine norm_sum_le_of_le _ fun p _ => ?_
        by_cases hb : T.b p = i
        · by_cases hc : T.c p ∈ S
          · simp only [hb, hc, if_true, and_self, mul_one]
            rw [pw_mem hc, pw_mem hc, (h.bil p).sub_l, (h.bil p).norm]
            refine (mul_le_of_le_one_right (norm_nonneg _) (hq p)).trans ?_
            exact dq_le_two _ _
          · simp [hb, hc, pw_notMem hc]
        · simp [hb]
      nlinarith
  have hv : ∀ i, ε i + ∑ j, T.cf β S i j * v j ≤ v i := by
    intro i
    by_cases hi : i ∈ S
    · simp [ε, v, hi, Tri.cf]
    rw [T.sum_cf_S β S v i hi]
    by_cases hb : ∃ p, T.b p = i
    · have e1 : v i = ε i + β / 4 * (6 * w) := by simp only [v, if_neg hi, if_pos hb]
      rw [e1, h.adjo_b _ hb]
      have : ∑ p ∈ Finset.univ.filter (fun p => T.b p = i),
          (if T.c p ∈ S then 0 else v (T.c p)) ≤ 6 * w := by
        refine (Finset.sum_le_card_nsmul _ _ w fun p _ => ?_).trans ?_
        · split_ifs with hc
          · exact hw
          · simp only [v, if_neg hc, if_neg (not_exists.2 fun p' => h.bc p' p)]; exact le_rfl
        · obtain ⟨p, rfl⟩ := hb
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.degb (T.b p)) hw
      nlinarith
    · have hb' : ∀ p, T.b p ≠ i := not_exists.1 hb
      have e1 : v i = w := by simp only [v, if_neg hi, if_neg hb]
      have e2 : ε i = 0 := by
        simp only [ε, if_neg hi, sg]
        rw [Finset.filter_false_of_mem fun p _ h' => hb' p h'.1]; simp
      rw [e1, e2, zero_add, T.adjo_nb _ hb']
      have e3 : ∀ p, (if T.b p ∈ S then 0 else v (T.b p)) = β / 2 * sg (T.b p) + β / 4 * (6 * w) := by
        intro p
        simp only [v, ε, if_neg (hS p), if_pos (⟨p, rfl⟩ : ∃ p', T.b p' = T.b p)]
      simp only [e3]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have b1 : ∑ p ∈ Finset.univ.filter (fun p => T.c p = i), sg (T.b p) ≤ 2 * S.card := by
        have e4 : ∀ p, sg (T.b p)
            = ((∑ o ∈ S, (Finset.univ.filter fun p' => T.b p' = T.b p ∧ T.c p' = o).card : ℕ) : ℝ) := by
          intro p
          simp only [sg]; congr 1
          rw [Finset.card_eq_sum_card_fiberwise (f := T.c) (t := S)
            (fun p' hp' => (Finset.mem_filter.1 hp').2.2)]
          refine Finset.sum_congr rfl fun o ho => congrArg _ ?_
          ext p'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨a, -⟩, c⟩; exact ⟨a, c⟩
          · rintro ⟨a, c⟩; exact ⟨⟨a, c ▸ ho⟩, c⟩
        simp only [e4]
        rw [← Nat.cast_sum, Finset.sum_comm]
        have : ∑ o ∈ S, ∑ p ∈ Finset.univ.filter (fun p => T.c p = i),
            (Finset.univ.filter fun p' => T.b p' = T.b p ∧ T.c p' = o).card ≤ ∑ o ∈ S, 2 :=
          Finset.sum_le_sum fun o ho => h.mult i o fun e => hi (e ▸ ho)
        rw [Finset.sum_const, smul_eq_mul, mul_comm] at this
        exact_mod_cast this
      have b2 : ((Finset.univ.filter fun p => T.c p = i).card : ℝ) ≤ 6 := by exact_mod_cast h.degc i
      have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      have c1 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ β / 2)
      have c2 := mul_le_mul_of_nonneg_right b2 (mul_nonneg (by linarith) (by linarith) : 0 ≤ β / 4 * (6 * w))
      have hβ2 : β * β ≤ 81 / 400 := by nlinarith
      calc _ ≤ β / 4 * (β / 2 * (2 * S.card) + 6 * (β / 4 * (6 * w))) :=
            mul_le_mul_of_nonneg_left (add_le_add c1 c2) (by linarith)
        _ = β * β * (S.card / 4 + 36 / 16 * w) := by ring
        _ ≤ 81 / 400 * (S.card / 4 + 36 / 16 * w) :=
            mul_le_mul_of_nonneg_right hβ2 (by linarith)
        _ ≤ w := by unfold w vb; nlinarith
  have key := s1.primal s2 hε (θ := β / 4 * 6) (by linarith) (h.sum_cf_le hβ S) cF
    (δ := fun i => if i = k then ‖e‖ else 0) (fun i => by split_ifs <;> simp) (lip_inner e k) hv
  rw [hneg] at key
  have e5 : ∑ i, (if i = k then ‖e‖ else 0) * v i = ‖e‖ * w := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [v, if_neg hk, if_neg (not_exists.2 hkb)]
  rw [e5, sub_neg_eq_add, ← two_mul, abs_mul, abs_two] at key
  unfold w at key; linarith

theorem pw_single (S : Finset I) {l : I} (hl : l ∉ S) (z z' x : I → S2) :
    pw S z (pw {l} z' x) = pw (insert l S) (update z l (z' l)) x := by
  funext i
  by_cases hi : i ∈ S
  · have : i ≠ l := fun e => hl (e ▸ hi)
    rw [pw_mem hi, pw_mem (Finset.mem_insert_of_mem hi), update_of_ne this]
  · rw [pw_notMem hi]
    by_cases hil : i = l
    · subst hil; rw [pw_mem (by simp), pw_mem (by simp), update_self]
    · rw [pw_notMem (by simp [hil]), pw_notMem (by simp [hil, hi])]

/-- **Two different links are almost orthogonal in the mean**, with one link `o` frozen. -/
theorem Tri.Ok.pair_small (h : T.Ok) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 9 / 20) {q : P → ℍ[ℝ]}
    (hq : ∀ p, ‖q p‖ ≤ 1) {p k l : P} (hkl : T.c k ≠ T.c l) (hk : T.c k ≠ T.c p)
    (hl : T.c l ≠ T.c p) (z : I → S2) :
    |Ex (T.potS β q {T.c p} z) fun x =>
      ⟪T.N l (qt (x (T.c l))) (q l), T.N k (qt (x (T.c k))) (q k)⟫_ℝ| ≤ 2 * vb := by
  have cq := continuous_qt
  have cN : ∀ p', Continuous fun x : I → S2 => T.N p' (qt (x (T.c p'))) (q p') := fun p' =>
    (h.bil p').cont.comp ((cq.comp (continuous_apply (T.c p'))).prodMk continuous_const)
  have s := h.sys hβ hq {T.c p} z
  have cF : Continuous fun x : I → S2 =>
      ⟪T.N l (qt (x (T.c l))) (q l), T.N k (qt (x (T.c k))) (q k)⟫_ℝ := (cN l).inner (cN k)
  have hl' : T.c l ∉ ({T.c p} : Finset I) := by simpa using hl
  rw [Ex_tower s.cV cF {T.c l}]
  refine Ex_abs_le s.cV (continuous_Cx s.cV cF _) fun z' => ?_
  unfold Cx
  have e1 : (fun x => T.potS β q {T.c p} z (pw {T.c l} z' x))
      = T.potS β q (insert (T.c l) {T.c p}) (update z (T.c l) (z' (T.c l))) := by
    funext x; unfold Tri.potS; rw [pw_single _ hl']
  have e2 : (fun x => ⟪T.N l (qt (pw {T.c l} z' x (T.c l))) (q l),
      T.N k (qt (pw {T.c l} z' x (T.c k))) (q k)⟫_ℝ)
      = fun x => ⟪T.N' k (T.N l (qt (z' (T.c l))) (q l)) (q k), qt (x (T.c k))⟫_ℝ := by
    funext x
    rw [pw_mem (by simp), pw_notMem (by simpa using hkl), h.adj]
  rw [e1, e2]
  refine (h.mean_small hβ hβ1 hq (fun p' => ?_) _ (k := T.c k) (by simp [hkl, hk])
    (fun p' => h.bc p' k) _).trans ?_
  · simp [h.bc]
  · rw [Finset.card_pair hl, (h.bil' k).norm, (h.bil l).norm, norm_qt, one_mul]
    have := mul_le_one₀ (hq l) (norm_nonneg _) (hq k)
    have hv : (0 : ℝ) ≤ 2 * vb := by unfold vb; norm_num
    push_cast
    exact mul_le_of_le_one_right hv this

end YangMills.TrackSD
