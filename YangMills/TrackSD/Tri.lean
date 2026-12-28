import YangMills.TrackSD.Dual

/-!
# Track SD (5): links of two colours coupled through plaquettes

With the links of two of the four colours held fixed, every plaquette `p` couples one link `b p` and
one link `c p` by the energy `β ⟨x_b, N p x_c (q p)⟩`, where `q p` is the third moving link of `p`.
`Tri` records this structure, and `Tri.Ok` the facts of the lattice that are used: at most 6
plaquettes at a link, at most one plaquette through a pair, at most two common neighbours `b` for
two different links `c`.

`Tri.sys`: with any set `S` of links frozen, this is a `Sys` of `Dual.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSD

open TrackD Dob

/-- A product of quaternions, linear in both arguments, with `‖f x q‖ = ‖x‖ ‖q‖`. -/
structure BiN (f : ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]) : Prop where
  sub_l : ∀ x y q, f x q - f y q = f (x - y) q
  sub_r : ∀ x q r, f x q - f x r = f x (q - r)
  norm : ∀ x q, ‖f x q‖ = ‖x‖ * ‖q‖
  cont : Continuous fun p : ℍ[ℝ] × ℍ[ℝ] => f p.1 p.2

theorem BiN.neg_l {f : ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]} (h : BiN f) (x q : ℍ[ℝ]) : f (-x) q = -f x q := by
  have h0 : f 0 q = 0 := norm_eq_zero.1 (by rw [h.norm, norm_zero, zero_mul])
  have := h.sub_l 0 x q
  rw [h0, zero_sub, zero_sub] at this; exact this.symm

/-- Polarization. -/
theorem BiN.inner {f : ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]} (h : BiN f) (x q r : ℍ[ℝ]) :
    ⟪f x q, f x r⟫_ℝ = ‖x‖ ^ 2 * ⟪q, r⟫_ℝ := by
  have h1 := norm_sub_sq_real (f x q) (f x r)
  have h2 := norm_sub_sq_real q r
  rw [h.sub_r, h.norm, h.norm, h.norm] at h1
  nlinarith

/-- Two colours of links coupled through plaquettes. -/
structure Tri (I P : Type*) where
  b : P → I
  c : P → I
  N : P → ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]
  N' : P → ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

/-- The facts used about the coupling. -/
structure Tri.Ok (T : Tri I P) : Prop where
  bc : ∀ p p', T.b p ≠ T.c p'
  bil : ∀ p, BiN (T.N p)
  bil' : ∀ p, BiN (T.N' p)
  adj : ∀ p y x q, ⟪y, T.N p x q⟫_ℝ = ⟪T.N' p y q, x⟫_ℝ
  degb : ∀ i, (Finset.univ.filter fun p => T.b p = i).card ≤ 6
  degc : ∀ i, (Finset.univ.filter fun p => T.c p = i).card ≤ 6
  uniq : ∀ p p', T.b p = T.b p' → T.c p = T.c p' → p = p'
  mult : ∀ i o, i ≠ o → ∑ p ∈ Finset.univ.filter (fun p => T.c p = i),
    (Finset.univ.filter fun p' => T.b p' = T.b p ∧ T.c p' = o).card ≤ 2

variable (T : Tri I P)

/-- The energy. -/
def Tri.pot (β : ℝ) (q : P → ℍ[ℝ]) (x : I → S2) : ℝ :=
  β * ∑ p, ⟪qt (x (T.b p)), T.N p (qt (x (T.c p))) (q p)⟫_ℝ

/-- The field at `i`, with the links in `S` frozen at `z`. -/
def Tri.fld (β : ℝ) (q : P → ℍ[ℝ]) (S : Finset I) (z : I → S2) (i : I) (x : I → S2) : ℍ[ℝ] :=
  if i ∈ S then 0 else
    β • ((∑ p, if T.b p = i then T.N p (qt (pw S z x (T.c p))) (q p) else 0)
      + ∑ p, if T.c p = i then T.N' p (qt (pw S z x (T.b p))) (q p) else 0)

/-- Influence coefficients. -/
def Tri.cf (β : ℝ) (S : Finset I) (i j : I) : ℝ :=
  if i ∈ S ∨ j ∈ S then 0 else
    β / 4 * ∑ p, ((if T.b p = i ∧ T.c p = j then 1 else 0) + if T.c p = i ∧ T.b p = j then 1 else 0)

/-- The adjacency operator. -/
def Tri.adjo (v : I → ℝ) (i : I) : ℝ :=
  ∑ p, ((if T.b p = i then v (T.c p) else 0) + if T.c p = i then v (T.b p) else 0)

theorem Tri.sum_cf (β : ℝ) (v : I → ℝ) (i : I) :
    ∑ j, T.cf β ∅ i j * v j = β / 4 * T.adjo v i := by
  unfold Tri.cf Tri.adjo
  simp only [Finset.notMem_empty, or_self, if_false, mul_assoc]
  rw [← Finset.mul_sum]; congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  congr 1
  · by_cases h : T.b p = i <;> simp [h]
  · by_cases h : T.c p = i <;> simp [h]

theorem Tri.cf_symm (β : ℝ) (S : Finset I) (i j : I) : T.cf β S i j = T.cf β S j i := by
  unfold Tri.cf
  simp only [or_comm (a := i ∈ S)]
  split_ifs
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [add_comm]; simp only [and_comm]

theorem Tri.cf_nn {β : ℝ} (hβ : 0 ≤ β) (S : Finset I) (i j : I) : 0 ≤ T.cf β S i j := by
  unfold Tri.cf; split_ifs
  · exact le_rfl
  · exact mul_nonneg (by linarith) (Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num)

theorem Tri.cf_le {β : ℝ} (hβ : 0 ≤ β) (S : Finset I) (i j : I) : T.cf β S i j ≤ T.cf β ∅ i j := by
  by_cases h : i ∈ S ∨ j ∈ S
  · have : T.cf β S i j = 0 := by unfold Tri.cf; rw [if_pos h]
    rw [this]; exact T.cf_nn hβ _ _ _
  · unfold Tri.cf; rw [if_neg h, if_neg (by simp)]

/-- With `S` frozen, sums may be restricted to vectors that vanish on `S`. -/
theorem Tri.sum_cf_S (β : ℝ) (S : Finset I) (v : I → ℝ) (i : I) (hi : i ∉ S) :
    ∑ j, T.cf β S i j * v j = β / 4 * T.adjo (fun j => if j ∈ S then 0 else v j) i := by
  rw [← T.sum_cf β]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S
  · simp [Tri.cf, hj]
  · simp [Tri.cf, hi, hj]

variable {T}

theorem Tri.Ok.sum_cf_le (h : T.Ok) {β : ℝ} (hβ : 0 ≤ β) (S : Finset I) (i : I) :
    ∑ j, T.cf β S i j ≤ β / 4 * 6 := by
  refine (Finset.sum_le_sum fun j _ => T.cf_le hβ S i j).trans ?_
  have := T.sum_cf β (fun _ => 1) i
  simp only [mul_one] at this
  rw [this]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  unfold Tri.adjo
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  by_cases hb : ∃ p, T.b p = i
  · obtain ⟨p, rfl⟩ := hb
    have : (Finset.univ.filter fun p' => T.c p' = T.b p) = ∅ := by
      ext p'; simp [(h.bc p p').symm]
    rw [this]; simpa using h.degb (T.b p)
  · push Not at hb
    have : (Finset.univ.filter fun p' => T.b p' = i) = ∅ := by ext p'; simp [hb p']
    rw [this]; simpa using h.degc i

theorem Tri.Ok.continuous_pot (h : T.Ok) (β : ℝ) (q : P → ℍ[ℝ]) : Continuous (T.pot β q) := by
  have cq := continuous_qt
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  have h1 : Continuous fun x : I → S2 => qt (x (T.b p)) := cq.comp (continuous_apply (T.b p))
  have h2 : Continuous fun x : I → S2 => T.N p (qt (x (T.c p))) (q p) :=
    (h.bil p).cont.comp ((cq.comp (continuous_apply (T.c p))).prodMk continuous_const)
  fun_prop

/-- With the links in `S` frozen at `z`. -/
def Tri.potS (T : Tri I P) (β : ℝ) (q : P → ℍ[ℝ]) (S : Finset I) (z x : I → S2) : ℝ :=
  T.pot β q (pw S z x)

theorem pw_update {S : Finset I} {i : I} (hi : i ∉ S) (z x : I → S2) (s : S2) :
    pw S z (update x i s) = update (pw S z x) i s := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [pw_notMem hi]
  · rw [update_of_ne hj]
    by_cases hS : j ∈ S
    · simp [pw_mem hS]
    · simp [pw_notMem hS, update_of_ne hj]

theorem pw_update_mem {S : Finset I} {i : I} (hi : i ∈ S) (z x : I → S2) (s : S2) :
    pw S z (update x i s) = pw S z x := by
  funext j
  by_cases hS : j ∈ S
  · simp [pw_mem hS]
  · have : j ≠ i := fun e => hS (e ▸ hi)
    simp [pw_notMem hS, update_of_ne this]

theorem Tri.Ok.sys (h : T.Ok) {β : ℝ} (hβ : 0 ≤ β) {q : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1)
    (S : Finset I) (z : I → S2) : Sys (T.potS β q S z) (T.fld β q S z) (T.cf β S) where
  cV := (h.continuous_pot β q).comp (continuous_pw' S z)
  cφ := by
    intro i
    have cq := continuous_qt
    have cp : ∀ j, Continuous fun x => qt (pw S z x j) := fun j =>
      cq.comp ((continuous_apply j).comp (continuous_pw' S z))
    unfold Tri.fld
    split_ifs
    · exact continuous_const
    · refine Continuous.const_smul (Continuous.add (continuous_finsetSum _ fun p _ => ?_)
        (continuous_finsetSum _ fun p _ => ?_)) β <;> split_ifs
      · exact (h.bil p).cont.comp ((cp _).prodMk continuous_const)
      · exact continuous_const
      · exact (h.bil' p).cont.comp ((cp _).prodMk continuous_const)
      · exact continuous_const
  indep := by
    intro i x s
    unfold Tri.fld
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, if_false]
      congr 2
      · refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rw [pw_update hi, update_of_ne (fun e => h.bc p p (hp.trans e.symm))]
        · rfl
      · refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · rw [pw_update hi, update_of_ne (fun e => h.bc p p (e.trans hp.symm))]
        · rfl
  split := by
    intro i
    by_cases hi : i ∈ S
    · refine ⟨T.potS β q S z, fun x s => ?_⟩
      unfold Tri.potS; rw [pw_update_mem hi]; simp [Tri.fld, hi]
    · refine ⟨fun x => β * ∑ p, if T.b p = i ∨ T.c p = i then 0 else
        ⟪qt (pw S z x (T.b p)), T.N p (qt (pw S z x (T.c p))) (q p)⟫_ℝ, fun x s => ?_⟩
      unfold Tri.potS Tri.pot Tri.fld
      rw [if_neg hi, pw_update hi, real_inner_smul_left, inner_add_left, sum_inner, sum_inner,
        ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hb : T.b p = i
      · have hc : T.c p ≠ i := fun e => h.bc p p (hb.trans e.symm)
        simp only [hb, hc, true_or, if_true, if_false, update_self, update_of_ne hc, inner_zero_left,
          zero_add, add_zero]
        exact real_inner_comm _ _
      · by_cases hc : T.c p = i
        · simp only [hb, hc, or_true, if_true, if_false, update_self, update_of_ne hb,
            inner_zero_left, zero_add]
          exact h.adj p _ _ _
        · simp [hb, hc]
  infl := by
    intro i x j t
    by_cases hi : i ∈ S
    · simp [Tri.fld, Tri.cf, hi]
    by_cases hj : j ∈ S
    · have : T.fld β q S z i (update x j t) = T.fld β q S z i x := by
        unfold Tri.fld; rw [pw_update_mem hj]
      rw [this]; simp [Tri.cf, hj]
    have hd := dq_nonneg t (x j)
    have hx : ∀ k, ‖qt (update (pw S z x) j t k) - qt (pw S z x k)‖ ≤ if k = j then dq t (x j) else 0 := by
      intro k
      split_ifs with hk
      · subst hk; rw [update_self, pw_notMem hj]; exact le_rfl
      · rw [update_of_ne hk]; simp
    unfold Tri.fld Tri.cf
    rw [if_neg hi, if_neg hi, if_neg (not_or.2 ⟨hi, hj⟩), pw_update hj, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hβ, add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    have key : ‖∑ p, (((if T.b p = i then T.N p (qt (update (pw S z x) j t (T.c p))) (q p) else 0)
          - if T.b p = i then T.N p (qt (pw S z x (T.c p))) (q p) else 0)
        + ((if T.c p = i then T.N' p (qt (update (pw S z x) j t (T.b p))) (q p) else 0)
          - if T.c p = i then T.N' p (qt (pw S z x (T.b p))) (q p) else 0))‖
        ≤ (∑ p, (((if T.b p = i ∧ T.c p = j then 1 else 0) + if T.c p = i ∧ T.b p = j then 1 else 0 : ℝ)))
          * dq t (x j) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases hb : T.b p = i
        · simp only [hb, if_true, true_and]
          rw [(h.bil p).sub_l, (h.bil p).norm]
          refine (mul_le_of_le_one_right (norm_nonneg _) (hq p)).trans ((hx _).trans ?_)
          split_ifs <;> simp
        · simp [hb]
      · by_cases hc : T.c p = i
        · simp only [hc, if_true, true_and]
          rw [(h.bil' p).sub_l, (h.bil' p).norm]
          refine (mul_le_of_le_one_right (norm_nonneg _) (hq p)).trans ((hx _).trans ?_)
          split_ifs <;> simp
        · simp [hc]
    calc _ = 1 / 4 * β * _ := by ring
      _ ≤ 1 / 4 * β * _ := mul_le_mul_of_nonneg_left key (by linarith)
      _ = _ := by ring
  nn := T.cf_nn hβ S

theorem Tri.Ok.norm_fld_le (h : T.Ok) {β : ℝ} (hβ : 0 ≤ β) {q : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1)
    (S : Finset I) (z : I → S2) (p0 : P) (x : I → S2) :
    ‖T.fld β q S z (T.b p0) x‖ ≤ β * 6 := by
  unfold Tri.fld
  split_ifs
  · simp; linarith
  · rw [norm_smul, Real.norm_of_nonneg hβ]
    apply mul_le_mul_of_nonneg_left _ hβ
    have e : ∑ p, (if T.c p = T.b p0 then T.N' p (qt (pw S z x (T.b p))) (q p) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ => if_neg (h.bc p0 p).symm
    rw [e, add_zero, ← Finset.sum_filter]
    refine (norm_sum_le_of_le _ (n := fun _ => 1) fun p _ => ?_).trans ?_
    · rw [(h.bil p).norm, norm_qt, one_mul]; exact hq p
    · simpa using h.degb (T.b p0)

end YangMills.TrackSD
