import YangMills.TrackSD.BlockLip

/-!
# Track SD (10): averaging over a block, against a measure

`Tri.EE d β F x` is the mean of `F` when all links `b`, `c` of `T` are resampled given the others, with
`q p = x (d p)`. For a probability measure `μ` that is invariant under one-link resampling with fields
`φ'`, and `φ'` equal to the field of `T` up to `4 ε`:
* `cond_err`: `∫ F dμ` and `∫ EE F dμ` differ by at most `Σ ε u`. No block kernel for `μ` is needed.
* `EE_lip`: Lipschitz constants of `EE F`.
* `Tri.Ok.one_step`: both together, with weights.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSD

open TrackD Dob

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] (T : Tri I P)

/-- The links that are resampled. -/
def Tri.act : Finset I := Finset.univ.image T.b ∪ Finset.univ.image T.c

theorem Tri.b_act (p : P) : T.b p ∈ T.act :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))

theorem Tri.c_act (p : P) : T.c p ∈ T.act :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))

/-- The third links. -/
def qf (d : P → I) (x : I → S2) : P → ℍ[ℝ] := fun p => qt (x (d p))

/-- Field of `T` in the configuration `x`. -/
def Tri.fi (d : P → I) (β : ℝ) (i : I) (x : I → S2) : ℍ[ℝ] :=
  T.fld β (qf d x) ∅ (fun _ => 1) i x

/-- Mean over the links of `T`. -/
def Tri.EE (d : P → I) (β : ℝ) (F : (I → S2) → ℝ) (x : I → S2) : ℝ :=
  Ex (T.pot β (qf d x)) fun y => F (pw T.actᶜ x y)

theorem pw_empty (z x : I → S2) : pw ∅ z x = x := by
  funext i; exact pw_notMem (by simp) z x

theorem pw_self (S : Finset I) (x : I → S2) : pw S x x = x := by
  funext i
  by_cases h : i ∈ S
  · exact pw_mem h _ _
  · exact pw_notMem h _ _

variable {T}

theorem Tri.Ok.sys0 (h : T.Ok) {β : ℝ} (hβ : 0 ≤ β) {q : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1) :
    Sys (T.pot β q) (T.fld β q ∅ fun _ => 1) (T.cf β ∅) := by
  have := h.sys hβ hq ∅ fun _ => 1
  have e : T.potS β q ∅ (fun _ => 1) = T.pot β q := by
    funext x; unfold Tri.potS; rw [pw_empty]
  rwa [e] at this

theorem qf_le (d : P → I) (x : I → S2) (p : P) : ‖qf d x p‖ ≤ 1 := (norm_qt _).le

section

variable (h : T.Ok) {d : P → I} (hd : ∀ p, d p ∉ T.act) {β : ℝ} (hβ : 0 ≤ β)
include h hd hβ

theorem qf_pw (x y : I → S2) : qf d (pw T.actᶜ x y) = qf d x := by
  funext p; unfold qf; rw [pw_mem (by simpa using hd p)]

theorem fi_pw (i : I) (x y : I → S2) :
    T.fi d β i (pw T.actᶜ x y) = T.fld β (qf d x) ∅ (fun _ => 1) i y := by
  unfold Tri.fi Tri.fld
  rw [qf_pw h hd hβ]
  simp only [pw_empty]
  have e1 : ∀ p, pw T.actᶜ x y (T.b p) = y (T.b p) := fun p => pw_notMem (by simpa using T.b_act p) _ _
  have e2 : ∀ p, pw T.actᶜ x y (T.c p) = y (T.c p) := fun p => pw_notMem (by simpa using T.c_act p) _ _
  simp only [e1, e2]

theorem continuous_pot2 : Continuous fun p : (I → S2) × (I → S2) => T.pot β (qf d p.1) p.2 := by
  have cq := continuous_qt
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  have h1 : Continuous fun x : (I → S2) × (I → S2) => qt (x.2 (T.b p)) := by fun_prop
  have h2 : Continuous fun x : (I → S2) × (I → S2) => T.N p (qt (x.2 (T.c p))) (qf d x.1 p) := by
    have h3 : Continuous fun x : (I → S2) × (I → S2) => (qt (x.2 (T.c p)), qf d x.1 p) := by
      unfold qf; fun_prop
    exact (h.bil p).cont.comp h3
  fun_prop

theorem continuous_EE {F : (I → S2) → ℝ} (cF : Continuous F) : Continuous (T.EE d β F) := by
  have h1 := (continuous_pot2 h hd hβ).rexp
  have h2 : Continuous fun p : (I → S2) × (I → S2) => F (pw T.actᶜ p.1 p.2) :=
    cF.comp (continuous_pw _)
  exact (continuous_int (h2.mul h1)).div (continuous_int h1) fun x =>
    (pf_pos (h.continuous_pot β (qf d x))).ne'

theorem continuous_fi (i : I) : Continuous (T.fi d β i) := by
  have cq := continuous_qt
  unfold Tri.fi Tri.fld
  simp only [pw_empty, Finset.notMem_empty, if_false]
  refine Continuous.const_smul (Continuous.add (continuous_finsetSum _ fun p _ => ?_)
    (continuous_finsetSum _ fun p _ => ?_)) β <;> split_ifs
  · have h3 : Continuous fun x : I → S2 => (qt (x (T.c p)), qf d x p) := by unfold qf; fun_prop
    exact (h.bil p).cont.comp h3
  · exact continuous_const
  · have h3 : Continuous fun x : I → S2 => (qt (x (T.b p)), qf d x p) := by unfold qf; fun_prop
    exact (h.bil' p).cont.comp h3
  · exact continuous_const

theorem Rs_pw {i : I} (hi : i ∈ T.act) (F : (I → S2) → ℝ) (x y : I → S2) :
    Rs (T.fi d β i) i F (pw T.actᶜ x y)
      = Rs (T.fld β (qf d x) ∅ (fun _ => 1) i) i (fun y => F (pw T.actᶜ x y)) y := by
  unfold Rs
  rw [fi_pw h hd hβ]
  congr 1; funext s
  beta_reduce
  rw [pw_update (by simpa using hi)]

theorem EE_Rs {i : I} (hi : i ∈ T.act) {F : (I → S2) → ℝ} (cF : Continuous F) :
    T.EE d β (Rs (T.fi d β i) i F) = T.EE d β F := by
  funext x
  have s := h.sys0 hβ (qf_le d x)
  unfold Tri.EE
  have c1 : Continuous fun y => F (pw T.actᶜ x y) := cF.comp (continuous_pw' _ x)
  rw [s.site c1 i]
  congr 1; funext y
  exact Rs_pw h hd hβ hi F x y

/-- **Averaging over the block changes the mean by at most `Σ ε u`.** -/
theorem cond_err (μ : Measure (I → S2)) [IsProbabilityMeasure μ] {φ' : I → (I → S2) → ℍ[ℝ]}
    (cφ' : ∀ i, Continuous (φ' i))
    (hμ : ∀ i ∈ T.act, ∀ F : (I → S2) → ℝ, Continuous F → ∫ x, F x ∂μ = ∫ x, Rs (φ' i) i F x ∂μ)
    {ε : I → ℝ} (hε0 : ∀ i, 0 ≤ ε i)
    (hε : ∀ i ∈ T.act, ∀ x, 1 / 4 * ‖φ' i x - T.fi d β i x‖ ≤ ε i)
    {F : (I → S2) → ℝ} (cF : Continuous F) {δ u : I → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hδ0 : ∀ i ∉ T.act, δ i = 0) (hF : ∀ x, LipBound dq (fun y => F (pw T.actᶜ x y)) δ)
    (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ j, δ j + ∑ i, u i * T.cf β ∅ i j ≤ u j) :
    |∫ x, F x ∂μ - ∫ x, T.EE d β F x ∂μ| ≤ ∑ i, ε i * u i := by
  have hC := T.cf_nn hβ ∅
  have int : ∀ {f : (I → S2) → ℝ}, Continuous f → Integrable f μ := by
    intro f hf
    obtain ⟨K, hK⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
    exact Integrable.of_bound hf.aestronglyMeasurable K
      (Filter.Eventually.of_forall fun x => hK _ ⟨x, trivial, rfl⟩)
  have dif : ∀ {f g : (I → S2) → ℝ} {K : ℝ}, Continuous f → Continuous g → (∀ x, |f x - g x| ≤ K) →
      |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ K := by
    intro f g K hf hg hK
    rw [← integral_sub (int hf) (int hg), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := K) (Filter.Eventually.of_forall fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact hK x
    · simp
  apply le_of_forall_pos_le_add
  intro η' hη'
  obtain ⟨η, hη, hη1⟩ : ∃ η : ℝ, 0 < η ∧ Fintype.card I * (η * 2) ≤ η' := by
    refine ⟨η' / (2 * (Fintype.card I + 1)), by positivity, ?_⟩
    have hc : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
    rw [show (Fintype.card I : ℝ) * (η' / (2 * (Fintype.card I + 1)) * 2)
      = η' * (Fintype.card I / (Fintype.card I + 1)) by field_simp]
    exact mul_le_of_le_one_right hη'.le (div_le_one_of_le₀ (by linarith) (by linarith))
  have small : ∀ (F : (I → S2) → ℝ) (δ u : I → ℝ), Continuous F →
      (∀ x, LipBound dq (fun y => F (pw T.actᶜ x y)) δ) → (∀ i, 0 ≤ u i) → (∀ i, δ i ≤ η) →
      |∫ x, F x ∂μ - ∫ x, T.EE d β F x ∂μ| ≤ ∑ i, ε i * u i + η' := by
    intro F δ u cF hF hu hs
    have hn : 0 ≤ ∑ i, ε i * u i := Finset.sum_nonneg fun i _ => mul_nonneg (hε0 i) (hu i)
    refine (dif cF (continuous_EE h hd hβ cF) fun x => ?_).trans
      (hη1.trans (le_add_of_nonneg_left hn))
    have cV := h.continuous_pot β (qf d x)
    have c1 : Continuous fun y => F (pw T.actᶜ x y) := cF.comp (continuous_pw' _ x)
    have c2 : Continuous fun y => F x - F (pw T.actᶜ x y) := continuous_const.sub c1
    have := Ex_abs_le cV (M := Fintype.card I * (η * 2)) c2 fun y => by
      have e : F x = F (pw T.actᶜ x x) := by rw [pw_self]
      have h1 := lip_tele (hF x) x y
      rw [← e] at h1
      refine h1.trans ?_
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        mul_le_mul (hs i) (dq_le_two _ _) (dq_nonneg _ _) hη.le
    rwa [Ex_sub cV continuous_const c1, Ex_const cV] at this
  have key : ∀ n : ℕ, ∀ (F : (I → S2) → ℝ) (δ u : I → ℝ), Continuous F → (∀ i, 0 ≤ δ i) →
      (∀ i ∉ T.act, δ i = 0) → (∀ x, LipBound dq (fun y => F (pw T.actᶜ x y)) δ) → (∀ i, 0 ≤ u i) →
      (∀ j, δ j + ∑ i, u i * T.cf β ∅ i j ≤ u j) → ∑ i, u i ≤ n * η →
      |∫ x, F x ∂μ - ∫ x, T.EE d β F x ∂μ| ≤ ∑ i, ε i * u i + η' := by
    intro n
    induction n with
    | zero =>
      intro F δ u cF hδ hδ0 hF hu hu1 hs
      refine small F δ u cF hF hu fun i => ?_
      have h1 := Finset.single_le_sum (fun i _ => hu i) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ k, u k * T.cf β ∅ k i := Finset.sum_nonneg fun k _ => mul_nonneg (hu k) (hC k i)
      have h3 := hu1 i
      simp only [Nat.cast_zero, zero_mul] at hs
      linarith
    | succ n ih =>
      intro F δ u cF hδ hδ0 hF hu hu1 hs
      by_cases hsm : ∀ i, δ i ≤ η
      · exact small F δ u cF hF hu hsm
      push Not at hsm
      obtain ⟨i, hi⟩ := hsm
      have hia : i ∈ T.act := by
        by_contra hc; rw [hδ0 i hc] at hi; linarith
      have hsub : ∀ j, ∑ k, (u k - if k = i then δ i else 0) * T.cf β ∅ k j
          = ∑ k, u k * T.cf β ∅ k j - δ i * T.cf β ∅ i j := by
        intro j
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      have hui : δ i ≤ u i := by
        have : 0 ≤ ∑ k, u k * T.cf β ∅ k i := Finset.sum_nonneg fun k _ => mul_nonneg (hu k) (hC k i)
        linarith [hu1 i]
      have cR := continuous_Rs (continuous_fi h hd hβ i) i cF
      have cR' := continuous_Rs (cφ' i) i cF
      have h1 := ih (Rs (T.fi d β i) i F) (fun j => if j = i then 0 else δ j + δ i * T.cf β ∅ i j)
        (fun j => u j - if j = i then δ i else 0) cR
        (fun j => by
          split_ifs
          · exact le_rfl
          · exact add_nonneg (hδ j) (mul_nonneg (hδ i) (hC i j)))
        (fun j hj => by
          have hji : j ≠ i := fun e => hj (e ▸ hia)
          rw [if_neg hji, hδ0 j hj, zero_add]
          have : T.cf β ∅ i j = 0 := by
            unfold Tri.cf
            rw [if_neg (by simp), Finset.sum_eq_zero, mul_zero]
            intro p _
            rw [if_neg (fun e : T.b p = i ∧ T.c p = j => hj (e.2 ▸ T.c_act p)),
              if_neg (fun e : T.c p = i ∧ T.b p = j => hj (e.2 ▸ T.b_act p)), add_zero]
          rw [this, mul_zero])
        (fun x => by
          have := (h.sys0 hβ (qf_le d x)).lip_Rs (cF.comp (continuous_pw' _ x)) hδ (hF x) i
          intro y j t
          have h2 := this y j t
          beta_reduce
          rw [Rs_pw h hd hβ hia, Rs_pw h hd hβ hia]
          exact h2)
        (fun j => by
          split_ifs with hj
          · subst hj; linarith
          · linarith [hu j])
        (fun j => by
          rw [hsub j]
          have h3 := hu1 j
          have h4 := mul_nonneg (hδ i) (hC i j)
          split_ifs with hj
          · subst hj; linarith
          · linarith)
        (by
          simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          push_cast at hs; linarith)
      rw [EE_Rs h hd hβ hia cF] at h1
      have h2 : |∫ x, Rs (φ' i) i F x ∂μ - ∫ x, Rs (T.fi d β i) i F x ∂μ| ≤ ε i * δ i := by
        refine dif cR' cR fun x => ?_
        have hs : ∀ s s', |F (update x i s) - F (update x i s')| ≤ δ i * dq s s' := by
          intro s s'
          have := lip_site (hF x) x i s s'
          have e : ∀ s, pw T.actᶜ x (update x i s) = update x i s := by
            intro s
            rw [pw_update (by simpa using hia)]
            rw [pw_self]
          rwa [e, e] at this
        have := sm_sens (hδ i) hs (T.fi d β i x) (φ' i x)
        have h3 := mul_le_mul_of_nonneg_left (hε i hia x) (hδ i)
        unfold Rs; linarith
      have e : ∑ k, ε k * (u k - if k = i then δ i else 0) = ∑ k, ε k * u k - ε i * δ i := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      rw [e] at h1
      rw [hμ i hia F cF]
      have := abs_sub_le (∫ x, Rs (φ' i) i F x ∂μ) (∫ x, Rs (T.fi d β i) i F x ∂μ)
        (∫ x, T.EE d β F x ∂μ)
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((∑ i, u i) / η)
  exact key n F δ u cF hδ hδ0 hF hu hu1 ((div_le_iff₀ hη).1 hn)

/-- Lipschitz constants of the block mean. -/
theorem EE_lip (hβ1 : β ≤ 9 / 20) {F : (I → S2) → ℝ} (cF : Continuous F) {δ δa u : I → ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hF : LipBound dq F δ) (hδa : ∀ i, δa i = if i ∈ T.act then δ i else 0)
    (hδb : ∀ p, δ (T.b p) = 0) (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ j, u j = δa j + β / 4 * T.adjo u j) :
    LipBound dq (T.EE d β F) fun j => if j ∈ T.act then 0 else δ j +
      ∑ p, if d p = j then β / 4 * T.utl β u (T.c p) (T.b p) + om * T.Lo β δa u (T.c p) else 0 := by
  intro x j t
  have hdd := dq_nonneg t (x j)
  by_cases hj : j ∈ T.act
  · have e : T.EE d β F (update x j t) = T.EE d β F x := by
      have e1 : qf d (update x j t) = qf d x := by
        funext p; unfold qf; rw [update_of_ne (fun e : d p = j => hd p (e ▸ hj))]
      have e2 : ∀ y, pw T.actᶜ (update x j t) y = pw T.actᶜ x y := by
        intro y; funext i
        by_cases hi : i ∈ T.act
        · rw [pw_notMem (by simpa using hi), pw_notMem (by simpa using hi)]
        · rw [pw_mem (by simpa using hi), pw_mem (by simpa using hi),
            update_of_ne (fun e : i = j => hi (e ▸ hj))]
      unfold Tri.EE; simp only [e1, e2]
    rw [e]; simp [hj]
  · beta_reduce
    rw [if_neg hj]
    have hda0 : ∀ i, 0 ≤ δa i := fun i => by rw [hδa]; split_ifs; exacts [hδ i, le_rfl]
    have hdab : ∀ p, δa (T.b p) = 0 := fun p => by rw [hδa, hδb]; simp
    have e2 : ∀ y, pw T.actᶜ (update x j t) y = update (pw T.actᶜ x y) j t := by
      intro y; funext i
      by_cases hij : i = j
      · subst hij; rw [pw_mem (by simpa using hj), update_self, update_self]
      · rw [update_of_ne hij]
        by_cases hi : i ∈ T.act
        · rw [pw_notMem (by simpa using hi), pw_notMem (by simpa using hi)]
        · rw [pw_mem (by simpa using hi), pw_mem (by simpa using hi), update_of_ne hij]
    have cV := h.continuous_pot β (qf d (update x j t))
    have c1 : ∀ x, Continuous fun y => F (pw T.actᶜ x y) := fun x => cF.comp (continuous_pw' _ x)
    have a1 : |Ex (T.pot β (qf d (update x j t))) (fun y => F (pw T.actᶜ (update x j t) y))
        - Ex (T.pot β (qf d (update x j t))) (fun y => F (pw T.actᶜ x y))| ≤ δ j * dq t (x j) := by
      rw [← Ex_sub cV (c1 _) (c1 _)]
      refine Ex_abs_le cV ((c1 _).sub (c1 _)) fun y => ?_
      rw [e2]
      have := hF (pw T.actᶜ x y) j t
      rwa [pw_mem (by simpa using hj)] at this
    have hG : LipBound dq (fun y => F (pw T.actᶜ x y)) δa := by
      intro y i s
      beta_reduce
      by_cases hi : i ∈ T.act
      · rw [pw_update (by simpa using hi), hδa, if_pos hi]
        have := hF (pw T.actᶜ x y) i s
        rwa [pw_notMem (by simpa using hi)] at this
      · rw [pw_update_mem (by simpa using hi), sub_self, abs_zero]
        exact mul_nonneg (hda0 i) (dq_nonneg _ _)
    have a2 := step5 h hβ hda0 hdab hu hu1 hβ1 (qf_le d (update x j t)) (qf_le d x) (c1 x) hG
    have e3 : ∑ p, (β / 4 * T.utl β u (T.c p) (T.b p) + om * T.Lo β δa u (T.c p))
          * ‖qf d (update x j t) p - qf d x p‖
        = (∑ p, if d p = j then β / 4 * T.utl β u (T.c p) (T.b p) + om * T.Lo β δa u (T.c p) else 0)
          * dq t (x j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold qf
      split_ifs with hp
      · rw [hp, update_self]; rfl
      · rw [update_of_ne hp]; simp
    rw [e3] at a2
    unfold Tri.EE
    rw [add_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add a1 a2)

/-- **One block step.** -/
theorem Tri.Ok.one_step (hβ1 : β ≤ 9 / 20) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hww : ∀ p p', T.b p = T.b p' → w (T.c p) ≤ 1.001 * w (T.c p'))
    (hWw : ∀ p p', T.b p = T.b p' → w (d p) ≤ 1.001 * w (T.c p'))
    {φ' : I → (I → S2) → ℍ[ℝ]} (cφ' : ∀ i, Continuous (φ' i)) {ε : I → ℝ} (hε0 : ∀ i, 0 ≤ ε i)
    (hε : ∀ i ∈ T.act, ∀ x, 1 / 4 * ‖φ' i x - T.fi d β i x‖ ≤ ε i)
    (hεc : ∀ p, ε (T.c p) = 0) (hεb : ∀ p, ε (T.b p) ≤ 0.675 * (1.001 * w (T.c p)))
    {F : (I → S2) → ℝ} (cF : Continuous F) {δ : I → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hF : LipBound dq F δ)
    (hδb : ∀ p, δ (T.b p) = 0) :
    ∃ (F' : (I → S2) → ℝ) (κ : P → ℝ), Continuous F' ∧ (∀ p, 0 ≤ κ p) ∧
      LipBound dq F' (fun j => if j ∈ T.act then 0 else δ j + ∑ p, if d p = j then κ p else 0) ∧
      ∑ p, κ p * w (d p) ≤ 0.975 * ∑ i ∈ Finset.univ.image T.c, w i * δ i ∧
      ∀ (μ : Measure (I → S2)) [IsProbabilityMeasure μ],
        (∀ i ∈ T.act, ∀ F : (I → S2) → ℝ, Continuous F → ∫ x, F x ∂μ = ∫ x, Rs (φ' i) i F x ∂μ) →
        |∫ x, F x ∂μ - ∫ x, F' x ∂μ| ≤ ∑ i ∈ Finset.univ.image T.c, w i * δ i := by
  let δa : I → ℝ := fun i => if i ∈ T.act then δ i else 0
  have hda0 : ∀ i, 0 ≤ δa i := fun i => by simp only [δa]; split_ifs; exacts [hδ i, le_rfl]
  have hdab : ∀ p, δa (T.b p) = 0 := fun p => by simp only [δa]; rw [hδb]; simp
  obtain ⟨u, hu, hu0⟩ := exists_dual (T.cf_nn hβ ∅) (θ := β / 4 * 6) (by linarith)
    (h.sum_cf_le hβ ∅) hda0
  have hu1 : ∀ j, u j = δa j + β / 4 * T.adjo u j := by
    intro j
    rw [← T.sum_cf]
    conv_lhs => rw [hu0 j]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [T.cf_symm, mul_comm]
  have hda : ∑ i ∈ Finset.univ.image T.c, w i * δa i = ∑ i ∈ Finset.univ.image T.c, w i * δ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show δa i = δ i from if_pos (Finset.mem_union_right _ hi)]
  obtain ⟨s1, s2⟩ := h.sum_infl hβ hβ1 (W := fun p => w (d p)) hda0 hdab hu hu1 hw (fun p => hw _)
    hww hWw
  rw [hda] at s1 s2
  refine ⟨T.EE d β F, fun p => β / 4 * T.utl β u (T.c p) (T.b p) + om * T.Lo β δa u (T.c p),
    continuous_EE h hd hβ cF, fun p => ?_, EE_lip h hd hβ hβ1 cF hδ hF (fun _ => rfl) hδb hu hu1, s1,
    fun μ _ hμ => ?_⟩
  · have k1 := utl_nn h hβ hda0 hdab hu hu1
    exact add_nonneg (mul_nonneg (by linarith) (k1 _ _)) (mul_nonneg (by unfold om; norm_num)
      (add_nonneg (hda0 _) (mul_nonneg (by linarith) (Finset.sum_nonneg fun p _ => k1 _ _))))
  · refine (cond_err h hd hβ μ cφ' hμ hε0 hε cF hda0 (fun i hi => if_neg hi) (fun x => ?_) hu
      fun j => (hu0 j).ge).trans ?_
    · intro y i s
      beta_reduce
      by_cases hi : i ∈ T.act
      · rw [pw_update (by simpa using hi), show δa i = δ i from if_pos hi]
        have := hF (pw T.actᶜ x y) i s
        rwa [pw_notMem (by simpa using hi)] at this
      · rw [pw_update_mem (by simpa using hi), sub_self, abs_zero]
        exact mul_nonneg (hda0 i) (dq_nonneg _ _)
    · -- only links `b` near the boundary contribute
      have f1 : ∑ i, ε i * u i = ∑ i ∈ Finset.univ.image T.b, ε i * u i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hb : ∀ p, T.b p ≠ i := fun p e => hi (Finset.mem_image.2 ⟨p, Finset.mem_univ p, e⟩)
        by_cases hc : ∃ p, T.c p = i
        · obtain ⟨p, rfl⟩ := hc; rw [hεc, zero_mul]
        · have : u i = 0 := by
            rw [hu1 i]
            have e1 : δa i = 0 := by
              simp only [δa]
              rw [if_neg]
              intro hm
              rcases Finset.mem_union.1 hm with hm | hm
              · exact hi hm
              · obtain ⟨p, -, e⟩ := Finset.mem_image.1 hm; exact hc ⟨p, e⟩
            rw [e1, T.adjo_nb u hb, Finset.filter_false_of_mem fun p _ e => hc ⟨p, e⟩]; simp
          rw [this, mul_zero]
      have f2 : ∀ i ∈ Finset.univ.image T.b, ε i * u i
          ≤ β / 4 * ∑ p ∈ Finset.univ.filter (fun p => T.b p = i),
            0.675 * (1.001 * (w (T.c p) * u (T.c p))) := by
        intro i hi
        obtain ⟨p0, -, rfl⟩ := Finset.mem_image.1 hi
        rw [hu1 (T.b p0), hdab, zero_add, h.adjo_b u ⟨p0, rfl⟩, mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have := mul_le_mul_of_nonneg_right (hεb p) (hu (T.c p))
        rw [(Finset.mem_filter.1 hp).2] at this
        linarith
      have f3 : ∑ p, w (T.c p) * u (T.c p) ≤ 6 * ∑ i ∈ Finset.univ.image T.c, w i * u i := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := T.c) (t := Finset.univ.image T.c)
          (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ p)), Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2] :
          ∀ p ∈ Finset.univ.filter (fun p => T.c p = i), w (T.c p) * u (T.c p) = w i * u i),
          Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.degc i) (mul_nonneg (hw i) (hu i))
      rw [f1]
      refine (Finset.sum_le_sum f2).trans ?_
      rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (g := T.b) (t := Finset.univ.image T.b)
        (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ p)), ← Finset.mul_sum, ← Finset.mul_sum]
      have hn : 0 ≤ ∑ p, w (T.c p) * u (T.c p) := Finset.sum_nonneg fun p _ => mul_nonneg (hw _) (hu _)
      have hn2 : 0 ≤ ∑ i ∈ Finset.univ.image T.c, w i * δ i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hw _) (hδ _)
      have := mul_le_mul_of_nonneg_right hβ1 hn
      nlinarith

end

end YangMills.TrackSD
