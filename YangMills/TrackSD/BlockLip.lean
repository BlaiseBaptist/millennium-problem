import YangMills.TrackSD.Gamma

/-!
# Track SD (8): sensitivity of the block mean

`Tri.Ok.sum_infl` (from `step1` to `step5`): for `β ≤ 0.45`, let `F` be a function of the links `c` with Lipschitz constants `δ`.
If the third moving link of each plaquette `p` changes by at most `W p`, the mean of `F` over all links
`b` and `c` changes by at most `0.975 Σ_c δ_c w_c`. Here `W` and `w` are weights that vary by at most
a factor `1.001` between plaquettes with a common link.

One plaquette `p₀` is changed at a time. Conditioning on `o = c p₀` splits the change in two:
* given `o`, the field on `b p₀` changes; this reaches the other links `c` by paths from `b p₀`
  (`step1`), total `30κ/(1 - 36κ)` with `κ = β²/16`;
* the law of `o` changes by a density that is constant up to `om` (`Gamma.lean`), total
  `6 om (1 + 30κ/(1 - 36κ))`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSD

open TrackD Dob

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] {T : Tri I P}

/-- From a bound with a quadratic error to a Lipschitz bound, by subdivision. -/
theorem lip_of_quad {f : ℝ → ℝ} {K C : ℝ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |f s - f t| ≤ K * |s - t| + C * |s - t| ^ 2) :
    |f 1 - f 0| ≤ K := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_ge (C / ε)
  have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have key : ∀ k : ℕ, k ≤ n + 1 →
      |f (k / (n + 1 : ℕ)) - f 0| ≤ k * (K / (n + 1 : ℕ) + C / (n + 1 : ℕ) ^ 2) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hk
      have hk0 : (k : ℝ) ≤ (n + 1 : ℕ) := by push_cast at hk' ⊢; linarith
      have h2 := h ((k + 1 : ℕ) / (n + 1 : ℕ)) ⟨by positivity, (div_le_one hN).2 hk'⟩
        (k / (n + 1 : ℕ)) ⟨by positivity, (div_le_one hN).2 hk0⟩
      have e : ((k + 1 : ℕ) : ℝ) / (n + 1 : ℕ) - k / (n + 1 : ℕ) = 1 / (n + 1 : ℕ) := by
        push_cast; field_simp; ring
      rw [e, abs_of_pos (a := 1 / ((n + 1 : ℕ) : ℝ)) (by positivity)] at h2
      refine (abs_sub_le _ _ _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
      push_cast; field_simp; ring
  have h1 := key (n + 1) le_rfl
  rw [div_self hN.ne'] at h1
  refine h1.trans ?_
  have e : ((n + 1 : ℕ) : ℝ) * (K / (n + 1 : ℕ) + C / (n + 1 : ℕ) ^ 2) = K + C / (n + 1 : ℕ) := by
    field_simp
  rw [e]
  have : C / (n + 1 : ℕ) ≤ ε := by
    rw [div_le_iff₀ hN]
    rw [div_le_iff₀ hε] at hn
    push_cast; nlinarith
  linarith

/-- Values of `u` corrected at the links `b`, when `o` is frozen. -/
def Tri.utl (T : Tri I P) (β : ℝ) (u : I → ℝ) (o i : I) : ℝ :=
  if ∃ p, T.b p = i then
    β / 4 * ∑ p ∈ Finset.univ.filter (fun p => T.b p = i ∧ T.c p ≠ o), u (T.c p) else u i

section step

variable (h : T.Ok) {β : ℝ} (hβ : 0 ≤ β) {δ u : I → ℝ} (hδ : ∀ i, 0 ≤ δ i)
  (hδb : ∀ p, δ (T.b p) = 0) (hu : ∀ i, 0 ≤ u i)
  (hu1 : ∀ j, u j = δ j + β / 4 * T.adjo u j)
include h hβ hδ hδb hu hu1

theorem utl_nn (o i : I) : 0 ≤ T.utl β u o i := by
  unfold Tri.utl; split_ifs
  · exact mul_nonneg (by linarith) (Finset.sum_nonneg fun p _ => hu _)
  · exact hu i

theorem utl_le (o i : I) : T.utl β u o i ≤ u i := by
  unfold Tri.utl; split_ifs with hb
  · have h1 := hu1 i
    rw [h.adjo_b u hb] at h1
    obtain ⟨p, rfl⟩ := hb
    rw [hδb, zero_add] at h1
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p' hp'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp' ⊢; exact hp'.1
    · exact fun _ _ _ => hu _
  · exact le_rfl

theorem utl_dual (o j : I) :
    δ j + ∑ i, T.utl β u o i * T.cf β {o} i j ≤ T.utl β u o j := by
  have e0 : ∑ i, T.utl β u o i * T.cf β {o} i j = ∑ i, T.cf β {o} j i * T.utl β u o i :=
    Finset.sum_congr rfl fun i _ => by rw [T.cf_symm, mul_comm]
  rw [e0]
  by_cases hb : ∃ p, T.b p = j
  · by_cases hjo : j = o
    · have : ∑ i, T.cf β {o} j i * T.utl β u o i = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [Tri.cf, hjo]
      rw [this, add_zero]
      obtain ⟨p, rfl⟩ := hb
      rw [hδb]; exact utl_nn h hβ hδ hδb hu hu1 _ _
    · rw [T.sum_cf_S β {o} _ j (by simpa using hjo), h.adjo_b _ hb]
      have e1 : δ j = 0 := by obtain ⟨p, rfl⟩ := hb; exact hδb p
      rw [e1, zero_add]
      conv_rhs => unfold Tri.utl
      rw [if_pos hb]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [← Finset.filter_filter, Finset.sum_filter (fun p => T.c p ≠ o)]
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hc : T.c p = o
      · simp [hc]
      · rw [if_neg (by simpa using hc), if_pos hc]
        exact utl_le h hβ hδ hδb hu hu1 _ _
  · have e1 : T.utl β u o j = u j := by unfold Tri.utl; rw [if_neg hb]
    rw [e1]
    conv_rhs => rw [hu1 j]
    rw [← T.sum_cf β u j]
    gcongr with i _
    · exact utl_nn h hβ hδ hδb hu hu1 _ _
    · exact T.cf_nn hβ _ _ _
    · exact T.cf_le hβ _ _ _
    · exact utl_le h hβ hδ hδb hu hu1 _ _

/-- The first part: with `o = c p₀` frozen, only the field at `b p₀` changes. -/
theorem step1 {q : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1) (p0 : P) {r : ℍ[ℝ]} (hr : ‖r‖ ≤ 1)
    (z : I → S2) {F : (I → S2) → ℝ} (cF : Continuous F) (hF : LipBound dq F δ) :
    |Ex (T.potS β q {T.c p0} z) F - Ex (T.potS β (update q p0 r) {T.c p0} z) F|
      ≤ β / 4 * ‖q p0 - r‖ * T.utl β u (T.c p0) (T.b p0) := by
  have hq' : ∀ p, ‖update q p0 r p‖ ≤ 1 := fun p => by
    by_cases hp : p = p0
    · subst hp; rwa [update_self]
    · rw [update_of_ne hp]; exact hq p
  have s1 := h.sys hβ hq {T.c p0} z
  have s2 := h.sys hβ hq' {T.c p0} z
  have hε : ∀ i x, 1 / 4 * ‖T.fld β q {T.c p0} z i x - T.fld β (update q p0 r) {T.c p0} z i x‖
      ≤ if i = T.b p0 then β / 4 * ‖q p0 - r‖ else 0 := by
    intro i x
    by_cases hi : i ∈ ({T.c p0} : Finset I)
    · unfold Tri.fld; simp only [if_pos hi, sub_self, norm_zero, mul_zero]
      split_ifs <;> positivity
    have hi' : i ≠ T.c p0 := by simpa using hi
    unfold Tri.fld
    rw [if_neg hi, if_neg hi, ← smul_sub, norm_smul, Real.norm_of_nonneg hβ, add_sub_add_comm,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have z2 : ∑ p, ((if T.c p = i then T.N' p (qt (pw {T.c p0} z x (T.b p))) (q p) else 0)
        - if T.c p = i then T.N' p (qt (pw {T.c p0} z x (T.b p))) (update q p0 r p) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        by_cases hp : p = p0
        · subst hp; rw [if_neg (Ne.symm hi'), if_neg (Ne.symm hi'), sub_zero]
        · rw [update_of_ne hp, sub_self]
    have z1 : ∑ p, ((if T.b p = i then T.N p (qt (pw {T.c p0} z x (T.c p))) (q p) else 0)
        - if T.b p = i then T.N p (qt (pw {T.c p0} z x (T.c p))) (update q p0 r p) else 0)
        = if T.b p0 = i then T.N p0 (qt (z (T.c p0))) (q p0 - r) else 0 := by
      rw [Finset.sum_eq_single p0]
      · rw [update_self, pw_mem (by simp)]
        split_ifs
        · rw [(h.bil p0).sub_r]
        · simp
      · intro p _ hp; rw [update_of_ne hp, sub_self]
      · simp
    rw [z1, z2, add_zero]
    by_cases hb : T.b p0 = i
    · rw [if_pos hb, if_pos hb.symm, (h.bil p0).norm, norm_qt, one_mul]; exact le_of_eq (by ring)
    · rw [if_neg hb, if_neg (Ne.symm hb)]; simp
  refine (s1.dual s2 hε cF hδ hF (utl_nn h hβ hδ hδb hu hu1 (T.c p0))
    (utl_dual h hβ hδ hδb hu hu1 (T.c p0))).trans (le_of_eq ?_)
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Lipschitz constant of the conditional mean, as a function of the frozen link `o`. -/
def Tri.Lo (T : Tri I P) (β : ℝ) (δ u : I → ℝ) (o : I) : ℝ :=
  δ o + β / 4 * ∑ p ∈ Finset.univ.filter (fun p => T.c p = o), T.utl β u o (T.b p)

theorem step2 {q : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1) {o : I} (ho : ∀ p, T.b p ≠ o)
    {F : (I → S2) → ℝ} (cF : Continuous F) (hF : LipBound dq F δ) (z z' : I → S2) :
    |Cx (T.pot β q) F {o} z - Cx (T.pot β q) F {o} z'| ≤ T.Lo β δ u o * dq (z o) (z' o) := by
  have s1 := h.sys hβ hq {o} z
  have s2 := h.sys hβ hq {o} z'
  have cF1 : ∀ z, Continuous fun x => F (pw {o} z x) := fun z => cF.comp (continuous_pw' _ z)
  have hd := dq_nonneg (z o) (z' o)
  have a1 : |Ex (T.potS β q {o} z) (fun x => F (pw {o} z x))
      - Ex (T.potS β q {o} z) (fun x => F (pw {o} z' x))| ≤ δ o * dq (z o) (z' o) := by
    rw [← Ex_sub s1.cV (cF1 z) (cF1 z')]
    refine Ex_abs_le s1.cV ((cF1 z).sub (cF1 z')) fun x => ?_
    have e : ∀ z : I → S2, pw {o} z x = update x o (z o) := by
      intro z; funext i
      by_cases hi : i = o
      · subst hi; rw [pw_mem (by simp), update_self]
      · rw [pw_notMem (by simpa using hi), update_of_ne hi]
    rw [e, e]; exact lip_site hF x o _ _
  have hF' : LipBound dq (fun x => F (pw {o} z' x)) δ := by
    intro x i s
    beta_reduce
    by_cases hi : i ∈ ({o} : Finset I)
    · rw [pw_update_mem hi, sub_self, abs_zero]; exact mul_nonneg (hδ i) (dq_nonneg _ _)
    · rw [pw_update hi]
      have := hF (pw {o} z' x) i s
      rwa [pw_notMem hi] at this
  let ε : I → ℝ := fun i =>
    β / 4 * ∑ p ∈ Finset.univ.filter (fun p => T.c p = o), if T.b p = i then dq (z o) (z' o) else 0
  have hε : ∀ i x, 1 / 4 * ‖T.fld β q {o} z i x - T.fld β q {o} z' i x‖ ≤ ε i := by
    intro i x
    have hε0 : 0 ≤ ε i := mul_nonneg (by linarith) (Finset.sum_nonneg fun p _ => by
      split_ifs
      · exact hd
      · exact le_rfl)
    by_cases hi : i ∈ ({o} : Finset I)
    · unfold Tri.fld; simpa only [if_pos hi, sub_self, norm_zero, mul_zero] using hε0
    unfold Tri.fld
    rw [if_neg hi, if_neg hi, ← smul_sub, norm_smul, Real.norm_of_nonneg hβ, add_sub_add_comm,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have z2 : ∑ p, ((if T.c p = i then T.N' p (qt (pw {o} z x (T.b p))) (q p) else 0)
        - if T.c p = i then T.N' p (qt (pw {o} z' x (T.b p))) (q p) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        rw [pw_notMem (by simpa using ho p), pw_notMem (by simpa using ho p), sub_self]
    rw [z2, add_zero]
    have key : ‖∑ p, ((if T.b p = i then T.N p (qt (pw {o} z x (T.c p))) (q p) else 0)
        - if T.b p = i then T.N p (qt (pw {o} z' x (T.c p))) (q p) else 0)‖
        ≤ ∑ p ∈ Finset.univ.filter (fun p => T.c p = o),
          if T.b p = i then dq (z o) (z' o) else 0 := by
      rw [Finset.sum_filter]
      refine norm_sum_le_of_le _ fun p _ => ?_
      by_cases hb : T.b p = i
      · by_cases hc : T.c p = o
        · simp only [if_pos hb, if_pos hc]
          rw [pw_mem (by simp [hc]), pw_mem (by simp [hc]), (h.bil p).sub_l, (h.bil p).norm, hc]
          exact mul_le_of_le_one_right (norm_nonneg _) (hq p)
        · rw [pw_notMem (by simpa using hc), pw_notMem (by simpa using hc), sub_self, norm_zero,
            if_neg hc]
      · simp [hb]
    calc _ = β / 4 * _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left key (by linarith)
  have a2 := s1.dual s2 hε (cF1 z') hδ hF' (utl_nn h hβ hδ hδb hu hu1 o)
    (utl_dual h hβ hδ hδb hu hu1 o)
  have e2 : ∑ i, ε i * T.utl β u o i
      = β / 4 * (∑ p ∈ Finset.univ.filter (fun p => T.c p = o), T.utl β u o (T.b p))
        * dq (z o) (z' o) := by
    simp only [ε, mul_assoc]
    rw [← Finset.mul_sum]; congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
  rw [e2] at a2
  refine (abs_sub_le _ _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
  unfold Tri.Lo; ring

/-- Change of one plaquette, with a quadratic error. -/
theorem step3 (hβ1 : β ≤ 9 / 20) {q : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1) (p0 : P) {r : ℍ[ℝ]}
    (hr : ‖r‖ ≤ 1) {F : (I → S2) → ℝ} (cF : Continuous F) (hF : LipBound dq F δ) {M : ℝ}
    (hM : ∀ x, |F x| ≤ M) :
    |Ex (T.pot β q) F - Ex (T.pot β (update q p0 r)) F|
      ≤ (β / 4 * T.utl β u (T.c p0) (T.b p0) + om * T.Lo β δ u (T.c p0)) * ‖q p0 - r‖
        + 26 * M * ‖q p0 - r‖ ^ 2 := by
  have cq := continuous_qt
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => 1)
  set o := T.c p0 with ho
  set q' := update q p0 r with hq'
  set Δ := q p0 - r with hΔ
  have hq1 : ∀ p, ‖q' p‖ ≤ 1 := fun p => by
    by_cases hp : p = p0
    · subst hp; rwa [hq', update_self]
    · rw [hq', update_of_ne hp]; exact hq p
  have hob : ∀ p, T.b p ≠ o := fun p => h.bc p p0
  have cV := h.continuous_pot β q
  have cV' := h.continuous_pot β q'
  have hL0 : 0 ≤ T.Lo β δ u o := add_nonneg (hδ o) (mul_nonneg (by linarith)
    (Finset.sum_nonneg fun p _ => utl_nn h hβ hδ hδb hu hu1 _ _))
  have hΔ2 : ‖Δ‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hq p0])
  set H := Cx (T.pot β q') F {o} with hH
  have cH : Continuous H := continuous_Cx cV' cF _
  have hHM : ∀ z, |H z| ≤ M := fun z =>
    Ex_abs_le (cV'.comp (continuous_pw' _ z)) (cF.comp (continuous_pw' _ z)) fun x => hM _
  have cF1 : ∀ z, Continuous fun x => F (pw {o} z x) := fun z => cF.comp (continuous_pw' _ z)
  have hF1 : ∀ z, LipBound dq (fun x => F (pw {o} z x)) δ := by
    intro z x i s
    beta_reduce
    by_cases hi : i ∈ ({o} : Finset I)
    · rw [pw_update_mem hi, sub_self, abs_zero]; exact mul_nonneg (hδ i) (dq_nonneg _ _)
    · rw [pw_update hi]
      have := hF (pw {o} z x) i s
      rwa [pw_notMem hi] at this
  -- first part
  have p1 : |Ex (T.pot β q) F - Ex (T.pot β q) H| ≤ β / 4 * ‖Δ‖ * T.utl β u o (T.b p0) := by
    rw [Ex_tower cV cF {o}, ← Ex_sub cV (continuous_Cx cV cF _) cH]
    refine Ex_abs_le cV ((continuous_Cx cV cF _).sub cH) fun z => ?_
    exact step1 h hβ hδ hδb hu hu1 hq p0 hr z (cF1 z) (hF1 z)
  have p2 : Ex (T.pot β q') F = Ex (T.pot β q') H := Ex_tower cV' cF {o}
  -- second part
  have p3 : |Ex (T.pot β q) H - Ex (T.pot β q') H| ≤ om * ‖Δ‖ * T.Lo β δ u o + 26 * M * ‖Δ‖ ^ 2 := by
    set m := Ex (T.pot β q') H with hm
    let G : (I → S2) → ℝ := fun x => β * ⟪qt (x (T.b p0)), T.N p0 (qt (x o)) Δ⟫_ℝ
    have cN : Continuous fun x : I → S2 => T.N p0 (qt (x o)) Δ :=
      (h.bil p0).cont.comp ((cq.comp (continuous_apply o)).prodMk continuous_const)
    have cG : Continuous G := by simp only [G]; fun_prop
    have hVG : ∀ x, T.pot β q x = T.pot β q' x + G x := by
      intro x
      simp only [Tri.pot, G]
      rw [← mul_add]; congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
        ← Finset.add_sum_erase (a := p0) _ (fun p => ⟪qt (x (T.b p)), T.N p (qt (x (T.c p))) (q' p)⟫_ℝ)
          (Finset.mem_univ p0)]
      have e1 : ∑ p ∈ Finset.univ.erase p0, ⟪qt (x (T.b p)), T.N p (qt (x (T.c p))) (q' p)⟫_ℝ
          = ∑ p ∈ Finset.univ.erase p0, ⟪qt (x (T.b p)), T.N p (qt (x (T.c p))) (q p)⟫_ℝ :=
        Finset.sum_congr rfl fun p hp => by rw [hq', update_of_ne (Finset.ne_of_mem_erase hp)]
      rw [e1, hΔ, ← (h.bil p0).sub_r, inner_sub_right, hq', update_self]; ring
    have hGb : ∀ x, |G x| ≤ β * ‖Δ‖ := by
      intro x
      simp only [G]
      rw [abs_mul, abs_of_nonneg hβ]
      apply mul_le_mul_of_nonneg_left _ hβ
      refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [norm_qt, one_mul, (h.bil p0).norm, norm_qt, one_mul]
    have cHm : Continuous fun x => H x - m := cH.sub continuous_const
    have h0 : Ex (T.pot β q') (fun x => H x - m) = 0 := by
      rw [Ex_sub cV' cH continuous_const, Ex_const cV', sub_self]
    have hmM : |m| ≤ M := Ex_abs_le cV' cH hHM
    have t := tilt cV' cG hVG (g := β * ‖Δ‖) (M := 2 * M) (by nlinarith [norm_nonneg Δ]) hGb cHm
      (fun x => (abs_sub _ _).trans (by linarith [hHM x])) h0
    rw [Ex_sub cV cH continuous_const, Ex_const cV] at t
    refine t.trans (add_le_add ?_ ?_)
    · have e1 : Ex (T.pot β q') (fun x => (H x - m) * G x)
          = Ex (T.pot β q') fun z => (H z - m) * Cx (T.pot β q') G {o} z :=
        Ex_tower_mul cV' cG cHm {o} fun z x => by rw [hH, Cx_pw]
      set c := β ^ 2 / 4 * ⟪q' p0, Δ⟫_ℝ with hc
      have cC := continuous_Cx cV' cG {o}
      have e2 : Ex (T.pot β q') (fun z => (H z - m) * Cx (T.pot β q') G {o} z)
          = Ex (T.pot β q') fun z => (H z - m) * (Cx (T.pot β q') G {o} z - c) := by
        have : (fun z => (H z - m) * (Cx (T.pot β q') G {o} z - c))
            = fun z => (H z - m) * Cx (T.pot β q') G {o} z - c * (H z - m) := by
          funext z; ring
        have k1 : Continuous fun z => (H z - m) * Cx (T.pot β q') G {o} z := cHm.mul cC
        have k2 : Continuous fun z => c * (H z - m) := continuous_const.mul cHm
        rw [this, Ex_sub cV' k1 k2, Ex_smul, h0, mul_zero, sub_zero]
      rw [e1, e2]
      have g1 : ∀ z, |Cx (T.pot β q') G {o} z - c| ≤ om * ‖Δ‖ := by
        intro z
        have := h.gamma hβ hβ1 hq1 p0 z Δ
        have e3 : (fun x => G (pw {o} z x))
            = fun x => β * ⟪qt (x (T.b p0)), T.N p0 (qt (z (T.c p0))) Δ⟫_ℝ := by
          funext x
          simp only [G]
          rw [pw_mem (i := o) (by simp), pw_notMem (i := T.b p0) (by simpa using hob p0)]
        unfold Cx; rw [e3]; exact this
      have cHa : Continuous fun z => |H z - m| := cHm.abs
      have g2 := Ex_abs_le' cV' (F := fun z => (H z - m) * (Cx (T.pot β q') G {o} z - c))
        (G := fun z => om * ‖Δ‖ * |H z - m|) (cHm.mul (cC.sub continuous_const))
        (continuous_const.mul cHa) fun z => by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (g1 z) (abs_nonneg _)
      rw [Ex_smul] at g2
      have g3 := abs_dev cV' cH hL0 (step2 h hβ hδ hδb hu hu1 hq1 hob cF hF)
      have hom : 0 ≤ om * ‖Δ‖ := mul_nonneg (by unfold om; norm_num) (norm_nonneg _)
      exact g2.trans (mul_le_mul_of_nonneg_left g3 hom)
    · have hb2 : β ^ 2 ≤ 1 := by nlinarith
      rw [mul_pow]
      have := mul_nonneg hM0 (sq_nonneg ‖Δ‖)
      nlinarith
  rw [p2]
  refine (abs_sub_le _ _ _).trans ((add_le_add p1 p3).trans (le_of_eq ?_))
  ring

/-- Change of one plaquette. -/
theorem step4 (hβ1 : β ≤ 9 / 20) {q : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1) (p0 : P) {r : ℍ[ℝ]}
    (hr : ‖r‖ ≤ 1) {F : (I → S2) → ℝ} (cF : Continuous F) (hF : LipBound dq F δ) :
    |Ex (T.pot β q) F - Ex (T.pot β (update q p0 r)) F|
      ≤ (β / 4 * T.utl β u (T.c p0) (T.b p0) + om * T.Lo β δ u (T.c p0)) * ‖q p0 - r‖ := by
  obtain ⟨M, hM⟩ := (isCompact_univ.image cF).isBounded.exists_norm_le
  have hM' : ∀ x, |F x| ≤ M := fun x => hM _ ⟨x, trivial, rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' fun _ => 1)
  set K := β / 4 * T.utl β u (T.c p0) (T.b p0) + om * T.Lo β δ u (T.c p0)
  let f : ℝ → ℝ := fun s => Ex (T.pot β (update q p0 (r + s • (q p0 - r)))) F
  have hball : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖r + s • (q p0 - r)‖ ≤ 1 := by
    intro s hs
    have e : r + s • (q p0 - r) = (1 - s) • r + s • q p0 := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
    nlinarith [hs.1, hs.2, hq p0]
  have key := lip_of_quad (f := f) (K := K * ‖q p0 - r‖) (C := 26 * M * ‖q p0 - r‖ ^ 2)
    fun s hs t ht => by
      have hq1 : ∀ p, ‖update q p0 (r + s • (q p0 - r)) p‖ ≤ 1 := fun p => by
        by_cases hp : p = p0
        · subst hp; rw [update_self]; exact hball s hs
        · rw [update_of_ne hp]; exact hq p
      have := step3 h hβ hδ hδb hu hu1 hβ1 hq1 p0 (hball t ht) cF hF hM'
      rw [update_idem, update_self] at this
      have e : ‖r + s • (q p0 - r) - (r + t • (q p0 - r))‖ = |s - t| * ‖q p0 - r‖ := by
        rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
      rw [e] at this
      refine this.trans (le_of_eq ?_)
      ring
  simp only [f, one_smul, zero_smul, add_zero, add_sub_cancel, update_eq_self] at key
  exact key

/-- Change of all plaquettes. -/
theorem step5 (hβ1 : β ≤ 9 / 20) {q q' : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1) (hq' : ∀ p, ‖q' p‖ ≤ 1)
    {F : (I → S2) → ℝ} (cF : Continuous F) (hF : LipBound dq F δ) :
    |Ex (T.pot β q) F - Ex (T.pot β q') F|
      ≤ ∑ p, (β / 4 * T.utl β u (T.c p) (T.b p) + om * T.Lo β δ u (T.c p)) * ‖q p - q' p‖ := by
  have key : ∀ A : Finset P, |Ex (T.pot β q) F - Ex (T.pot β (A.piecewise q' q)) F|
      ≤ ∑ p ∈ A, (β / 4 * T.utl β u (T.c p) (T.b p) + om * T.Lo β δ u (T.c p)) * ‖q p - q' p‖ := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert p A hp ih =>
      have hA : ∀ p', ‖A.piecewise q' q p'‖ ≤ 1 := fun p' => by
        by_cases hp' : p' ∈ A
        · rw [Finset.piecewise_eq_of_mem _ _ _ hp']; exact hq' p'
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hp']; exact hq p'
      have h1 := step4 h hβ hδ hδb hu hu1 hβ1 hA p (hq' p) cF hF
      rw [← Finset.piecewise_insert, Finset.piecewise_eq_of_notMem _ _ _ hp] at h1
      rw [Finset.sum_insert hp, add_comm]
      exact (abs_sub_le _ _ _).trans (add_le_add ih h1)
  have := key Finset.univ
  rwa [Finset.piecewise_univ] at this

end step

/-- **Weighted sum of the influences of all plaquettes**, at `β ≤ 0.45`. -/
theorem Tri.Ok.sum_infl (h : T.Ok) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 9 / 20) {δ u w : I → ℝ}
    {W : P → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδb : ∀ p, δ (T.b p) = 0) (hu : ∀ i, 0 ≤ u i)
    (hu1 : ∀ j, u j = δ j + β / 4 * T.adjo u j) (hw : ∀ i, 0 ≤ w i) (hW : ∀ p, 0 ≤ W p)
    (hww : ∀ p p', T.b p = T.b p' → w (T.c p) ≤ 1.001 * w (T.c p'))
    (hWw : ∀ p p', T.b p = T.b p' → W p ≤ 1.001 * w (T.c p')) :
    (∑ p, (β / 4 * T.utl β u (T.c p) (T.b p) + om * T.Lo β δ u (T.c p)) * W p
        ≤ 0.975 * ∑ i ∈ Finset.univ.image T.c, w i * δ i) ∧
      ∑ i ∈ Finset.univ.image T.c, w i * u i ≤ 2 * ∑ i ∈ Finset.univ.image T.c, w i * δ i := by
  classical
  set J := Finset.univ.image T.c with hJ
  set κ := β ^ 2 / 16 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 0.01265625 := by rw [hκ]; nlinarith
  have nbJ : ∀ i ∈ J, ∀ p, T.b p ≠ i := by
    intro i hi p
    obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 hi
    exact h.bc p p'
  set A := ∑ i ∈ J, w i * u i with hA
  set D := ∑ i ∈ J, w i * δ i with hD
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hu i)
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hδ i)
  -- sums over plaquettes, by the link `c`
  have fib : ∀ f : I → ℝ, (∀ i, 0 ≤ f i) → ∑ p, f (T.c p) ≤ 6 * ∑ i ∈ J, f i := by
    intro f hf
    rw [← Finset.sum_fiberwise_of_maps_to (g := T.c) (t := J)
      (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ p)), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2] :
      ∀ p ∈ Finset.univ.filter (fun p => T.c p = i), f (T.c p) = f i), Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.degc i) (hf i)
  -- pairs of plaquettes with a common link `b`
  have pairs : ∀ X : P → ℝ, (∀ p, 0 ≤ X p) → (∀ p p', T.b p = T.b p' → X p ≤ 1.001 * w (T.c p')) →
      ∑ p, T.utl β u (T.c p) (T.b p) * X p ≤ β / 4 * (30 * (1.001 * A)) := by
    intro X hX hXw
    have e1 : ∀ p, T.utl β u (T.c p) (T.b p) * X p
        ≤ β / 4 * ∑ p', if T.b p' = T.b p ∧ p' ≠ p then u (T.c p') * (1.001 * w (T.c p')) else 0 := by
      intro p
      unfold Tri.utl
      rw [if_pos ⟨p, rfl⟩, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_le_sum fun p' _ => ?_
      by_cases h1 : T.b p' = T.b p ∧ T.c p' ≠ T.c p
      · rw [if_pos h1, if_pos ⟨h1.1, fun e => h1.2 (e ▸ rfl)⟩]
        exact mul_le_mul_of_nonneg_left (hXw p p' h1.1.symm) (hu _)
      · rw [if_neg h1, zero_mul]
        split_ifs
        · exact mul_nonneg (hu _) (mul_nonneg (by norm_num) (hw _))
        · exact le_rfl
    refine (Finset.sum_le_sum fun p _ => e1 p).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [Finset.sum_comm]
    have e2 : ∀ p', ∑ p, (if T.b p' = T.b p ∧ p' ≠ p then u (T.c p') * (1.001 * w (T.c p')) else 0)
        ≤ 5 * (1.001 * (w (T.c p') * u (T.c p'))) := by
      intro p'
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter fun p => T.b p' = T.b p ∧ p' ≠ p).card ≤ 5 := by
        have h1 := h.degb (T.b p')
        have h2 : (Finset.univ.filter fun p => T.b p' = T.b p ∧ p' ≠ p)
            ⊆ (Finset.univ.filter fun p => T.b p = T.b p').erase p' := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hp ⊢
          exact ⟨hp.2.symm, hp.1.symm⟩
        have h3 := Finset.card_le_card h2
        rw [Finset.card_erase_of_mem (by simp)] at h3
        omega
      have hn := mul_nonneg (hw (T.c p')) (hu (T.c p'))
      calc _ ≤ (5 : ℝ) * (u (T.c p') * (1.001 * w (T.c p'))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by nlinarith)
        _ = _ := by ring
    refine (Finset.sum_le_sum fun p' _ => e2 p').trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have := fib (fun i => w i * u i) fun i => mul_nonneg (hw i) (hu i)
    linarith
  -- total of `u`
  have hAle : A ≤ D + 36 * 1.001 * κ * A := by
    have e1 : ∀ i ∈ J, w i * u i = w i * δ i
        + β / 4 * ∑ p ∈ Finset.univ.filter (fun p => T.c p = i), u (T.b p) * w (T.c p) := by
      intro i hi
      rw [hu1 i, T.adjo_nb u (nbJ i hi), mul_add]
      congr 1
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2] :
        ∀ p ∈ Finset.univ.filter (fun p => T.c p = i), u (T.b p) * w (T.c p) = u (T.b p) * w i),
        ← Finset.sum_mul]
      ring
    have e2 : A = D + β / 4 * ∑ p, u (T.b p) * w (T.c p) := by
      rw [hA, Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_fiberwise_of_maps_to (g := T.c) (t := J)
          (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ p))]
    have e3 : ∀ p, u (T.b p) * w (T.c p)
        ≤ β / 4 * ∑ p', if T.b p' = T.b p then u (T.c p') * (1.001 * w (T.c p')) else 0 := by
      intro p
      rw [hu1 (T.b p), hδb, zero_add, h.adjo_b u ⟨p, rfl⟩, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_le_sum fun p' _ => ?_
      split_ifs with h1
      · exact mul_le_mul_of_nonneg_left (hww p p' h1.symm) (hu _)
      · simp
    have e4 : ∑ p, u (T.b p) * w (T.c p) ≤ β / 4 * (36 * (1.001 * A)) := by
      refine (Finset.sum_le_sum fun p _ => e3 p).trans ?_
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [Finset.sum_comm]
      have e5 : ∀ p', ∑ p, (if T.b p' = T.b p then u (T.c p') * (1.001 * w (T.c p')) else 0)
          ≤ 6 * (1.001 * (w (T.c p') * u (T.c p'))) := by
        intro p'
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc : (Finset.univ.filter fun p => T.b p' = T.b p).card ≤ 6 := by
          have := h.degb (T.b p')
          rwa [show (Finset.univ.filter fun p => T.b p' = T.b p)
            = Finset.univ.filter fun p => T.b p = T.b p' from Finset.filter_congr fun p _ => eq_comm]
        have hn := mul_nonneg (hw (T.c p')) (hu (T.c p'))
        calc _ ≤ (6 : ℝ) * (u (T.c p') * (1.001 * w (T.c p'))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by nlinarith)
          _ = _ := by ring
      refine (Finset.sum_le_sum fun p' _ => e5 p').trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have := fib (fun i => w i * u i) fun i => mul_nonneg (hw i) (hu i)
      linarith
    have := mul_le_mul_of_nonneg_left e4 (by linarith : 0 ≤ β / 4)
    rw [e2]
    calc _ ≤ D + β / 4 * (β / 4 * (36 * (1.001 * A))) := by linarith
      _ = D + 36 * 1.001 * κ * A := by rw [hκ]; ring
      _ = _ := by rw [← e2]
  have hκA : κ * A ≤ 0.01265625 * A := mul_le_mul_of_nonneg_right hκ1 hA0
  have hA1 : A ≤ 1.8386 * D := by nlinarith
  refine ⟨?_, by linarith⟩
  have t1 := pairs W hW hWw
  have t2 : ∑ p, T.Lo β δ u (T.c p) * W p ≤ 6 * (1.001 * (D + 30 * 1.001 * κ * A)) := by
    have e1 : ∀ p, T.Lo β δ u (T.c p) * W p ≤ 1.001 * (w (T.c p) * T.Lo β δ u (T.c p)) := by
      intro p
      have hL : 0 ≤ T.Lo β δ u (T.c p) := add_nonneg (hδ _) (mul_nonneg (by linarith)
        (Finset.sum_nonneg fun p _ => utl_nn h hβ hδ hδb hu hu1 _ _))
      have := mul_le_mul_of_nonneg_left (hWw p p rfl) hL
      linarith
    refine (Finset.sum_le_sum fun p _ => e1 p).trans ?_
    rw [← Finset.mul_sum]
    have e2 := fib (fun i => w i * T.Lo β δ u i) fun i => mul_nonneg (hw i)
      (add_nonneg (hδ _) (mul_nonneg (by linarith)
        (Finset.sum_nonneg fun p _ => utl_nn h hβ hδ hδb hu hu1 _ _)))
    have e3 : ∑ i ∈ J, w i * T.Lo β δ u i
        = D + β / 4 * ∑ p, T.utl β u (T.c p) (T.b p) * w (T.c p) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := T.c) (t := J)
          (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ p)), Finset.mul_sum, hD,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold Tri.Lo
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2] :
        ∀ p ∈ Finset.univ.filter (fun p => T.c p = i),
          T.utl β u (T.c p) (T.b p) * w (T.c p) = T.utl β u i (T.b p) * w i), ← Finset.sum_mul]
      ring
    have e4 := mul_le_mul_of_nonneg_left (pairs (fun p => w (T.c p)) (fun p => hw _) hww)
      (by linarith : 0 ≤ β / 4)
    have e5 : β / 4 * (β / 4 * (30 * (1.001 * A))) = 30 * 1.001 * κ * A := by rw [hκ]; ring
    rw [e5] at e4
    rw [e3] at e2
    linarith
  have t3 : ∑ p, (β / 4 * T.utl β u (T.c p) (T.b p) + om * T.Lo β δ u (T.c p)) * W p
      = β / 4 * (∑ p, T.utl β u (T.c p) (T.b p) * W p) + om * ∑ p, T.Lo β δ u (T.c p) * W p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [t3]
  have t4 := mul_le_mul_of_nonneg_left t1 (by linarith : 0 ≤ β / 4)
  have e5 : β / 4 * (β / 4 * (30 * (1.001 * A))) = 30 * 1.001 * κ * A := by rw [hκ]; ring
  rw [e5] at t4
  have t5 := mul_le_mul_of_nonneg_left t2 (by unfold om; norm_num : 0 ≤ om)
  have t6 : 30 * 1.001 * κ * A ≤ 0.6988 * D := by nlinarith
  unfold om at t5 ⊢
  nlinarith

end YangMills.TrackSD
