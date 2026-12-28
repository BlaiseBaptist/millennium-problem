import YangMills.TrackBK.Err

/-!
# Track BK (6): the comparison theorem for an abstract block

`compare`: two measures on the links that are invariant under one-link resampling, up to a boundary
error, give a plaquette the same mean up to a boundary term, if there is a supersolution `X` whose loop
sum along every plaquette of a D-link `i` satisfies `β² Σ_p yy ≤ lr · w i`, `lr < 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackBK

open TrackD TrackSD Dob

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] {T : Tri I P}

/-- Influence of the D-link `k` on the D-link `i`. -/
def cc (h : T.Ok) (d : P → I) (β : ℝ) (T0 : I → I → ℝ) (x : I → I → I → ℝ) (i k : I) : ℝ :=
  β ^ 2 * ∑ p, mk d i p * yy (nt h) β T0 (mk d k) (x k) p

theorem qf_upd (d : P → I) (k : I) (t : S2) (z : I → S2) :
    qf d (update z k t) = upq d k (qt t) (qf d z) := (upq_qf d k t z).symm

theorem qf_self (d : P → I) (k : I) (z : I → S2) : qf d z = upq d k (qt (z k)) (qf d z) := by
  rw [upq_qf, update_eq_self]

section

variable (h : T.Ok) {d : P → I} (hd : ∀ p, d p ∉ T.act) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β * 6 / 4 < 1)
  (hdeg : ∀ i, ((nt h).out i).card ≤ 6) {T0 : I → I → ℝ} (hT : TOK (nt h) β T0)
  {x : I → I → I → ℝ} (hx : ∀ k i j, 0 ≤ x k i j) (hC : ∀ k, CC (nt h) β (mk d k) (x k))
include hd hβ hβ1 hdeg hT hx hC

theorem cc_nn (i k : I) : 0 ≤ cc h d β T0 x i k :=
  mul_nonneg (sq_nonneg β) (Finset.sum_nonneg fun p _ => mul_nonneg (mk_nn _ _ _)
    (yy_nn h hd hβ hβ1 hdeg hT hx hC k p))

/-- Lipschitz constants of the marginal mean. -/
theorem Kd_lip {i : I} (hi : i ∉ T.act) {F : (I → S2) → ℝ} (cF : Continuous F) (hF : DF T F)
    {δ : I → ℝ} (hδ : ∀ j, 0 ≤ δ j) (hL : LipBound dq F δ) :
    LipBound dq (Kd T d β i F) fun k => if k = i ∨ k ∈ T.act then 0 else δ k + δ i * cc h d β T0 x i k := by
  intro z k t
  beta_reduce
  by_cases hk : k = i ∨ k ∈ T.act
  · rw [if_pos hk, zero_mul]
    have : Kd T d β i F (update z k t) = Kd T d β i F z := by
      rcases hk with rfl | hk
      · unfold Kd
        simp only [update_idem]
        congr 1; funext y; unfold Jp
        rw [qf_upd]; congr 1; funext p; unfold upq; split_ifs <;> rfl
      · exact DF_Kd h hd hF _ _ fun j hj => update_of_ne (fun e : j = k => hj (e ▸ hk)) _ _
    rw [this, sub_self, abs_zero]
  · rw [if_neg hk]
    push Not at hk
    have cJ := continuous_Jp h d β i (qf d (update z k t))
    have cf : ∀ z : I → S2, Continuous fun y : I → S2 => F (update z i (y i)) := fun z =>
      cF.comp (continuous_const.update i (continuous_apply i))
    have a1 : |Ex (Jp T d β i (qf d (update z k t))) (fun y => F (update (update z k t) i (y i)))
        - Ex (Jp T d β i (qf d (update z k t))) (fun y => F (update z i (y i)))| ≤ δ k * dq t (z k) := by
      rw [← Ex_sub cJ (cf _) (cf _)]
      refine Ex_abs_le cJ ((cf _).sub (cf _)) fun y => ?_
      rw [update_comm hk.1]
      have := hL (update z i (y i)) k t
      rwa [update_of_ne hk.1] at this
    have a2 := infl h hd hβ hβ1 hdeg hT hx hC hi (Ne.symm hk.1) (q := qf d z) (qf_le d z)
      (f := fun s => F (update z i s)) (cF.comp (continuous_const.update i continuous_id)) (hδ i)
      (fun s s' => lip_site hL z i s s') (v := qt (z k)) (v' := qt t) (norm_qt _).le (norm_qt _).le
    rw [← qf_upd, ← qf_self] at a2
    unfold Kd
    refine (abs_sub_le _ _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
    unfold cc dq; ring

/-- The start: a plaquette averaged over the block. -/
theorem start_lip (p0 : P) :
    LipBound dq (T.EE d β fun y => ⟪qt (y (T.b p0)), T.N p0 (qt (y (T.c p0))) (qf d y p0)⟫_ℝ)
      fun k => if k ∈ T.act then 0 else (if d p0 = k then 1 else 0) + β * x k (T.b p0) (T.c p0) := by
  intro z k t
  beta_reduce
  have hD := DF_EE h hd hβ fun y => ⟪qt (y (T.b p0)), T.N p0 (qt (y (T.c p0))) (qf d y p0)⟫_ℝ
  by_cases hk : k ∈ T.act
  · rw [if_pos hk, zero_mul, hD (update z k t) z fun j hj =>
      update_of_ne (fun e : j = k => hj (e ▸ hk)) _ _, sub_self, abs_zero]
  · rw [if_neg hk]
    have e : ∀ z, T.EE d β (fun y => ⟪qt (y (T.b p0)), T.N p0 (qt (y (T.c p0))) (qf d y p0)⟫_ℝ) z
        = Ex (T.pot β (qf d z)) (bf (T.b p0) (T.c p0) (opR (h.bil p0) (qf d z p0))) := by
      intro z
      unfold Tri.EE
      congr 1; funext y
      beta_reduce
      rw [qf_pw h hd hβ, pw_notMem (act_b _), pw_notMem (act_c _)]; rfl
    rw [e, e]
    set z' := update z k t with hz'
    have cV := h.continuous_pot β (qf d z')
    have a1 : |Ex (T.pot β (qf d z')) (bf (T.b p0) (T.c p0) (opR (h.bil p0) (qf d z' p0)))
        - Ex (T.pot β (qf d z')) (bf (T.b p0) (T.c p0) (opR (h.bil p0) (qf d z p0)))|
        ≤ (if d p0 = k then 1 else 0) * dq t (z k) := by
      rw [← Ex_sub cV (continuous_bf _ _ _) (continuous_bf _ _ _)]
      refine Ex_abs_le cV ((continuous_bf _ _ _).sub (continuous_bf _ _ _)) fun y => ?_
      unfold bf
      rw [← inner_sub_right, opR_apply, opR_apply, (h.bil p0).sub_r]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [(h.bil p0).norm, norm_qt, norm_qt, one_mul, one_mul]
      unfold qf
      split_ifs with hp
      · rw [hp, hz', update_self, one_mul]; rfl
      · rw [hz', update_of_ne hp]; simp
    have a2 := bf_move h hβ hβ1 hC (k := k) (q := qf d z) (qf_le d z) (T.b p0) (T.c p0)
      (O := opR (h.bil p0) (qf d z p0)) ((norm_opR _ _).trans (qf_le d z p0)) (v := qt (z k)) (v' := qt t)
      (norm_qt _).le (norm_qt _).le
    rw [← qf_upd, ← qf_self] at a2
    rw [add_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add a1 a2)

end

/-! ### Field at a D-link -/

theorem norm_le_of_inner {u : ℍ[ℝ]} {c : ℝ} (hc : 0 ≤ c) (h : ⟪u, u⟫_ℝ ≤ c * ‖u‖) : ‖u‖ ≤ c := by
  rcases eq_or_ne u 0 with rfl | hu
  · simpa using hc
  · rw [real_inner_self_eq_norm_sq] at h
    have := norm_pos_iff.2 hu
    nlinarith

/-- How often `j` occurs in the plaquettes of the D-link `i`. -/
def oc (T : Tri I P) (d : P → I) (i j : I) : ℝ :=
  ∑ p, if d p = i then ((if T.b p = j then 1 else 0) + if T.c p = j then 1 else 0) else 0

theorem oc_nn (d : P → I) (i j : I) : 0 ≤ oc T d i j :=
  Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num

theorem Fi.lip (h : T.Ok) {d : P → I} {β : ℝ} (hβ : 0 ≤ β) {i : I} {φ : (I → S2) → ℍ[ℝ]}
    (hφ : Fi T d β i φ) (x : I → S2) (j : I) (t : S2) :
    ‖φ (update x j t) - φ x‖ ≤ β * oc T d i j * dq t (x j) := by
  have hdq := dq_nonneg t (x j)
  refine norm_le_of_inner (mul_nonneg (mul_nonneg hβ (oc_nn _ _ _)) hdq) ?_
  set u := φ (update x j t) - φ x with hu
  conv_lhs => rw [hu, inner_sub_left]
  rw [← hφ.eq, ← hφ.eq, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [show β * oc T d i j * dq t (x j) * ‖u‖ = β * (oc T d i j * dq t (x j) * ‖u‖) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  unfold oc
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  have hn := norm_nonneg u
  have hdu := mul_nonneg hdq hn
  split_ifs with hp hb hc hc
  · exact absurd (hb.trans hc.symm) (h.bc p p)
  · rw [hb, update_self, update_of_ne hc, ← inner_sub_left]
    refine (real_inner_le_norm _ _).trans ?_
    rw [(h.bil p).norm, norm_qt, one_mul, add_zero, one_mul]; exact le_rfl
  · rw [hc, update_self, update_of_ne hb, ← inner_sub_right, (h.bil p).sub_l]
    refine (real_inner_le_norm _ _).trans ?_
    rw [(h.bil p).norm, norm_qt, one_mul, zero_add, one_mul]; exact le_rfl
  · rw [update_of_ne hb, update_of_ne hc, sub_self]; simp
  · simp

theorem Fi.norm_le (h : T.Ok) {d : P → I} {β : ℝ} (hβ : 0 ≤ β) {i : I} {φ : (I → S2) → ℍ[ℝ]}
    (hφ : Fi T d β i φ) (hdd : (Finset.univ.filter fun p => d p = i).card ≤ 6) (x : I → S2) :
    ‖φ x‖ ≤ β * 6 := by
  refine norm_le_of_inner (by positivity) ?_
  rw [← hφ.eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  rw [← Finset.sum_filter]
  calc _ ≤ ∑ p ∈ Finset.univ.filter (fun p => d p = i), ‖φ x‖ := Finset.sum_le_sum fun p _ => by
        refine (real_inner_le_norm _ _).trans ?_
        rw [(h.bil p).norm, norm_qt, norm_qt, one_mul, one_mul]
    _ ≤ 6 * ‖φ x‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdd) (norm_nonneg _)

/-! ### Weighted sums of the influences -/

theorem yy_sum {κ : Type*} [Fintype κ] {N : Net I P} {β : ℝ} {T0 : I → I → ℝ} (w : κ → ℝ)
    (m : κ → P → ℝ) (x : κ → I → I → ℝ) (p0 : P) : ∑ k, w k * yy N β T0 (m k) (x k) p0
      = yy N β T0 (fun p => ∑ k, w k * m k p) (fun i j => ∑ k, w k * x k i j) p0 := by
  unfold yy
  rw [← KK_sum]
  have e1 : ∑ e ∈ (N.out (N.b p0)).erase (p0, true), ((∑ k, w k * m k e.1) * T0 (N.tgt e) (N.c p0)
        + β * ∑ k, w k * x k (N.tgt e) (N.c p0))
      = ∑ k, w k * ∑ e ∈ (N.out (N.b p0)).erase (p0, true), (m k e.1 * T0 (N.tgt e) (N.c p0)
        + β * x k (N.tgt e) (N.c p0)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1]
  generalize (∑ e ∈ N.out (N.b p0), T0 (N.tgt e) (N.c p0)) = S
  rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem yy_le {N : Net I P} {β : ℝ} (hβ : 0 ≤ β) {T0 : I → I → ℝ} (hT : ∀ i j, 0 ≤ T0 i j) {m : P → ℝ}
    (hm : ∀ p, 0 ≤ m p) {x X : I → I → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ i j, x i j ≤ (1 + t) * X i j)
    (p0 : P) : yy N β T0 m x p0 ≤ (1 + t) * yy N β T0 m X p0 := by
  have hK : KK N β T0 m x (N.b p0) ≤ (1 + t) * KK N β T0 m X (N.b p0) := by
    unfold KK; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have a1 := mul_le_mul_of_nonneg_left (h (N.b p0) (N.tgt e)) hβ
    have a2 := mul_nonneg ht (mul_nonneg (hm e.1) (hT (N.b p0) (N.tgt e)))
    linarith
  have hS : ∑ e ∈ (N.out (N.b p0)).erase (p0, true), (m e.1 * T0 (N.tgt e) (N.c p0) + β * x (N.tgt e) (N.c p0))
      ≤ (1 + t) * ∑ e ∈ (N.out (N.b p0)).erase (p0, true),
        (m e.1 * T0 (N.tgt e) (N.c p0) + β * X (N.tgt e) (N.c p0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have a1 := mul_le_mul_of_nonneg_left (h (N.tgt e) (N.c p0)) hβ
    have a2 := mul_nonneg ht (mul_nonneg (hm e.1) (hT (N.tgt e) (N.c p0)))
    linarith
  have hs : 0 ≤ β * ∑ e ∈ N.out (N.b p0), T0 (N.tgt e) (N.c p0) :=
    mul_nonneg hβ (Finset.sum_nonneg fun e _ => hT _ _)
  unfold yy
  have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hK (by norm_num : (0:ℝ) ≤ 24)) hs
  linarith

/-! ### The comparison -/

set_option maxHeartbeats 1000000 in
theorem compare (h : T.Ok) {d : P → I} (hd : ∀ p, d p ∉ T.act) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β * 6 / 4 < 1)
    (hdeg : ∀ i, ((nt h).out i).card ≤ 6)
    (hdd : ∀ i, (Finset.univ.filter fun p => d p = i).card ≤ 6)
    {T0 : I → I → ℝ} (hT : TOK (nt h) β T0) {w : I → ℝ} (hw : ∀ i, 0 < w i)
    {X : I → I → ℝ} (hX0 : ∀ i j, 0 < X i j) {l : ℝ} (hl0 : 0 ≤ l) (hl : l < 1)
    (hX : ∀ i j, nx (nt h) β T0 (fun p => w (d p)) X i j ≤ X i j)
    (hX1 : ∀ i j, nx (nt h) β T0 (fun _ => 0) X i j ≤ l * X i j)
    {A : Finset I} (hA : ∀ i ∈ A, i ∉ T.act) (hwA : ∀ i ∉ A, i ∉ T.act → 1 ≤ w i) {lr : ℝ} (hr0 : 0 ≤ lr)
    (hr1 : lr < 1)
    (hrow : ∀ i ∈ A, β ^ 2 * ∑ p, mk d i p * yy (nt h) β T0 (fun p => w (d p)) X p ≤ lr * w i)
    {φ' : I → (I → S2) → ℍ[ℝ]} (cφ' : ∀ i, Continuous (φ' i)) (hφ : ∀ i ∈ A, Fi T d β i (φ' i))
    {ε v : I → ℝ} (hε0 : ∀ i, 0 ≤ ε i) (hε : ∀ i ∈ T.act, ∀ x, 1 / 4 * ‖φ' i x - T.fi d β i x‖ ≤ ε i)
    (hv0 : ∀ i, 0 ≤ v i) (hv : ∀ i, ε i + ∑ j, T.cf β ∅ i j * v j ≤ v i) {Kv : ℝ} (hKv : 0 ≤ Kv)
    (hvw : ∀ i ∈ A, ∀ p, d p = i → v (T.b p) + v (T.c p) ≤ Kv * w i)
    (μ ν : Measure (I → S2)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ i, i ∈ T.act ∨ i ∈ A → ∀ F : (I → S2) → ℝ, Continuous F →
      ∫ x, F x ∂μ = ∫ x, Rs (φ' i) i F x ∂μ)
    (hν : ∀ i, i ∈ T.act ∨ i ∈ A → ∀ F : (I → S2) → ℝ, Continuous F →
      ∫ x, F x ∂ν = ∫ x, Rs (φ' i) i F x ∂ν) (p0 : P) :
    |∫ y, ⟪qt (y (T.b p0)), T.N p0 (qt (y (T.c p0))) (qf d y p0)⟫_ℝ ∂μ
        - ∫ y, ⟪qt (y (T.b p0)), T.N p0 (qt (y (T.c p0))) (qf d y p0)⟫_ℝ ∂ν|
      ≤ 2 * (v (T.b p0) + v (T.c p0))
        + (2 + 2 * (24 * β * Kv * Real.exp (12 * β)) / ((1 - lr) / 2))
          * (w (d p0) + 2 * β * X (T.b p0) (T.c p0)) := by
  have cq := continuous_qt
  have hβ1' : β / 4 * 6 < 1 := by linarith
  set η := (1 - lr) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η ≤ 1 := by rw [hη]; linarith
  have hsw : ∀ p, ∑ k, w k * mk d k p = w (d p) := by
    intro p; unfold mk; simp
  obtain ⟨x, hx, hC, hs⟩ := CC_family (N := nt h) hβ hβ1 hdeg hT (m := mk d) (mk_nn d)
    (fun k => (hw k).le) hX0 hl0 hl (by simpa only [hsw] using hX) hX1 hη0
  -- the row sums
  have row : ∀ i ∈ A, ∑ k, w k * cc h d β T0 x i k ≤ (1 - η) * w i := by
    intro i hi
    have e : ∑ k, w k * cc h d β T0 x i k = β ^ 2 * ∑ p, mk d i p *
        ∑ k, w k * yy (nt h) β T0 (mk d k) (x k) p := by
      unfold cc
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    have a1 : β ^ 2 * ∑ p, mk d i p * ∑ k, w k * yy (nt h) β T0 (mk d k) (x k) p
        ≤ (1 + η) * (β ^ 2 * ∑ p, mk d i p * yy (nt h) β T0 (fun p => w (d p)) X p) := by
      rw [mul_left_comm (1 + η), Finset.mul_sum (a := 1 + η)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (sq_nonneg β)
      rw [yy_sum, mul_left_comm]
      simp only [hsw]
      exact mul_le_mul_of_nonneg_left (yy_le hβ hT.nn (fun p => (hw _).le) hη0.le hs p) (mk_nn _ _ _)
    have a2 := mul_le_mul_of_nonneg_left (hrow i hi) (by linarith : (0:ℝ) ≤ 1 + η)
    have a3 : (1 + η) * lr ≤ 1 - η := by rw [hη]; nlinarith
    have a4 := mul_le_mul_of_nonneg_right a3 (hw i).le
    linarith
  -- one step
  set K := 24 * β * Kv * Real.exp (12 * β) with hK
  have hK0 : 0 ≤ K := by positivity
  have err : ∀ (ρ : Measure (I → S2)) [IsProbabilityMeasure ρ],
      (∀ i, i ∈ T.act ∨ i ∈ A → ∀ F : (I → S2) → ℝ, Continuous F → ∫ x, F x ∂ρ = ∫ x, Rs (φ' i) i F x ∂ρ) →
      ∀ i ∈ A, ∀ (F : (I → S2) → ℝ) (δ : I → ℝ), Continuous F → DF T F → (∀ j, 0 ≤ δ j) → LipBound dq F δ →
      |∫ x, F x ∂ρ - ∫ x, Kd T d β i F x ∂ρ| ≤ K * (w i * δ i) := by
    intro ρ _ hρ i hiA F δ cF hF hδ hL
    have hi := hA i hiA
    have hf := hφ i hiA
    have key := Kd_err h hd hβ hi hf ρ (Φ := β * 6) (e := 12 * β * Kv * w i)
      (hf.norm_le h hβ (hdd i)) (by have := hw i; positivity) (hρ i (Or.inr hiA)) (fun F o cF hF ho => ?_)
      cF hF (o := 2 * δ i) (fun y s t => by
        have a1 := lip_site hL y i s t
        have a2 := mul_le_mul_of_nonneg_left (dq_le_two s t) (hδ i)
        linarith)
    · refine key.trans (le_of_eq ?_)
      rw [hK, show 2 * (β * 6) = 12 * β by ring]; ring
    · have ho0 : 0 ≤ o := (abs_nonneg _).trans (ho (fun _ => 1) 1 1)
      have cR := continuous_Rs hf.cont i cF
      set δ' : I → ℝ := fun j => if j ∈ T.act then 2 * o * (β * oc T d i j) else 0 with hδ'
      have hδ0 : ∀ j, 0 ≤ δ' j := fun j => by
        simp only [hδ']; have := oc_nn (T := T) d i j; split_ifs <;> positivity
      refine (block_err h hd hβ hβ1' ρ cφ' (fun i hi => hρ i (Or.inl hi)) hε0 hε hv cR hδ0
        (fun j hj => if_neg hj) (fun y => ?_)).trans ?_
      · intro z j t
        beta_reduce
        by_cases hj : j ∈ T.act
        · have e : ∀ z', Rs (φ' i) i F (pw T.actᶜ y z') = sm (φ' i (pw T.actᶜ y z'))
              fun s => F (update y i s) := by
            intro z'; unfold Rs; congr 1; funext s
            refine hF _ _ fun j hj => ?_
            by_cases hji : j = i
            · subst hji; rw [update_self, update_self]
            · rw [update_of_ne hji, update_of_ne hji, pw_mem (by simpa using hj)]
          rw [e, e, pw_update (by simpa using hj)]
          refine (sm_sens_osc (cF.comp (continuous_const.update i continuous_id)) (ho y) _ _).trans ?_
          have a1 := hf.lip h hβ (pw T.actᶜ y z) j t
          rw [pw_notMem (by simpa using hj)] at a1
          have a2 := mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ 2 * o)
          simp only [hδ', if_pos hj]
          linarith
        · rw [pw_update_mem (by simpa using hj), sub_self, abs_zero]
          exact mul_nonneg (hδ0 j) (dq_nonneg _ _)
      · have b1 : ∑ j, v j * δ' j ≤ 2 * o * β * ∑ j, v j * oc T d i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have := mul_nonneg (hv0 j) (oc_nn (T := T) d i j)
          simp only [hδ']; split_ifs
          · exact le_of_eq (by ring)
          · rw [mul_zero]; positivity
        have b2 : ∑ j, v j * oc T d i j = ∑ p, if d p = i then v (T.b p) + v (T.c p) else 0 := by
          unfold oc
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs
          · simp [mul_add, Finset.sum_add_distrib]
          · simp
        have b3 : (∑ p, if d p = i then v (T.b p) + v (T.c p) else 0) ≤ 6 * (Kv * w i) := by
          rw [← Finset.sum_filter]
          refine (Finset.sum_le_sum fun p hp => hvw i hiA p (Finset.mem_filter.1 hp).2).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdd i) (mul_nonneg hKv (hw i).le)
        rw [b2] at b1
        have b4 := mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ 2 * o * β)
        linarith
  -- the start
  set G : (I → S2) → ℝ := fun y => ⟪qt (y (T.b p0)), T.N p0 (qt (y (T.c p0))) (qf d y p0)⟫_ℝ with hG
  have cG : Continuous G := by
    have h3 : Continuous fun y : I → S2 => (qt (y (T.c p0)), qf d y p0) := by unfold qf; fun_prop
    have h4 := (h.bil p0).cont.comp h3
    have h5 : Continuous fun y : I → S2 => qt (y (T.b p0)) := by fun_prop
    exact h5.inner h4
  have st : ∀ (ρ : Measure (I → S2)) [IsProbabilityMeasure ρ],
      (∀ i, i ∈ T.act ∨ i ∈ A → ∀ F : (I → S2) → ℝ, Continuous F → ∫ x, F x ∂ρ = ∫ x, Rs (φ' i) i F x ∂ρ) →
      |∫ x, G x ∂ρ - ∫ x, T.EE d β G x ∂ρ| ≤ v (T.b p0) + v (T.c p0) := by
    intro ρ _ hρ
    refine (block_err h hd hβ hβ1' ρ cφ' (fun i hi => hρ i (Or.inl hi)) hε0 hε hv cG
      (δ := fun j => (if T.b p0 = j then 1 else 0) + if T.c p0 = j then 1 else 0)
      (fun j => by split_ifs <;> norm_num) (fun j hj => ?_) (fun y => ?_)).trans ?_
    · rw [if_neg (fun e : T.b p0 = j => hj (e ▸ T.b_act p0)),
        if_neg (fun e : T.c p0 = j => hj (e ▸ T.c_act p0)), add_zero]
    · intro z j t
      have hdt := dq_nonneg t (z j)
      simp only [hG]
      rw [qf_pw h hd hβ, qf_pw h hd hβ]
      simp only [pw_notMem (act_b _), pw_notMem (act_c _)]
      have hbc := h.bc p0 p0
      have hq := qf_le d y p0
      by_cases hb : T.b p0 = j
      · have hc : T.c p0 ≠ j := fun e => hbc (hb.trans e.symm)
        rw [if_pos hb, if_neg hc, hb, update_self, update_of_ne hc, ← inner_sub_left, add_zero, one_mul]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [(h.bil p0).norm, norm_qt, one_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) hq
      · by_cases hc : T.c p0 = j
        · rw [if_neg hb, if_pos hc, hc, update_self, update_of_ne hb, ← inner_sub_right, zero_add, one_mul,
            (h.bil p0).sub_l]
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [(h.bil p0).norm, norm_qt, one_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) hq
        · rw [if_neg hb, if_neg hc, update_of_ne hb, update_of_ne hc, sub_self]; simp
    · simp [mul_add, Finset.sum_add_distrib]
  -- iterate
  have it := iterate (A := A) (S := T.act) hw hwA (Q := DF T) (l := 1 - η) (K := K) (by linarith) hK0 μ ν
    (fun i hiA F δ cF hF hδ hδ0 hL => by
      have hi := hA i hiA
      have hcn := fun k => cc_nn h hd hβ hβ1 hdeg hT hx hC i k
      refine ⟨Kd T d β i F, _, continuous_Kd h i cF, DF_Kd h hd hF, fun j => ?_, fun j hj => ?_,
        Kd_lip h hd hβ hβ1 hdeg hT hx hC hi cF hF hδ hL, ?_, err μ hμ i hiA F δ cF hF hδ hL,
        err ν hν i hiA F δ cF hF hδ hL⟩
      · beta_reduce; split_ifs
        · exact le_rfl
        · exact add_nonneg (hδ j) (mul_nonneg (hδ i) (hcn j))
      · exact if_pos (Or.inr hj)
      · have b1 : ∀ k, w k * (if k = i ∨ k ∈ T.act then 0 else δ k + δ i * cc h d β T0 x i k)
            ≤ (w k * δ k - if k = i then w i * δ i else 0) + δ i * (w k * cc h d β T0 x i k) := by
          intro k
          have p1 := mul_nonneg (hw k).le (hδ k)
          have p2 := mul_nonneg (hδ i) (mul_nonneg (hw k).le (hcn k))
          by_cases hk : k = i
          · subst hk; rw [if_pos (Or.inl rfl), if_pos rfl]; linarith
          · by_cases hk2 : k ∈ T.act
            · rw [if_pos (Or.inr hk2), if_neg hk]; linarith
            · rw [if_neg (by tauto), if_neg hk]; linarith
        refine (Finset.sum_le_sum fun k _ => b1 k).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have := mul_le_mul_of_nonneg_left (row i hiA) (hδ i)
        linarith)
    (continuous_EE h hd hβ cG) (DF_EE h hd hβ G)
    (δ := fun k => if k ∈ T.act then 0 else (if d p0 = k then 1 else 0) + β * x k (T.b p0) (T.c p0))
    (fun k => by have := hx k (T.b p0) (T.c p0); split_ifs <;> positivity) (fun k hk => if_pos hk)
    (start_lip h hd hβ hβ1 hdeg hT hx hC p0)
  have sum0 : ∑ k, w k * (if k ∈ T.act then 0 else (if d p0 = k then 1 else 0) + β * x k (T.b p0) (T.c p0))
      ≤ w (d p0) + 2 * β * X (T.b p0) (T.c p0) := by
    have b1 : ∀ k, w k * (if k ∈ T.act then 0 else (if d p0 = k then 1 else 0) + β * x k (T.b p0) (T.c p0))
        ≤ w k * (if d p0 = k then 1 else 0) + β * (w k * x k (T.b p0) (T.c p0)) := by
      intro k
      have p1 := mul_nonneg hβ (mul_nonneg (hw k).le (hx k (T.b p0) (T.c p0)))
      have p2 : 0 ≤ w k * (if d p0 = k then 1 else 0) :=
        mul_nonneg (hw k).le (by split_ifs <;> norm_num)
      split_ifs at * <;> linarith
    refine (Finset.sum_le_sum fun k _ => b1 k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have b2 := mul_le_mul_of_nonneg_left (hs (T.b p0) (T.c p0)) hβ
    have b3 := mul_le_mul_of_nonneg_right hη1 (mul_nonneg hβ (hX0 (T.b p0) (T.c p0)).le)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    linarith
  have hc0 : 0 ≤ 2 + 2 * K / (1 - (1 - η)) := by
    have : 0 ≤ 2 * K / (1 - (1 - η)) := div_nonneg (by linarith) (by linarith)
    linarith
  have it2 := it.trans (mul_le_mul_of_nonneg_left sum0 hc0)
  rw [show 1 - (1 - η) = η by ring] at it2
  have s1 := st μ hμ
  have s2 := st ν hν
  have t := abs_sub_le (∫ x, G x ∂μ) (∫ x, T.EE d β G x ∂μ) (∫ x, G x ∂ν)
  have t2 := abs_sub_le (∫ x, T.EE d β G x ∂μ) (∫ x, T.EE d β G x ∂ν) (∫ x, G x ∂ν)
  rw [abs_sub_comm (∫ x, T.EE d β G x ∂ν)] at t2
  linarith

end YangMills.TrackBK
