import YangMills.TrackBK.Marg

/-!
# Track BK (5): resampling one D-link from its marginal, against a measure

`Kd i F z`: the D-link `i` is drawn from its marginal law with all B- and C-links integrated out, the
other D-links being `z`. For functions of the D-links only:
* `Kd_lip`: Lipschitz constants of `Kd i F`.
* `Kd_err`: `∫ F dμ` and `∫ Kd i F dμ` are close if `μ` is invariant under one-link resampling and close
  to the block mean `Tri.EE`. Proof: `Kd i ∘ EE ∘ Rs i = Kd i`, and `EE ∘ Rs i` contracts the
  oscillation in the link `i`.
* `iterate`: two measures with these properties give nearly the same means.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackBK

open TrackD TrackSD Dob

/-! ### One link -/

theorem sm_pos_ge {a : ℍ[ℝ]} {Φ : ℝ} (ha : ‖a‖ ≤ Φ) {f : S2 → ℝ} (cf : Continuous f) (h0 : ∀ s, 0 ≤ f s) :
    Real.exp (-(2 * Φ)) * ∫ s, f s ∂sig ≤ sm a f := by
  have cq := continuous_qt
  have hin : ∀ s : S2, |⟪a, qt s⟫_ℝ| ≤ Φ := fun s => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_qt, mul_one]; exact ha
  have h1 : vN a (fun _ => 1) ≤ Real.exp Φ := by
    unfold vN
    have : ∫ U, (1:ℝ) * Real.exp ⟪a, qt U⟫_ℝ ∂sig ≤ ∫ _U : S2, Real.exp Φ ∂sig :=
      integral_mono (intg (by fun_prop)) (intg continuous_const) fun s => by
        beta_reduce; rw [one_mul]; exact Real.exp_le_exp.2 (abs_le.1 (hin s)).2
    simpa using this
  have h2 : Real.exp (-Φ) * ∫ s, f s ∂sig ≤ vN a f := by
    unfold vN; rw [← integral_const_mul]
    refine integral_mono (intg (by fun_prop)) (intg (by fun_prop)) fun s => ?_
    beta_reduce; rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (hin s)).1) (h0 s)
  have hI : 0 ≤ ∫ s, f s ∂sig := integral_nonneg h0
  unfold sm
  rw [le_div_iff₀ (Z_pos a)]
  calc _ ≤ Real.exp (-(2 * Φ)) * (∫ s, f s ∂sig) * Real.exp Φ :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.exp_pos _).le hI)
    _ = Real.exp (-Φ) * ∫ s, f s ∂sig := by
        rw [show -(2 * Φ) = -Φ + -Φ by ring, Real.exp_add]
        have : Real.exp (-Φ) * Real.exp Φ = 1 := by rw [← Real.exp_add]; simp
        linear_combination (Real.exp (-Φ) * ∫ s, f s ∂sig) * this
    _ ≤ _ := h2

/-- One resampling contracts the oscillation. -/
theorem sm_window {Φ o : ℝ} {f : S2 → ℝ} (cf : Continuous f) (hf : ∀ s t, |f s - f t| ≤ o) :
    ∃ lo, ∀ a : ℍ[ℝ], ‖a‖ ≤ Φ → lo ≤ sm a f ∧ sm a f ≤ lo + (1 - Real.exp (-(2 * Φ))) * o := by
  obtain ⟨s0, -, h0⟩ := isCompact_univ.exists_isMinOn (s := (Set.univ : Set S2)) ⟨1, trivial⟩ cf.continuousOn
  set c := f s0
  set e := Real.exp (-(2 * Φ))
  have lo : ∀ s, 0 ≤ f s + -c := fun s => by have := h0 (Set.mem_univ s); simp only [Set.mem_setOf_eq] at this; linarith
  have hi : ∀ s, 0 ≤ (c + o) + -1 * f s := fun s => by have := (abs_le.1 (hf s s0)).2; linarith
  set I := ∫ s, f s ∂sig with hI
  have i1 : ∫ s, (f s + -c) ∂sig = I - c := by
    rw [integral_add (intg cf) (intg continuous_const)]; simp [hI, sub_eq_add_neg]
  have i2 : ∫ s, ((c + o) + -1 * f s) ∂sig = c + o - I := by
    rw [integral_add (intg continuous_const) (intg (by fun_prop)), integral_const_mul]
    simp [hI, sub_eq_add_neg]
  refine ⟨c + e * (I - c), fun a ha => ?_⟩
  have k1 := sm_pos_ge ha (by fun_prop) lo
  have k2 := sm_pos_ge ha (by fun_prop) hi
  rw [i1, sm_add cf continuous_const, sm_const] at k1
  rw [i2, sm_add continuous_const (by fun_prop), sm_const] at k2
  have k3 : sm a (fun s => -1 * f s) = -1 * sm a f := by
    unfold sm; rw [vN_smul, mul_div_assoc]
  rw [k3] at k2
  constructor <;> nlinarith

theorem sm_sens_osc {f : S2 → ℝ} (cf : Continuous f) {o : ℝ} (hf : ∀ s t, |f s - f t| ≤ o) (a b : ℍ[ℝ]) :
    |sm b f - sm a f| ≤ 2 * o * ‖b - a‖ := by
  have cq := continuous_qt
  have e : ∀ c, TrackSC.pm (fun _ => 1) c f = sm c f := fun c => by simp [TrackSC.pm, sm]
  rw [← e, ← e]
  refine TrackSC.pm_sens_of_cov cf continuous_const (fun _ => one_pos) fun t _ e he => ?_
  simp only [mul_one]
  set v := a + t • (b - a)
  have hZ := Z_pos v
  have h0 : 0 ≤ o := (abs_nonneg _).trans (hf 1 1)
  have e1 : ∀ s : S2, |⟪e, qt s⟫_ℝ| ≤ 1 := fun s => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_qt, he, mul_one]
  have b1 : |vN v fun s => (f s + -f 1) * ⟪e, qt s⟫_ℝ| ≤ o * vN v fun _ => 1 := by
    rw [← vN_const]
    refine vN_abs_le (by fun_prop) continuous_const fun s => ?_
    rw [abs_mul]
    calc _ ≤ o * 1 := mul_le_mul (hf s 1) (e1 s) (abs_nonneg _) h0
      _ = o := mul_one o
  have b2 : |vN v fun s => f s + -f 1| ≤ o * vN v fun _ => 1 := by
    rw [← vN_const]; exact vN_abs_le (by fun_prop) continuous_const fun s => hf s 1
  have b3 : |vN v fun s => ⟪e, qt s⟫_ℝ| ≤ 1 * vN v fun _ => 1 := by
    rw [← vN_const]; exact vN_abs_le (by fun_prop) continuous_const e1
  have s1 : (vN v fun s => (f s + -f 1) * ⟪e, qt s⟫_ℝ)
      = (vN v fun s => f s * ⟪e, qt s⟫_ℝ) + -f 1 * vN v fun s => ⟪e, qt s⟫_ℝ := by
    rw [← vN_smul, ← vN_add (by fun_prop) (by fun_prop)]; congr 1; funext s; ring
  have s2 : (vN v fun s => f s + -f 1) = vN v f + -f 1 * vN v fun _ => 1 := by
    rw [vN_add cf continuous_const, vN_const]
  set Z := vN v fun _ => 1
  rw [show (vN v fun s => f s * ⟪e, qt s⟫_ℝ) * Z - vN v f * (vN v fun s => ⟪e, qt s⟫_ℝ)
    = (vN v fun s => (f s + -f 1) * ⟪e, qt s⟫_ℝ) * Z - (vN v fun s => f s + -f 1) * vN v fun s => ⟪e, qt s⟫_ℝ
    by rw [s1, s2]; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hZ]
  have c1 := mul_le_mul_of_nonneg_right b1 hZ.le
  have c2 := mul_le_mul b2 b3 (abs_nonneg _) (mul_nonneg h0 hZ.le)
  calc _ ≤ o * Z * Z + o * Z * (1 * Z) := add_le_add c1 c2
    _ = _ := by ring

/-! ### The marginal kernel -/

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] {T : Tri I P}

/-- A function of the links outside the block. -/
def DF (T : Tri I P) (F : (I → S2) → ℝ) : Prop := ∀ x y, (∀ j ∉ T.act, x j = y j) → F x = F y

/-- `φ` is the field at the D-link `i`. -/
structure Fi (T : Tri I P) (d : P → I) (β : ℝ) (i : I) (φ : (I → S2) → ℍ[ℝ]) : Prop where
  cont : Continuous φ
  loc : ∀ x y, (∀ j ∈ T.act, x j = y j) → φ x = φ y
  eq : ∀ x q, β * ∑ p, (if d p = i then ⟪qt (x (T.b p)), T.N p (qt (x (T.c p))) q⟫_ℝ else 0) = ⟪φ x, q⟫_ℝ

/-- Resample the D-link `i` from its marginal. -/
def Kd (T : Tri I P) (d : P → I) (β : ℝ) (i : I) (F : (I → S2) → ℝ) (z : I → S2) : ℝ :=
  Ex (Jp T d β i (qf d z)) fun x => F (update z i (x i))

theorem act_b (p : P) : T.b p ∉ T.actᶜ := by simpa using T.b_act p
theorem act_c (p : P) : T.c p ∉ T.actᶜ := by simpa using T.c_act p

theorem upq_qf (d : P → I) (i : I) (s : S2) (z : I → S2) : upq d i (qt s) (qf d z) = qf d (update z i s) := by
  funext p; unfold upq qf
  split_ifs with hp
  · rw [hp, update_self]
  · rw [update_of_ne hp]

section

variable (h : T.Ok) {d : P → I} (hd : ∀ p, d p ∉ T.act) {β : ℝ} (hβ : 0 ≤ β)
include h hd hβ

theorem DF_EE (F : (I → S2) → ℝ) : DF T (T.EE d β F) := by
  intro x y hxy
  have e1 : qf d x = qf d y := by funext p; unfold qf; rw [hxy _ (hd p)]
  have e2 : ∀ z, pw T.actᶜ x z = pw T.actᶜ y z := by
    intro z; funext j
    by_cases hj : j ∈ T.act
    · rw [pw_notMem (by simpa using hj), pw_notMem (by simpa using hj)]
    · rw [pw_mem (by simpa using hj), pw_mem (by simpa using hj), hxy j hj]
  unfold Tri.EE; simp only [e1, e2]

omit hβ in
theorem DF_Kd {i : I} {F : (I → S2) → ℝ} (hF : DF T F) : DF T (Kd T d β i F) := by
  intro x y hxy
  have e1 : qf d x = qf d y := by funext p; unfold qf; rw [hxy _ (hd p)]
  unfold Kd
  rw [e1]; congr 1; funext z
  refine hF _ _ fun j hj => ?_
  by_cases hji : j = i
  · subst hji; rw [update_self, update_self]
  · rw [update_of_ne hji, update_of_ne hji, hxy j hj]

omit hd hβ in
theorem continuous_Kd (i : I) {F : (I → S2) → ℝ} (cF : Continuous F) : Continuous (Kd T d β i F) := by
  have cq := continuous_qt
  have h1 : Continuous fun p : (I → S2) × (I → S2) => Jp T d β i (qf d p.1) p.2 := by
    unfold Jp Tri.pot
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have h1 : Continuous fun x : (I → S2) × (I → S2) => qt (x.2 (T.b p)) := by fun_prop
    have h2 : Continuous fun x : (I → S2) × (I → S2) =>
        T.N p (qt (x.2 (T.c p))) (upq d i (qt (x.2 i)) (qf d x.1) p) := by
      have h3 : Continuous fun x : (I → S2) × (I → S2) =>
          (qt (x.2 (T.c p)), upq d i (qt (x.2 i)) (qf d x.1) p) := by
        unfold upq qf; split_ifs <;> fun_prop
      exact (h.bil p).cont.comp h3
    fun_prop
  have h2 : Continuous fun p : (I → S2) × (I → S2) => F (update p.1 i (p.2 i)) :=
    cF.comp (continuous_fst.update i ((continuous_apply i).comp continuous_snd))
  exact (continuous_int (h2.mul h1.rexp)).div (continuous_int h1.rexp) fun x =>
    (pf_pos (continuous_Jp h d β i (qf d x))).ne'

variable {i : I} (hi : i ∉ T.act) {φ : (I → S2) → ℍ[ℝ]} (hφ : Fi T d β i φ)
include hi hφ

omit h hd hβ in
theorem φ_upd (x : I → S2) (s : S2) : φ (update x i s) = φ x :=
  hφ.loc _ _ fun j hj => update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _

omit hd hβ in
theorem Jp_split (q : P → ℍ[ℝ]) (x : I → S2) (s : S2) :
    Jp T d β i q (update x i s) = T.pot β (upq d i 0 q) x + ⟪φ x, qt s⟫_ℝ := by
  have hb : ∀ p, update x i s (T.b p) = x (T.b p) := fun p =>
    update_of_ne (fun e : T.b p = i => hi (e ▸ T.b_act p)) _ _
  have hc : ∀ p, update x i s (T.c p) = x (T.c p) := fun p =>
    update_of_ne (fun e : T.c p = i => hi (e ▸ T.c_act p)) _ _
  unfold Jp
  rw [update_self]
  have e : ∀ q', T.pot β q' (update x i s) = T.pot β q' x := fun q' => by
    unfold Tri.pot; simp only [hb, hc]
  rw [e, ← hφ.eq x (qt s)]
  have := pot_upq h d β i 0 (qt s) 1 q x
  rw [one_smul, zero_add, one_mul] at this
  rw [this]
  congr 2
  unfold Net.En Lk
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · rfl
  · simp

/-- **The marginal kernel absorbs the block step.** -/
theorem Kd_absorb {F : (I → S2) → ℝ} (cF : Continuous F) (hF : DF T F) :
    Kd T d β i (T.EE d β (Rs φ i F)) = Kd T d β i F := by
  funext z
  have cJ := continuous_Jp h d β i (qf d z)
  have cf : Continuous fun x : I → S2 => F (update z i (x i)) :=
    cF.comp (continuous_const.update i (continuous_apply i))
  unfold Kd
  rw [Ex_site cJ cf hφ.cont (φ_upd hi hφ) (Jp_split h hi hφ (qf d z)),
    Ex_tower cJ (continuous_Rs hφ.cont i cf) T.actᶜ]
  congr 1; funext w
  unfold Cx Tri.EE
  have hw : ∀ y, pw T.actᶜ w y i = w i := fun y => pw_mem (by simpa using hi) _ _
  congr 1
  · funext y
    unfold Jp
    rw [hw, upq_qf]
    unfold Tri.pot
    simp only [pw_notMem (act_b _), pw_notMem (act_c _)]
  · funext y
    unfold Rs
    congr 1
    · exact hφ.loc _ _ fun j hj => by
        rw [pw_notMem (by simpa using hj), pw_notMem (by simpa using hj)]
    · funext s
      beta_reduce
      rw [update_self]
      refine hF _ _ fun j hj => ?_
      by_cases hji : j = i
      · subst hji; rw [update_self, update_self]
      · rw [update_of_ne hji, update_of_ne hji, pw_mem (by simpa using hj), update_of_ne hji]

/-- The block step contracts the oscillation in the link `i`. -/
theorem step_osc {Φ o : ℝ} (hΦ : ∀ x, ‖φ x‖ ≤ Φ) {F : (I → S2) → ℝ} (cF : Continuous F) (hF : DF T F)
    (ho : ∀ x s t, |F (update x i s) - F (update x i t)| ≤ o) (x : I → S2) (s t : S2) :
    |T.EE d β (Rs φ i F) (update x i s) - T.EE d β (Rs φ i F) (update x i t)|
      ≤ (1 - Real.exp (-(2 * Φ))) * o := by
  have cf : Continuous fun s => F (update x i s) := cF.comp (continuous_const.update i continuous_id)
  obtain ⟨lo, hlo⟩ := sm_window (Φ := Φ) cf (ho x)
  have key : ∀ r, lo ≤ T.EE d β (Rs φ i F) (update x i r)
      ∧ T.EE d β (Rs φ i F) (update x i r) ≤ lo + (1 - Real.exp (-(2 * Φ))) * o := by
    intro r
    have cV := h.continuous_pot β (qf d (update x i r))
    have cG : Continuous fun y => Rs φ i F (pw T.actᶜ (update x i r) y) :=
      (continuous_Rs hφ.cont i cF).comp (continuous_pw' _ _)
    have e : ∀ y, Rs φ i F (pw T.actᶜ (update x i r) y)
        = sm (φ (pw T.actᶜ (update x i r) y)) fun s => F (update x i s) := by
      intro y; unfold Rs; congr 1; funext s
      refine hF _ _ fun j hj => ?_
      by_cases hji : j = i
      · subst hji; rw [update_self, update_self]
      · rw [update_of_ne hji, update_of_ne hji, pw_mem (by simpa using hj), update_of_ne hji]
    unfold Tri.EE
    constructor
    · rw [← Ex_const cV lo]
      exact Ex_mono cV continuous_const cG fun y => by rw [e]; exact (hlo _ (hΦ _)).1
    · rw [← Ex_const cV (lo + _)]
      exact Ex_mono cV cG continuous_const fun y => by rw [e]; exact (hlo _ (hΦ _)).2
  rw [abs_le]; constructor <;> linarith [(key s).1, (key s).2, (key t).1, (key t).2]

/-- **Error of the marginal kernel.** -/
theorem Kd_err (μ : Measure (I → S2)) [IsProbabilityMeasure μ] {Φ e : ℝ} (hΦ : ∀ x, ‖φ x‖ ≤ Φ) (he : 0 ≤ e)
    (hμ : ∀ F : (I → S2) → ℝ, Continuous F → ∫ x, F x ∂μ = ∫ x, Rs φ i F x ∂μ)
    (hE : ∀ (F : (I → S2) → ℝ) (o : ℝ), Continuous F → DF T F →
      (∀ x s t, |F (update x i s) - F (update x i t)| ≤ o) →
      |∫ x, Rs φ i F x ∂μ - ∫ x, T.EE d β (Rs φ i F) x ∂μ| ≤ e * o)
    {F : (I → S2) → ℝ} (cF : Continuous F) (hF : DF T F) {o : ℝ}
    (ho : ∀ x s t, |F (update x i s) - F (update x i t)| ≤ o) :
    |∫ x, F x ∂μ - ∫ x, Kd T d β i F x ∂μ| ≤ e * Real.exp (2 * Φ) * o := by
  have h0Φ : 0 ≤ Φ := (norm_nonneg _).trans (hΦ fun _ => 1)
  set a := Real.exp (-(2 * Φ)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := by rw [ha, Real.exp_le_one_iff]; linarith
  have hinv : Real.exp (2 * Φ) * a = 1 := by rw [ha, ← Real.exp_add]; simp
  set b := Real.exp (2 * Φ)
  have hb0 : 0 < b := Real.exp_pos _
  have int : ∀ {f : (I → S2) → ℝ}, Continuous f → Integrable f μ := by
    intro f hf
    obtain ⟨K, hK⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
    exact Integrable.of_bound hf.aestronglyMeasurable K
      (Filter.Eventually.of_forall fun x => hK _ ⟨x, trivial, rfl⟩)
  have key : ∀ n : ℕ, ∀ (F : (I → S2) → ℝ) (o : ℝ), Continuous F → DF T F →
      (∀ x s t, |F (update x i s) - F (update x i t)| ≤ o) →
      |∫ x, F x ∂μ - ∫ x, Kd T d β i F x ∂μ| ≤ (e * b + (1 - a) ^ n) * o := by
    intro n
    induction n with
    | zero =>
      intro F o cF hF ho
      have h0 : 0 ≤ o := (abs_nonneg _).trans (ho (fun _ => 1) 1 1)
      rw [← integral_sub (int cF) (int (continuous_Kd h i cF)), ← Real.norm_eq_abs]
      have : ‖∫ x, (F x - Kd T d β i F x) ∂μ‖ ≤ o := by
        refine (norm_integral_le_of_norm_le_const (C := o) (Filter.Eventually.of_forall fun x => ?_)).trans
          (by simp)
        have cJ := continuous_Jp h d β i (qf d x)
        have cf : Continuous fun y : I → S2 => F (update x i (y i)) :=
          cF.comp (continuous_const.update i (continuous_apply i))
        rw [Real.norm_eq_abs]
        unfold Kd
        rw [← Ex_const cJ (F x), ← Ex_sub cJ continuous_const cf]
        refine Ex_abs_le cJ (continuous_const.sub cf) fun y => ?_
        have := ho x (x i) (y i)
        rwa [update_eq_self] at this
      have h1 : 0 ≤ e * b * o := by positivity
      rw [pow_zero, add_mul, one_mul]; linarith
    | succ n ih =>
      intro F o cF hF ho
      have cR := continuous_Rs hφ.cont i cF
      have h1 := ih _ _ (continuous_EE h hd hβ cR) (DF_EE h hd hβ _) (step_osc h hd hβ hi hφ hΦ cF hF ho)
      rw [Kd_absorb h hd hβ hi hφ cF hF] at h1
      have h2 := hE F o cF hF ho
      rw [hμ F cF]
      refine (abs_sub_le _ (∫ x, T.EE d β (Rs φ i F) x ∂μ) _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
      rw [pow_succ]
      linear_combination (-(e * o)) * hinv
  have lim : Filter.Tendsto (fun n : ℕ => (e * b + (1 - a) ^ n) * o) Filter.atTop
      (nhds ((e * b + 0) * o)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).const_add _).mul_const _
  rw [add_zero] at lim
  exact ge_of_tendsto' lim fun n => key n F o cF hF ho

end

/-! ### The block mean against a measure, with weights -/

theorem block_err (h : T.Ok) {d : P → I} (hd : ∀ p, d p ∉ T.act) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β / 4 * 6 < 1)
    (μ : Measure (I → S2)) [IsProbabilityMeasure μ] {φ' : I → (I → S2) → ℍ[ℝ]}
    (cφ' : ∀ i, Continuous (φ' i))
    (hμ : ∀ i ∈ T.act, ∀ F : (I → S2) → ℝ, Continuous F → ∫ x, F x ∂μ = ∫ x, Rs (φ' i) i F x ∂μ)
    {ε v : I → ℝ} (hε0 : ∀ i, 0 ≤ ε i) (hε : ∀ i ∈ T.act, ∀ x, 1 / 4 * ‖φ' i x - T.fi d β i x‖ ≤ ε i)
    (hv : ∀ i, ε i + ∑ j, T.cf β ∅ i j * v j ≤ v i)
    {F : (I → S2) → ℝ} (cF : Continuous F) {δ : I → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ0 : ∀ i ∉ T.act, δ i = 0)
    (hF : ∀ x, LipBound dq (fun y => F (pw T.actᶜ x y)) δ) :
    |∫ x, F x ∂μ - ∫ x, T.EE d β F x ∂μ| ≤ ∑ i, v i * δ i := by
  obtain ⟨u, hu, hu0⟩ := exists_dual (T.cf_nn hβ ∅) hβ1 (h.sum_cf_le hβ ∅) hδ
  refine (cond_err h hd hβ μ cφ' hμ hε0 hε cF hδ hδ0 hF hu fun j => (hu0 j).ge).trans ?_
  have e : ∑ i, v i * δ i = ∑ i, u i * (v i - ∑ j, T.cf β ∅ i j * v j) := by
    have : ∀ j, v j * δ j = v j * u j - ∑ i, u i * T.cf β ∅ i j * v j := fun j => by
      rw [← Finset.sum_mul]; have := hu0 j; linear_combination (-(v j)) * this
    simp only [this, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · rw [Finset.sum_comm]; simp only [Finset.mul_sum, mul_assoc]
  rw [e]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [hv i]) (hu i)

/-! ### Iteration -/

/-- **Two measures that are nearly invariant under contracting one-link updates agree.** -/
theorem iterate {A S : Finset I} {w : I → ℝ} (hw : ∀ i, 0 < w i) (hwA : ∀ i ∉ A, i ∉ S → 1 ≤ w i)
    {Q : ((I → S2) → ℝ) → Prop} {l K : ℝ} (hl : l < 1) (hK : 0 ≤ K) (μ ν : Measure (I → S2))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (step : ∀ i ∈ A, ∀ (F : (I → S2) → ℝ) (δ : I → ℝ), Continuous F → Q F → (∀ j, 0 ≤ δ j) →
      (∀ j ∈ S, δ j = 0) → LipBound dq F δ → ∃ (F' : (I → S2) → ℝ) (δ' : I → ℝ), Continuous F' ∧ Q F' ∧
        (∀ j, 0 ≤ δ' j) ∧ (∀ j ∈ S, δ' j = 0) ∧ LipBound dq F' δ' ∧
        ∑ j, w j * δ' j ≤ ∑ j, w j * δ j - (1 - l) * (w i * δ i) ∧
        |∫ x, F x ∂μ - ∫ x, F' x ∂μ| ≤ K * (w i * δ i) ∧ |∫ x, F x ∂ν - ∫ x, F' x ∂ν| ≤ K * (w i * δ i))
    {F : (I → S2) → ℝ} {δ : I → ℝ} (cF : Continuous F) (hQ : Q F) (hδ : ∀ j, 0 ≤ δ j)
    (hδ0 : ∀ j ∈ S, δ j = 0) (hF : LipBound dq F δ) :
    |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤ (2 + 2 * K / (1 - l)) * ∑ j, w j * δ j := by
  have hl' : 0 < 1 - l := by linarith
  set C := 2 + 2 * K / (1 - l) with hC
  have hC2 : 2 ≤ C := by have : 0 ≤ 2 * K / (1 - l) := by positivity
                         linarith
  have hC3 : 2 * K ≤ C * (1 - l) := by
    rw [hC, add_mul, div_mul_cancel₀ _ hl'.ne']; linarith
  apply le_of_forall_pos_le_add
  intro η' hη'
  have hS0 : 0 ≤ ∑ j, 2 / w j := Finset.sum_nonneg fun j _ => (div_pos two_pos (hw j)).le
  obtain ⟨η, hη, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η * ∑ j, 2 / w j ≤ η' := by
    refine ⟨η' / (∑ j, 2 / w j + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have key : ∀ n : ℕ, ∀ (F : (I → S2) → ℝ) (δ : I → ℝ), Continuous F → Q F → (∀ j, 0 ≤ δ j) →
      (∀ j ∈ S, δ j = 0) → LipBound dq F δ → ∑ j, w j * δ j ≤ n * ((1 - l) * η) →
      |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤ C * ∑ j, w j * δ j + η' := by
    have small : ∀ (F : (I → S2) → ℝ) (δ : I → ℝ), Continuous F → (∀ j, 0 ≤ δ j) →
        (∀ j ∈ S, δ j = 0) → LipBound dq F δ → (∀ i ∈ A, w i * δ i ≤ η) →
        |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤ C * ∑ j, w j * δ j + η' := by
      intro F δ cF hδ hδ0 hF hs
      have int : ∀ (ρ : Measure (I → S2)) [IsProbabilityMeasure ρ], Integrable F ρ := by
        intro ρ _
        obtain ⟨K, hK⟩ := (isCompact_univ.image cF).isBounded.exists_norm_le
        exact Integrable.of_bound cF.aestronglyMeasurable K
          (Filter.Eventually.of_forall fun x => hK _ ⟨x, trivial, rfl⟩)
      have osc : ∀ x y, |F x - F y| ≤ ∑ i, 2 * δ i := fun x y =>
        (lip_tele hF x y).trans (Finset.sum_le_sum fun i _ => by
          have := mul_le_mul_of_nonneg_left (dq_le_two (x i) (y i)) (hδ i); linarith)
      have h1 : |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤ ∑ i, 2 * δ i := by
        have e : ∫ x, F x ∂μ - ∫ x, F x ∂ν = ∫ x, (F x - ∫ y, F y ∂ν) ∂μ := by
          rw [integral_sub (int μ) (integrable_const _)]; simp
        rw [e, ← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := ∑ i, 2 * δ i)
          (Filter.Eventually.of_forall fun x => ?_)).trans (by simp)
        have e2 : F x - ∫ y, F y ∂ν = ∫ y, (F x - F y) ∂ν := by
          rw [integral_sub (integrable_const _) (int ν)]; simp
        rw [e2]
        exact (norm_integral_le_of_norm_le_const (C := ∑ i, 2 * δ i)
          (Filter.Eventually.of_forall fun y => osc x y)).trans (by simp)
      refine h1.trans ?_
      have h2 : ∀ i, 2 * δ i ≤ C * (w i * δ i) + η * (2 / w i) := by
        intro i
        have p1 : 0 ≤ w i * δ i := mul_nonneg (hw i).le (hδ i)
        have p2 : 0 ≤ η * (2 / w i) := mul_nonneg hη.le (div_pos two_pos (hw i)).le
        have p3 : 0 ≤ C * (w i * δ i) := mul_nonneg (by linarith) p1
        by_cases hiA : i ∈ A
        · have : 2 * δ i ≤ η * (2 / w i) := by
            rw [mul_div_assoc', le_div_iff₀ (hw i)]
            have := hs i hiA; linarith
          linarith
        · by_cases hiS : i ∈ S
          · rw [hδ0 i hiS] at p3 ⊢; linarith
          · have a1 := mul_le_mul_of_nonneg_right (hwA i hiA hiS) (hδ i)
            have a2 := mul_le_mul_of_nonneg_right hC2 p1
            linarith
      refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith
    intro n
    induction n with
    | zero =>
      intro F δ cF _ hδ hδ0 hF hs
      refine small F δ cF hδ hδ0 hF fun i _ => ?_
      have := Finset.single_le_sum (f := fun j => w j * δ j)
        (fun j _ => mul_nonneg (hw j).le (hδ j)) (Finset.mem_univ i)
      simp only [Nat.cast_zero, zero_mul] at hs
      linarith
    | succ n ih =>
      intro F δ cF hQ hδ hδ0 hF hs
      by_cases hsm : ∀ i ∈ A, w i * δ i ≤ η
      · exact small F δ cF hδ hδ0 hF hsm
      push Not at hsm
      obtain ⟨i, hiA, hi⟩ := hsm
      obtain ⟨F', δ', c1, c2, c3, c4, c5, c6, c7, c8⟩ := step i hiA F δ cF hQ hδ hδ0 hF
      have h1 := ih F' δ' c1 c2 c3 c4 c5 (by
        have := mul_le_mul_of_nonneg_left hi.le hl'.le
        push_cast at hs; linarith)
      have h2 := mul_le_mul_of_nonneg_left c6 (by linarith : 0 ≤ C)
      have h3 := mul_le_mul_of_nonneg_right hC3 (mul_nonneg (hw i).le (hδ i))
      have t := abs_sub_le (∫ x, F x ∂μ) (∫ x, F' x ∂μ) (∫ x, F x ∂ν)
      have t2 := abs_sub_le (∫ x, F' x ∂μ) (∫ x, F' x ∂ν) (∫ x, F x ∂ν)
      rw [abs_sub_comm (∫ x, F' x ∂ν)] at t2
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((∑ j, w j * δ j) / ((1 - l) * η))
  exact key n F δ cF hQ hδ hδ0 hF ((div_le_iff₀ (mul_pos hl' hη)).1 hn)

end YangMills.TrackBK
