import YangMills.TrackSC.Pert

/-!
# Track SC (4): the law of a link after integrating out its neighbours of one colour

A link `s` sees `Π_k Z(r_k + β s)`, one factor for each integrated neighbour. Each factor is
`∫ e^{⟨r_k + β s, u⟩} dσ(u)`, so the law of `s` is a mixture over `u`. Changing `r_k` moves the
law of `u` by a linear tilt, and `u` moves the law of `s` by a linear tilt. Two uses of `pm_sens`
give the influence `K₁ K₂ β` in place of `β/16`.
-/

set_option autoImplicit false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSC

open TrackD

/-- `Z(a) = ∫ e^{⟨a,u⟩} dσ`. -/
def ze (a : ℍ[ℝ]) : ℝ := vN a fun _ => 1

theorem ze_pos (a : ℍ[ℝ]) : 0 < ze a := Z_pos a

theorem continuous_ze : Continuous ze := continuous_vN_one

theorem ze_norm {a b : ℍ[ℝ]} (h : ‖a‖ = ‖b‖) : ze a = ze b := by
  unfold ze; rw [vN_eq_g, vN_eq_g, h]

/-- The weight of a link, with the neighbours in `P` integrated out. -/
def wt {κ : Type*} (P : Finset κ) (β : ℝ) (r : κ → ℍ[ℝ]) (s : S2) : ℝ := ∏ k ∈ P, ze (r k + β • qt s)

theorem continuous_wt {κ : Type*} (P : Finset κ) (β : ℝ) (r : κ → ℍ[ℝ]) : Continuous (wt P β r) := by
  have cq := continuous_qt
  exact continuous_finsetProd _ fun k _ => continuous_ze.comp (by fun_prop)

theorem wt_pos {κ : Type*} (P : Finset κ) (β : ℝ) (r : κ → ℍ[ℝ]) (s : S2) : 0 < wt P β r s :=
  Finset.prod_pos fun _ _ => ze_pos _

/-- The product of `n` factors is log-linear up to a small one-sided error. -/
theorem wt_split {κ : Type*} [DecidableEq κ] {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 2 / 5) (r : κ → ℍ[ℝ])
    (P : Finset κ) (hr : ∀ k ∈ P, ‖r k‖ ≤ 2) :
    ∃ (c : ℝ) (v : ℍ[ℝ]) (q : S2 → ℝ), Continuous q ∧ ‖v‖ ≤ P.card * (β / 2) ∧
      (∀ s, -(P.card / 150 : ℝ) ≤ q s ∧ q s ≤ 0) ∧
      ∀ s, wt P β r s = Real.exp (c + ⟪v, qt s⟫_ℝ + q s) := by
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, fun _ => 0, continuous_const, by simp, fun s => by simp, fun s => by simp [wt]⟩
  | insert k P hk ih =>
    obtain ⟨c, v, q, h1, h2, h3, h4⟩ := ih fun j hj => hr j (Finset.mem_insert_of_mem hj)
    have hrk := hr k (Finset.mem_insert_self k P)
    have hn := norm_nonneg (r k)
    obtain ⟨c', v', q', g1, g2, g3, g4⟩ := zeta_split (r := r k) hβ (by nlinarith)
    refine ⟨c' + c, v' + v, fun s => q' s + q s, g1.add h1, ?_, fun s => ?_, fun s => ?_⟩
    · rw [Finset.card_insert_of_notMem hk]
      push_cast
      have := mul_le_mul_of_nonneg_left hrk (by positivity : 0 ≤ β / 4)
      linarith [norm_add_le v' v]
    · rw [Finset.card_insert_of_notMem hk]
      push_cast
      have e : (2 * β * ‖r k‖) ^ 2 ≤ (8 / 5) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity); nlinarith
      have h5 := h3 s
      have g5 := g3 s
      constructor <;> linarith
    · unfold wt at h4 ⊢
      rw [Finset.prod_insert hk, h4 s, inner_add_left]
      unfold ze
      rw [g4 s, ← Real.exp_add]; congr 1; ring

theorem one_sub_le_exp {η x : ℝ} (h : -η ≤ x) : 1 - η ≤ Real.exp x := by
  have := Real.add_one_le_exp x; linarith

/-- Constants of the two steps. -/
def K1 : ℝ := 0.26295
@[inherit_doc K1] def K2 : ℝ := 0.26363

set_option maxHeartbeats 800000 in
/-- **One factor changed.** -/
theorem two_step {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 2 / 5) {w : S2 → ℝ} {c : ℝ} {v : ℍ[ℝ]} {q : S2 → ℝ}
    (hq : Continuous q) (hv : ‖v‖ ≤ 5 * (β / 2)) (hq2 : ∀ s, -(1 / 30 : ℝ) ≤ q s ∧ q s ≤ 0)
    (hw : ∀ s, w s = Real.exp (c + ⟪v, qt s⟫_ℝ + q s)) {f : S2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ s s', |f s - f s'| ≤ M * dq s s') (cf : Continuous f) {r r' : ℍ[ℝ]} (hr : ‖r‖ ≤ 2)
    (hr' : ‖r'‖ ≤ 2) :
    |(∫ s, f s * (ze (r' + β • qt s) * w s) ∂sig) / (∫ s, ze (r' + β • qt s) * w s ∂sig)
        - (∫ s, f s * (ze (r + β • qt s) * w s) ∂sig) / (∫ s, ze (r + β • qt s) * w s ∂sig)|
      ≤ K1 * K2 * β * M * ‖r' - r‖ := by
  have cq := continuous_qt
  let h : S2 → ℝ := fun s => Real.exp (q s)
  have ch : Continuous h := hq.rexp
  have h1 : ∀ s, 1 - 1 / 30 ≤ h s := fun s => one_sub_le_exp (hq2 s).1
  have h2 : ∀ s, h s ≤ 1 := fun s => Real.exp_le_one_iff.2 (hq2 s).2
  have h0 : ∀ s, 0 < h s := fun s => Real.exp_pos _
  -- law of `s` given `u`
  let F : S2 → ℝ := fun u => pm h (v + β • qt u) f
  have hvn : ‖v‖ ≤ 1 := by linarith
  have hfld : ∀ u, ‖v + β • qt u‖ ^ 2 ≤ 9 / 2 := by
    intro u
    have : ‖v + β • qt u‖ ≤ 7 / 5 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_qt, Real.norm_of_nonneg hβ]; linarith
    nlinarith [norm_nonneg (v + β • qt u)]
  have hF : ∀ u u', |F u - F u'| ≤ K1 * M * β * dq u u' := by
    intro u u'
    have := pm_sens (K := K1) hM hf ch h1 h2 (by norm_num) (by unfold K1; norm_num) (hfld u') (hfld u)
    refine this.trans (le_of_eq ?_)
    rw [show v + β • qt u - (v + β • qt u') = β • (qt u - qt u') by rw [smul_sub]; abel, norm_smul,
      Real.norm_of_nonneg hβ]
    unfold dq; ring
  -- law of `u`
  obtain ⟨c2, v2, q2, hc2, hv2, hb2, he2⟩ := zeta_split (r := v) hβ (by
    nlinarith [norm_nonneg v])
  have hb2' : ∀ s, -(1 / 600 : ℝ) ≤ q2 s := fun s => by
    refine le_trans ?_ (hb2 s).1
    have : (2 * β * ‖v‖) ^ 2 ≤ (4 / 5) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity); nlinarith [norm_nonneg v]
    linarith
  let y : S2 → ℝ := fun u => vN (v + β • qt u) h
  have cy : Continuous y := by
    apply continuous_of_dominated (bound := fun U => h U * Real.exp (‖v‖ + β))
    · intro u; exact (by fun_prop : Continuous fun U : S2 => h U * Real.exp ⟪v + β • qt u, qt U⟫_ℝ).aestronglyMeasurable
    · intro u
      refine Filter.Eventually.of_forall fun U => ?_
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (h0 U) (Real.exp_pos _))]
      apply mul_le_mul_of_nonneg_left _ (h0 U).le
      apply Real.exp_le_exp.2
      refine (le_abs_self _).trans ((abs_inner_qt_le _ U).trans ((norm_add_le _ _).trans ?_))
      rw [norm_smul, norm_qt, Real.norm_of_nonneg hβ, mul_one]
    · exact intg (by fun_prop)
    · exact Filter.Eventually.of_forall fun U => by fun_prop
  let k : S2 → ℝ := fun u => y u * Real.exp (-(c2 + ⟪v2, qt u⟫_ℝ))
  have ck : Continuous k := by fun_prop
  have hky : ∀ u, k u = y u / ze (v + β • qt u) * Real.exp (q2 u) := by
    intro u
    have : ze (v + β • qt u) = Real.exp (c2 + ⟪v2, qt u⟫_ℝ + q2 u) := he2 u
    rw [this]
    simp only [k]
    rw [Real.exp_add (c2 + ⟪v2, qt u⟫_ℝ), Real.exp_neg]
    field_simp
  have hyz : ∀ u, 1 - 1 / 30 ≤ y u / ze (v + β • qt u) ∧ y u / ze (v + β • qt u) ≤ 1 := by
    intro u
    have hz := ze_pos (v + β • qt u)
    rw [le_div_iff₀ hz, div_le_one hz]
    refine ⟨?_, vN_mono ch continuous_const h2⟩
    unfold ze; rw [← vN_const]; exact vN_mono continuous_const ch h1
  have k1 : ∀ u, 1 - 0.035 ≤ k u := by
    intro u
    rw [hky]
    have a1 := (hyz u).1
    have a2 := one_sub_le_exp (hb2' u)
    nlinarith [mul_le_mul a1 a2 (by norm_num) (by linarith : 0 ≤ y u / ze (v + β • qt u))]
  have k2 : ∀ u, k u ≤ 1 := by
    intro u
    rw [hky]
    exact mul_le_one₀ (hyz u).2 (Real.exp_pos _).le (Real.exp_le_one_iff.2 (hb2 u).2)
  have k0 : ∀ u, 0 < k u := fun u => lt_of_lt_of_le (by norm_num) (k1 u)
  have hv2n : ‖v2‖ ≤ 1 / 10 := by
    refine hv2.trans ?_
    nlinarith [norm_nonneg v]
  have hfr : ∀ ρ : ℍ[ℝ], ‖ρ‖ ≤ 2 → ‖v2 + ρ‖ ^ 2 ≤ 9 / 2 := by
    intro ρ hρ
    have : ‖v2 + ρ‖ ≤ 21 / 10 := (norm_add_le _ _).trans (by linarith)
    nlinarith [norm_nonneg (v2 + ρ)]
  -- the mixture
  have swap : ∀ (ρ : ℍ[ℝ]) (φ : S2 → ℝ), Continuous φ →
      ∫ s, φ s * (ze (ρ + β • qt s) * w s) ∂sig
        = Real.exp c * ∫ u, vN (v + β • qt u) (fun s => φ s * h s) * Real.exp ⟪ρ, qt u⟫_ℝ ∂sig := by
    intro ρ φ hφ
    have e1 : ∀ s, φ s * (ze (ρ + β • qt s) * w s) = ∫ u, Real.exp c * (φ s * h s
        * Real.exp ⟪v + β • qt u, qt s⟫_ℝ * Real.exp ⟪ρ, qt u⟫_ℝ) ∂sig := by
      intro s
      unfold ze vN
      rw [hw s, mul_comm (∫ U, _ ∂sig), ← mul_assoc, ← integral_const_mul]
      congr 1; funext u
      simp only [h, inner_add_left, inner_smul_left, one_mul, Real.exp_add]
      rw [real_inner_comm (qt u) (qt s)]
      simp
      ring
    simp only [e1]
    rw [integral_integral_swap]
    · rw [← integral_const_mul]
      congr 1; funext u
      unfold vN
      rw [integral_const_mul, integral_mul_const]
    · obtain ⟨C, hC⟩ := (isCompact_univ.image (by fun_prop : Continuous fun p : S2 × S2 =>
        Real.exp c * (φ p.1 * h p.1 * Real.exp ⟪v + β • qt p.2, qt p.1⟫_ℝ
          * Real.exp ⟪ρ, qt p.2⟫_ℝ))).isBounded.exists_norm_le
      refine Integrable.of_bound (by fun_prop : Continuous fun p : S2 × S2 =>
        Real.exp c * (φ p.1 * h p.1 * Real.exp ⟪v + β • qt p.2, qt p.1⟫_ℝ
          * Real.exp ⟪ρ, qt p.2⟫_ℝ)).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p => hC _ ⟨p, trivial, rfl⟩)
  have cF : Continuous F := by
    rcases (mul_nonneg (mul_nonneg (by unfold K1; norm_num : 0 ≤ K1) hM) hβ).eq_or_lt with h' | h'
    · have : F = fun _ => F 1 := funext fun u => by
        have := hF u 1
        rw [← h', zero_mul] at this
        exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
      rw [this]; exact continuous_const
    · have hL : Lip1 fun u => (K1 * M * β)⁻¹ * F u := fun s s' => by
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 h'), inv_mul_le_iff₀ h']; exact hF s s'
      have := hL.continuous.const_mul (K1 * M * β)
      refine this.congr fun u => ?_
      show K1 * M * β * ((K1 * M * β)⁻¹ * F u) = F u
      rw [← mul_assoc, mul_inv_cancel₀ h'.ne', one_mul]
  have mix : ∀ ρ : ℍ[ℝ], (∫ s, f s * (ze (ρ + β • qt s) * w s) ∂sig)
      / (∫ s, ze (ρ + β • qt s) * w s ∂sig) = pm k (v2 + ρ) F := by
    intro ρ
    have a1 := swap ρ f cf
    have a2 := swap ρ (fun _ => 1) continuous_const
    simp only [one_mul] at a2
    rw [a1, a2, mul_div_mul_left _ _ (Real.exp_pos c).ne']
    have b1 : ∀ u, y u = k u * Real.exp (c2 + ⟪v2, qt u⟫_ℝ) := by
      intro u; simp only [k]; rw [mul_assoc, ← Real.exp_add]; simp
    have b2 : ∀ u, vN (v + β • qt u) (fun s => f s * h s) = F u * y u := by
      intro u; simp only [F, y, pm]; rw [div_mul_cancel₀ _ (vN_pos ch h0 _).ne']
    have c1 : ∫ u, vN (v + β • qt u) (fun s => f s * h s) * Real.exp ⟪ρ, qt u⟫_ℝ ∂sig
        = Real.exp c2 * vN (v2 + ρ) fun u => F u * k u := by
      unfold vN
      rw [← integral_const_mul]; congr 1; funext u
      have := b2 u; unfold vN at this
      rw [this, b1, inner_add_left, Real.exp_add, Real.exp_add]; ring
    have c3 : ∫ u, vN (v + β • qt u) h * Real.exp ⟪ρ, qt u⟫_ℝ ∂sig
        = Real.exp c2 * vN (v2 + ρ) k := by
      have : ∀ u, vN (v + β • qt u) h * Real.exp ⟪ρ, qt u⟫_ℝ
          = Real.exp c2 * (k u * Real.exp ⟪v2 + ρ, qt u⟫_ℝ) := by
        intro u
        change y u * _ = _
        rw [b1, inner_add_left, Real.exp_add, Real.exp_add]; ring
      simp only [this]
      rw [integral_const_mul]; rfl
    rw [c1, c3, mul_div_mul_left _ _ (Real.exp_pos c2).ne']
    rfl
  rw [mix, mix]
  have := pm_sens (K := K2) (η := 0.035) (M := K1 * M * β)
    (mul_nonneg (mul_nonneg (by unfold K1; norm_num) hM) hβ) hF ck k1 k2 (by norm_num)
    (by unfold K2; norm_num) (hfr r hr) (hfr r' hr')
  refine this.trans (le_of_eq ?_)
  rw [show v2 + r' - (v2 + r) = r' - r by abel]; ring

/-- Mean of `f` under the law of a link with the neighbours in `P` integrated out. -/
def mn {κ : Type*} (P : Finset κ) (β : ℝ) (r : κ → ℍ[ℝ]) (f : S2 → ℝ) : ℝ :=
  (∫ s, f s * wt P β r s ∂sig) / ∫ s, wt P β r s ∂sig

theorem mn_step {κ : Type*} [DecidableEq κ] {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 2 / 5) {P : Finset κ}
    (hP : P.card ≤ 6) {r : κ → ℍ[ℝ]} (hr : ∀ k ∈ P, ‖r k‖ ≤ 2) {k : κ} (hk : k ∈ P) {b : ℍ[ℝ]}
    (hb : ‖b‖ ≤ 2) {f : S2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ s s', |f s - f s'| ≤ M * dq s s')
    (cf : Continuous f) :
    |mn P β (update r k b) f - mn P β r f| ≤ K1 * K2 * β * M * ‖b - r k‖ := by
  obtain ⟨c, v, q, h1, h2, h3, h4⟩ := wt_split hβ hβ1 r (P.erase k)
    fun j hj => hr j (Finset.mem_of_mem_erase hj)
  have hcard : ((P.erase k).card : ℝ) ≤ 5 := by
    rw [Finset.card_erase_of_mem hk]; exact_mod_cast (by omega : P.card - 1 ≤ 5)
  have e1 : ∀ s, wt P β r s = ze (r k + β • qt s) * wt (P.erase k) β r s := fun s =>
    (Finset.mul_prod_erase P _ hk).symm
  have e2 : ∀ s, wt P β (update r k b) s = ze (b + β • qt s) * wt (P.erase k) β r s := fun s => by
    unfold wt
    rw [← Finset.mul_prod_erase P _ hk, update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  unfold mn
  simp only [e1, e2]
  exact two_step hβ hβ1 h1 (h2.trans (mul_le_mul_of_nonneg_right hcard (by linarith)))
    (fun s => ⟨by linarith [(h3 s).1], (h3 s).2⟩) h4 hM hf cf (hr k hk) hb

/-- **Sensitivity to all the factors.** -/
theorem mn_sens {κ : Type*} [DecidableEq κ] {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 2 / 5) {P : Finset κ}
    (hP : P.card ≤ 6) {r r' : κ → ℍ[ℝ]} (hr : ∀ k ∈ P, ‖r k‖ ≤ 2) (hr' : ∀ k ∈ P, ‖r' k‖ ≤ 2)
    {f : S2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ s s', |f s - f s'| ≤ M * dq s s')
    (cf : Continuous f) :
    |mn P β r' f - mn P β r f| ≤ K1 * K2 * β * M * ∑ k ∈ P, ‖r' k - r k‖ := by
  have key : ∀ Q ⊆ P, |mn P β (fun k => if k ∈ Q then r' k else r k) f - mn P β r f|
      ≤ K1 * K2 * β * M * ∑ k ∈ Q, ‖r' k - r k‖ := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => intro _; simp
    | insert k Q hk ih =>
      intro hQ
      have hkP := hQ (Finset.mem_insert_self k Q)
      have h1 := ih fun j hj => hQ (Finset.mem_insert_of_mem hj)
      set ρ : κ → ℍ[ℝ] := fun k => if k ∈ Q then r' k else r k with hρ
      have hρ2 : ∀ j ∈ P, ‖ρ j‖ ≤ 2 := fun j hj => by
        simp only [hρ]; split_ifs
        · exact hr' j hj
        · exact hr j hj
      have h2 := mn_step hβ hβ1 hP hρ2 hkP (hr' k hkP) hM hf cf
      have e : (fun j => if j ∈ insert k Q then r' j else r j) = update ρ k (r' k) := by
        funext j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hρ, hj]
      have e3 : ρ k = r k := by simp [hρ, hk]
      rw [e3] at h2
      rw [e, Finset.sum_insert hk, mul_add]
      exact (abs_sub_le _ (mn P β ρ f) _).trans (add_le_add h2 h1)
  have h := key P subset_rfl
  have e : mn P β (fun k => if k ∈ P then r' k else r k) f = mn P β r' f := by
    have : ∀ s, wt P β (fun k => if k ∈ P then r' k else r k) s = wt P β r' s := fun s =>
      Finset.prod_congr rfl fun k hk => by simp only [if_pos hk]
    unfold mn; simp only [this]
  rwa [e] at h

/-- `90 K₁ K₂ β² < 1` up to `β = 2/5`. -/
theorem numerics {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 2 / 5) : 90 * (K1 * K2 * β * β) ≤ 0.9983 := by
  have : β * β ≤ 4 / 25 := by nlinarith
  unfold K1 K2; nlinarith

end YangMills.TrackSC
