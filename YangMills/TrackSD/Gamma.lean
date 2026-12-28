import YangMills.TrackSD.Odd

/-!
# Track SD (7): one plaquette, conditioned on its link `c`

* `tilt`: first-order change of a mean under a small change of the energy.
* `abs_dev`: `E|H - E H| ≤ L` for a function of one link with Lipschitz constant `L`, for every law.
* `Tri.Ok.gamma`: given the link `o = c p₀`, the mean of `β ⟨x_b, N x_o Δ⟩` is a constant up to
  `0.02695 |Δ|`, for `β ≤ 0.45`. The constant is `(β²/4) ⟨q, Δ⟩`, because `|x_o| = 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSD

open TrackD Dob

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] {T : Tri I P}

theorem tilt {V V' G H : (I → S2) → ℝ} (cV' : Continuous V') (cG : Continuous G)
    (hV : ∀ x, V x = V' x + G x) {g M : ℝ} (hg1 : g ≤ 1) (hG : ∀ x, |G x| ≤ g)
    (cH : Continuous H) (hH : ∀ x, |H x| ≤ M) (h0 : Ex V' H = 0) :
    |Ex V H| ≤ |Ex V' fun x => H x * G x| + 13 * M * g ^ 2 := by
  have hg0 : 0 ≤ g := (abs_nonneg _).trans (hG fun _ => 1)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hH fun _ => 1)
  have cV : Continuous V := by rw [show V = fun x => V' x + G x from funext hV]; exact cV'.add cG
  have cE : Continuous fun x => Real.exp (G x) := cG.rexp
  set D := Ex V' fun x => Real.exp (G x) with hD
  have e1 : Ex V H * D = Ex V' fun x => H x * Real.exp (G x) := by
    have p1 := (pf_pos cV).ne'
    have p2 := (pf_pos cV').ne'
    have a1 : (fun x => H x * Real.exp (V x)) = fun x => H x * Real.exp (G x) * Real.exp (V' x) := by
      funext x; rw [hV, Real.exp_add]; ring
    have a2 : (fun x => Real.exp (V x)) = fun x => Real.exp (G x) * Real.exp (V' x) := by
      funext x; rw [hV, Real.exp_add]; ring
    rw [hD]; unfold Ex
    rw [a1]
    rw [show (∫ x, Real.exp (V x) ∂(piS I)) = ∫ x, Real.exp (G x) * Real.exp (V' x) ∂(piS I) by
      rw [← a2]] at p1 ⊢
    field_simp
  have b1 : ∀ x, |Real.exp (G x) - 1| ≤ 2 * g := fun x =>
    (Real.abs_exp_sub_one_le ((hG x).trans hg1)).trans (by linarith [hG x])
  have b2 : ∀ x, |Real.exp (G x) - 1 - G x| ≤ g ^ 2 := fun x =>
    (Real.abs_exp_sub_one_sub_id_le ((hG x).trans hg1)).trans (by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hG x) 2)
  have c1 : |D - 1| ≤ 2 * g := by
    have cd : Continuous fun x => Real.exp (G x) - 1 := cE.sub continuous_const
    have := Ex_abs_le cV' cd b1
    rwa [Ex_sub cV' cE continuous_const, Ex_const cV'] at this
  have c2 : 1 / 3 ≤ D := by
    rw [hD, ← Ex_const cV' (1 / 3)]
    refine Ex_mono cV' continuous_const cE fun x => ?_
    have h1 : -1 ≤ G x := by have := (abs_le.1 (hG x)).1; linarith
    have h2 := Real.exp_le_exp.2 h1
    have h3 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    exact h3.trans h2
  have cHG : Continuous fun x => H x * G x := cH.mul cG
  have cHE : Continuous fun x => H x * Real.exp (G x) := cH.mul cE
  have d1 : |Ex V H * D| ≤ 2 * g * M := by
    rw [e1]
    have cd : Continuous fun x => H x * Real.exp (G x) - H x := cHE.sub cH
    have := Ex_abs_le cV' (M := 2 * g * M) cd fun x => by
      rw [show H x * Real.exp (G x) - H x = (Real.exp (G x) - 1) * H x by ring, abs_mul]
      exact mul_le_mul (b1 x) (hH x) (abs_nonneg _) (by linarith)
    rwa [Ex_sub cV' cHE cH, h0, sub_zero] at this
  have d2 : |Ex V H * D| ≤ |Ex V' fun x => H x * G x| + M * g ^ 2 := by
    rw [e1]
    have cd : Continuous fun x => H x * Real.exp (G x) - H x := cHE.sub cH
    have cd' : Continuous fun x => (H x * Real.exp (G x) - H x) - H x * G x := cd.sub cHG
    have := Ex_abs_le cV' (M := M * g ^ 2) cd' fun x => by
      rw [show H x * Real.exp (G x) - H x - H x * G x = H x * (Real.exp (G x) - 1 - G x) by ring,
        abs_mul]
      exact mul_le_mul (hH x) (b2 x) (abs_nonneg _) hM
    rw [Ex_sub cV' cd cHG, Ex_sub cV' cHE cH, h0, sub_zero] at this
    have h2 := abs_sub_abs_le_abs_sub (Ex V' fun x => H x * Real.exp (G x)) (Ex V' fun x => H x * G x)
    linarith
  have hDp : 0 < D := by linarith
  rw [abs_mul, abs_of_pos hDp] at d1 d2
  set a := |Ex V H| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  have f1 : a ≤ 6 * g * M := by nlinarith
  have f2 : a * (1 - D) ≤ a * (2 * g) :=
    mul_le_mul_of_nonneg_left (by have := (abs_le.1 c1).1; linarith) ha0
  have f3 := mul_le_mul_of_nonneg_right f1 (by linarith : 0 ≤ 2 * g)
  nlinarith

/-- The mean of `⟨u, x_o⟩` is linear in `u`. -/
theorem exists_mean {V : (I → S2) → ℝ} (cV : Continuous V) (o : I) :
    ∃ e : ℍ[ℝ], ∀ u : ℍ[ℝ], Ex V (fun x => ⟪u, qt (x o)⟫_ℝ) = ⟪u, e⟫_ℝ := by
  have cq : Continuous fun x : I → S2 => qt (x o) := continuous_qt.comp (continuous_apply o)
  have c0 : Continuous fun x : I → S2 => (qt (x o)).re := Quaternion.continuous_re.comp cq
  have c1 : Continuous fun x : I → S2 => (qt (x o)).imI := Quaternion.continuous_imI.comp cq
  have c2 : Continuous fun x : I → S2 => (qt (x o)).imJ := Quaternion.continuous_imJ.comp cq
  have c3 : Continuous fun x : I → S2 => (qt (x o)).imK := Quaternion.continuous_imK.comp cq
  refine ⟨⟨Ex V fun x => (qt (x o)).re, Ex V fun x => (qt (x o)).imI, Ex V fun x => (qt (x o)).imJ,
    Ex V fun x => (qt (x o)).imK⟩, fun u => ?_⟩
  simp only [inner_eq]
  rw [Ex_add cV (by fun_prop) (by fun_prop), Ex_add cV (by fun_prop) (by fun_prop),
    Ex_add cV (by fun_prop) (by fun_prop), Ex_smul, Ex_smul, Ex_smul, Ex_smul]

/-- Mean deviation of a Lipschitz function of one link. -/
theorem abs_dev {V H : (I → S2) → ℝ} (cV : Continuous V) (cH : Continuous H) {o : I} {L : ℝ}
    (hL : 0 ≤ L) (h : ∀ x y, |H x - H y| ≤ L * dq (x o) (y o)) :
    Ex V (fun x => |H x - Ex V H|) ≤ L := by
  have cq : Continuous fun x : I → S2 => qt (x o) := continuous_qt.comp (continuous_apply o)
  set m := Ex V H with hm
  refine Ex_abs_sq (F := fun x => H x - m) cV (by fun_prop) hL ?_
  obtain ⟨e, he⟩ := exists_mean cV o
  set m2 := Ex V fun x => H x ^ 2 with hm2
  have dqs : ∀ s t : S2, dq s t ^ 2 = 2 - 2 * ⟪qt s, qt t⟫_ℝ := by
    intro s t; unfold dq; rw [norm_sub_sq_real, norm_qt, norm_qt]; ring
  have step : ∀ x, H x ^ 2 - 2 * m * H x + m2 ≤ L ^ 2 * (2 - 2 * ⟪e, qt (x o)⟫_ℝ) := by
    intro x
    have e1 : Ex V (fun y => H y ^ 2 + (-2 * H x) * H y + H x ^ 2) = m2 + (-2 * H x) * m + H x ^ 2 := by
      rw [Ex_add cV (by fun_prop) continuous_const, Ex_add cV (by fun_prop) (by fun_prop), Ex_smul,
        Ex_const cV]
    have e2 : Ex V (fun y => (-2 * L ^ 2) * ⟪qt (x o), qt (y o)⟫_ℝ + 2 * L ^ 2)
        = (-2 * L ^ 2) * ⟪qt (x o), e⟫_ℝ + 2 * L ^ 2 := by
      rw [Ex_add cV (by fun_prop) continuous_const, Ex_smul, Ex_const cV, he]
    have e3 := Ex_mono cV (F := fun y => H y ^ 2 + (-2 * H x) * H y + H x ^ 2)
      (G := fun y => (-2 * L ^ 2) * ⟪qt (x o), qt (y o)⟫_ℝ + 2 * L ^ 2) (by fun_prop) (by fun_prop)
      fun y => by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (h x y) 2
        rw [sq_abs, mul_pow, dqs] at h1
        nlinarith
    rw [e1, e2, real_inner_comm] at e3
    linarith
  have e1 : Ex V (fun x => H x ^ 2 + (-2 * m) * H x + m2) = m2 + (-2 * m) * m + m2 := by
    rw [Ex_add cV (by fun_prop) continuous_const, Ex_add cV (by fun_prop) (by fun_prop), Ex_smul,
      Ex_const cV]
  have e2 : Ex V (fun x => (-2 * L ^ 2) * ⟪e, qt (x o)⟫_ℝ + 2 * L ^ 2)
      = (-2 * L ^ 2) * ⟪e, e⟫_ℝ + 2 * L ^ 2 := by
    rw [Ex_add cV (by fun_prop) continuous_const, Ex_smul, Ex_const cV, he]
  have e3 := Ex_mono cV (F := fun x => H x ^ 2 + (-2 * m) * H x + m2)
    (G := fun x => (-2 * L ^ 2) * ⟪e, qt (x o)⟫_ℝ + 2 * L ^ 2) (by fun_prop) (by fun_prop)
    fun x => by have := step x; linarith
  rw [e1, e2] at e3
  have e4 : Ex V (fun x => (H x - m) ^ 2) = m2 - m ^ 2 := by
    have : (fun x => (H x - m) ^ 2) = fun x => H x ^ 2 + (-2 * m) * H x + m ^ 2 := by
      funext x; ring
    rw [this, Ex_add cV (by fun_prop) continuous_const, Ex_add cV (by fun_prop) (by fun_prop),
      Ex_smul, Ex_const cV]
    ring
  rw [e4]
  have := mul_nonneg (sq_nonneg L) (real_inner_self_nonneg (x := e))
  nlinarith

/-- Bound for the variation of the conditional mean in one plaquette. -/
def om : ℝ := 0.02695

theorem om_bound {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 9 / 20) :
    β * (β / 4 * (5 * vb) + β ^ 2 * (6 + 50 * vb) / 50) ≤ om := by
  have h2 : β ^ 2 ≤ (9 / 20) ^ 2 := pow_le_pow_left₀ hβ hβ1 2
  calc _ ≤ 9 / 20 * ((9 / 20) / 4 * (5 * vb) + (9 / 20) ^ 2 * (6 + 50 * vb) / 50) := by
        unfold vb; gcongr
    _ ≤ om := by unfold vb om; norm_num

/-- **The conditional mean of the coupling in `p₀` is nearly constant.** -/
theorem Tri.Ok.gamma (h : T.Ok) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 9 / 20) {q : P → ℍ[ℝ]}
    (hq : ∀ p, ‖q p‖ ≤ 1) (p0 : P) (z : I → S2) (Δ : ℍ[ℝ]) :
    |Ex (T.potS β q {T.c p0} z) (fun x => β * ⟪qt (x (T.b p0)), T.N p0 (qt (z (T.c p0))) Δ⟫_ℝ)
      - β ^ 2 / 4 * ⟪q p0, Δ⟫_ℝ| ≤ om * ‖Δ‖ := by
  have cq := continuous_qt
  have cN : ∀ p', Continuous fun x : I → S2 => T.N p' (qt (x (T.c p'))) (q p') := fun p' =>
    (h.bil p').cont.comp ((cq.comp (continuous_apply (T.c p'))).prodMk continuous_const)
  have s := h.sys hβ hq {T.c p0} z
  set V := T.potS β q {T.c p0} z with hV
  have cV := s.cV
  set y := T.N p0 (qt (z (T.c p0))) Δ with hy
  have hyn : ‖y‖ = ‖Δ‖ := by rw [hy, (h.bil p0).norm, norm_qt, one_mul]
  set n0 := T.N p0 (qt (z (T.c p0))) (q p0) with hn0
  have hn0n : ‖n0‖ ≤ 1 := by rw [hn0, (h.bil p0).norm, norm_qt, one_mul]; exact hq p0
  let Q : Finset P := (Finset.univ.filter fun p => T.b p = T.b p0).erase p0
  have hQc : (Q.card : ℝ) ≤ 5 := by
    have h1 := h.degb (T.b p0)
    have h2 : Q.card = (Finset.univ.filter fun p => T.b p = T.b p0).card - 1 :=
      Finset.card_erase_of_mem (by simp)
    have : Q.card ≤ 5 := by omega
    exact_mod_cast this
  have hQ : ∀ p ∈ Q, T.b p = T.b p0 ∧ p ≠ p0 ∧ T.c p ≠ T.c p0 := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hp
    have h3 := (Finset.mem_filter.1 h2).2
    exact ⟨h3, h1, fun e => h1 (h.uniq p p0 h3 e)⟩
  let nn : P → (I → S2) → ℍ[ℝ] := fun p x => T.N p (qt (x (T.c p))) (q p)
  let η : (I → S2) → ℍ[ℝ] := fun x => ∑ p ∈ Q, nn p x
  have cη : Continuous η := continuous_finsetSum _ fun p _ => cN p
  let φ : (I → S2) → ℍ[ℝ] := T.fld β q {T.c p0} z (T.b p0)
  have hφ : ∀ x, φ x = β • (n0 + η x) := by
    intro x
    simp only [φ, Tri.fld]
    rw [if_neg (by simpa using h.bc p0 p0)]
    congr 1
    have e : ∑ p, (if T.c p = T.b p0 then T.N' p (qt (pw {T.c p0} z x (T.b p))) (q p) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ => if_neg (h.bc p0 p).symm
    rw [e, add_zero, ← Finset.sum_filter, ← Finset.add_sum_erase _ _ (by simp : p0 ∈ _),
      pw_mem (by simp)]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [pw_notMem (by simpa using (hQ p hp).2.2)]
  have hφn : ∀ x, ‖φ x‖ ≤ 2.7 := fun x =>
    (h.norm_fld_le hβ hq _ z p0 x).trans (by norm_num; linarith)
  have cφ : Continuous φ := s.cφ _
  have cF : Continuous fun x : I → S2 => ⟪y, qt (x (T.b p0))⟫_ℝ := by fun_prop
  -- resample the link `b`
  have r1 : Ex V (fun x => β * ⟪qt (x (T.b p0)), y⟫_ℝ)
      = β * Ex V fun x => sm (φ x) fun s => ⟪y, qt s⟫_ℝ := by
    rw [Ex_smul]; congr 1
    have : (fun x : I → S2 => ⟪qt (x (T.b p0)), y⟫_ℝ) = fun x => ⟪y, qt (x (T.b p0))⟫_ℝ :=
      funext fun x => real_inner_comm _ _
    rw [this, s.site cF (T.b p0)]
    congr 1; funext x; unfold Rs; simp only [update_self]; rfl
  have cS : Continuous fun x => sm (φ x) fun s => ⟪y, qt s⟫_ℝ :=
    continuous_sm cφ (f := fun _ s => ⟪y, qt s⟫_ℝ) (by fun_prop)
  have cφy : Continuous fun x => ⟪φ x, y⟫_ℝ := by fun_prop
  -- first moments
  have m1 : ∀ p ∈ Q, ∀ e : ℍ[ℝ], |Ex V fun x => ⟪e, nn p x⟫_ℝ| ≤ vb * ‖e‖ := by
    intro p hp e
    have e1 : (fun x => ⟪e, nn p x⟫_ℝ) = fun x : I → S2 => ⟪T.N' p e (q p), qt (x (T.c p))⟫_ℝ :=
      funext fun x => h.adj p _ _ _
    rw [e1]
    refine (h.mean_small hβ hβ1 hq (S := {T.c p0}) (fun p' => by simpa using h.bc p' p0) z
      (k := T.c p) (by simpa using (hQ p hp).2.2) (fun p' => h.bc p' p) _).trans ?_
    rw [Finset.card_singleton, (h.bil' p).norm, Nat.cast_one, one_mul]
    have : (0 : ℝ) ≤ vb := by unfold vb; norm_num
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (hq p)) this
  have m2 : ∀ e : ℍ[ℝ], |Ex V fun x => ⟪e, η x⟫_ℝ| ≤ 5 * vb * ‖e‖ := by
    intro e
    simp only [η, inner_sum]
    have cc : ∀ p, Continuous fun x => ⟪e, nn p x⟫_ℝ := fun p => continuous_const.inner (cN p)
    rw [Ex_sum cV Q cc]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p hp =>
      m1 p hp e).trans ?_)
    rw [nsmul_eq_mul]
    have : (0 : ℝ) ≤ vb * ‖e‖ := mul_nonneg (by unfold vb; norm_num) (norm_nonneg _)
    nlinarith
  -- second moment
  have m3 : Ex V (fun x => ‖η x‖ ^ 2) ≤ 5 * (1 + 8 * vb) := by
    have e1 : (fun x => ‖η x‖ ^ 2) = fun x => ∑ l ∈ Q, ∑ k ∈ Q, ⟪nn l x, nn k x⟫_ℝ := by
      funext x
      rw [← real_inner_self_eq_norm_sq]
      simp only [η, sum_inner, inner_sum]
      exact Finset.sum_comm
    have cc : ∀ l k, Continuous fun x => ⟪nn l x, nn k x⟫_ℝ := fun l k => (cN l).inner (cN k)
    rw [e1, Ex_sum cV Q fun l => continuous_finsetSum _ fun k _ => cc l k]
    have hvb : (0 : ℝ) ≤ vb := by unfold vb; norm_num
    have b1 : ∀ l ∈ Q, Ex V (fun x => ∑ k ∈ Q, ⟪nn l x, nn k x⟫_ℝ) ≤ 1 + 8 * vb := by
      intro l hl
      rw [Ex_sum cV Q fun k => cc l k]
      calc _ ≤ ∑ k ∈ Q, (2 * vb + if k = l then 1 - 2 * vb else 0) := by
            refine Finset.sum_le_sum fun k hk => ?_
            split_ifs with hkl
            · subst hkl
              rw [add_sub_cancel, ← Ex_const cV 1]
              refine Ex_mono cV (cc k k) continuous_const fun x => ?_
              rw [real_inner_self_eq_norm_sq]
              have : ‖nn k x‖ ≤ 1 := by
                simp only [nn]; rw [(h.bil k).norm, norm_qt, one_mul]; exact hq k
              exact pow_le_one₀ (norm_nonneg _) this
            · rw [add_zero]
              refine (le_abs_self _).trans (h.pair_small hβ hβ1 hq (p := p0) (k := k) (l := l)
                (fun e => hkl (h.uniq k l ((hQ k hk).1.trans (hQ l hl).1.symm) e)) (hQ k hk).2.2
                (hQ l hl).2.2 z)
        _ = Q.card * (2 * vb) + (1 - 2 * vb) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq' Q l,
              if_pos hl]
        _ ≤ _ := by nlinarith
    refine (Finset.sum_le_card_nsmul _ _ _ b1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hQc (by linarith)
  have m4 : Ex V (fun x => ‖φ x‖ ^ 2) ≤ β ^ 2 * (6 + 50 * vb) := by
    have e1 : (fun x => ‖φ x‖ ^ 2)
        = fun x => β ^ 2 * (2 * ⟪n0, η x⟫_ℝ + ‖η x‖ ^ 2 + ‖n0‖ ^ 2) := by
      funext x
      rw [hφ, norm_smul, mul_pow, norm_add_sq_real, Real.norm_eq_abs, sq_abs]; ring
    rw [e1, Ex_smul, Ex_add cV (by fun_prop) continuous_const, Ex_add cV (by fun_prop) (by fun_prop),
      Ex_smul, Ex_const cV]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg β)
    have a1 := (le_abs_self _).trans (m2 n0)
    have a2 : ‖n0‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hn0n
    have hvb : (0 : ℝ) ≤ 5 * vb := by unfold vb; norm_num
    have a3 := mul_le_mul_of_nonneg_left hn0n hvb
    linarith
  -- the linear approximation
  have k1 : |Ex V (fun x => sm (φ x) fun s => ⟪y, qt s⟫_ℝ) - Ex V (fun x => 1 / 4 * ⟪φ x, y⟫_ℝ)|
      ≤ β ^ 2 * (6 + 50 * vb) / 50 * ‖y‖ := by
    rw [← Ex_sub cV cS (by fun_prop)]
    refine (Ex_abs_le' cV (by fun_prop) (G := fun x => (‖y‖ / 50) * ‖φ x‖ ^ 2) (by fun_prop)
      fun x => ?_).trans ?_
    · have := sm_lin (hφn x) y
      rw [show ⟪φ x, y⟫_ℝ / 4 = 1 / 4 * ⟪φ x, y⟫_ℝ by ring] at this
      linarith
    · rw [Ex_smul]
      have := mul_le_mul_of_nonneg_left m4 (by positivity : 0 ≤ ‖y‖ / 50)
      linarith
  have k2 : Ex V (fun x => 1 / 4 * ⟪φ x, y⟫_ℝ)
      = β / 4 * ⟪q p0, Δ⟫_ℝ + β / 4 * Ex V fun x => ⟪y, η x⟫_ℝ := by
    have e1 : (fun x => 1 / 4 * ⟪φ x, y⟫_ℝ)
        = fun x => β / 4 * ⟪y, η x⟫_ℝ + β / 4 * ⟪q p0, Δ⟫_ℝ := by
      funext x
      rw [hφ, real_inner_smul_left, inner_add_left, hn0, hy, (h.bil p0).inner, norm_qt,
        real_inner_comm (η x)]
      ring
    rw [e1, Ex_add cV (by fun_prop) continuous_const, Ex_smul, Ex_const cV]; ring
  rw [r1]
  have k3 := m2 y
  have k4 : |Ex V (fun x => sm (φ x) fun s => ⟪y, qt s⟫_ℝ) - β / 4 * ⟪q p0, Δ⟫_ℝ|
      ≤ (β / 4 * (5 * vb) + β ^ 2 * (6 + 50 * vb) / 50) * ‖y‖ := by
    rw [k2] at k1
    set A := Ex V (fun x => sm (φ x) fun s => ⟪y, qt s⟫_ℝ)
    set B := Ex V fun x => ⟪y, η x⟫_ℝ
    have a1 : |β / 4 * B| ≤ β / 4 * (5 * vb * ‖y‖) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ β / 4)]
      exact mul_le_mul_of_nonneg_left k3 (by linarith)
    have a2 : A - β / 4 * ⟪q p0, Δ⟫_ℝ
        = (A - (β / 4 * ⟪q p0, Δ⟫_ℝ + β / 4 * B)) + β / 4 * B := by ring
    rw [a2]
    refine (abs_add_le _ _).trans ?_
    linarith
  rw [show β * Ex V (fun x => sm (φ x) fun s => ⟪y, qt s⟫_ℝ) - β ^ 2 / 4 * ⟪q p0, Δ⟫_ℝ
    = β * (Ex V (fun x => sm (φ x) fun s => ⟪y, qt s⟫_ℝ) - β / 4 * ⟪q p0, Δ⟫_ℝ) by ring, abs_mul,
    abs_of_nonneg hβ, ← hyn]
  calc _ ≤ β * ((β / 4 * (5 * vb) + β ^ 2 * (6 + 50 * vb) / 50) * ‖y‖) :=
        mul_le_mul_of_nonneg_left k4 hβ
    _ = β * (β / 4 * (5 * vb) + β ^ 2 * (6 + 50 * vb) / 50) * ‖y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (om_bound hβ hβ1) (norm_nonneg _)

end YangMills.TrackSD
