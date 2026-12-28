import YangMills.Target

/-!
# Track E: a lower bound for the defect by one partition function

`J β = ∫ exp(-β (1 - Re tr u / d)) du` is the single-link integral. Every row of the transfer
kernel integrates to at most `J^(3V)`, so the top eigenvalue is at most `J^(3V)`, and

  `log Z(L, 2L, 2L, 2L) - 3 X log J ≤ defect G β L`,   `X = L (2L)³`  (`defect_ge`).

The bound holds for every gauge group, every `β ≥ 0` and every `L ≥ 2`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackE

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

variable {d : ℕ} (G : UGroup d)

/-- The single-link integral. -/
def singleLink (β : ℝ) : ℝ := ∫ u, Real.exp (-β * (1 - reTrG G u / (d : ℝ))) ∂(haarG G)

variable {G}

theorem continuous_link (β : ℝ) :
    Continuous fun u : G.carrier => Real.exp (-β * (1 - reTrG G u / (d : ℝ))) :=
  Real.continuous_exp.comp (continuous_const.mul
    (continuous_const.sub (continuous_reTr.div_const _)))

theorem singleLink_pos {β : ℝ} : 0 < singleLink G β :=
  integral_exp_pos ((continuous_link β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

theorem singleLink_translate (β : ℝ) (a b : G.carrier) :
    ∫ u, Real.exp (-β * (1 - reTrG G (a * u * b) / (d : ℝ))) ∂(haarG G) = singleLink G β := by
  let F : G.carrier → ℝ := fun u => Real.exp (-β * (1 - reTrG G u / (d : ℝ)))
  exact (integral_mul_left_eq_self (μ := haarG G) (fun u => F (u * b)) a).trans
    (integral_mul_right_eq_self (μ := haarG G) F b)

variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem integral_kernel_le {β : ℝ} (hβ : 0 ≤ β) (V : SConfigG G S) :
    ∫ V', kernel β V V' ∂(sHaarG G (S := S)) ≤ singleLink G β ^ Fintype.card (SLink S) := by
  have hcont : Continuous fun p : SConfigG G S × TConfigG G S =>
      Real.exp (-β * tAction V p.1 p.2) := by
    have hT : Continuous fun p : SConfigG G S × TConfigG G S => tAction V p.1 p.2 := by
      unfold tAction tTerm
      refine continuous_finsetSum _ fun e _ => ?_
      have h : Continuous fun p : SConfigG G S × TConfigG G S =>
          p.2 e.1 * p.1 e * (p.2 (sshift e.1 e.2))⁻¹ * (V e)⁻¹ := by fun_prop
      exact continuous_const.sub ((continuous_reTr.comp h).div_const (d : ℝ))
    exact Real.continuous_exp.comp (continuous_const.mul hT)
  have hint : Integrable (fun p : SConfigG G S × TConfigG G S =>
      Real.exp (-β * tAction V p.1 p.2)) ((sHaarG G (S := S)).prod (tHaarG G (S := S))) :=
    Integrable.of_bound hcont.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (by nlinarith [tAction_nonneg V p.1 p.2]))
  have h1 : ∀ V', kernel β V V' ≤ ∫ W, Real.exp (-β * tAction V V' W) ∂(tHaarG G (S := S)) := by
    intro V'
    unfold kernel
    have ha : Real.exp (-(β / 2) * sActionG G V) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sAction_nonneg V])
    have hb : Real.exp (-(β / 2) * sActionG G V') ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sAction_nonneg V'])
    have hc0 := (Real.exp_pos _).le.trans (integral_temporal_bounds hβ V V').1
    exact mul_le_of_le_one_left hc0 (mul_le_one₀ ha (Real.exp_pos _).le hb)
  have hk : Integrable (fun V' => kernel β V V') (sHaarG G (S := S)) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun V' => ?_)
    · exact ((continuous_kernel hβ).comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (kernel_pos hβ V V')]; exact kernel_le_one hβ V V'
  refine (integral_mono hk hint.integral_prod_left h1).trans (le_of_eq ?_)
  rw [integral_integral_swap hint]
  have h2 : ∀ W : TConfigG G S, ∫ V', Real.exp (-β * tAction V V' W) ∂(sHaarG G (S := S)) =
      singleLink G β ^ Fintype.card (SLink S) := by
    intro W
    have : ∀ V' : SConfigG G S, Real.exp (-β * tAction V V' W) =
        ∏ e : SLink S, Real.exp (-β * (1 - reTrG G (W e.1 * V' e *
          ((W (sshift e.1 e.2))⁻¹ * (V e)⁻¹)) / (d : ℝ))) := fun V' => by
      rw [← Real.exp_sum, tAction, Finset.mul_sum]
      simp only [tTerm, mul_assoc]
    simp_rw [this]
    unfold sHaarG
    rw [integral_fintype_prod_eq_prod (fun (e : SLink S) (u : G.carrier) =>
      Real.exp (-β * (1 - reTrG G (W e.1 * u * ((W (sshift e.1 e.2))⁻¹ * (V e)⁻¹)) / (d : ℝ))))]
    simp only [singleLink_translate, Finset.prod_const, Finset.card_univ]
  simp only [h2, integral_const, probReal_univ, one_smul]

theorem kpow_le {β : ℝ} (hβ : 0 ≤ β) : ∀ (m : ℕ) (p : SConfigG G S × SConfigG G S),
    0 ≤ kpowG G (S := S) β m p ∧
      kpowG G (S := S) β m p ≤ (singleLink G β ^ Fintype.card (SLink S)) ^ m := by
  intro m
  induction m with
  | zero => exact fun p => ⟨(kernel_pos hβ _ _).le, by rw [pow_zero]; exact kernel_le_one hβ p.1 p.2⟩
  | succ m ih =>
    rintro ⟨a, b⟩
    have hk : Measurable fun c => kernel β a c :=
      ((continuous_kernel (G := G) (S := S) hβ).comp
        (continuous_const.prodMk continuous_id)).measurable
    have hki : Integrable (fun c => kernel β a c) (sHaarG G (S := S)) :=
      Integrable.of_bound hk.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun c => by
        rw [Real.norm_eq_abs, abs_of_pos (kernel_pos hβ a c)]; exact kernel_le_one hβ a c)
    have hp : Measurable fun c => kpowG G (S := S) β m (c, b) :=
      (measurable_kpow β m).comp (measurable_id.prodMk measurable_const)
    refine ⟨integral_nonneg fun c => mul_nonneg (kernel_pos hβ _ _).le (ih _).1, ?_⟩
    calc kpowG G (S := S) β (m + 1) (a, b)
        = ∫ c, kernel β a c * kpowG G (S := S) β m (c, b) ∂(sHaarG G (S := S)) := rfl
      _ ≤ ∫ c, kernel β a c * (singleLink G β ^ Fintype.card (SLink S)) ^ m
            ∂(sHaarG G (S := S)) := by
          refine integral_mono ?_ (hki.mul_const _) fun c =>
            mul_le_mul_of_nonneg_left (ih _).2 (kernel_pos hβ _ _).le
          refine Integrable.of_bound (hk.mul hp).aestronglyMeasurable
            (1 * (singleLink G β ^ Fintype.card (SLink S)) ^ m)
            (Filter.Eventually.of_forall fun c => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kernel_pos hβ _ _).le (ih _).1)]
          exact mul_le_mul (kernel_le_one hβ _ _) (ih _).2 (ih _).1 zero_le_one
      _ ≤ _ := by
          rw [integral_mul_const, pow_succ, mul_comm]
          exact mul_le_mul_of_nonneg_left (integral_kernel_le hβ a)
            (pow_nonneg (pow_nonneg singleLink_pos.le _) _)

/-- The partition function with `m + 2` time slices is at most `J^(3V(m+1))`. -/
theorem partition_le {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    partitionG G (Site := RTorus (m + 2) S) β ≤
      (singleLink G β ^ Fintype.card (SLink S)) ^ (m + 1) := by
  rw [partition_eq_trace (n := m + 1) hβ]
  have hm : Measurable fun a => kpowG G (S := S) β (m + 1) (a, a) :=
    (measurable_kpow β (m + 1)).comp (measurable_id.prodMk measurable_id)
  have hi : Integrable (fun a => kpowG G (S := S) β (m + 1) (a, a)) (sHaarG G (S := S)) :=
    Integrable.of_bound hm.aestronglyMeasurable
      ((singleLink G β ^ Fintype.card (SLink S)) ^ (m + 1))
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (kpow_le hβ _ _).1]; exact (kpow_le hβ _ _).2)
  refine (integral_mono hi (integrable_const _) fun a => (kpow_le hβ (m + 1) (a, a)).2).trans ?_
  simp

theorem le_of_pow_le {a J : ℝ} (ha : 0 < a) (hJ : 0 < J)
    (h : ∀ m : ℕ, a ^ (m + 2) ≤ J ^ (m + 1)) : a ≤ J := by
  by_contra hc
  push Not at hc
  have h1 : 1 < a / J := (one_lt_div hJ).2 hc
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / a) h1
  have h2 : a * (a / J) ^ (m + 1) ≤ 1 := by
    rw [div_pow, ← mul_div_assoc, div_le_one (by positivity), ← pow_succ']
    exact h m
  have h3 : (a / J) ^ m ≤ (a / J) ^ (m + 1) := pow_le_pow_right₀ h1.le (by omega)
  have h4 : 1 / a < (a / J) ^ (m + 1) := hm.trans_le h3
  rw [div_lt_iff₀ ha] at h4
  linarith

/-- **Lower bound for the defect.** -/
theorem defect_ge {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L) :
    Real.log (ZqG G β ![L, 2 * L, 2 * L, 2 * L]) -
        3 * (L * (2 * L) ^ 3 : ℕ) * Real.log (singleLink G β) ≤ defect G β L := by
  have h2 : 2 ≤ 2 * L := by omega
  obtain ⟨ι, μ, j0, h0, hmax, hpos, hs⟩ := eigen_family (G := G) hβ h2 h2 h2
  have hJ := singleLink_pos (G := G) (β := β)
  haveI : ∀ k, NeZero ((![2 * L, 2 * L, 2 * L] : Fin 3 → ℕ) k) := fun k => by
    fin_cases k <;> exact ⟨by simp; omega⟩
  have hV : Fintype.card (SLink ![2 * L, 2 * L, 2 * L]) = 3 * (2 * L) ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fin.prod_univ_three, Fintype.card_fin]
    simp; ring
  have htop : μ j0 ≤ singleLink G β ^ (3 * (2 * L) ^ 3) := by
    refine le_of_pow_le hpos (by positivity) fun m => ?_
    have h1 := (hs (m + 2) (by omega))
    refine (le_hasSum h1 j0 fun i _ => pow_nonneg (h0 i) _).trans ?_
    rw [vec_cons_eq, ← partition_rtorus_eq_Zq, ← hV]
    exact partition_le hβ m
  have hsL := hs L hL
  have hs2 := hs (2 * L) h2
  have hZ1 : 0 < ZqG G β ![L, 2 * L, 2 * L, 2 * L] :=
    (pow_pos hpos L).trans_le (le_hasSum hsL j0 fun i _ => pow_nonneg (h0 i) _)
  have hZ2 : 0 < ZqG G β ![2 * L, 2 * L, 2 * L, 2 * L] :=
    (pow_pos hpos (2 * L)).trans_le (le_hasSum hs2 j0 fun i _ => pow_nonneg (h0 i) _)
  have hle : ZqG G β ![2 * L, 2 * L, 2 * L, 2 * L] ≤
      μ j0 ^ L * ZqG G β ![L, 2 * L, 2 * L, 2 * L] := by
    refine hasSum_le (fun i => ?_) hs2 (hsL.mul_left (μ j0 ^ L))
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (hmax i) L) (pow_nonneg (h0 i) L)
  have hl := Real.log_le_log hZ2 hle
  rw [Real.log_mul (pow_pos hpos L).ne' hZ1.ne', Real.log_pow] at hl
  have ht := Real.log_le_log hpos htop
  rw [Real.log_pow] at ht
  have hLt := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) L)
  have hd : defect G β L = 2 * Real.log (ZqG G β ![L, 2 * L, 2 * L, 2 * L]) -
      Real.log (ZqG G β ![2 * L, 2 * L, 2 * L, 2 * L]) := rfl
  rw [hd]
  push_cast at hLt ⊢
  linarith

end YangMills.TrackE
