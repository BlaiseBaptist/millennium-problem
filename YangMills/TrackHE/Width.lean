import YangMills.TrackHE.Series
import YangMills.TrackCN.Main

/-!
# Track HE, part 6: class weights of positive type up to width `1/8`

* `scalar_bound`: the influence constant from the width alone.
* `defect_8`: width at most `1/8` gives defect at most `10⁻³` on every box `L ≥ 4096`. (Track CN: `1/14`, `L ≥ 1024`.)
* `su2ScalingSeed_of_tunedStepAbove_8`: Track ES's reduction with `w ≤ 1/8`, `L₁ ≥ 4096`. `TunedStepAbove` is OPEN.

Strong coupling only. Nothing here concerns the crossover or weak coupling.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B

noncomputable section

namespace YangMills.TrackHE

open TrackF TrackCN TrackBE TrackES TrackTD TrackME
open TrackD (dq dq_nonneg)

variable {f : S2 → ℝ}

/-- A weight of width `κ`, normalised: `f = a (1 + β ht + q)` with `q` small in size and in slope. -/
theorem split_width (hf : Nn f) (cf : IsClass f) (hf0 : ∀ x, 0 < f x) {κ : ℝ} (hκ : 0 ≤ κ) (C : Curv torusSU2 f κ) :
    ∃ (a β K : ℝ) (q : S2 → ℝ), 0 < a ∧ 0 ≤ β ∧ 0 ≤ K ∧ (∀ x, f x = a * (1 + β * ht x + q x)) ∧
      (∀ x, |q x| ≤ 3 / 8 * K) ∧ (∀ x y, |q x - q y| ≤ K / 2 * dq x y) ∧ β + K ≤ κ * (1 + β + 3 / 8 * K) := by
  have ha : 0 < an f 0 := by
    unfold an; simp only [chi_zero, mul_one]
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (s := (Set.univ : Set S2)) ⟨1, trivial⟩ hf.1.continuousOn
    have := integral_mono (integrable_const (f p)) (ic hf.1) fun x => hp (Set.mem_univ x)
    simp at this
    exact (hf0 p).trans_le this
  set a := an f 0 with hadef
  have sD : Summable fun n => an f n * Dn n :=
    summable_of_sum_range_le (c := κ * f 1) (fun n => mul_nonneg (an_nonneg hf n) (Dn_nonneg n)) fun N => width_le hf cf hf0 C N
  have sD2 := (summable_nat_add_iff 2).2 sD
  have s1 := an_summable hf
  have s12 := (summable_nat_add_iff 2).2 s1
  set KK := ∑' n, an f (n + 2) * Dn (n + 2) with hKK
  have KK0 : 0 ≤ KK := tsum_nonneg fun n => mul_nonneg (an_nonneg hf _) (Dn_nonneg _)
  have sx : ∀ x, Summable fun n => an f n * chi n x := fun x => Summable.of_norm_bounded s1 fun n => term_le hf n x
  set qq : S2 → ℝ := fun x => ∑' n, an f (n + 2) * chi (n + 2) x with hqq
  have e : ∀ x, f x = a + 2 * an f 1 * ht x + qq x := fun x => by
    rw [eq_series hf cf x, ← (sx x).sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, chi_zero, chi_one']
    ring
  have q1 : ∀ x, |qq x| ≤ 3 / 8 * KK := fun x => by
    have g := sD2.hasSum.mul_left (3 / 8)
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded g fun n => (term_le hf (n + 2) x).trans ?_
    have := mul_le_mul_of_nonneg_left (Dn_ge (show 2 ≤ n + 2 by omega)) (an_nonneg hf (n + 2))
    linarith
  have q2 : ∀ x y, |qq x - qq y| ≤ KK / 2 * dq x y := fun x y => by
    have g := (sD2.hasSum.mul_left (1 / 2)).mul_right (dq x y)
    rw [show KK / 2 * dq x y = 1 / 2 * KK * dq x y by ring]
    simp only [hqq]
    rw [← ((summable_nat_add_iff 2).2 (sx x)).tsum_sub ((summable_nat_add_iff 2).2 (sx y)), ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded g fun n => ?_
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (an_nonneg hf _)]
    have := mul_le_mul_of_nonneg_left (chi_lip_dq (show 2 ≤ n + 2 by omega) x y) (an_nonneg hf (n + 2))
    linarith
  have w : 2 * an f 1 + KK ≤ κ * f 1 := by
    have h : ∑' n, an f n * Dn n ≤ κ * f 1 := Real.tsum_le_of_sum_range_le
      (fun n => mul_nonneg (an_nonneg hf n) (Dn_nonneg n)) fun N => width_le hf cf hf0 C N
    rw [← sD.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one] at h
    have d0 : Dn 0 = 0 := by simp [Dn]
    have d1 : Dn 1 = 2 := by unfold Dn; norm_num
    rw [d0, d1] at h; linarith
  have w2 : f 1 ≤ a + 2 * an f 1 + 3 / 8 * KK := by
    have := (abs_le.1 (q1 1)).2
    have h := e 1
    rw [ht_one] at h; linarith
  refine ⟨a, 2 * an f 1 / a, KK / a, fun x => qq x / a, ha, div_nonneg (by have := an_nonneg hf 1; linarith) ha.le,
    div_nonneg KK0 ha.le, fun x => ?_, fun x => ?_, fun x y => ?_, ?_⟩
  · rw [e x]; field_simp
  · rw [abs_div, abs_of_pos ha, mul_div_assoc']; exact div_le_div_of_nonneg_right (q1 x) ha.le
  · rw [← sub_div, abs_div, abs_of_pos ha]
    refine (div_le_div_of_nonneg_right (q2 x y) ha.le).trans (le_of_eq ?_); ring
  · have h := w.trans (mul_le_mul_of_nonneg_left w2 hκ)
    have h' := div_le_div_of_nonneg_right h ha.le
    calc _ = (2 * an f 1 + KK) / a := by ring
      _ ≤ _ := h'
      _ = _ := by field_simp

/-- The size of the two parts of the remainder at width `1/8`, as functions of `β`. -/
theorem scalar_bound {β K : ℝ} (hβ : 0 ≤ β) (hK : 0 ≤ K) (h : β + K ≤ 1 / 8 * (1 + β + 3 / 8 * K)) :
    β ≤ 1 / 7 ∧ β + 3 / 8 * K ≤ 1 / 7 ∧
    CC (6 * (3 / 4 * K + 7 / 6 * (β + 3 / 8 * K) ^ 2)) * β + (β * (β + 3 / 8 * K) + K / 2) / (1 - (β + 3 / 8 * K)) ≤ 0.0807 := by
  have hb : β ≤ 1 / 7 := by linarith
  have hK' : K ≤ (8 - 56 * β) / 61 := by linarith
  set z := β + 3 / 8 * K with hz
  have hz0 : 0 ≤ z := by positivity
  have hz' : z ≤ (3 + 40 * β) / 61 := by rw [hz]; linarith
  have hz1 : z ≤ 1 / 7 := by linarith
  refine ⟨hb, hz1, ?_⟩
  set Ω := 6 * (3 / 4 * K + 7 / 6 * z ^ 2) with hΩ
  have hΩ0 : 0 ≤ Ω := by positivity
  have z2 : z ^ 2 ≤ 0.00242 + 0.1261 * β := by
    have := pow_le_pow_left₀ hz0 hz' 2
    nlinarith [mul_nonneg hβ (sub_nonneg.2 hb)]
  have hΩ1 : Ω ≤ 0.6074 - 3.248 * β := by rw [hΩ]; linarith
  have hexp : Real.exp Ω ≤ 1 + 1.377 * Ω := by
    have hΩ2 : Ω ≤ 0.6074 := by linarith
    have a := Real.exp_bound' hΩ0 (by linarith) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at a
    have b2 : Ω * Ω ≤ 0.6074 * Ω := mul_le_mul_of_nonneg_right hΩ2 hΩ0
    have b3 : Ω ^ 3 ≤ 0.6074 ^ 2 * Ω := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΩ0 hΩ2 2) hΩ0
      calc Ω ^ 3 = Ω ^ 2 * Ω := by ring
        _ ≤ _ := this
    have b4 : Ω ^ 4 ≤ 0.6074 ^ 3 * Ω := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΩ0 hΩ2 3) hΩ0
      calc Ω ^ 4 = Ω ^ 3 * Ω := by ring
        _ ≤ _ := this
    norm_num at b2 b3 b4
    nlinarith
  have he0 := eta_nonneg hΩ0
  have he : eta Ω ≤ 0.4182 - 2.2362 * β := by unfold eta; linarith
  have hC : CC Ω ≤ 1 / 4 + 3 / 4 * (0.4182 - 2.2362 * β) + (0.4182 - 2.2362 * β) ^ 2 / 2 := by
    have := pow_le_pow_left₀ he0 he 2
    unfold CC; linarith
  have h1 := mul_le_mul_of_nonneg_right hC hβ
  have hm : 0 < 1 - z := by linarith
  have h2 : (β * z + K / 2) / (1 - z) ≤ (β * ((3 + 40 * β) / 61) + (8 - 56 * β) / 122) / (1 - (3 + 40 * β) / 61) := by
    refine div_le_div₀ (by have : 0 ≤ 8 - 56 * β := by linarith
                           positivity) (by nlinarith [mul_le_mul_of_nonneg_left hz' hβ]) (by linarith) (by linarith)
  have h3 : (β * ((3 + 40 * β) / 61) + (8 - 56 * β) / 122) / (1 - (3 + 40 * β) / 61) ≤
      0.0807 - (1 / 4 + 3 / 4 * (0.4182 - 2.2362 * β) + (0.4182 - 2.2362 * β) ^ 2 / 2) * β := by
    rw [div_le_iff₀ (by linarith)]
    have g := sub_nonneg.2 hb
    nlinarith [sq_nonneg (β - 1 / 14), mul_nonneg hβ g, mul_nonneg hβ (sq_nonneg (β - 1 / 14)),
      mul_nonneg g (sq_nonneg (β - 1 / 14)), mul_nonneg (mul_nonneg hβ g) (sq_nonneg (β - 1 / 14)), mul_nonneg (mul_nonneg hβ g) hβ]
  linarith

/-- **Width at most `1/8`: defect at most `10⁻³` on every box of side at least 4096.** -/
theorem defect_8 (hf0 : ∀ x, 0 < f x) (cf : IsClass f) (hf : Nn f) {κ : ℝ} (hκ : κ ≤ 1 / 8) (C : Curv torusSU2 f κ)
    {L : ℕ} (hL : 4096 ≤ L) : defectW UGroup.su2 f L ≤ 1 / 1000 := by
  obtain ⟨a, β, K, q, ha, hβ, hK, e, q1, q2, w⟩ := split_width hf cf hf0 (by norm_num) (C.mono hκ)
  obtain ⟨b1, z1, hs⟩ := scalar_bound hβ hK w
  set z := β + 3 / 8 * K with hz
  have hz0 : 0 ≤ z := by positivity
  have hm : 0 < 1 - z := by linarith
  set W : S2 → ℝ := fun x => 1 + β * ht x + q x with hW
  have hWz : ∀ x, |W x - 1| ≤ z := fun x => by
    have h1 : |β * ht x| ≤ β := by rw [abs_mul, abs_of_nonneg hβ]; exact mul_le_of_le_one_right hβ (abs_ht_le x)
    have : W x - 1 = β * ht x + q x := by simp only [hW]; ring
    rw [this]; exact (abs_add_le _ _).trans (add_le_add h1 (q1 x))
  have hW1 : ∀ x, 1 - z ≤ W x := fun x => by linarith [(abs_le.1 (hWz x)).1]
  have hW0 : ∀ x, 0 < W x := fun x => hm.trans_le (hW1 x)
  have hr : ∀ x, Real.log (f x) - β * ht x = Real.log a + (Real.log (W x) - β * ht x) := fun x => by
    rw [e x, Real.log_mul ha.ne' (hW0 x).ne']; ring
  set ℓ := (β * z + K / 2) / (1 - z) with hℓ
  have hl0 : 0 ≤ ℓ := by positivity
  have hosc : ∀ x y, (Real.log (f x) - β * ht x) - (Real.log (f y) - β * ht y) ≤ 3 / 4 * K + 7 / 6 * z ^ 2 := fun x y => by
    rw [hr, hr]
    have u1 := Real.log_le_sub_one_of_pos (hW0 x)
    have u2 := Real.one_sub_inv_le_log_of_pos (hW0 y)
    have u3 : W y - 1 - 7 / 6 * z ^ 2 ≤ 1 - (W y)⁻¹ := by
      have e1 : W y - 1 - (1 - (W y)⁻¹) = (W y - 1) ^ 2 / W y := by field_simp [(hW0 y).ne']; try ring
      have e2 : (W y - 1) ^ 2 / W y ≤ z ^ 2 / (6 / 7) :=
        div_le_div₀ (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hWz y) 2) (by norm_num)
          (by linarith [hW1 y])
      have e3 : z ^ 2 / (6 / 7) = 7 / 6 * z ^ 2 := by ring
      linarith
    have v1 : W x - 1 = β * ht x + q x := by simp only [hW]; ring
    have v2 : W y - 1 = β * ht y + q y := by simp only [hW]; ring
    linarith [(abs_le.1 (q1 x)).2, (abs_le.1 (q1 y)).1]
  have hone : ∀ x y, (Real.log (f x) - β * ht x) - (Real.log (f y) - β * ht y) ≤ ℓ * dq x y := fun x y => by
    rw [hr, hr]
    have u1 := Real.log_le_sub_one_of_pos (div_pos (hW0 x) (hW0 y))
    rw [Real.log_div (hW0 x).ne' (hW0 y).ne'] at u1
    have e1 : W x / W y - 1 - β * (ht x - ht y) = (β * (ht x - ht y) * (1 - W y) + (q x - q y)) / W y := by
      have : W x = W y + β * (ht x - ht y) + (q x - q y) := by simp only [hW]; ring
      rw [this]; field_simp [(hW0 y).ne']; ring
    have hd := dq_nonneg x y
    have e2 : β * (ht x - ht y) * (1 - W y) + (q x - q y) ≤ (β * z + K / 2) * dq x y := by
      have a1 : β * (ht x - ht y) * (1 - W y) ≤ β * dq x y * z := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_sub_comm 1]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_ht_sub_le x y) hβ) (hWz y) (abs_nonneg _) (by positivity)
      have a2 := (le_abs_self _).trans (q2 x y)
      linarith
    have e3 : (β * (ht x - ht y) * (1 - W y) + (q x - q y)) / W y ≤ (β * z + K / 2) * dq x y / (1 - z) :=
      (div_le_div_of_nonneg_right e2 (hW0 y).le).trans (div_le_div_of_nonneg_left (by positivity) hm (hW1 y))
    have e4 : ℓ * dq x y = (β * z + K / 2) * dq x y / (1 - z) := by rw [hℓ]; ring
    linarith
  have hlip : ∀ x y, |(Real.log (f x) - β * ht x) - (Real.log (f y) - β * ht y)| ≤ ℓ * dq x y := fun x y => by
    have h1 := hone y x
    have h2 : dq y x = dq x y := by unfold dq; exact norm_sub_rev _ _
    rw [h2] at h1
    rw [abs_le]; exact ⟨by linarith, hone x y⟩
  have hbl : β + ℓ ≤ 0.2222 := by
    have h1 : 1 / 4 ≤ CC (6 * (3 / 4 * K + 7 / 6 * z ^ 2)) := by
      have := eta_nonneg (show 0 ≤ 6 * (3 / 4 * K + 7 / 6 * z ^ 2) by positivity)
      unfold CC; nlinarith [sq_nonneg (eta (6 * (3 / 4 * K + 7 / 6 * z ^ 2)))]
    have := mul_le_mul_of_nonneg_right h1 hβ
    linarith
  refine (le_abs_self _).trans ((near_defect hf.1 hf0 cf hβ (by linarith) hl0 hosc hlip hs (by norm_num) (s := 103 / 100)
    (by norm_num) (by norm_num) (by omega)).trans (le_trans ?_ (er2_le (R := (L - 1) / 2) (by omega))))
  set R := (L - 1) / 2 with hR
  have h1 : (L : ℝ) ≤ 2 * ((R : ℝ) + 1) := by exact_mod_cast (by omega : L ≤ 2 * (R + 1))
  rw [show ((103 / 100 : ℝ))⁻¹ = 100 / 103 by norm_num]
  calc 6 * (2 * (L : ℝ)) ^ 4 * (8 * (β + ℓ) * (100 / 103 : ℝ) ^ (R - 1))
      ≤ 6 * (2 * (2 * ((R : ℝ) + 1))) ^ 4 * (8 * 0.2222 * (100 / 103 : ℝ) ^ (R - 1)) := by gcongr
    _ = (6 * 4 ^ 4 * 8 * 0.2222) * ((R : ℝ) + 1) ^ 4 * (100 / 103 : ℝ) ^ (R - 1) := by ring
    _ ≤ er2 R := by unfold er2; gcongr; norm_num

variable {k₀ : ℕ} {M w δ : ℝ} {L₁ : ℕ}

/-- **T3 from the step inequality for weights wider than `w ≤ 1/8`.** `TunedStepAbove` is open. -/
theorem su2ScalingSeed_of_tunedStepAbove_8 (hM : 0 < M) (hw : 0 < w) (hw1 : w ≤ 1 / 8) (hL₁ : 4096 ≤ L₁)
    (hδ : δ ≤ 0.0385) (h : TunedStepAbove UGroup.su2 torusSU2 k₀ M δ w L₁) : SU2ScalingSeed := by
  have hT : ∀ β, 0 ≤ β → Curv torusSU2 (wilsonW UGroup.su2 β) β := fun β hβ => curv_wilson_su2 hβ
  have hL : (0 : ℝ) < L₁ := by exact_mod_cast (by omega : 0 < L₁)
  have hc := c₀_pos
  have H : ∀ᶠ β in atTop, ∃ L : ℕ, SeedAt UGroup.su2 β L ∧ (L : ℝ) ≤ 32 * L₁ * (2 ^ (k₀ + 1) *
      (2 * c₀) ^ (51 / 121 : ℝ) * Real.exp (3 * M - Psi w - M * Real.log (w / (1 + w)))) * twoLoopLength β := by
    filter_upwards [h, eventually_ge_atTop 1] with β h1 hβ
    have h0 : 0 < β := by linarith
    set N := stop UGroup.su2 torusSU2 k₀ M w β
    have hcp := orbit_cont_pos (G := UGroup.su2) (T := torusSU2) (k₀ := k₀) (M := M) (β := β) N
    have hend : defectW UGroup.su2 (orbit UGroup.su2 torusSU2 k₀ M β N) L₁ ≤ 0.0385 :=
      (defect_8 hcp.2 (orbit_class N) (orbit_nn h0.le N) hw1 (stop_curv hM h0 hw (hT β h0.le)) hL₁).trans
        (by norm_num)
    have hd := defect_of_steps (f := orbit UGroup.su2 torusSU2 k₀ M β) rfl hend h1
    refine ⟨32 * (2 ^ N * L₁), seedAt_of_8 h0.le
      ((show 8 ≤ L₁ by omega).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (hd.trans (max_le le_rfl hδ)), ?_⟩
    have h2 : (2 : ℝ) ^ N ≤ 2 ^ stepsTo k₀ M w β :=
      pow_le_pow_right₀ (by norm_num) (stop_le hM h0 hw (hT β h0.le))
    have := mul_le_mul_of_nonneg_left (h2.trans (two_pow_stepsTo_le (k₀ := k₀) hM hβ hw (by linarith)))
      (show (0 : ℝ) ≤ 32 * L₁ by positivity)
    push_cast
    calc _ = 32 * L₁ * (2 : ℝ) ^ N := by ring
      _ ≤ _ := this
      _ = _ := by ring
  obtain ⟨b, hb⟩ := eventually_atTop.1 H
  exact ⟨_, max b 1, by positivity, by positivity, fun β hβ => hb β ((le_max_left _ _).trans hβ)⟩

end YangMills.TrackHE

#print axioms YangMills.TrackHE.defect_8
#print axioms YangMills.TrackHE.su2ScalingSeed_of_tunedStepAbove_8
