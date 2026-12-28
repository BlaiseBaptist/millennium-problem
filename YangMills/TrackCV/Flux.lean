import YangMills.TrackCV.Seed
import YangMills.TrackBF.Seed

/-!
# Track CV, part 3: ℤ₂ has no uniform gap for `β ≥ 1`, and which states are responsible

For every group containing `-1`, a gap on `(ℤ/n)³` forces every temporal twist ratio
`Z_twist / Z` on `T × n³` to 1 once `T ≫ n³ / m` (`twist_of_gap`). For ℤ₂ the Peierls bound of
Track BF keeps all seven twist ratios near 0 for `T` up to `exp(c n)`, so the seven electric flux
sectors weigh as much as the neutral one (`z2_sector`) and the gap closes
(`z2_not_uniformGap`). No ultraviolet hypothesis is used.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackCV

open YangMillsMassGap MeasureTheory YangMills.TrackA YangMills.TrackH YangMills.TrackBF
open YangMillsMassGap.R5 (QTorus ZqG)
open YangMills.TrackE (z2)

variable {d : ℕ} {G : G5A.UGroup d}

/-! ## Every group with `-1` -/

/-- The neutral sector has weight at least `exp(-slab)`. -/
theorem neutral_ge (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β)
    {T n : ℕ} (hT : 2 ≤ T) (hn : 0 < n) :
    Real.exp (-slab G β T n) * ZqG G β ![T, n, n, n] ≤ Zsec G β ![T, n, n, n] 0 := by
  have p1 : 0 < ZqG G β ![T, n, n, n] :=
    ((TrackJ.wilson_wilsonLike G).elementary T n n n).2.1 β
  have p2 : 0 < ZqG G β ![2 * T, n, n, n] :=
    ((TrackJ.wilson_wilsonLike G).elementary (2 * T) n n n).2.1 β
  have h1 : ZqG G β ![2 * T, n, n, n] ≤
      Zsec G β ![T, n, n, n] 0 * ZqG G β ![T, n, n, n] := by
    rw [← sum_Zsec, ← sum_Zsec β ![T, n, n, n], Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => (Zsec_double h hβ hT hn hn hn e).1.trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (Zsec_le_neutral hβ _ e) (Zsec_nonneg h hβ hT hn hn hn e)
  have e : Real.exp (-slab G β T n) =
      ZqG G β ![2 * T, n, n, n] / ZqG G β ![T, n, n, n] ^ 2 := by
    unfold slab R5.FwG
    rw [neg_sub, Real.exp_sub, Real.exp_log p2]
    congr 1
    rw [two_mul, Real.exp_add, Real.exp_log p1, sq]
  rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc _ ≤ Zsec G β ![T, n, n, n] 0 * ZqG G β ![T, n, n, n] * ZqG G β ![T, n, n, n] :=
        mul_le_mul_of_nonneg_right h1 p1.le
    _ = _ := by ring

/-- `Z_twist(m) ≥ (1 - 2 slab) Z`. -/
theorem twist_ge (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β)
    {T n : ℕ} (hT : 2 ≤ T) (hn : 0 < n) (m : K3) :
    (1 - 2 * slab G β T n) * ZqG G β ![T, n, n, n] ≤ Ztw G β ![T, n, n, n] m := by
  have p1 : 0 < ZqG G β ![T, n, n, n] :=
    ((TrackJ.wilson_wilsonLike G).elementary T n n n).2.1 β
  have h1 := neutral_ge h hβ hT hn
  have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-slab G β T n)) p1.le
  have h3 : 2 * Zsec G β ![T, n, n, n] 0 - ZqG G β ![T, n, n, n] ≤ Ztw G β ![T, n, n, n] m := by
    rw [Ztw_eq_sum, ← sum_Zsec, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K3)),
      ← Finset.add_sum_erase _ (fun e => chi e m * _) (Finset.mem_univ (0 : K3)), chi_zero_left]
    have : -∑ e ∈ Finset.univ.erase (0 : K3), Zsec G β ![T, n, n, n] e ≤
        ∑ e ∈ Finset.univ.erase (0 : K3), chi e m * Zsec G β ![T, n, n, n] e := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have a := Zsec_nonneg h hβ hT hn hn hn e
      have b := (abs_le.1 (abs_chi e m).le).1
      nlinarith
    linarith
  nlinarith

/-- **A gap costs the twist nothing at long times.** This is what ℤ₂ violates, and what SU(2)
must satisfy if it has a uniform gap. -/
theorem twist_of_gap (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} [NeZero n] {μ : ℝ} (hg : HasGap G hβ n μ) {T : ℕ} (hT : 2 ≤ T) (m : K3) :
    (1 - 4 * Real.exp (48 * β * (n : ℝ) ^ 3 - μ * ((T : ℝ) - 2))) * ZqG G β ![T, n, n, n] ≤
      Ztw G β ![T, n, n, n] m := by
  have p1 : 0 < ZqG G β ![T, n, n, n] :=
    ((TrackJ.wilson_wilsonLike G).elementary T n n n).2.1 β
  refine le_trans (mul_le_mul_of_nonneg_right ?_ p1.le)
    (twist_ge h hβ hT (Nat.pos_of_ne_zero (NeZero.ne n)) m)
  linarith [slab_elongated hβ hg hT]

/-! ## ℤ₂ -/

/-- Peierls parameter of `T × n³`. -/
def peierls (β : ℝ) (T n : ℕ) : ℝ := T * (n : ℝ) ^ 3 * (6 * Real.exp (-(2 * β))) ^ n

/-- Track BF's Peierls bound on `T × n³`, any time extent. -/
theorem z2_twist_le {m : K3} (hm : m ≠ 0) {β : ℝ} (hβ : 0 ≤ β) {T n : ℕ} (hT : 1 ≤ T)
    (hn : 1 ≤ n) : Ztw z2 β ![T, n, n, n] m ≤ peierls β T n * ZqG z2 β ![T, n, n, n] := by
  have hN : ∀ μ, 0 < (![T, n, n, n] : Fin 4 → ℕ) μ := fun μ => by
    fin_cases μ <;> simp <;> omega
  haveI : ∀ μ, NeZero ((![T, n, n, n] : Fin 4 → ℕ) μ) := fun μ => ⟨(hN μ).ne'⟩
  obtain ⟨k, hk⟩ : ∃ k, m k = 1 := by
    by_contra hc
    push Not at hc
    exact hm (funext fun k => (z_cases (m k)).resolve_right (hc k))
  have hperm := Ztw_perm β ![T, n, n, n] hN k m
  have hbox : (![T, n, n, n] : Fin 4 → ℕ) ∘ Equiv.swap (0 : Fin 3).succ k.succ = ![T, n, n, n] := by
    funext μ; fin_cases k <;> fin_cases μ <;> rfl
  rw [hbox] at hperm
  have hc : (Fintype.card (QTorus ![T, n, n, n]) : ℝ) = T * (n : ℝ) ^ 3 := by
    simp only [Fintype.card_pi, ZMod.card, Fin.prod_univ_four]
    simp
    ring
  have h3 := Sw_peierls (N := ![T, n, n, n]) (m := m ∘ Equiv.swap 0 k) (by simp [hk]) hβ
  rw [hc] at h3
  have h0 : st ![T, n, n, n] 0 = 0 := by simp [st, stack]
  rw [← hperm, ← Ztw_zero, Ztw_z2, Ztw_z2, h0]
  have hp : (0 : ℝ) < ((2 : ℝ) ^ (4 * Fintype.card (QTorus ![T, n, n, n])))⁻¹ := by positivity
  calc _ ≤ _ := mul_le_mul_of_nonneg_left h3 hp.le
    _ = _ := by unfold peierls; show _ = _; simp only [Matrix.cons_val]; ring

/-- **The responsible states**: each of the eight electric flux sectors of ℤ₂ carries at least
`(1 - 7 ε) / 8` of the partition function of `T × n³`, `ε = T n³ (6 e^{-2β})ⁿ`. -/
theorem z2_sector {β : ℝ} (hβ : 0 ≤ β) {T n : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n) (e : K3) :
    (1 - 7 * peierls β T n) / 8 * ZqG z2 β ![T, n, n, n] ≤ Zsec z2 β ![T, n, n, n] e := by
  unfold Zsec
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K3)), chi_zero_right, Ztw_zero, one_mul]
  have h2 : ∑ m ∈ Finset.univ.erase (0 : K3), -(peierls β T n * ZqG z2 β ![T, n, n, n]) ≤
      ∑ m ∈ Finset.univ.erase (0 : K3), chi e m * Ztw z2 β ![T, n, n, n] m := by
    refine Finset.sum_le_sum fun m hm => ?_
    have a := z2_twist_le (Finset.ne_of_mem_erase hm) hβ hT hn
    have b := (abs_le.1 (abs_chi e m).le).1
    have c := (Ztw_pos (G := z2) hβ ![T, n, n, n] m).le
    nlinarith
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_K3,
    nsmul_eq_mul, show ((8 - 1 : ℕ) : ℝ) = 7 by norm_num] at h2
  linarith

/-- A ℤ₂ gap `m` on `(ℤ/n)³` is at most of order `n³ / T` for every `T` with small Peierls
parameter, so for `T` up to `exp(c n)`. -/
theorem z2_gap_le {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} [NeZero n] {m : ℝ} (hg : HasGap z2 hβ n m)
    {T : ℕ} (hT : 2 ≤ T) (hP : peierls β T n ≤ 1 / 4) :
    m * ((T : ℝ) - 2) ≤ 48 * β * (n : ℝ) ^ 3 + 2 := by
  by_contra hc
  push Not at hc
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have p1 : 0 < ZqG z2 β ![T, n, n, n] :=
    ((TrackJ.wilson_wilsonLike z2).elementary T n n n).2.1 β
  have h1 := twist_of_gap neg_one_mem_z2 hβ hg hT (fun _ => 1)
  have h2 := z2_twist_le (m := fun _ => 1) (fun h => one_ne_zero (congrFun h 0)) hβ
    (by omega : 1 ≤ T) hn
  have h3 := le_of_mul_le_mul_right (h1.trans h2) p1
  have h4 : Real.exp (48 * β * (n : ℝ) ^ 3 - m * ((T : ℝ) - 2)) ≤ Real.exp (-2) :=
    Real.exp_le_exp.2 (by linarith)
  have h5 : Real.exp (-2) < 3 / 16 := by
    have h6 : (2.7 : ℝ) ^ 2 ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      calc (2.7 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h6).trans_lt (by norm_num)
  linarith

/-- **ℤ₂ has no uniform gap for `β ≥ 1`.** No hypothesis. -/
theorem z2_not_uniformGap {β : ℝ} (hβ : 0 ≤ β) (h1 : 1 ≤ β) : ¬ UniformGap z2 hβ := by
  rintro ⟨m, hm, hg⟩
  have hq : 6 * Real.exp (-(2 * β)) ≤ 5 / 6 := by
    have h6 : (2.7 : ℝ) ^ 2 ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      calc (2.7 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    have h7 : Real.exp (-(2 * β)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg 2] at h7
    have h8 := inv_anti₀ (by norm_num) h6
    have h9 : ((2.7 : ℝ) ^ 2)⁻¹ ≤ 5 / 36 := by norm_num
    linarith
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one 7
    (by rw [abs_of_pos (by norm_num)]; norm_num : |(5 / 6 : ℝ)| < 1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually_le_const (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨A, hA⟩ := exists_nat_gt ((48 * β + 2 + 2 * m) / m)
  set n := N + A + 2 with hn
  haveI : NeZero n := ⟨by omega⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hP : peierls β (n ^ 4) n ≤ 1 / 4 := by
    refine le_trans ?_ (hN n (by omega))
    unfold peierls
    push_cast
    calc (n : ℝ) ^ 4 * (n : ℝ) ^ 3 * (6 * Real.exp (-(2 * β))) ^ n
        ≤ (n : ℝ) ^ 4 * (n : ℝ) ^ 3 * (5 / 6) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq n) (by positivity)
      _ = _ := by ring
  have hT : 2 ≤ n ^ 4 := (by omega : 2 ≤ n).trans (Nat.le_self_pow (by norm_num) n)
  have key := z2_gap_le hβ (hg n) hT hP
  push_cast at key
  rw [div_lt_iff₀ hm] at hA
  have hAn : (A : ℝ) ≤ n := by exact_mod_cast (by omega : A ≤ n)
  have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hnR
  have h4 : 48 * β + 2 + 2 * m < n * m := hA.trans_le (mul_le_mul_of_nonneg_right hAn hm.le)
  have h5 := mul_lt_mul_of_pos_right h4 (by linarith : (0 : ℝ) < (n : ℝ) ^ 3)
  have e : m * ((n : ℝ) ^ 4 - 2) = n * m * (n : ℝ) ^ 3 - 2 * m := by ring
  rw [e] at key
  nlinarith

end YangMills.TrackCV

#print axioms YangMills.TrackCV.twist_of_gap
#print axioms YangMills.TrackCV.z2_sector
#print axioms YangMills.TrackCV.z2_gap_le
#print axioms YangMills.TrackCV.z2_not_uniformGap
