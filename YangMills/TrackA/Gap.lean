import YangMills.TrackA.Purity
import YangMills.TrackA.Operator

/-!
# Track A, part 3: the seed at one scale gives a volume-uniform gap of the transfer operator

Purity (part 1) makes the defect at scale `b ≥ L` at most `2 exp(-b/(100 L))`. Lemma R′
(`R5.lema_R_prime_wilson`), applied to the eigenbasis of the actual operator (part 2), then gives
the gap `1/(100 L) - log 156 / b` on every spatial torus of side `n ≥ 2 b`.

The seed is a hypothesis throughout, except in `gap_strong_coupling`. The consequences of T2 and T3
are conditional on those open targets.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackA

open YangMillsMassGap MeasureTheory

variable {d : ℕ} {G : G5A.UGroup d}

/-- **Master statement.** Seed at `L`, any scale `b ≥ L` with `2 exp(-b/(100 L)) ≤ 0.008`, any
`n ≥ 2 b`: the transfer operator on `(ℤ/n)³` has gap `1/(100 L) - log 156 / b`, and for `t ≥ n`
the partition function is `‖T‖ᵗ` up to an exponentially small relative correction. -/
theorem gap_at_scale {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (h : SeedAt G β L) {b n : ℕ} [NeZero n]
    (hLb : L ≤ b) (hbn : 2 * b ≤ n) (hb : 2 * Real.exp (-((b : ℝ) / (100 * L))) ≤ 0.008) :
    HasGap G hβ n (1 / (100 * L) - Real.log 156 / b) ∧
    ∀ t, n ≤ t →
      0 ≤ R5.FwG G β t n n n - t * Real.log ‖R5.transferOpG G (S := fun _ => n) hβ‖ ∧
      R5.FwG G β t n n n - t * Real.log ‖R5.transferOpG G (S := fun _ => n) hβ‖ ≤
        (1 / 39) * Real.exp (-(1 / (100 * L) - Real.log 156 / b) * t) := by
  have hL := h.1
  have hb2 : 2 ≤ b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hLR : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨ι, B, μ, j0, e, c, h0, hmax, hj0, hpos, hB, hZ, he1, hep, he, hc, hbj⟩ :=
    spectral_data (G := G) (S := fun _ => n) hβ
  have key : ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (R5.ZqG G β ![t, n, n, n]) := by
    intro t ht
    have e1 : (![t, n, n, n] : Fin 4 → ℕ) = Fin.cons t (fun _ => n) := by
      funext i; fin_cases i <;> rfl
    rw [e1]; exact hZ t ht
  set δ := 2 * Real.exp (-((b : ℝ) / (100 * L))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hD : E8.seed0 (R5.FwG G β) b ≤ δ := defect_decay hβ h hLb
  have hr : ∀ j, 0 ≤ R5.exRatio μ j0 j := fun j => by
    unfold R5.exRatio; split_ifs
    · exact le_rfl
    · exact div_nonneg (h0 j) hpos.le
  have hr1 : ∀ j, R5.exRatio μ j0 j ≤ 1 := fun j => by
    unfold R5.exRatio; split_ifs
    · exact zero_le_one
    · exact (div_le_one hpos).2 (hmax j)
  have hs : ∀ t, 2 ≤ t → Summable (fun j => R5.exRatio μ j0 j ^ t) := by
    intro t ht
    refine Summable.of_nonneg_of_le (fun j => pow_nonneg (hr j) t) (fun j => ?_)
      ((key t ht).summable.div_const (μ j0 ^ t))
    unfold R5.exRatio; split_ifs
    · rw [zero_pow (by omega)]; exact div_nonneg (pow_nonneg (h0 j) t) (pow_pos hpos t).le
    · rw [div_pow]
  have hspec : ∀ t, 2 ≤ t → R5.FwG G β t n n n =
      t * Real.log (μ j0) + Real.log (1 + RPrime.X (R5.exRatio μ j0) t) := by
    intro t ht
    unfold R5.FwG
    rw [← (key t ht).tsum_eq]
    exact R5.log_tsum_eq_spectral h0 hpos (by omega) (key t ht).summable
  obtain ⟨hi, k, -, hkn, -, hX⟩ := R5.lema_R_prime_wilson hβ hb2 hbn hδ0 hb hD
    (by rw [seed1_eq]; exact hD) (by rw [seed2_eq]; exact hD) (by rw [seed3_eq]; exact hD)
    hr hr1 hs hspec
  -- the rate
  set m : ℝ := 1 / (100 * L) - Real.log 156 / b with hm
  have hlog : Real.log (78 * δ) = -(m * b) := by
    have e1 : 78 * δ = 156 * Real.exp (-((b : ℝ) / (100 * L))) := by rw [hδ]; ring
    rw [e1, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, hm]
    field_simp; ring
  have h78 : 78 * δ = Real.exp (-m) ^ b := by
    rw [← Real.exp_log (by positivity : 0 < 78 * δ), hlog, ← Real.exp_nat_mul]
    congr 1; ring
  constructor
  · refine ⟨hj0 ▸ hpos, e, he1, hep, he, fun f hf => ?_⟩
    refine norm_le_of_eigenbasis _ (R5.transferOp_isSymmetric hβ) B μ h0 hB j0 (by positivity)
      (fun i hij => ?_) (by rw [hbj, inner_smul_left, hf, mul_zero])
    have h1 := hi i
    rw [h78] at h1
    have h2 := (pow_le_pow_iff_left₀ (hr i) (Real.exp_pos _).le (by omega : b ≠ 0)).1 h1
    unfold R5.exRatio at h2
    rw [if_neg hij, div_le_iff₀ hpos] at h2
    rwa [← hj0]
  · intro t ht
    have hx0 := RPrime.X_nonneg hr t
    rw [hspec t (by omega), hj0, add_sub_cancel_left]
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + RPrime.X (R5.exRatio μ j0) t)
    have h2 := hX t (hkn.trans ht)
    have e2 : -(-Real.log (78 * δ)) * (t : ℝ) / b = -m * t := by
      rw [hlog]; field_simp
    rw [e2] at h2
    linarith

lemma log_156_le : Real.log 156 ≤ 5.5 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 5.5 = Real.exp 1 ^ 5 * Real.exp 0.5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h3 : (1.5 : ℝ) ≤ Real.exp 0.5 := by
    have := Real.add_one_le_exp (0.5 : ℝ); linarith
  have h4 : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  rw [h2]
  nlinarith [Real.exp_pos (0.5 : ℝ)]

lemma small_defect {L b : ℕ} (hL : 0 < L) (hb : 1100 * L ≤ b) :
    2 * Real.exp (-((b : ℝ) / (100 * L))) ≤ 0.008 := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hbR : (1100 : ℝ) * L ≤ b := by exact_mod_cast hb
  have h1 : (11 : ℝ) ≤ b / (100 * L) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h2 : (2.7 : ℝ) ^ 11 ≤ Real.exp 11 := by
    have := Real.exp_one_gt_d9
    calc (2.7 : ℝ) ^ 11 ≤ Real.exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num) (by linarith) 11
      _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp (-((b : ℝ) / (100 * L))) ≤ (Real.exp 11)⁻¹ := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
  have h4 : (Real.exp 11)⁻¹ ≤ ((2.7 : ℝ) ^ 11)⁻¹ := inv_anti₀ (by positivity) h2
  have h5 : ((2.7 : ℝ) ^ 11)⁻¹ ≤ 0.004 := by norm_num
  linarith

/-- **Seed ⟹ volume-uniform gap.** For every `n ≥ 2200 L` the transfer operator on `(ℤ/n)³` has
gap at least `1/(200 L)`. -/
theorem gap_of_seed {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (h : SeedAt G β L) {n : ℕ} [NeZero n]
    (hn : 2200 * L ≤ n) : HasGap G hβ n (1 / (200 * L)) := by
  have hL := h.1
  have hLR : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine (gap_at_scale hβ h (b := 1100 * L) (by omega) (by omega)
    (small_defect (by omega) le_rfl)).1.mono ?_
  have h1 : Real.log 156 / ((1100 * L : ℕ) : ℝ) ≤ 5.5 / (1100 * L) := by
    push_cast; exact div_le_div_of_nonneg_right log_156_le (by positivity)
  have e : (1 : ℝ) / (100 * L) - 5.5 / (1100 * L) = 1 / (200 * L) := by field_simp; norm_num
  linarith

/-- **Asymptotic rate.** Any `m < 1/(100 L)` is a gap on all sufficiently large tori. -/
theorem gap_of_seed_asymptotic {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (h : SeedAt G β L) {m : ℝ}
    (hm : m < 1 / (100 * L)) : ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → HasGap G hβ n m := by
  have hL := h.1
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.log 156 / (1 / (100 * L) - m))
  have hgap : 0 < 1 / (100 * (L : ℝ)) - m := by linarith
  set b := max M (1100 * L) with hbdef
  have hb1 : 1100 * L ≤ b := le_max_right _ _
  have hbM : (M : ℝ) ≤ b := by exact_mod_cast le_max_left _ _
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  refine ⟨2 * b, fun n _ hn => (gap_at_scale hβ h (b := b) (by omega) hn
    (small_defect (by omega) hb1)).1.mono ?_⟩
  have h1 : Real.log 156 / b ≤ 1 / (100 * L) - m := by
    rw [div_le_iff₀ hbR]
    rw [div_lt_iff₀ hgap] at hM
    nlinarith
  linarith

/-- With the finite-volume gap on the small tori, the seed gives one positive gap for **all** `n`. -/
theorem uniform_gap_of_seed {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (h : SeedAt G β L) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) [NeZero n], HasGap G hβ n m := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast (by have := h.1; omega : 0 < L)
  have small : ∀ N : ℕ, ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) [NeZero n], n < N → HasGap G hβ n m := by
    intro N
    induction N with
    | zero => exact ⟨1, one_pos, fun n _ hn => absurd hn (Nat.not_lt_zero n)⟩
    | succ N ih =>
      obtain ⟨m, hm, H⟩ := ih
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact ⟨m, hm, fun n inst hn => absurd inst.out (by omega)⟩
      · haveI : NeZero N := ⟨hN.ne'⟩
        obtain ⟨m', hm', H'⟩ := hasGap_finite (G := G) hβ N
        refine ⟨min m m', lt_min hm hm', fun n _ hn => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h1 | rfl
        · exact (H n h1).mono (min_le_left _ _)
        · exact H'.mono (min_le_right _ _)
  obtain ⟨m, hm, H⟩ := small (2200 * L)
  refine ⟨min m (1 / (200 * L)), lt_min hm (by positivity), fun n _ => ?_⟩
  rcases lt_or_ge n (2200 * L) with h1 | h1
  · exact (H n h1).mono (min_le_left _ _)
  · exact (gap_of_seed hβ h h1).mono (min_le_right _ _)

/-- **T2 ⟹** at every `β ≥ 0` the SU(2) transfer operators have one positive gap for all volumes. -/
theorem uniform_gap_of_T2 (h : SU2AllCouplings) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) [NeZero n], HasGap G5A.UGroup.su2 hβ n m := by
  obtain ⟨L, hL⟩ := h β hβ
  exact uniform_gap_of_seed hβ hL

/-- **T3 ⟹** for `β ≥ β₀` the SU(2) gap is at least `c / twoLoopLength β`, on every spatial torus
of side at least `C * twoLoopLength β`; `c`, `C`, `β₀` do not depend on `β` or `n`. -/
theorem scaling_gap_of_T3 (h : SU2ScalingSeed) :
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β →
      ∀ (n : ℕ) [NeZero n], C * twoLoopLength β ≤ n →
        HasGap G5A.UGroup.su2 hβ n (c / twoLoopLength β) := by
  obtain ⟨K, β₀, hK, hβ₀, H⟩ := h
  refine ⟨1 / (200 * K), 2200 * K, β₀, by positivity, by positivity, hβ₀,
    fun β hβ hb n _ hn => ?_⟩
  obtain ⟨L, hL, hLK⟩ := H β hb
  have hLR : (0 : ℝ) < L := by exact_mod_cast (by have := hL.1; omega : 0 < L)
  have hn' : 2200 * L ≤ n := by
    have : (2200 : ℝ) * L ≤ n := by linarith
    exact_mod_cast this
  refine (gap_of_seed hβ hL hn').mono ?_
  rw [div_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **Unconditional instance** (so the hypotheses above are not vacuous): for every gauge group and
`0 ≤ β ≤ 1/100`, one positive gap for all volumes. The seed is `Dob.Seed.seed0_strong`. -/
theorem gap_strong_coupling {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 100) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) [NeZero n], HasGap G hβ n m :=
  uniform_gap_of_seed hβ (L := 512)
    ⟨by norm_num, ((le_abs_self _).trans (Dob.Seed.seed0_strong hβ hβ1)).trans (by norm_num)⟩

end YangMills.TrackA

#print axioms YangMills.TrackA.gap_at_scale
#print axioms YangMills.TrackA.gap_of_seed
#print axioms YangMills.TrackA.gap_of_seed_asymptotic
#print axioms YangMills.TrackA.uniform_gap_of_seed
#print axioms YangMills.TrackA.uniform_gap_of_T2
#print axioms YangMills.TrackA.scaling_gap_of_T3
#print axioms YangMills.TrackA.gap_strong_coupling
