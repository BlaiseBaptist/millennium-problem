import YangMills.TrackSF.Flow

/-!
# Track TS, part 1: what the proof of T3 needs from `TwoSpacing`

`Carry G A L₀ e`: for arbitrarily large reference couplings `βr`, and for the ONE box `2^⌊A βr⌋ L₀` that the
decimation argument supplies there, some box of bounded physical size passes at all large `β`, up to an additive
error `e`. The physical size may depend on `βr` in any way, `e` need not be small in the spacing, and only an upper
bound counts.

* `su2ScalingSeed_of_oneStep_carry`: `OneStep` and `Carry` give T3. Both are open for SU(2).
* `carry_of_twoSpacing`: `TwoSpacing` gives `Carry`.
* `carry_of_scalingSeed`, `carry_iff`: T3 gives `Carry`; so, given `OneStep`, `Carry` is equivalent to T3.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMills.TrackME YangMills.TrackSF

namespace YangMills.TrackTS

/-- The side of the box that the decimation argument supplies at the coupling `β`. -/
def side (A : ℝ) (L₀ : ℕ) (β : ℝ) : ℕ := 2 ^ ⌊A * β⌋₊ * L₀

/-- **OPEN for SU(2) (ultraviolet).** The weakest form of the two-spacing comparison. -/
def Carry {d : ℕ} (G : UGroup d) (A : ℝ) (L₀ : ℕ) (e : ℝ) : Prop :=
  ∃ᶠ βr in atTop, ∃ K : ℝ, 0 < K ∧ ∀ᶠ β in atTop, ∃ L' : ℕ, 8 ≤ L' ∧
    (L' : ℝ) ≤ K * twoLoopLength β ∧
    defect G β L' ≤ max (defect G βr (side A L₀ βr) + e) 0.0385

/-- A box of side `≥ 8` and bounded physical size with defect `≤ 0.0385` at all large `β` is T3. -/
theorem su2ScalingSeed_of_eventually {K : ℝ} (hK : 0 < K)
    (h : ∀ᶠ β in atTop, ∃ L : ℕ, 8 ≤ L ∧ (L : ℝ) ≤ K * twoLoopLength β ∧
      defect UGroup.su2 β L ≤ 0.0385) : SU2ScalingSeed := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 h
  refine ⟨32 * K, max b 1, by positivity, by positivity, fun β hβ => ?_⟩
  obtain ⟨L, hL, hLK, hd⟩ := hb β ((le_max_left _ _).trans hβ)
  have h0 : (0 : ℝ) ≤ β := by linarith [(le_max_right b 1).trans hβ]
  exact ⟨32 * L, seedAt_of_8 h0 hL hd, by push_cast; linarith⟩

/-- **T3 from `OneStep` and `Carry`**, both open. No condition links `A` to the two-loop exponent. -/
theorem su2ScalingSeed_of_oneStep_carry {δ A e : ℝ} {L₀ : ℕ} (hA : 4 < A) (he : e < 0.0385)
    (hδ : δ + e ≤ 0.0385) (h1 : OneStep δ L₀ A) (h2 : Carry UGroup.su2 A L₀ e) :
    SU2ScalingSeed := by
  have hd := defect_le_of_oneStep (by linarith) h1
    (sharpFlow hA (show (0 : ℝ) < 0.0385 - e by linarith) L₀)
  obtain ⟨βr, ⟨K, hK, H⟩, hr⟩ := (h2.and_eventually hd).exists
  refine su2ScalingSeed_of_eventually hK (H.mono fun β ⟨L', h8, hL', hD⟩ => ⟨L', h8, hL', ?_⟩)
  refine hD.trans (max_le ?_ le_rfl)
  have := hr.trans (max_le le_rfl (show δ ≤ 0.0385 - e by linarith))
  unfold side; linarith

/-- T3 gives `Carry`, for every rate, box and error. -/
theorem carry_of_scalingSeed (h : SU2ScalingSeed) (A : ℝ) (L₀ : ℕ) (e : ℝ) :
    Carry UGroup.su2 A L₀ e := by
  obtain ⟨K, β₀, hK, hβ₀, H⟩ := h
  refine Eventually.frequently (Eventually.of_forall fun βr => ⟨500 * K, by positivity, ?_⟩)
  filter_upwards [eventually_ge_atTop β₀] with β hβ
  obtain ⟨L, hs, hLK⟩ := H β hβ
  have h256 := hs.1
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨500 * L, by omega, by push_cast; linarith, le_trans ?_ (le_max_right _ _)⟩
  refine (TrackA.defect_decay (hβ₀.le.trans hβ) hs (S := 500 * L) (by omega)).trans ?_
  have e5 : -(((500 * L : ℕ) : ℝ) / (100 * L)) = -5 := by push_cast; field_simp; norm_num
  rw [e5, Real.exp_neg]
  have h5 : (2.7 : ℝ) ^ 5 ≤ Real.exp 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
  have : (Real.exp 5)⁻¹ ≤ ((2.7 : ℝ) ^ 5)⁻¹ := inv_anti₀ (by norm_num) h5
  refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num)

/-- **Given `OneStep`, `Carry` is exactly T3.** So nothing weaker can be paired with `OneStep`. -/
theorem carry_iff {δ A e : ℝ} {L₀ : ℕ} (hA : 4 < A) (he : e < 0.0385) (hδ : δ + e ≤ 0.0385)
    (h1 : OneStep δ L₀ A) : Carry UGroup.su2 A L₀ e ↔ SU2ScalingSeed :=
  ⟨su2ScalingSeed_of_oneStep_carry hA he hδ h1, fun h => carry_of_scalingSeed h A L₀ e⟩

/-! ## The size of the reference box -/

theorem two_pow_floor (x : ℝ) : ((2 ^ ⌊x⌋₊ : ℕ) : ℝ) = Real.exp (⌊x⌋₊ * Real.log 2) := by
  push_cast; rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- The box lies between `ξ` and `ξ^s` when `c₀ < A log 2 < s c₀`. -/
theorem side_bounds {A s : ℝ} {L₀ : ℕ} (hL₀ : 1 ≤ L₀) (hs : 0 < s)
    (hlo : c₀ < A * Real.log 2) (hhi : A * Real.log 2 < s * c₀) :
    ∀ᶠ β in atTop, twoLoopLength β ≤ side A L₀ β ∧ (side A L₀ β : ℝ) ≤ twoLoopLength β ^ s := by
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast hL₀
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := pos_of_mul_pos_left (c₀_pos.trans hlo) hl2.le
  filter_upwards [eventually_gt_atTop 0, eventually_exp_le (M := Real.log L₀) hs hhi,
    eventually_le_exp (M := Real.log 2) hlo] with β hβ hup hdn
  have hfl := Nat.floor_le (show 0 ≤ A * β by positivity)
  have hfl' := Nat.lt_floor_add_one (A * β)
  unfold side
  rw [Nat.cast_mul, two_pow_floor]
  constructor
  · refine hdn.trans (le_trans (Real.exp_le_exp.2 ?_)
      (le_mul_of_one_le_right (Real.exp_pos _).le (by exact_mod_cast hL₀)))
    nlinarith
  · refine le_trans ?_ hup
    rw [Real.exp_add, Real.exp_log hL, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hL.le
    nlinarith

/-- If `c₀ < A log 2 < (1 + α/4) c₀`, an error `C (L/ξ)⁴ ξ^(-α)` on the reference box tends to `0`. -/
theorem tendsto_box_error {A C α : ℝ} {L₀ : ℕ} (hL₀ : 1 ≤ L₀) (hC : 0 ≤ C)
    (hlo : c₀ < A * Real.log 2) (hhi : A * Real.log 2 < (1 + α / 4) * c₀) :
    Tendsto (fun β => C * (side A L₀ β / twoLoopLength β) ^ (4 : ℝ) * twoLoopLength β ^ (-α))
      atTop (𝓝 0) := by
  have hc := c₀_pos
  obtain ⟨s, hs1, hs2⟩ := exists_between ((div_lt_iff₀ hc).2 hhi)
  have hs0 : 0 < s := lt_trans (div_pos (hc.trans hlo) hc) hs1
  have hlim : Tendsto (fun β => C * twoLoopLength β ^ (-(α - 4 * (s - 1)))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show 0 < α - 4 * (s - 1) by linarith)).comp
      tendsto_twoLoopLength).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with β hβ
    have := twoLoopLength_pos hβ
    positivity
  · filter_upwards [eventually_gt_atTop 0,
      side_bounds hL₀ hs0 hlo ((div_lt_iff₀ hc).1 hs1)] with β hβ hb
    have hξ := twoLoopLength_pos hβ
    have h1 : (side A L₀ β / twoLoopLength β : ℝ) ≤ twoLoopLength β ^ (s - 1) := by
      rw [Real.rpow_sub_one hξ.ne']; have := hb.2; gcongr
    have h3 : (side A L₀ β / twoLoopLength β : ℝ) ^ (4 : ℝ) ≤ twoLoopLength β ^ (4 * (s - 1)) := by
      rw [mul_comm 4, Real.rpow_mul hξ.le]
      exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rw [show -(α - 4 * (s - 1)) = 4 * (s - 1) + -α by ring, Real.rpow_add hξ, ← mul_assoc]
    gcongr

/-- **`TwoSpacing` gives `Carry`** with any error `e > 0`, under Track ME's condition on the rate. -/
theorem carry_of_twoSpacing {A C α b K e : ℝ} {L₀ : ℕ} (hL₀ : 8 ≤ L₀) (hC : 0 ≤ C) (hK : 0 < K)
    (he : 0 < e) (hlo : c₀ < A * Real.log 2) (hhi : A * Real.log 2 < (1 + α / 4) * c₀)
    (h : TwoSpacing C α b K) : Carry UGroup.su2 A L₀ e := by
  have hc := c₀_pos
  have hs : 0 < 1 + α / 4 := pos_of_mul_pos_left ((hc.trans hlo).trans hhi) hc.le
  refine Eventually.frequently ?_
  filter_upwards [side_bounds (by omega : 1 ≤ L₀) hs hlo hhi, eventually_ge_atTop b,
    eventually_gt_atTop 0, (tendsto_box_error (by omega : 1 ≤ L₀) hC hlo hhi).eventually_le_const he]
    with βr hb hbr h0 herr
  have hξ := twoLoopLength_pos h0
  have h8 : 8 ≤ side A L₀ βr := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hS : (0 : ℝ) < side A L₀ βr := by exact_mod_cast (by omega : 0 < side A L₀ βr)
  refine ⟨K * (side A L₀ βr / twoLoopLength βr), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop βr] with β hβ
  obtain ⟨L', h1, h2, h3⟩ := h βr hbr _ h8 hb.1 β hβ
  exact ⟨L', h8.trans h1, h2, le_trans (by linarith) (le_max_left _ _)⟩

end YangMills.TrackTS

#print axioms YangMills.TrackTS.su2ScalingSeed_of_oneStep_carry
#print axioms YangMills.TrackTS.carry_iff
#print axioms YangMills.TrackTS.carry_of_twoSpacing
