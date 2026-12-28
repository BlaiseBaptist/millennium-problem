import YangMills.TrackB.Critical

/-!
# Track B, part 5: what a critical coupling looks like

* `allCouplings_iff_equicontinuousOn`: the seed holds at all couplings iff the functions
  `β ↦ defect G β L`, `L ≥ 256`, are equicontinuous on `[0, ∞)`.
* `IsCritical.steep`: below `βc` some finite-volume derivative of the defect exceeds
  `0.021 / (βc − β)`.
* `IsCritical.excited`: at `βc` the excited states of the slice `(2L)³` carry more than `2.9%` of
  the leading weight at time `L`, for every `L ≥ 256`.

All statements hold for every gauge group, so none of them can exclude `βc` for SU(2).
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap Set Filter Topology

namespace YangMills.TrackB

variable {d : ℕ} (G : G5A.UGroup d)

theorem defect_nonneg {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 1 < L) : 0 ≤ defect G β L := by
  have hS := (symSpec G hβ).spec (2 * L) (2 * L) (2 * L) (by omega) (by omega) (by omega)
  have h1 := hS.P_le_one (t := L) hL
  have p1 := hS.pos (t := L) hL
  have p2 := hS.pos (t := 2 * L) (by omega)
  rw [Syl.Pf, div_le_one (pow_pos p1 2)] at h1
  have h2 := Real.log_le_log p2 h1
  rw [Real.log_pow] at h2
  rw [defect_eq, Syl.A4, Syl.Af]
  push_cast at h2
  linarith

theorem equicontinuousWithinAt_iff_dist {ι : Type*} (F : ι → ℝ → ℝ) (S : Set ℝ) (x₀ : ℝ) :
    EquicontinuousWithinAt F S x₀ ↔
      ∀ ε > 0, ∀ᶠ x in 𝓝[S] x₀, ∀ i, dist (F i x₀) (F i x) < ε := by
  constructor
  · intro h ε hε
    exact h _ (Metric.dist_mem_uniformity hε)
  · intro h U hU
    obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.1 hU
    filter_upwards [h ε hε] with x hx i
    exact hU (hx i)

/-- **No critical point as equicontinuity.** -/
theorem allCouplings_iff_equicontinuousOn : AllCouplings G ↔
    EquicontinuousOn (fun (L : {L : ℕ // 256 ≤ L}) (β : ℝ) => defect G β L) (Ici 0) := by
  constructor
  · intro h β₀ hβ₀
    obtain ⟨L₀, hL₀, hd₀⟩ := (exists_seedAt_iff_lt G hβ₀).1 (h β₀ hβ₀)
    rw [equicontinuousWithinAt_iff_dist]
    intro ε hε
    have hL0 : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
    have hlim : Tendsto (fun S : ℕ => 2 * Real.exp (-((S : ℝ) / (100 * L₀)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun S : ℕ => (S : ℝ) / (100 * L₀)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    have hnear : ∀ᶠ β in 𝓝 β₀, defect G β L₀ < 0.058 :=
      (continuous_defect G L₀).continuousAt.eventually (gt_mem_nhds hd₀)
    have hfin : ∀ᶠ β in 𝓝 β₀, ∀ S ∈ Finset.range (max S₀ L₀),
        dist (defect G β₀ S) (defect G β S) < ε := by
      rw [Filter.eventually_all_finset]
      intro S _
      have : ∀ᶠ β in 𝓝 β₀, defect G β S ∈ Metric.ball (defect G β₀ S) ε :=
        (continuous_defect G S).continuousAt.eventually (Metric.ball_mem_nhds _ hε)
      filter_upwards [this] with β hβ
      rwa [dist_comm, ← Metric.mem_ball]
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hfin.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with β hβ hf h0 S
    by_cases hS : (S : ℕ) < max S₀ L₀
    · exact hf S (Finset.mem_range.2 hS)
    · have hS1 : S₀ ≤ (S : ℕ) := by omega
      have hS2 : L₀ ≤ (S : ℕ) := by omega
      have hS3 : 1 < (S : ℕ) := by have := S.2; omega
      have a1 := defect_decay G hβ₀ ⟨hL₀, hd₀.le⟩ hS2
      have a2 := defect_decay G h0 ⟨hL₀, hβ.le⟩ hS2
      have b1 := defect_nonneg G hβ₀ hS3
      have b2 := defect_nonneg G h0 hS3
      have := hS₀ S hS1
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  · intro h
    by_contra hn
    obtain ⟨βc, hc⟩ := (not_allCouplings_iff G).1 hn
    have hpos : 0 < βc := by linarith [hc.ge]
    have h1 := (equicontinuousWithinAt_iff_dist _ _ _).1 (h βc hc.1) 0.021 (by norm_num)
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
    obtain ⟨β, hβ1, hβ2⟩ := exists_between (max_lt hpos (sub_lt_self βc hr))
    have h0 : 0 ≤ β := (le_max_left _ _).trans hβ1.le
    have hr' : βc - r < β := (le_max_right _ _).trans_lt hβ1
    obtain ⟨L, hL⟩ := hc.2.1 β h0 hβ2
    have hj := hc.jump h0 hL
    have hd := hb ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, h0⟩
      ⟨400 * L, by have := hL.1; omega⟩
    rw [Real.dist_eq] at hd
    exact absurd ((le_abs_self _).trans_lt hd) (not_lt.2 hj.le)

theorem su2AllCouplings_iff_equicontinuousOn : SU2AllCouplings ↔
    EquicontinuousOn (fun (L : {L : ℕ // 256 ≤ L}) (β : ℝ) => defect G5A.UGroup.su2 β L) (Ici 0) :=
  allCouplings_iff_equicontinuousOn _

variable {G}

/-- Below a critical coupling some finite-volume `β`-derivative of the defect is at least of order
`1/(βc − β)`. -/
theorem IsCritical.steep {βc β : ℝ} (h : IsCritical G βc) (h0 : 0 ≤ β) (hlt : β < βc) :
    ∃ S : ℕ, 256 ≤ S ∧ ∃ x ∈ Ioo β βc, 0.021 / (βc - β) < deriv (fun b => defect G b S) x := by
  obtain ⟨L, hL⟩ := h.2.1 β h0 hlt
  refine ⟨400 * L, by have := hL.1; omega, ?_⟩
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope (fun b => defect G b (400 * L)) hlt
    (continuous_defect G _).continuousOn
    fun x _ => (analyticAt_defect G _ x).differentiableAt.differentiableWithinAt
  refine ⟨x, hx, ?_⟩
  rw [he]
  exact div_lt_div_of_pos_right (h.jump h0 hL) (sub_pos.2 hlt)

/-- At `βc`, on every slice `(2L)³`, the trace `Z(L × (2L)³) = Σ μᵢᴸ` exceeds its leading term by
more than `2.9%`: excited states stay visible at time `L`, at every scale. -/
theorem IsCritical.excited {βc : ℝ} (h : IsCritical G βc) {L : ℕ} (hL : 256 ≤ L) :
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
      (∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (R5.ZqG G βc ![t, 2 * L, 2 * L, 2 * L])) ∧
      1.029 * μ j0 ^ L < R5.ZqG G βc ![L, 2 * L, 2 * L, 2 * L] := by
  obtain ⟨ι, μ, j0, hn, hmax, hpos, key⟩ :=
    R5.eigen_family (G := G) h.1 (b := 2 * L) (c := 2 * L) (d := 2 * L)
      (by omega) (by omega) (by omega)
  refine ⟨ι, μ, j0, hn, hmax, hpos, key, ?_⟩
  by_contra hc
  have hp : 0 < μ j0 ^ L := pow_pos hpos L
  have h1 := Real.log_le_log (ZqG_pos G βc ![L, 2 * L, 2 * L, 2 * L]) (not_lt.1 hc)
  have h2 := Real.log_le_log (pow_pos hpos (2 * L))
    (le_hasSum (key (2 * L) (by omega)) j0 fun i _ => pow_nonneg (hn i) _)
  rw [Real.log_mul (by norm_num) hp.ne', Real.log_pow] at h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.029 by norm_num)
  have h4 := h.2.2 L hL
  unfold defect E8.seed0 R5.FwG at h4
  push_cast at h2
  linarith

end YangMills.TrackB

#print axioms YangMills.TrackB.su2AllCouplings_iff_equicontinuousOn
#print axioms YangMills.TrackB.IsCritical.steep
#print axioms YangMills.TrackB.IsCritical.excited
