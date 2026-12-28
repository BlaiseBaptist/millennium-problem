import YangMills.TrackTS.Truth
import YangMills.TrackTS.Cells
import YangMills.TrackCR.Compact

/-!
# Track FK: an ultraviolet statement plus one finite check

`R β` is the side of a cell, of order `ξ(β) = twoLoopLength β`; a box has `M` cells on a side.

* `BoxCauchy R e b` (OPEN, ultraviolet): at a FIXED number of cells the box value at `βr` bounds that at every large
  `β`, up to `e βr M`. `CellUV` is the same for the blocked densities (Track G) and implies it (`CellUV.box`).
* `seed_iff_check`: if `e βr M → 0` as `βr → ∞` for each `M`, at any rate, T3 is EQUIVALENT to one strict
  inequality at one natural number `k` and one box: `defect k (R k * M) + e k M < 0.0385`.
* `seed_iff_limit`: with no rate at all, T3 is equivalent to one inequality for the limit at some fixed `M`.
* `su2ScalingSeed_of_orbitUV`: along a decimation orbit, closeness with summable errors and ONE level `J` give T3.
  No sign and no step inequality is used.
* `finite_net_iff`: a strict inequality on a compact set of weights is finitely many inequalities with margins.
* `z2_box_limit`: ℤ₂ has the ultraviolet statement on cells whose side tends to infinity, and every check fails.

None of the open statements is proved here for SU(2).
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMills.TrackME YangMills.TrackF
  YangMills.TrackG YangMills.TrackTS

namespace YangMills.TrackFK

/-- The cell has a side between `s` and `t` two-loop lengths. -/
structure Calibrated (R : ℝ → ℕ) (s t : ℝ) : Prop where
  s_pos : 0 < s
  t_pos : 0 < t
  bounds : ∀ᶠ β in atTop, s * twoLoopLength β ≤ R β ∧ (R β : ℝ) ≤ t * twoLoopLength β

/-- **OPEN (ultraviolet).** At a fixed number of cells, the box value at `βr` bounds the one at all large `β`. -/
def BoxCauchy (R : ℝ → ℕ) (e : ℝ → ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ M : ℕ, 0 < M → ∀ βr, b ≤ βr → e βr M ≤ 1 → ∀ᶠ β in atTop,
    defect UGroup.su2 β (R β * M) ≤ defect UGroup.su2 βr (R βr * M) + e βr M

/-- **OPEN (ultraviolet).** The same for the exact blocked densities, `M` cells on a side, `M` fixed. -/
def CellUV (κ : KernelFamily) (R : ℝ → ℕ) (e : ℝ → ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ (M : ℕ) [NeZero M], ∀ βr, b ≤ βr → ∀ᶠ β in atTop, ∃ (_ : NeZero (R β)) (_ : NeZero (R βr)) (v : ℝ),
    BlockedClose κ β βr (R β) (R βr) (tall M) (v * (8 * (M : ℝ) ^ 4)) (e βr M) (e βr M) ∧
    BlockedClose κ β βr (R β) (R βr) (cube M) (v * (16 * (M : ℝ) ^ 4)) (e βr M) (e βr M)

theorem CellUV.box {κ : KernelFamily} (hκ : κ.Markov) {R : ℝ → ℕ} {e : ℝ → ℕ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : CellUV κ R e b) : BoxCauchy R (fun β M => 9 * e β M) b := by
  intro M hM βr hr he
  haveI : NeZero M := ⟨hM.ne'⟩
  filter_upwards [h M βr hr, eventually_ge_atTop 0] with β ⟨_, _, v, h1, h2⟩ hβ
  have := (abs_le.1 (defect_transfer hκ hβ (hb.trans hr) (by linarith) h1 h2)).2
  linarith

/-- Under T3 a box with enough cells passes, by any margin, at every large `β`. -/
theorem small_of_seed {R : ℝ → ℕ} {s t : ℝ} (hR : Calibrated R s t) (h : SU2ScalingSeed) {δ : ℝ}
    (hδ : 0 < δ) : ∃ M : ℕ, 0 < M ∧ ∀ᶠ β in atTop, defect UGroup.su2 β (R β * M) ≤ δ := by
  obtain ⟨K, β₀, hK, hβ₀, H⟩ := h
  have hs := hR.s_pos
  obtain ⟨x, hx⟩ : ∃ x : ℝ, 1 ≤ x ∧ 2 * Real.exp (-x) ≤ δ := by
    have h1 : Tendsto (fun x : ℝ => 2 * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2
    exact ((eventually_ge_atTop 1).and (h1.eventually_le_const hδ)).exists
  obtain ⟨M, hM⟩ := exists_nat_ge (100 * K * x / s)
  have hx0 : 0 < x := by linarith [hx.1]
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  refine ⟨M, by exact_mod_cast hM0, ?_⟩
  filter_upwards [hR.bounds, eventually_ge_atTop β₀] with β ⟨h1, _⟩ hβ
  have hξ := twoLoopLength_pos (hβ₀.trans_le hβ)
  obtain ⟨L, hL, hLK⟩ := H β hβ
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by have := hL.1; omega : 0 < L)
  have key : x * (100 * L) ≤ ((R β * M : ℕ) : ℝ) := by
    rw [div_le_iff₀ hs] at hM
    push_cast
    calc x * (100 * L) ≤ x * (100 * (K * twoLoopLength β)) := by gcongr
      _ = (100 * K * x) * twoLoopLength β := by ring
      _ ≤ (M * s) * twoLoopLength β := by gcongr
      _ = (s * twoLoopLength β) * M := by ring
      _ ≤ _ := by gcongr
  have hLS : L ≤ R β * M := by
    have : (L : ℝ) ≤ ((R β * M : ℕ) : ℝ) := le_trans (by nlinarith [hx.1]) key
    exact_mod_cast this
  refine (TrackA.defect_decay (hβ₀.le.trans hβ) hL hLS).trans (le_trans ?_ hx.2)
  gcongr
  rwa [le_div_iff₀ (by positivity)]

/-- A box with a fixed number of cells that passes at all large `β` is T3. -/
theorem seed_of_cells {R : ℝ → ℕ} {s t : ℝ} (hR : Calibrated R s t) {M : ℕ} (hM : 0 < M)
    (h : ∀ᶠ β in atTop, defect UGroup.su2 β (R β * M) ≤ 0.0385) : SU2ScalingSeed := by
  have ht := hR.t_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine su2ScalingSeed_of_eventually (K := t * M) (by positivity) ?_
  filter_upwards [h, hR.bounds, (tendsto_twoLoopLength.const_mul_atTop hR.s_pos).eventually_ge_atTop 8]
    with β h1 ⟨h2, h3⟩ h4
  have h8 : 8 ≤ R β := by exact_mod_cast h4.trans h2
  refine ⟨R β * M, h8.trans (Nat.le_mul_of_pos_right _ hM), ?_, h1⟩
  push_cast; nlinarith

/-- **One finite check.** -/
theorem seed_of_check {R : ℝ → ℕ} {s t b βr : ℝ} {e : ℝ → ℕ → ℝ} (hR : Calibrated R s t)
    (hU : BoxCauchy R e b) {M : ℕ} (hM : 0 < M) (hr : b ≤ βr) (he : e βr M ≤ 1)
    (hF : defect UGroup.su2 βr (R βr * M) + e βr M ≤ 0.0385) : SU2ScalingSeed :=
  seed_of_cells hR hM ((hU M hM βr hr he).mono fun _ h => h.trans hF)

/-- **Given the ultraviolet statement at any rate, T3 is one strict inequality at one pair of natural numbers.** -/
theorem seed_iff_check {R : ℝ → ℕ} {s t b : ℝ} {e : ℝ → ℕ → ℝ} (hR : Calibrated R s t)
    (hU : BoxCauchy R e b) (he : ∀ M, 0 < M → Tendsto (fun β => e β M) atTop (𝓝 0)) :
    SU2ScalingSeed ↔ ∃ k M : ℕ, b ≤ k ∧ 0 < M ∧ e k M ≤ 1 ∧
      defect UGroup.su2 k (R k * M) + e k M < 0.0385 := by
  constructor
  · intro h
    obtain ⟨M, hM, h1⟩ := small_of_seed hR h (show (0 : ℝ) < 0.01 by norm_num)
    have h2 := (he M hM).eventually_le_const (show (0 : ℝ) < 0.01 by norm_num)
    obtain ⟨k, h3, h4, h5⟩ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (h1.and (h2.and (eventually_ge_atTop b))) |>.exists
    exact ⟨k, M, h5, hM, h4.trans (by norm_num), by linarith⟩
  · rintro ⟨k, M, hk, hM, h1, h2⟩
    exact seed_of_check hR hU hM hk h1 h2.le

/-- The same from closeness of the blocked densities, with any error per cell that vanishes. -/
theorem seed_iff_check_of_cellUV {κ : KernelFamily} (hκ : κ.Markov) {R : ℝ → ℕ} {s t b : ℝ}
    {e : ℝ → ℕ → ℝ} (hb : 0 ≤ b) (hR : Calibrated R s t) (hU : CellUV κ R e b)
    (he : ∀ M, 0 < M → Tendsto (fun β => e β M) atTop (𝓝 0)) :
    SU2ScalingSeed ↔ ∃ k M : ℕ, b ≤ k ∧ 0 < M ∧ 9 * e k M ≤ 1 ∧
      defect UGroup.su2 k (R k * M) + 9 * e k M < 0.0385 :=
  seed_iff_check hR (hU.box hκ hb) fun M hM => by simpa using (he M hM).const_mul 9

/-- **With no rate**: if the box value has a limit at each fixed number of cells, T3 is one inequality for the limit. -/
theorem seed_iff_limit {R : ℝ → ℕ} {s t : ℝ} (hR : Calibrated R s t) {D : ℕ → ℝ}
    (hU : ∀ M, 0 < M → Tendsto (fun β => defect UGroup.su2 β (R β * M)) atTop (𝓝 (D M))) :
    SU2ScalingSeed ↔ ∃ M, 0 < M ∧ D M < 0.0385 := by
  constructor
  · intro h
    obtain ⟨M, hM, h1⟩ := small_of_seed hR h (show (0 : ℝ) < 0.01 by norm_num)
    exact ⟨M, hM, (le_of_tendsto (hU M hM) h1).trans_lt (by norm_num)⟩
  · rintro ⟨M, hM, h⟩
    exact seed_of_cells hR hM ((hU M hM).eventually_le_const h)

/-! ## The orbit form: steps, signs and margins drop out -/

/-- **OPEN (ultraviolet for `i ≥ J`).** One step changes the value on the matched box by at most `r i`, `i` the
number of steps left. `r` contains both the margin of the step and the remainder. -/
def OrbitUV (f : ℝ → ℕ → UGroup.su2.carrier → ℝ) (N : ℝ → ℕ) (L₀ J : ℕ) (r : ℕ → ℝ) : Prop :=
  ∀ᶠ β in atTop, ∀ i, J ≤ i → i < N β →
    defectW UGroup.su2 (f β (N β - (i + 1))) (2 ^ (i + 1) * L₀) ≤
      defectW UGroup.su2 (f β (N β - i)) (2 ^ i * L₀) + r i

theorem sum_steps {E r : ℕ → ℝ} {J : ℕ} : ∀ {n : ℕ}, J ≤ n → (∀ i, J ≤ i → i < n → E (i + 1) ≤ E i + r i) →
    E n ≤ E J + ∑ i ∈ Finset.Ico J n, r i := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    intro h
    have h1 := ih fun i h1 h2 => h i h1 (by omega)
    have h2 := h n hn (by omega)
    rw [Finset.sum_Ico_succ_top hn]; linarith

/-- **T3 from closeness along the orbit and one level.** The checks at the levels below `J`, and the sign of any
step, are not needed. -/
theorem su2ScalingSeed_of_orbitUV {f : ℝ → ℕ → UGroup.su2.carrier → ℝ} {N : ℝ → ℕ} {r : ℕ → ℝ}
    {L₀ J : ℕ} {K τ : ℝ} (hL₀ : 8 ≤ L₀) (hK : 0 < K) (h0 : ∀ β, f β 0 = wilsonW UGroup.su2 β)
    (hN : Tendsto N atTop atTop)
    (hsize : ∀ᶠ β in atTop, ((2 ^ N β * L₀ : ℕ) : ℝ) ≤ K * twoLoopLength β)
    (hU : OrbitUV f N L₀ J r) (hr : ∀ n, ∑ i ∈ Finset.Ico J n, r i ≤ τ)
    (hF : ∀ᶠ β in atTop, defectW UGroup.su2 (f β (N β - J)) (2 ^ J * L₀) + τ ≤ 0.0385) :
    SU2ScalingSeed := by
  refine su2ScalingSeed_of_eventually hK ?_
  filter_upwards [hU, hF, hsize, hN.eventually_ge_atTop J] with β h1 h2 h3 h4
  have h := sum_steps (E := fun i => defectW UGroup.su2 (f β (N β - i)) (2 ^ i * L₀)) h4 h1
  rw [Nat.sub_self, h0, defectW_wilson] at h
  exact ⟨_, hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity)), h3, by linarith [hr (N β)]⟩

/-! ## What "finite check" means on a compact set of weights -/

/-- **Finitely many inequalities with margins**, for a compact set of weights and one box. -/
theorem finite_net_iff {A : Set C(UGroup.su2.carrier, ℝ)} (hA : IsCompact A) (L : ℕ) (δ : ℝ) :
    (∀ h ∈ A, defectW UGroup.su2 (TrackCR.wt h) L < δ) ↔
      ∃ (T : Set C(UGroup.su2.carrier, ℝ)) (ρ : ℝ), T.Finite ∧ T ⊆ A ∧ 0 < ρ ∧ (∀ h ∈ A, ∃ g ∈ T, dist h g ≤ ρ) ∧
        ∀ g ∈ T, defectW UGroup.su2 (TrackCR.wt g) L +
          (2 * nP ![L, 2 * L, 2 * L, 2 * L] + nP ![2 * L, 2 * L, 2 * L, 2 * L]) * ρ < δ := by
  set V := 2 * nP ![L, 2 * L, 2 * L, 2 * L] + nP ![2 * L, 2 * L, 2 * L, 2 * L] with hV
  have hV0 : 0 ≤ V := by
    have := nP_nonneg ![L, 2 * L, 2 * L, 2 * L]
    have := nP_nonneg ![2 * L, 2 * L, 2 * L, 2 * L]
    positivity
  constructor
  · intro H
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, 1, Set.finite_empty, le_rfl, one_pos, by simp, by simp⟩
    obtain ⟨m, hm, hmax⟩ := hA.exists_isMaxOn hne (TrackCR.continuous_box L).continuousOn
    have hd := sub_pos.2 (H m hm)
    set d := δ - defectW UGroup.su2 (TrackCR.wt m) L with hddef
    have hρ : 0 < d / (2 * (V + 1)) := by positivity
    obtain ⟨T, hTA, hT, hcov⟩ := hA.finite_cover_balls hρ
    refine ⟨T, d / (2 * (V + 1)), hT, hTA, hρ, fun h hh => ?_, fun g hg => ?_⟩
    · obtain ⟨g, hg, hb⟩ := Set.mem_iUnion₂.1 (hcov hh)
      exact ⟨g, hg, (Metric.mem_ball.1 hb).le⟩
    · have h1 : defectW UGroup.su2 (TrackCR.wt g) L ≤ defectW UGroup.su2 (TrackCR.wt m) L := hmax (hTA hg)
      have h2 : V * (d / (2 * (V + 1))) < d := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
  · rintro ⟨T, ρ, -, -, hρ, hcov, hT⟩ h hh
    obtain ⟨g, hg, hd⟩ := hcov h hh
    have h1 := TrackCR.abs_defectW_sub_le (TrackCR.continuous_wt h) (TrackCR.wt_pos h)
      (TrackCR.continuous_wt g) (TrackCR.wt_pos g) hρ.le (fun x => by
        simp only [TrackCR.wt, Real.log_exp]
        rw [← Real.dist_eq]
        exact (ContinuousMap.dist_apply_le_dist x).trans hd) L
    have h2 := (abs_le.1 h1).2
    have h3 := hT g hg
    rw [← hV] at h2
    linarith

/-! ## Control: ℤ₂ -/

/-- **ℤ₂ has the ultraviolet statement and fails every check.** There are cells whose side tends to infinity such that
the box value converges at every fixed number of cells; the limit is `3 log 2`. -/
theorem z2_box_limit : ∃ R : ℝ → ℕ, Tendsto R atTop atTop ∧ ∀ M, 0 < M →
    Tendsto (fun β => defect TrackE.z2 β (R β * M)) atTop (𝓝 (3 * Real.log 2)) := by
  classical
  let P : ℝ → ℕ → Prop := fun β k => ∀ β' ≥ β, ∀ L, 0 < L → L ≤ k ^ 2 →
    |defect TrackE.z2 β' L - 3 * Real.log 2| ≤ 1 / ((k : ℝ) + 1)
  have hP : ∀ k, ∀ᶠ β in atTop, P β k := by
    intro k
    have h1 : ∀ᶠ β in atTop, ∀ L ∈ Finset.Icc 1 (k ^ 2),
        |defect TrackE.z2 β L - 3 * Real.log 2| ≤ 1 / ((k : ℝ) + 1) := by
      rw [eventually_all_finset]
      intro L hL
      have h2 := (TrackE.tendsto_defect_z2 (Finset.mem_Icc.1 hL).1)
      have h3 := Metric.tendsto_nhds.1 h2 (1 / ((k : ℝ) + 1)) (by positivity)
      exact h3.mono fun β h => by rw [← Real.dist_eq]; exact h.le
    obtain ⟨B, hB⟩ := eventually_atTop.1 h1
    filter_upwards [eventually_ge_atTop B] with β hβ β' hβ' L h0 hL
    exact hB β' (hβ.trans hβ') L (Finset.mem_Icc.2 ⟨h0, hL⟩)
  let R : ℝ → ℕ := fun β => Nat.findGreatest (P β) ⌊β⌋₊
  have hR : Tendsto R atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hP k, (tendsto_nat_floor_atTop (α := ℝ)).eventually_ge_atTop k] with β h1 h2
    exact Nat.le_findGreatest h2 h1
  have hself : ∀ β, P β (R β) := fun β =>
    Nat.findGreatest_spec (P := P β) (m := 0) (Nat.zero_le _) fun β' _ L h0 hL => by
      simp at hL; omega
  refine ⟨R, hR, fun M hM => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [hR.eventually_ge_atTop (max (max M n) 1)] with β h
  have h1 : M ≤ R β := (le_max_left _ _).trans ((le_max_left _ _).trans h)
  have h2 : n ≤ R β := (le_max_right _ _).trans ((le_max_left _ _).trans h)
  have h3 : 0 < R β := (le_max_right _ _).trans h
  rw [Real.dist_eq]
  refine (hself β β le_rfl (R β * M) (Nat.mul_pos h3 hM) (by nlinarith)).trans_lt
    (lt_of_le_of_lt ?_ hn)
  have : (n : ℝ) ≤ R β := by exact_mod_cast h2
  gcongr

/-- No check passes for ℤ₂ at `β ≥ 1` on a box of side at least 256. -/
theorem z2_check_fails {β e : ℝ} (hβ : 1 ≤ β) (he : 0 ≤ e) {L : ℕ} (hL : 256 ≤ L) :
    ¬ defect TrackE.z2 β L + e ≤ 0.0385 := fun h => by
  have h1 := TrackBF.z2_defect_lower_explicit hβ hL
  have := Real.log_two_gt_d9
  norm_num at h1 h this
  linarith

end YangMills.TrackFK

#print axioms YangMills.TrackFK.seed_iff_check
#print axioms YangMills.TrackFK.seed_iff_check_of_cellUV
#print axioms YangMills.TrackFK.seed_iff_limit
#print axioms YangMills.TrackFK.su2ScalingSeed_of_orbitUV
#print axioms YangMills.TrackFK.finite_net_iff
#print axioms YangMills.TrackFK.z2_box_limit
#print axioms YangMills.TrackFK.z2_check_fails
