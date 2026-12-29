import YangMills.TrackHK.Heat
import YangMills.TrackCR.Compact
import YangMills.TrackA.Purity

/-!
# Track HK, part 2: T3 from a step inequality inside one family of weights

`F t L` is the defect of the box `L` for the heat-kernel weight `hk t`. The schedule `sch M` sends `t = 1/k` to `t' = 1/k'`, where
`Lam M k' = Lam M k - log 2` and `Lam M k = c₀ k - (51/121) log (1+k) + M log (k/(1+k))`: one loop, two loops, slack. No `β` enters.

* `HeatStep` (**OPEN**): `F t (2^(m+1) L₀) ≤ max (F (sch M t) (2^m L₀)) δ` for `0 < t < 2.7`, `m < rem M t`.
* `FirstStep` (**OPEN**): Wilson at `β` against the heat kernel at `1/(β + c)`, on one box, after `j` free doublings.
* `su2ScalingSeed_of_heatStep`: the two give T3.
* `seed_iff_firstStep`: given `HeatStep`, T3 is EQUIVALENT to `FirstStep` for some `j`. So the first step is not a detail.
* `passes_iff_diagonal`: the steps with `m + 1 = rem M t` alone say exactly that every heat kernel passes at its box.
* `stepAt_transfer`: a step passes from one pair of weights to a close pair at the price `ε · #plaquettes`.
* `fails_of_noSeed`, `z2_fails`: for a theory without seed, no family that passes at its end can satisfy both.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMills.TrackF YangMills.TrackME YangMills.TrackTD

namespace YangMills.TrackHK

/-! ## The schedule -/

/-- The logarithm of the two-loop length at inverse time `k`, plus slack. -/
def Lam (M k : ℝ) : ℝ := Psi k + M * Real.log (k / (1 + k))

theorem slack_mono {k k' : ℝ} (h' : 0 < k') (h : k' ≤ k) :
    Real.log (k' / (1 + k')) ≤ Real.log (k / (1 + k)) := by
  have hk : 0 < k := h'.trans_le h
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem Lam_lt {M k k' : ℝ} (hM : 0 ≤ M) (h' : 0 < k') (h : k' < k) : Lam M k' < Lam M k := by
  have h1 := le_Psi_diff' h'.le h.le
  have h2 := mul_le_mul_of_nonneg_left (slack_mono h' h.le) hM
  unfold Lam; linarith

theorem le_of_Lam_le {M k k' : ℝ} (hM : 0 ≤ M) (h : 0 < k) (hP : Lam M k' ≤ Lam M k) : k' ≤ k := by
  by_contra! hc
  exact absurd (Lam_lt hM h hc) (not_lt.2 hP)

theorem continuousOn_Lam {M : ℝ} : ContinuousOn (Lam M) (Set.Ioi 0) := by
  intro k hk
  have hk : 0 < k := hk
  have n1 : 1 + k ≠ 0 := by positivity
  have n3 : k / (1 + k) ≠ 0 := by positivity
  refine ContinuousAt.continuousWithinAt ?_
  unfold Lam Psi
  have c1 : ContinuousAt (fun k : ℝ => Real.log (1 + k)) k := ContinuousAt.log (by fun_prop) n1
  have c3 : ContinuousAt (fun k : ℝ => Real.log (k / (1 + k))) k :=
    ContinuousAt.log (continuousAt_id.div (by fun_prop) n1) n3
  fun_prop

theorem exists_inv {M k y : ℝ} (hM : 0 < M) (hk : 0 < k) (hy : y ≤ Lam M k) : ∃ k', 0 < k' ∧ Lam M k' = y := by
  set s := min k (Real.exp ((y - c₀ * k) / M)) with hs
  have hs0 : 0 < s := lt_min hk (Real.exp_pos _)
  have hsk : s ≤ k := min_le_left _ _
  have hlow : Lam M s ≤ y := by
    have h2 : Real.log (s / (1 + s)) ≤ (y - c₀ * k) / M := by
      rw [← Real.log_exp ((y - c₀ * k) / M)]
      exact Real.log_le_log (by positivity) ((div_le_self hs0.le (by linarith)).trans (min_le_right _ _))
    have h3 : M * Real.log (s / (1 + s)) ≤ y - c₀ * k := by
      calc _ ≤ M * ((y - c₀ * k) / M) := by gcongr
        _ = _ := by field_simp
    have h4 := Psi_diff_le le_rfl hs0.le
    have e : Psi 0 = 0 := by simp [Psi]
    have h5 := mul_le_mul_of_nonneg_left hsk c₀_pos.le
    unfold Lam; linarith
  obtain ⟨k', hk', h⟩ := intermediate_value_Icc hsk (continuousOn_Lam.mono fun x hx => hs0.trans_le hx.1) ⟨hlow, hy⟩
  exact ⟨k', hs0.trans_le hk'.1, h⟩

open Classical in
/-- The next inverse time. -/
def next (M k : ℝ) : ℝ := if h : ∃ k', 0 < k' ∧ Lam M k' = Lam M k - Real.log 2 then h.choose else k

theorem log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem next_spec {M k : ℝ} (hM : 0 < M) (hk : 0 < k) :
    0 < next M k ∧ Lam M (next M k) = Lam M k - Real.log 2 := by
  have h := exists_inv hM hk (show Lam M k - Real.log 2 ≤ Lam M k by linarith [log2])
  unfold next; rw [dif_pos h]; exact h.choose_spec

/-- **The next time**: an explicit function of `t` alone. -/
def sch (M t : ℝ) : ℝ := (next M t⁻¹)⁻¹

theorem sch_pos {M t : ℝ} (hM : 0 < M) (ht : 0 < t) : 0 < sch M t := inv_pos.2 (next_spec hM (inv_pos.2 ht)).1

/-- The coupling gets stronger at each step. -/
theorem lt_sch {M t : ℝ} (hM : 0 < M) (ht : 0 < t) : t < sch M t := by
  have h := next_spec hM (inv_pos.2 ht)
  have : next M t⁻¹ < t⁻¹ := by
    by_contra! hc
    rcases hc.eq_or_lt with hc | hc
    · rw [← hc] at h; linarith [log2]
    · linarith [Lam_lt hM.le (inv_pos.2 ht) hc, log2]
  unfold sch
  rwa [lt_inv_comm₀ ht h.1]

/-- **The margin of a step is exactly the slack it uses.** -/
theorem margin_eq {M k : ℝ} (hM : 0 < M) (hk : 0 < k) : margin k (next M k) =
    M * (Real.log (k / (1 + k)) - Real.log (next M k / (1 + next M k))) := by
  have := (next_spec hM hk).2
  unfold Lam at this; unfold margin; linarith

/-- Steps left before time `2.7`. -/
def rem (M t : ℝ) : ℕ := ⌈(Lam M t⁻¹ - Lam M (2.7 : ℝ)⁻¹) / Real.log 2⌉₊

theorem rem_sch {M t : ℝ} (hM : 0 < M) (ht : 0 < t) : rem M (sch M t) = rem M t - 1 := by
  unfold rem sch
  rw [inv_inv, (next_spec hM (inv_pos.2 ht)).2, ← Nat.ceil_sub_one]
  congr 1
  field_simp [log2.ne']
  ring

theorem rem_pos {M t : ℝ} (hM : 0 < M) (ht : 0 < t) (h : t < 2.7) : 0 < rem M t :=
  Nat.ceil_pos.2 (div_pos (sub_pos.2 (Lam_lt hM.le (by norm_num) (inv_strictAnti₀ ht h))) log2)

theorem end_of_rem {M t : ℝ} (hM : 0 < M) (ht : 0 < t) (h : rem M t = 0) : 2.7 ≤ t := by
  by_contra! hc
  exact absurd h (rem_pos hM ht hc).ne'

/-! ## The step in one family -/

/-- The step for a function `D` of time and box. -/
def StepFam (D : ℝ → ℕ → ℝ) (M δ : ℝ) (L₀ : ℕ) : Prop :=
  ∀ t, 0 < t → t < 2.7 → ∀ m, m + 1 ≤ rem M t → D t (2 * (2 ^ m * L₀)) ≤ max (D (sch M t) (2 ^ m * L₀)) δ

/-- Every member passes at the box that its own coupling prescribes. -/
def Passes (D : ℝ → ℕ → ℝ) (M δ : ℝ) (L₀ : ℕ) : Prop := ∀ t, 0 < t → D t (2 ^ rem M t * L₀) ≤ δ

variable {D : ℝ → ℕ → ℝ} {M δ : ℝ} {L₀ : ℕ}

/-- **The steps with `m + 1 = rem` alone say exactly that every member passes.** The other steps are extra. -/
theorem passes_iff_diagonal (hM : 0 < M) (hend : ∀ t, 2.7 ≤ t → D t L₀ ≤ δ) :
    (∀ t, 0 < t → t < 2.7 → ∀ m, m + 1 = rem M t → D t (2 * (2 ^ m * L₀)) ≤ max (D (sch M t) (2 ^ m * L₀)) δ) ↔
      Passes D M δ L₀ := by
  have e (m : ℕ) : 2 * (2 ^ m * L₀) = 2 ^ (m + 1) * L₀ := by ring
  constructor
  · intro h
    have key : ∀ r t, 0 < t → rem M t = r → D t (2 ^ r * L₀) ≤ δ := by
      intro r
      induction r with
      | zero => intro t ht hr; simpa using hend t (end_of_rem hM ht hr)
      | succ r ih =>
        intro t ht hr
        have h27 : t < 2.7 := by
          by_contra! hc
          have : Lam M t⁻¹ ≤ Lam M (2.7 : ℝ)⁻¹ := by
            rcases (inv_anti₀ (by norm_num) hc : t⁻¹ ≤ (2.7 : ℝ)⁻¹).eq_or_lt with h | h
            · rw [h]
            · exact (Lam_lt hM.le (inv_pos.2 ht) h).le
          have : rem M t = 0 := Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) log2.le)
          omega
        rw [← e]
        exact (h t ht h27 r hr.symm).trans (max_le (ih _ (sch_pos hM ht) (by rw [rem_sch hM ht, hr]; rfl)) le_rfl)
    exact fun t ht => key _ t ht rfl
  · intro h t ht h27 m hm
    rw [e, hm]
    exact (h t ht).trans (le_max_right _ _)

theorem passes_of_step (hM : 0 < M) (hend : ∀ t, 2.7 ≤ t → D t L₀ ≤ δ) (h : StepFam D M δ L₀) : Passes D M δ L₀ :=
  (passes_iff_diagonal hM hend).1 fun t ht h27 m hm => h t ht h27 m hm.le

/-! ## The heat kernel -/

/-- The defect of the heat-kernel weight at time `t` on the box `L`. -/
def F (t : ℝ) (L : ℕ) : ℝ := defectW UGroup.su2 (hk t) L

/-- **OPEN.** The step inequality inside the heat-kernel family. -/
def HeatStep (M δ : ℝ) (L₀ : ℕ) : Prop := StepFam F M δ L₀

/-- **OPEN.** Wilson at `β` against the heat kernel at time `1/(β + c)`, on the last box only, after `j` free doublings. -/
def FirstStep (c : ℝ) (j : ℕ) (M δ : ℝ) (L₀ : ℕ) : Prop :=
  ∀ᶠ β in atTop, defect UGroup.su2 β (2 ^ j * (2 ^ rem M (β + c)⁻¹ * L₀)) ≤
    max (F (β + c)⁻¹ (2 ^ rem M (β + c)⁻¹ * L₀)) δ

theorem F_end (hL₀ : 1024 ≤ L₀) (hδ : 1 / 1000 ≤ δ) : ∀ t, 2.7 ≤ t → F t L₀ ≤ δ :=
  fun _ ht => (hk_end ht hL₀).trans hδ

/-- **The number of steps**: `2^rem` is at most a constant times the two-loop length. -/
theorem two_pow_rem_le {c β : ℝ} (hM : 0 < M) (hc : 0 ≤ c) (hβ : 1 ≤ β) :
    (2 : ℝ) ^ rem M (β + c)⁻¹ ≤ 2 * (2 * c₀) ^ (51 / 121 : ℝ) * Real.exp (c₀ * c - Lam M (2.7 : ℝ)⁻¹) *
      twoLoopLength β := by
  have h0 : 0 < β := by linarith
  have hk : 0 < β + c := by linarith
  have hP : 0 ≤ (Lam M (β + c) - Lam M (2.7 : ℝ)⁻¹) / Real.log 2 := by
    refine div_nonneg (sub_nonneg.2 (Lam_lt hM.le (by norm_num) ?_).le) log2.le
    have : (2.7 : ℝ)⁻¹ < 1 := by norm_num
    linarith
  have h2 : (2 : ℝ) ^ rem M (β + c)⁻¹ ≤ 2 * Real.exp (Lam M (β + c) - Lam M (2.7 : ℝ)⁻¹) := by
    unfold rem
    rw [inv_inv, ← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hP).le).trans (le_of_eq ?_)
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ log2.ne',
      mul_comm]
  have h3 : Lam M (β + c) ≤ Psi β + c₀ * c := by
    have a1 := Psi_diff_le h0.le (show β ≤ β + c by linarith)
    have a2 := mul_nonneg hM.le (neg_nonneg.2 (log_ratio_nonpos hk))
    unfold Lam; rw [add_sub_cancel_left] at a1; linarith
  have h4 := exp_Psi_le h0
  calc (2 : ℝ) ^ rem M (β + c)⁻¹ ≤ 2 * Real.exp (Lam M (β + c) - Lam M (2.7 : ℝ)⁻¹) := h2
    _ ≤ 2 * Real.exp (Psi β + (c₀ * c - Lam M (2.7 : ℝ)⁻¹)) := by gcongr; linarith
    _ = 2 * (Real.exp (Psi β) * Real.exp (c₀ * c - Lam M (2.7 : ℝ)⁻¹)) := by rw [Real.exp_add]
    _ ≤ 2 * ((2 * c₀) ^ (51 / 121 : ℝ) * twoLoopLength β * Real.exp (c₀ * c - Lam M (2.7 : ℝ)⁻¹)) := by gcongr
    _ = _ := by ring

/-- **T3 from the step inside the heat-kernel family and the first step.** Both are open. -/
theorem su2ScalingSeed_of_heatStep {c : ℝ} {j : ℕ} (hM : 0 < M) (hc : 0 ≤ c) (hL₀ : 1024 ≤ L₀) (hδ0 : 1 / 1000 ≤ δ)
    (hδ : δ ≤ 0.0385) (h : HeatStep M δ L₀) (h1 : FirstStep c j M δ L₀) : SU2ScalingSeed := by
  have hp := passes_of_step hM (F_end hL₀ hδ0) h
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hc0 := c₀_pos
  refine TrackTS.su2ScalingSeed_of_eventually (K := 2 ^ j * (2 * (2 * c₀) ^ (51 / 121 : ℝ) *
    Real.exp (c₀ * c - Lam M (2.7 : ℝ)⁻¹)) * L₀) (by positivity) ?_
  filter_upwards [h1, eventually_ge_atTop 1] with β hβ1 hβ
  have hk : 0 < (β + c)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨_, ?_, ?_, hβ1.trans (max_le ((hp _ hk).trans hδ) hδ)⟩
  · exact (show 8 ≤ L₀ by omega).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  · have := mul_le_mul_of_nonneg_left (two_pow_rem_le hM hc hβ) (show (0 : ℝ) ≤ 2 ^ j * L₀ by positivity)
    push_cast
    calc _ = 2 ^ j * L₀ * (2 : ℝ) ^ rem M (β + c)⁻¹ := by ring
      _ ≤ _ := this
      _ = _ := by ring

/-- `2^rem` is at least a constant times the two-loop length. -/
theorem le_two_pow_rem {c β : ℝ} (hM : 0 < M) (hc : 0 ≤ c) (hβ : 1 ≤ β) :
    Real.exp (-(M * Real.log 2) - Lam M (2.7 : ℝ)⁻¹) * twoLoopLength β ≤ (2 : ℝ) ^ rem M (β + c)⁻¹ := by
  have h0 : 0 < β := by linarith
  have hk : 0 < β + c := by linarith
  have h1 := Nat.le_ceil ((Lam M (β + c) - Lam M (2.7 : ℝ)⁻¹) / Real.log 2)
  rw [div_le_iff₀ log2] at h1
  have h2 := log_twoLoop_le hβ
  have h3 : Psi β - M * Real.log 2 ≤ Lam M (β + c) := by
    have a1 := le_Psi_diff' h0.le (show β ≤ β + c by linarith)
    have a2 : -Real.log 2 ≤ Real.log ((β + c) / (1 + (β + c))) := by
      rw [← Real.log_inv]
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ (by linarith)]; norm_num; linarith
    have a3 := mul_le_mul_of_nonneg_left a2 hM.le
    unfold Lam; linarith
  calc Real.exp (-(M * Real.log 2) - Lam M (2.7 : ℝ)⁻¹) * twoLoopLength β
      = Real.exp (-(M * Real.log 2) - Lam M (2.7 : ℝ)⁻¹ + Real.log (twoLoopLength β)) := by
        rw [Real.exp_add, Real.exp_log (twoLoopLength_pos h0)]
    _ ≤ Real.exp (rem M (β + c)⁻¹ * Real.log 2) := by
        refine Real.exp_le_exp.2 ?_
        unfold rem; rw [inv_inv]; linarith
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- **T3 gives the first step**, for some number of free doublings. -/
theorem firstStep_of_seed {c : ℝ} (hM : 0 < M) (hc : 0 ≤ c) (hL₀ : 0 < L₀) (hδ0 : 0 < δ)
    (H : SU2ScalingSeed) : ∃ j, FirstStep c j M δ L₀ := by
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast hL₀
  obtain ⟨K, β₀, hK, hβ₀, H⟩ := H
  set a := Real.exp (-(M * Real.log 2) - Lam M (2.7 : ℝ)⁻¹) * L₀ with hadef
  have ha0 : 0 < a := by positivity
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (K * (1 + 100 * |Real.log (2 / δ)|) / a) (one_lt_two (α := ℝ))
  refine ⟨j, ?_⟩
  filter_upwards [eventually_ge_atTop β₀, eventually_ge_atTop 1] with β h1 hβ
  refine le_trans ?_ (le_max_right _ _)
  obtain ⟨L, hs, hLK⟩ := H β h1
  have hξ := twoLoopLength_pos (show 0 < β by linarith)
  have h2 := le_two_pow_rem hM hc hβ (β := β)
  set S := 2 ^ j * (2 ^ rem M (β + c)⁻¹ * L₀) with hS
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by have := hs.1; omega : 0 < L)
  have h3 : (1 + 100 * |Real.log (2 / δ)|) * L ≤ (S : ℝ) := by
    rw [div_lt_iff₀ ha0] at hj
    calc _ ≤ (1 + 100 * |Real.log (2 / δ)|) * (K * twoLoopLength β) := by gcongr
      _ = K * (1 + 100 * |Real.log (2 / δ)|) * twoLoopLength β := by ring
      _ ≤ 2 ^ j * a * twoLoopLength β := by gcongr
      _ = 2 ^ j * (Real.exp (-(M * Real.log 2) - Lam M (2.7 : ℝ)⁻¹) * twoLoopLength β * L₀) := by rw [hadef]; ring
      _ ≤ 2 ^ j * (2 ^ rem M (β + c)⁻¹ * L₀) := by gcongr
      _ = _ := by rw [hS]; push_cast; ring
  have hab := abs_nonneg (Real.log (2 / δ))
  have hLS : L ≤ S := by
    have : (L : ℝ) ≤ S := le_trans (by nlinarith) h3
    exact_mod_cast this
  refine (TrackA.defect_decay (by linarith) hs hLS).trans ?_
  have h4 : Real.log (2 / δ) ≤ (S : ℝ) / (100 * L) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (le_abs_self (Real.log (2 / δ))) hLpos.le
    nlinarith
  have h5 := Real.exp_le_exp.2 (neg_le_neg h4)
  rw [Real.exp_neg (Real.log (2 / δ)), Real.exp_log (by positivity)] at h5
  calc _ ≤ 2 * (2 / δ)⁻¹ := by gcongr
    _ = δ := by field_simp

/-- **Given the heat-kernel step, T3 is equivalent to the first step.** -/
theorem seed_iff_firstStep {c : ℝ} (hM : 0 < M) (hc : 0 ≤ c) (hL₀ : 1024 ≤ L₀) (hδ0 : 1 / 1000 ≤ δ) (hδ : δ ≤ 0.0385)
    (h : HeatStep M δ L₀) : SU2ScalingSeed ↔ ∃ j, FirstStep c j M δ L₀ :=
  ⟨firstStep_of_seed hM hc (by omega) (by linarith), fun ⟨_, h1⟩ => su2ScalingSeed_of_heatStep hM hc hL₀ hδ0 hδ h h1⟩

/-! ## Against the tuned decimation -/

/-- **Transfer.** A step for `h → h'` with room `ε · #plaquettes` gives the step for `f → f'` if the logarithms differ by at most `ε`.
Here `plaq L = 192 L⁴` (paper), so the room is `3264 L⁴ ε`. -/
theorem stepAt_transfer {d : ℕ} {G : UGroup d} {f f' h h' : G.carrier → ℝ} (cf : Continuous f) (pf : ∀ x, 0 < f x)
    (cf' : Continuous f') (pf' : ∀ x, 0 < f' x) (ch : Continuous h) (ph : ∀ x, 0 < h x) (ch' : Continuous h')
    (ph' : ∀ x, 0 < h' x) {ε δ : ℝ} (hε : 0 ≤ ε) (e1 : ∀ x, |Real.log (f x) - Real.log (h x)| ≤ ε)
    (e2 : ∀ x, |Real.log (f' x) - Real.log (h' x)| ≤ ε) {L : ℕ}
    (H : defectW G h (2 * L) + (plaq (2 * L) + plaq L) * ε ≤ max (defectW G h' L) δ) :
    defectW G f (2 * L) ≤ max (defectW G f' L) δ := by
  have h1 := abs_le.1 (TrackCR.abs_defectW_sub_le cf pf ch ph hε e1 (2 * L))
  have h2 := abs_le.1 (TrackCR.abs_defectW_sub_le cf' pf' ch' ph' hε e2 L)
  change -(plaq (2 * L) * ε) ≤ _ ∧ _ ≤ plaq (2 * L) * ε at h1
  change -(plaq L * ε) ≤ _ ∧ _ ≤ plaq L * ε at h2
  have h3 : 0 ≤ plaq L * ε := mul_nonneg (plaq_nonneg L) hε
  rcases le_max_iff.1 H with h | h
  · exact le_max_of_le_left (by linarith [h1.2, h2.1])
  · exact le_max_of_le_right (by linarith [h1.2])

/-! ## Controls -/

/-- **No seed, no chain**, for every group and every family of weights: if the family passes at its end and Wilson has no seed at `β`, then the
step fails in the family, or the first step fails at `β`, for every number of free doublings. -/
theorem fails_of_noSeed {d : ℕ} {G : UGroup d} {h : ℝ → G.carrier → ℝ} {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 < t)
    (hno : ∀ L, ¬ SeedAt G β L) (hM : 0 < M) (hL₀ : 8 ≤ L₀) (hδ : δ ≤ 0.0385)
    (hend : ∀ t, 2.7 ≤ t → defectW G (h t) L₀ ≤ δ) :
    ¬ StepFam (fun t => defectW G (h t)) M δ L₀ ∨ ∀ j, max (defectW G (h t) (2 ^ rem M t * L₀)) δ <
      defect G β (2 ^ j * (2 ^ rem M t * L₀)) := by
  by_cases hs : StepFam (fun t => defectW G (h t)) M δ L₀
  · refine Or.inr fun j => ?_
    by_contra! hc
    have hp := passes_of_step hM hend hs t ht
    exact hno _ (seedAt_of_8 hβ (hL₀.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))) (hc.trans (max_le (hp.trans hδ) hδ)))
  · exact Or.inl hs

/-- **ℤ₂** at every `β ≥ 1`. -/
theorem z2_fails {h : ℝ → TrackE.z2.carrier → ℝ} {β t : ℝ} (hβ : 1 ≤ β) (ht : 0 < t) (hM : 0 < M) (hL₀ : 8 ≤ L₀)
    (hδ : δ ≤ 0.0385) (hend : ∀ t, 2.7 ≤ t → defectW TrackE.z2 (h t) L₀ ≤ δ) :
    ¬ StepFam (fun t => defectW TrackE.z2 (h t)) M δ L₀ ∨ ∀ j, max (defectW TrackE.z2 (h t) (2 ^ rem M t * L₀)) δ <
      defect TrackE.z2 β (2 ^ j * (2 ^ rem M t * L₀)) :=
  fails_of_noSeed (by linarith) ht (TrackBF.z2_no_seed hβ) hM hL₀ hδ hend

end YangMills.TrackHK

#print axioms YangMills.TrackHK.su2ScalingSeed_of_heatStep
#print axioms YangMills.TrackHK.seed_iff_firstStep
#print axioms YangMills.TrackHK.passes_iff_diagonal
#print axioms YangMills.TrackHK.stepAt_transfer
#print axioms YangMills.TrackHK.z2_fails
