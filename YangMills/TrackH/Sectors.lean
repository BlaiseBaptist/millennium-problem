import YangMills.TrackH.Operator

/-!
# Track H.5: twisted partition functions and flux sectors on `QTorus N`

`Ztw G β N m` is the partition function with temporal twist `m ∈ (ℤ₂)³` (stack at the origin; the
position is irrelevant by `Ztw_eq`), and `Zsec G β N e = 2⁻³ Σ_m (-1)^{e·m} Ztw G β N m`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackH

variable {d : ℕ} {G : UGroup d}

variable (G) in
/-- Partition function of `QTorus N` with temporal twist `m` (`1` if a side vanishes, as `ZqG`). -/
def Ztw (β : ℝ) (N : Fin 4 → ℕ) (m : K3) : ℝ :=
  if hN : ∀ μ, 0 < N μ then
    haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(hN μ).ne'⟩
    twPartition G β (stack m fun _ => (0 : QTorus N))
  else 1

variable (G) in
/-- Sector function `Z_e = 2⁻³ Σ_m (-1)^{e·m} Z_twist(m)`. -/
def Zsec (β : ℝ) (N : Fin 4 → ℕ) (e : K3) : ℝ := 8⁻¹ * ∑ m, chi e m * Ztw G β N m

/-- **Independence of the position of the stacks.** -/
theorem Ztw_eq (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (m : K3) (c : Fin 3 → QTorus N) :
    Ztw G β N m = twPartition G β (stack m c) := by
  have hN : ∀ μ, 0 < N μ := fun μ => Nat.pos_of_ne_zero (NeZero.ne _)
  rw [Ztw, dif_pos hN]
  exact twPartition_stack h β m _ c

theorem Ztw_zero (β : ℝ) (N : Fin 4 → ℕ) : Ztw G β N 0 = ZqG G β N := by
  unfold Ztw ZqG
  split_ifs with hN
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(hN μ).ne'⟩
    have : stack 0 (fun _ => (0 : QTorus N)) = 0 := by simp [stack]
    rw [this]
    exact twPartition_zero β
  · rfl

/-- `0 < Z_twist(m)`. -/
theorem Ztw_pos {β : ℝ} (hβ : 0 ≤ β) (N : Fin 4 → ℕ) (m : K3) : 0 < Ztw G β N m := by
  unfold Ztw
  split_ifs with hN
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(hN μ).ne'⟩
    exact twPartition_pos hβ _
  · exact one_pos

/-- Inversion: `Z_twist(m) = Σ_e (-1)^{e·m} Z_e`. -/
theorem Ztw_eq_sum (β : ℝ) (N : Fin 4 → ℕ) (m : K3) :
    Ztw G β N m = ∑ e, chi e m * Zsec G β N e := by
  have h1 : ∀ e, chi e m * Zsec G β N e = ∑ k, 8⁻¹ * (chi (m + k) e * Ztw G β N k) := by
    intro e
    unfold Zsec
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [chi_comm (m + k) e, chi_add]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.sum_eq_single m]
  · rw [← Finset.mul_sum, ← Finset.sum_mul, K3_add_self, sum_chi, if_pos rfl]
    ring
  · intro k _ hk
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_chi, if_neg, zero_mul, mul_zero]
    intro h0
    apply hk
    have := congrArg (· + m) h0
    simp only [zero_add] at this
    rwa [add_right_comm, K3_add_self, zero_add] at this
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- **`Σ_e Z_e = Z`.** -/
theorem sum_Zsec (β : ℝ) (N : Fin 4 → ℕ) : ∑ e, Zsec G β N e = ZqG G β N := by
  rw [← Ztw_zero, Ztw_eq_sum]
  simp

/-- `0 < Z_0`: the neutral sector is an average of positive integrals. -/
theorem Zsec_zero_pos {β : ℝ} (hβ : 0 ≤ β) (N : Fin 4 → ℕ) : 0 < Zsec G β N 0 := by
  unfold Zsec
  simp only [chi_zero_left, one_mul]
  exact mul_pos (by norm_num) (Finset.sum_pos (fun m _ => Ztw_pos hβ N m) Finset.univ_nonempty)

/-- **The neutral sector dominates**: `Z_e ≤ Z_0`. -/
theorem Zsec_le_neutral {β : ℝ} (hβ : 0 ≤ β) (N : Fin 4 → ℕ) (e : K3) :
    Zsec G β N e ≤ Zsec G β N 0 := by
  unfold Zsec
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
  rw [chi_zero_left]
  exact mul_le_mul_of_nonneg_right (chi_le_one e m) (Ztw_pos hβ N m).le

/-! ## The transfer form -/

theorem stack_isSliced {n : ℕ} {S : Fin 3 → ℕ} (m : K3) :
    IsSliced (fun p => stack m (fun _ => rq (n + 1) S (-1, 0)) (plaqMap (rq (n + 1) S) p))
      fun t => if t = -1 then m else 0 := by
  constructor
  · intro t y k l hkl
    simp [stack, stack1, plaqMap, Fin.succ_ne_zero]
  · intro t y k
    have key : stack1 k (rq (n + 1) S (-1, 0))
        (plaqMap (rq (n + 1) S) ⟨site t y, 0, k.succ, Fin.succ_pos k⟩) =
        if t = -1 ∧ y k = 0 then 1 else 0 := by
      unfold stack1
      exact if_congr ⟨fun c => ⟨c.2.2.1, c.2.2.2⟩, fun c => ⟨rfl, rfl, c.1, c.2⟩⟩ rfl rfl
    show (∑ i, m i • stack1 i _) _ = _
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · rw [Pi.smul_apply, key, smul_eq_mul]
      by_cases ht : t = -1 <;> by_cases hy : y k = 0 <;> simp [ht, hy, tw]
    · intro i _ hi
      have : k.succ ≠ i.succ := fun e => hi (Fin.succ_injective _ e).symm
      simp [stack1, plaqMap, this]
    · intro hk; exact absurd (Finset.mem_univ k) hk

theorem Ztw_eq_trace (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (m : K3) :
    Ztw G β (Fin.cons (n + 1) S : Fin 4 → ℕ) m =
      ∫ a, kpowG G β n (a, twistV h m a) ∂(sHaarG G (S := S)) := by
  rw [Ztw_eq h β _ m fun _ => rq (n + 1) S (-1, 0), ← twPartition_eq_trace h hβ m
    (stack_isSliced (n := n) (S := S) m)]
  exact (twPartition_iso (rq (n + 1) S) rq_shift β _).symm

/-- **Each sector is a positive trace in the time extent.** -/
theorem Zsec_family (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β)
    {b c f : ℕ} (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (e : K3) :
    ∃ (ι : Type) (μ : ι → ℝ), (∀ i, 0 ≤ μ i) ∧
      ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (Zsec G β ![t, b, c, f] e) := by
  haveI : ∀ k, NeZero ((![b, c, f] : Fin 3 → ℕ) k) := fun k => by
    fin_cases k
    · exact ⟨hb.ne'⟩
    · exact ⟨hc.ne'⟩
    · exact ⟨hf.ne'⟩
  obtain ⟨ι, μ, h0, hs⟩ := sector_eigen (S := ![b, c, f]) h hβ e
  refine ⟨ι, μ, h0, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
  unfold Zsec
  rw [vec_cons_eq]
  simp only [Ztw_eq_trace h hβ (k + 1) ![b, c, f]]
  exact hs k

/-- **`Z_e ≥ 0`.** -/
theorem Zsec_nonneg (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β)
    {t b c f : ℕ} (ht : 2 ≤ t) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (e : K3) :
    0 ≤ Zsec G β ![t, b, c, f] e := by
  obtain ⟨ι, μ, h0, hs⟩ := Zsec_family h hβ hb hc hf e
  exact (hs t ht).nonneg fun i => pow_nonneg (h0 i) t

/-- **`Z_twist(m) ≤ Z`.** -/
theorem Ztw_le (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β)
    {t b c f : ℕ} (ht : 2 ≤ t) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (m : K3) :
    Ztw G β ![t, b, c, f] m ≤ ZqG G β ![t, b, c, f] := by
  rw [Ztw_eq_sum, ← sum_Zsec]
  exact Finset.sum_le_sum fun e _ =>
    mul_le_of_le_one_left (Zsec_nonneg h hβ ht hb hc hf e) (chi_le_one e m)

/-- Doubling: `Z_e(2t) ≤ Z_e(t)²`, and `Z_e(2t) > 0` iff `Z_e(t) > 0`. -/
theorem Zsec_double (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β)
    {t b c f : ℕ} (ht : 2 ≤ t) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (e : K3) :
    Zsec G β ![2 * t, b, c, f] e ≤ Zsec G β ![t, b, c, f] e ^ 2 ∧
      (0 < Zsec G β ![t, b, c, f] e → 0 < Zsec G β ![2 * t, b, c, f] e) := by
  obtain ⟨ι, μ, h0, hs⟩ := Zsec_family h hβ hb hc hf e
  have h1 := hs t ht
  have h2 := hs (2 * t) (by omega)
  have hle : ∀ i, μ i ^ t ≤ Zsec G β ![t, b, c, f] e := fun i =>
    le_hasSum h1 i fun j _ => pow_nonneg (h0 j) t
  constructor
  · rw [sq]
    refine hasSum_le (fun i => ?_) h2 (h1.mul_left (Zsec G β ![t, b, c, f] e))
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (hle i) (pow_nonneg (h0 i) t)
  · intro hpos
    obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
      by_contra hc'
      push Not at hc'
      have : (fun i => μ i ^ t) = fun _ => 0 := by
        funext i; rw [hc' i, zero_pow (by omega)]
      rw [this] at h1
      exact hpos.ne (hasSum_zero.unique h1)
    exact (pow_pos (lt_of_le_of_ne (h0 i) (Ne.symm hi)) _).trans_le
      (le_hasSum h2 i fun j _ => pow_nonneg (h0 j) _)

end YangMills.TrackH
