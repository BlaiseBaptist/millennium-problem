import YangMills.TrackTS.Sharp
import YangMills.TrackBF.Seed

/-!
# Track TS, part 3: is `TwoSpacing` true, and does it hide the infrared problem?

* `not_twoSpacing_of_lt_one`: false for `K < 1` (take `β = βr`), whatever `C`, `α`, `b`.
* `twoSpacing_of_scalingSeed`: T3 and `DefectFloor` (the defect does not fall faster than `exp(-μ L/ξ)`; open) give
  `TwoSpacing` with `C = 0`, hence for every `α`: with `K` free, a gapped theory satisfies it with no error term.
* `z2_carry`: ℤ₂ satisfies the weakest version `Carry`, unconditionally, for every rate and box. It has no seed for `β ≥ 1`
  (`TrackBF.z2_no_seed`). So `Carry` does not by itself contain a gap.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMills.TrackME YangMills.TrackE
  YangMills.TrackBF

namespace YangMills.TrackTS

/-- `TwoSpacing` is false for `K < 1`. -/
theorem not_twoSpacing_of_lt_one {C α b K : ℝ} (hK : K < 1) : ¬ TwoSpacing C α b K := by
  intro h
  set β := max b 1 with hβ
  have h0 : 0 < β := by linarith [le_max_right b 1]
  have hξ := twoLoopLength_pos h0
  obtain ⟨n, hn⟩ := exists_nat_ge (max 8 (twoLoopLength β))
  have h8 : (8 : ℝ) ≤ n := (le_max_left _ _).trans hn
  obtain ⟨L', h1, h2, -⟩ := h β (le_max_left _ _) n (by exact_mod_cast h8)
    ((le_max_right _ _).trans hn) β le_rfl
  have h3 : (n : ℝ) ≤ L' := by exact_mod_cast h1
  rw [mul_assoc, div_mul_cancel₀ _ hξ.ne'] at h2
  nlinarith

/-- **OPEN.** The SU(2) defect does not fall faster than `exp(-μ L/ξ)`: some excitation has a bounded physical mass. -/
def DefectFloor (μ b : ℝ) : Prop :=
  ∀ β, b ≤ β → ∀ L : ℕ, 8 ≤ L → twoLoopLength β ≤ L →
    Real.exp (-(μ * (L / twoLoopLength β))) ≤ defect UGroup.su2 β L

/-- **If SU(2) has a scaling gap of the expected kind, `TwoSpacing` holds with no error term**, for every `α`. -/
theorem twoSpacing_of_scalingSeed {μ b : ℝ} (hμ : 0 ≤ μ) (h : SU2ScalingSeed)
    (hf : DefectFloor μ b) : ∃ b' K : ℝ, 0 < b' ∧ 0 < K ∧ ∀ α, TwoSpacing 0 α b' K := by
  obtain ⟨K₀, β₀, hK₀, hβ₀, H⟩ := h
  -- a multiple of the seed scale that is at least `ξ`
  set Q : ℝ := K₀ + 1 with hQ
  obtain ⟨n, hn⟩ := exists_nat_ge (100 * Q * (μ + 1))
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  refine ⟨max (max b β₀) 1, 2 * n * Q, lt_of_lt_of_le one_pos (le_max_right _ _), by positivity,
    fun α βr hβr L hL hξL β hβ => ?_⟩
  have hb : b ≤ βr := (le_max_left _ _).trans ((le_max_left _ _).trans hβr)
  have h1r : 1 ≤ βr := (le_max_right _ _).trans hβr
  have h0β : β₀ ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans hβr)).trans hβ
  have hr := twoLoopLength_pos (show 0 < βr by linarith)
  have hξ := twoLoopLength_pos (show 0 < β by linarith)
  have hmono := twoLoopLength_mono h1r hβ
  set R : ℝ := L / twoLoopLength βr with hR
  have hR1 : 1 ≤ R := (one_le_div hr).2 hξL
  have hLR : (L : ℝ) = R * twoLoopLength βr := by rw [hR, div_mul_cancel₀ _ hr.ne']
  obtain ⟨S, hS, hSK⟩ := H β h0β
  have hS0 : (0 : ℝ) < S := by exact_mod_cast (by have := hS.1; omega : 0 < S)
  -- `L'` between `n R (S + ξ)`-ish bounds: `L' = ⌈n R Q ξ⌉`
  set y : ℝ := n * R * (Q * twoLoopLength β) with hy
  have hy1 : R * twoLoopLength β ≤ y := by
    have : 1 ≤ n * Q := by nlinarith
    have h2 : 0 < R * twoLoopLength β := by positivity
    calc R * twoLoopLength β ≤ (n * Q) * (R * twoLoopLength β) := le_mul_of_one_le_left h2.le this
      _ = y := by rw [hy]; ring
  have hyL : (L : ℝ) ≤ y := by
    refine le_trans ?_ hy1
    rw [hLR]; gcongr
  have hy8 : (1 : ℝ) ≤ y := by
    have : (8 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hyS : n * R * S ≤ y := by
    rw [hy]
    have : (S : ℝ) ≤ Q * twoLoopLength β := by rw [hQ]; nlinarith
    gcongr
  have hc := Nat.le_ceil y
  have hc' := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
  refine ⟨⌈y⌉₊, by exact_mod_cast hyL.trans hc, ?_, ?_⟩
  · have : 2 * n * Q * R * twoLoopLength β = 2 * y := by rw [hy]; ring
    rw [this]; linarith
  · have hSL : S ≤ ⌈y⌉₊ := by
      have : (S : ℝ) ≤ n * R * S := le_mul_of_one_le_left hS0.le (by nlinarith)
      exact_mod_cast (this.trans hyS).trans hc
    have hdec := TrackA.defect_decay (show 0 ≤ β by linarith) hS hSL
    have hfl := hf βr hb L hL hξL
    have hexp : (μ + 1) * R ≤ (⌈y⌉₊ : ℝ) / (100 * S) := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ (hyS.trans hc)
      have h3 : 100 * (μ + 1) ≤ n := by
        have : 1 ≤ Q := by rw [hQ]; linarith
        nlinarith
      have : (100 * (μ + 1)) * (R * S) ≤ n * (R * S) := by gcongr
      nlinarith
    have h2 : 2 * Real.exp (-((⌈y⌉₊ : ℝ) / (100 * S))) ≤ Real.exp (-(μ * R)) := by
      have e1 : Real.exp (-((⌈y⌉₊ : ℝ) / (100 * S))) ≤ Real.exp (-(μ * R)) * Real.exp (-1) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      have e2 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
      have e3 := Real.exp_pos (-(μ * R))
      nlinarith
    simp only [zero_mul, add_zero]
    exact hdec.trans (h2.trans hfl)

/-- **ℤ₂ satisfies `Carry`**, for every rate `A > 0`, box `L₀ ≥ 1` and error `e ≥ 10⁻²⁸`, and has no seed at `β ≥ 1`. -/
theorem z2_carry {A e : ℝ} {L₀ : ℕ} (hA : 0 < A) (hL₀ : 1 ≤ L₀) (he : 1 / 10 ^ 28 ≤ e) :
    Carry z2 A L₀ e ∧ ∀ β, 1 ≤ β → ∀ L, ¬ SeedAt z2 β L := by
  refine ⟨Eventually.frequently ?_, fun β hβ L => z2_no_seed hβ L⟩
  have hfl : Tendsto (fun β : ℝ => ⌊A * β⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hA)
  filter_upwards [hfl.eventually_ge_atTop 8, eventually_ge_atTop 1] with βr h8 h1
  have h256 : 256 ≤ side A L₀ βr := by
    have : 2 ^ 8 ≤ 2 ^ ⌊A * βr⌋₊ := Nat.pow_le_pow_right (by norm_num) h8
    unfold side
    calc 256 = 2 ^ 8 * 1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul this hL₀
  have hlow := z2_defect_lower_explicit h1 h256
  refine ⟨1, one_pos, ?_⟩
  have hlim := (tendsto_defect_z2 (by omega : 1 ≤ side A L₀ βr)).eventually_le_const
    (show 3 * Real.log 2 < 3 * Real.log 2 + 1 / 10 ^ 29 by norm_num)
  filter_upwards [hlim, tendsto_twoLoopLength.eventually_ge_atTop (side A L₀ βr : ℝ)] with β h2 h3
  refine ⟨side A L₀ βr, by omega, by rwa [one_mul], le_trans ?_ (le_max_left _ _)⟩
  norm_num at hlow h2 he ⊢
  linarith

end YangMills.TrackTS

#print axioms YangMills.TrackTS.not_twoSpacing_of_lt_one
#print axioms YangMills.TrackTS.twoSpacing_of_scalingSeed
#print axioms YangMills.TrackTS.z2_carry
