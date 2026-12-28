import YangMills.TrackBI.Tree
import YangMills.TrackE.SU2
import YangMills.Target

/-!
# Track BI, part 8: an upper bound for the defect at weak coupling

`defect_le_general`: for every gauge group there is `C` with
`defect G β L ≤ C (L³ + L² log (1 / m(β^{-1/2})))` for `β ≥ 1`, `L ≥ 2`, where `m(r)` is the Haar measure
of a ball of radius `r`. For SU(2) this is `defect ≤ C (L³ + L² log β)` (`su2_defect_upper`).
Method: with `μ_i` the eigenvalues of the transfer matrix of the slice `(2L)³` and `μ₀` the largest,
`defect ≤ 2 log Σ (μ_i/μ₀)²`; the two-step trace and `μ₀` are bounded with the same power of `β` per site.
This is far from what step scaling needs: a bound independent of `β` at `L ~ twoLoopLength β`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackBI

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackE

variable {d : ℕ} {G : UGroup d}

/-- `defect ≤ 2 (log Z(2, S) - 2 log μ₀)`, and `μ₀` is the exponential growth rate of `Z(n, S)`. -/
theorem defect_le_two_step {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L) : ∃ lam : ℝ,
    defect G β L ≤ 2 * (Real.log (ZqG G β ![2, 2 * L, 2 * L, 2 * L]) - 2 * lam) ∧
      ∀ n, 2 ≤ n → Real.log (ZqG G β ![n, 2 * L, 2 * L, 2 * L]) ≤
        (n - 2) * lam + Real.log (ZqG G β ![2, 2 * L, 2 * L, 2 * L]) := by
  have h2 : 2 ≤ 2 * L := by omega
  obtain ⟨ι, μ, j0, h0, hmax, hpos, hs⟩ := eigen_family (G := G) hβ h2 h2 h2
  have hZ : ∀ n, 2 ≤ n → μ j0 ^ n ≤ ZqG G β ![n, 2 * L, 2 * L, 2 * L] := fun n hn =>
    le_hasSum (hs n hn) j0 fun i _ => pow_nonneg (h0 i) _
  have hZp : ∀ n, 2 ≤ n → 0 < ZqG G β ![n, 2 * L, 2 * L, 2 * L] := fun n hn =>
    (pow_pos hpos n).trans_le (hZ n hn)
  have hle : ∀ n, 2 ≤ n → Real.log (ZqG G β ![n, 2 * L, 2 * L, 2 * L]) ≤
      (n - 2) * Real.log (μ j0) + Real.log (ZqG G β ![2, 2 * L, 2 * L, 2 * L]) := fun n hn => by
    have h1 : ZqG G β ![n, 2 * L, 2 * L, 2 * L] ≤
        μ j0 ^ (n - 2) * ZqG G β ![2, 2 * L, 2 * L, 2 * L] := by
      refine hasSum_le (fun i => ?_) (hs n hn) ((hs 2 le_rfl).mul_left (μ j0 ^ (n - 2)))
      calc μ i ^ n = μ i ^ (n - 2) * μ i ^ 2 := by rw [← pow_add]; congr 1; omega
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (hmax i) _)
          (pow_nonneg (h0 i) 2)
    have h3 := Real.log_le_log (hZp n hn) h1
    rwa [Real.log_mul (pow_pos hpos _).ne' (hZp 2 le_rfl).ne', Real.log_pow,
      Nat.cast_sub hn, Nat.cast_ofNat] at h3
  refine ⟨Real.log (μ j0), ?_, hle⟩
  have h1 := hle L hL
  have h3 := Real.log_le_log (pow_pos hpos _) (hZ (2 * L) h2)
  rw [Real.log_pow] at h3
  have hd : defect G β L = 2 * Real.log (ZqG G β ![L, 2 * L, 2 * L, 2 * L]) -
      Real.log (ZqG G β ![2 * L, 2 * L, 2 * L, 2 * L]) := rfl
  rw [hd]
  push_cast at h3
  linarith

/-- **Upper bound for the defect, every gauge group.** -/
theorem defect_le_general [NeZero d] : ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 < β → 0 < m G (1 / √β) →
    ∀ L : ℕ, 2 ≤ L →
      defect G β L ≤ C * (L : ℝ) ^ 3 - 24 * (L : ℝ) ^ 2 * Real.log (m G (1 / √β)) := by
  obtain ⟨C₁, hC₁, hJ⟩ := singleLink_le (G := G)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨96 * |Real.log C₁| + 1536 / d, by positivity, fun β hβ hm L hL => ?_⟩
  obtain ⟨lam, h1, h2⟩ := defect_le_two_step (G := G) hβ.le hL
  set ℓ := Real.log (m G (1 / √β)) with hℓ
  have hN2 : ∀ n, 2 ≤ n → ∀ μ, 2 ≤ (![n, 2 * L, 2 * L, 2 * L] : Fin 4 → ℕ) μ := fun n hn μ => by
    fin_cases μ <;> simp <;> omega
  have hNZ : ∀ n, 2 ≤ n → ∀ μ, NeZero ((![n, 2 * L, 2 * L, 2 * L] : Fin 4 → ℕ) μ) :=
    fun n hn μ => ⟨by have := hN2 n hn μ; omega⟩
  have hcard : ∀ n (hn : 2 ≤ n), haveI := hNZ n hn;
      (Fintype.card (QTorus ![n, 2 * L, 2 * L, 2 * L]) : ℝ) = n * (8 * L ^ 3) := fun n hn => by
    haveI := hNZ n hn
    rw [card_site]; simp; ring
  have hrβ : β * (1 / √β) ^ 2 = 1 := by rw [div_pow, one_pow, Real.sq_sqrt hβ.le]; field_simp
  -- two time slices
  have hu : Real.log (ZqG G β ![2, 2 * L, 2 * L, 2 * L]) ≤
      (6 * (8 * L ^ 3) - 12 * L ^ 2) * Real.log (singleLink G β) := by
    haveI := hNZ 2 le_rfl
    rw [Zq_eq]
    refine (partition_upper (G := G) (hN2 2 le_rfl) hβ.le).trans (le_of_eq ?_)
    have hW : (((![2, 2 * L, 2 * L, 2 * L] : Fin 4 → ℕ) 2 *
        (![2, 2 * L, 2 * L, 2 * L] : Fin 4 → ℕ) 3 : ℕ) : ℝ) = 4 * L ^ 2 := by simp; ring
    rw [hcard 2 le_rfl, hW]
    push_cast
    ring
  -- many time slices
  have hlow : ∀ n, 2 ≤ n → n * (3 * (8 * L ^ 3) * ℓ - 48 / d * (8 * L ^ 3)) + 4 * L ^ 2 * ℓ ≤
      Real.log (ZqG G β ![n, 2 * L, 2 * L, 2 * L]) := fun n hn => by
    haveI := hNZ n hn
    rw [Zq_eq]
    have h := partition_lower_tree (G := G) (N := ![n, 2 * L, 2 * L, 2 * L]) (r := 1 / √β) (β := β)
      (by positivity) hβ.le
    have h3 := Real.log_le_log (by positivity) h
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at h3
    push_cast at h3
    rw [hcard n hn] at h3
    refine (le_of_eq ?_).trans h3
    have e : β * (6 * (n * (8 * (L : ℝ) ^ 3)) * ((4 * (1 / √β)) ^ 2 / (2 * d))) =
        48 / d * (n * (8 * L ^ 3)) := by
      have : (4 * (1 / √β)) ^ 2 = 16 * (1 / √β) ^ 2 := by ring
      rw [this, show β * (6 * (n * (8 * (L : ℝ) ^ 3)) * (16 * (1 / √β) ^ 2 / (2 * d))) =
        48 / d * (n * (8 * L ^ 3)) * (β * (1 / √β) ^ 2) by ring, hrβ, mul_one]
    rw [e, ← hℓ]
    ring
  -- hence a lower bound for the growth rate
  have hlam : 3 * (8 * L ^ 3) * ℓ - 48 / d * (8 * L ^ 3) ≤ lam := by
    by_contra hc
    push Not at hc
    set x := 3 * (8 * (L : ℝ) ^ 3) * ℓ - 48 / d * (8 * L ^ 3) - lam with hx
    have hx0 : 0 < x := by linarith
    set K := Real.log (ZqG G β ![2, 2 * L, 2 * L, 2 * L]) - 2 * lam - 4 * L ^ 2 * ℓ with hK
    obtain ⟨n, hn⟩ := exists_nat_gt (K / x)
    have h3 := (hlow (n + 2) (by omega)).trans (h2 (n + 2) (by omega))
    rw [div_lt_iff₀ hx0] at hn
    push_cast at h3
    nlinarith
  have hJl := Real.log_le_log singleLink_pos (hJ β hβ)
  rw [Real.log_mul hC₁.ne' hm.ne'] at hJl
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hco : 0 ≤ 6 * (8 * (L : ℝ) ^ 3) - 12 * L ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (L : ℝ)) (by linarith : (0 : ℝ) ≤ L - 2), sq_nonneg (L : ℝ)]
  have h4 := hu.trans (mul_le_mul_of_nonneg_left hJl hco)
  have h5 : (6 * (8 * (L : ℝ) ^ 3) - 12 * L ^ 2) * Real.log C₁ ≤ 48 * L ^ 3 * |Real.log C₁| := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) hco).trans
      (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    nlinarith [sq_nonneg (L : ℝ)]
  have e6 : (96 * |Real.log C₁| + 1536 / d) * (L : ℝ) ^ 3 =
      2 * (48 * L ^ 3 * |Real.log C₁|) + 4 * (48 / d * (8 * L ^ 3)) := by ring
  rw [e6]
  nlinarith

/-- **Upper bound for the SU(2) defect**, explicit in `β` and `L`. -/
theorem su2_defect_upper : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1 ≤ β → ∀ L : ℕ, 2 ≤ L →
    defect UGroup.su2 β L ≤ C * (L : ℝ) ^ 3 + 36 * (L : ℝ) ^ 2 * Real.log β := by
  obtain ⟨C, hC, h⟩ := defect_le_general (G := UGroup.su2)
  obtain ⟨c, hc⟩ := su2_log_m_lower
  refine ⟨C + 24 * |c| + 1, by positivity, fun β hβ L hL => ?_⟩
  obtain ⟨hm, hl⟩ := hc β hβ
  have h1 := h β (by linarith) hm L hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have h2 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 24 * (L : ℝ) ^ 2)
  have h3 : 24 * (L : ℝ) ^ 2 * c ≤ 24 * |c| * L ^ 3 := by
    have a1 : (L : ℝ) ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    calc 24 * (L : ℝ) ^ 2 * c ≤ 24 * L ^ 2 * |c| :=
          mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)
      _ ≤ 24 * L ^ 3 * |c| := by gcongr
      _ = _ := by ring
  have h4 : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by positivity
  nlinarith

end YangMills.TrackBI

#print axioms YangMills.TrackBI.defect_le_general
#print axioms YangMills.TrackBI.su2_defect_upper
