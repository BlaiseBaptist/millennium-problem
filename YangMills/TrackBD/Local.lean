import YangMills.TrackBD.Spectral
import YangMills.TrackB.Equicontinuity

/-!
# Track BD, part 3: where the defect is small, its β-derivative one scale up is much smaller

`abs_deriv_defect_le`: for every gauge group, `β ≥ 0`, `L ≥ 2`, if `defect(β, L) ≤ 0.008` then
`|∂_β defect(β, 2L)| ≤ 2·10⁶ · L⁴ · defect(β, L)^{3/2}`.

`excited_time`: the excited weight of the slice `(4L)³` at time `L` is at most `16.3 defect(L)`. Its
proof is the chain of doubling steps inside `E8.E8_step2` (José Cláudio da Silva Junior, MIT), whose
intermediate bound is not exported there.
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.TrackB

namespace YangMills.TrackBD

/-- The last intermediate bound of `E8.E8_step2`. -/
theorem slab_step {F : ℕ → ℕ → ℕ → ℕ → ℝ} (h : E8.Hyp2 F) (L : ℕ) (hL : 2 ≤ L) {δ : ℝ}
    (hδ : δ ≤ 0.008) (h0 : E8.seed0 F L ≤ δ) (h1 : E8.seed1 F L ≤ δ) (h2 : E8.seed2 F L ≤ δ)
    (h3 : E8.seed3 F L ≤ δ) :
    2 * F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) L
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) (2 * L) ≤ 8.1456 * δ := by
  unfold E8.seed0 E8.seed1 E8.seed2 E8.seed3 at *
  have a2 : 2 ≤ 2 * L := by omega
  have a4 : 2 ≤ 2 * (2 * L) := by omega
  have e1n : 0 ≤ 2 * F L (2 * L) (2 * L) (2 * L) - F (2 * L) (2 * L) (2 * L) (2 * L) := by
    linarith [h.sub0 L (2 * L) (2 * L) (2 * L) hL a2 a2 a2]
  have hδ0 : 0 ≤ δ := le_trans e1n h0
  have hδδ : δ * δ ≤ 0.008 * δ := mul_le_mul_of_nonneg_right hδ hδ0
  have A1 : 2 * F (2 * L) (2 * L) (2 * L) (2 * L) - F (2 * (2 * L)) (2 * L) (2 * L) (2 * L)
      ≤ 0.65 * δ ^ 2 := by
    have := h.dbl0 L (2 * L) (2 * L) (2 * L) hL a2 a2 a2 (by linarith)
    have hs := E8.sq_le_of_le e1n h0
    nlinarith [sq_nonneg δ]
  have e2n : 0 ≤ 2 * F (2 * (2 * L)) L (2 * L) (2 * L)
      - F (2 * (2 * L)) (2 * L) (2 * L) (2 * L) := by
    linarith [h.sub1 (2 * (2 * L)) L (2 * L) (2 * L) a4 hL a2 a2]
  have hal2 := h.sub0 (2 * L) L (2 * L) (2 * L) a2 hL a2 a2
  have e2b : 2 * F (2 * (2 * L)) L (2 * L) (2 * L)
      - F (2 * (2 * L)) (2 * L) (2 * L) (2 * L) ≤ 2.0052 * δ := by nlinarith [hal2, h1, A1, hδδ]
  have A2 : 4 * F (2 * L) (2 * L) (2 * L) (2 * L) - F (2 * (2 * L)) (2 * (2 * L)) (2 * L) (2 * L)
      ≤ 3.9 * δ ^ 2 := by
    have := h.dbl1 (2 * (2 * L)) L (2 * L) (2 * L) a4 hL a2 a2 (by linarith)
    have hs := E8.sq_le_of_le e2n e2b
    nlinarith [sq_nonneg δ]
  have e3n : 0 ≤ 2 * F (2 * (2 * L)) (2 * (2 * L)) L (2 * L)
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * L) (2 * L) := by
    linarith [h.sub2 (2 * (2 * L)) (2 * (2 * L)) L (2 * L) a4 a4 hL a2]
  have hal3a := h.sub0 (2 * L) (2 * (2 * L)) L (2 * L) a2 a4 hL a2
  have hal3b := h.sub1 (2 * L) (2 * L) L (2 * L) a2 a2 hL a2
  have e3b : 2 * F (2 * (2 * L)) (2 * (2 * L)) L (2 * L)
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * L) (2 * L) ≤ 4.0312 * δ := by
    nlinarith [hal3a, hal3b, h2, A2, hδδ]
  have A3 : 8 * F (2 * L) (2 * L) (2 * L) (2 * L)
      - F (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) (2 * L) ≤ 18.2 * δ ^ 2 := by
    have := h.dbl2 (2 * (2 * L)) (2 * (2 * L)) L (2 * L) a4 a4 hL a2 (by linarith)
    have hs := E8.sq_le_of_le e3n e3b
    nlinarith [sq_nonneg δ]
  have hal4a := h.sub0 (2 * L) (2 * (2 * L)) (2 * (2 * L)) L a2 a4 a4 hL
  have hal4b := h.sub1 (2 * L) (2 * L) (2 * (2 * L)) L a2 a2 a4 hL
  have hal4c := h.sub2 (2 * L) (2 * L) (2 * L) L a2 a2 a2 hL
  nlinarith [hal4a, hal4b, hal4c, h3, A3, hδδ]

variable {d : ℕ} (G : UGroup d)

/-- `2 F(L, (4L)³) − F(2L, (4L)³) ≤ 8.1456 defect(L)`. -/
theorem slab_defect {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L) (hd : defect G β L ≤ 0.008) :
    2 * FwG G β L (4 * L) (4 * L) (4 * L) - FwG G β (2 * L) (4 * L) (4 * L) (4 * L) ≤
      8.1456 * defect G β L := by
  have h := slab_step (RPrime.hyp_of_ordSpectral (ordSpectralRep_wilson (G := G) hβ)) L hL hd
    le_rfl (by simp only [defect, E8.seed1, E8.seed0, Fw_swap1 (G := G) β (2 * L) L]; exact le_rfl)
    (by simp only [defect, E8.seed2, E8.seed0, Fw_swap2 (G := G) β (2 * L) (2 * L) L]; exact le_rfl)
    (by simp only [defect, E8.seed3, E8.seed0, Fw_swap3 (G := G) β (2 * L) (2 * L) (2 * L) L]
        exact le_rfl)
  rw [Fw_swap3 (G := G) β _ _ _ L, Fw_swap3 (G := G) β _ _ _ (2 * L),
    show 2 * (2 * L) = 4 * L by ring] at h
  exact h

variable {G}

/-- Excited weights from a slab bound: `X(2L − 1) ≤ (2ε)^{3/2}` when `2 F(L) − F(2L) ≤ ε`. -/
theorem excited_bound {β : ℝ} {L n : ℕ} (hL : 2 ≤ L) {ι : Type} {μ : ι → ℝ} {j0 : ι}
    (h0 : ∀ i, 0 ≤ μ i) (hmax : ∀ i, μ i ≤ μ j0) (hpos : 0 < μ j0)
    (hZ : ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (ZqG G β ![t, n, n, n])) {ε : ℝ}
    (hε : 2 * FwG G β L n n n - FwG G β (2 * L) n n n ≤ ε) (hε1 : 2 * ε ≤ 1) :
    RPrime.X (exRatio μ j0) (2 * L - 1) ≤ (2 * ε) * Real.sqrt (2 * ε) ∧
      (∀ s t, 2 ≤ s → s ≤ t → RPrime.X (exRatio μ j0) t ≤ RPrime.X (exRatio μ j0) s) := by
  have hr0 : ∀ i, 0 ≤ exRatio μ j0 i := fun i => by
    unfold exRatio; split_ifs; exacts [le_rfl, div_nonneg (h0 i) hpos.le]
  have hr1 : ∀ i, exRatio μ j0 i ≤ 1 := fun i => by
    unfold exRatio; split_ifs; exacts [zero_le_one, (div_le_one hpos).2 (hmax i)]
  have hsum : ∀ s, 2 ≤ s → Summable fun i => exRatio μ j0 i ^ s := fun s hs2 => by
    refine Summable.of_nonneg_of_le (fun i => pow_nonneg (hr0 i) s) (fun i => ?_)
      ((hZ s hs2).summable.div_const (μ j0 ^ s))
    unfold exRatio; split_ifs
    · rw [zero_pow (by omega)]; exact div_nonneg (pow_nonneg (h0 i) s) (pow_pos hpos s).le
    · rw [div_pow]
  have hmono : ∀ s t, 2 ≤ s → s ≤ t →
      RPrime.X (exRatio μ j0) t ≤ RPrime.X (exRatio μ j0) s := fun s t hs hst =>
    (hsum t (hs.trans hst)).tsum_le_tsum
      (fun i => pow_le_pow_of_le_one (hr0 i) (hr1 i) hst) (hsum s hs)
  refine ⟨?_, hmono⟩
  have hF : ∀ t, 2 ≤ t → FwG G β t n n n =
      t * Real.log (μ j0) + Real.log (1 + RPrime.X (exRatio μ j0) t) := fun t ht => by
    unfold FwG
    rw [← (hZ t ht).tsum_eq]
    exact log_tsum_eq_spectral h0 hpos (by omega) (hZ t ht).summable
  have hX0 := fun t => RPrime.X_nonneg hr0 t
  set x := RPrime.X (exRatio μ j0) L with hx
  have hxε : x ≤ 2 * ε := by
    have h1 : 2 * Real.log (1 + x) - Real.log (1 + RPrime.X (exRatio μ j0) (2 * L)) ≤ ε := by
      have := hε
      rw [hF L hL, hF (2 * L) (by omega)] at this
      push_cast at this
      linarith
    have := RPrime.excited_le_two_defect (hX0 (2 * L)) (hmono L (2 * L) hL (by omega)) rfl
      (h1.trans (by linarith))
    linarith
  have hε0 : 0 ≤ 2 * ε := (hX0 L).trans hxε
  -- each excited ratio
  have hri : ∀ i, exRatio μ j0 i ^ (L - 1) ≤ Real.sqrt (2 * ε) := fun i => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul]
    refine (pow_le_pow_of_le_one (hr0 i) (hr1 i) (by omega : L ≤ (L - 1) * 2)).trans ?_
    exact ((hsum L hL).le_tsum i fun j _ => pow_nonneg (hr0 j) L).trans hxε
  have h2 : RPrime.X (exRatio μ j0) (2 * L - 1) ≤ x * Real.sqrt (2 * ε) := by
    rw [hx]
    unfold RPrime.X
    rw [← tsum_mul_right]
    refine (hsum _ (by omega)).tsum_le_tsum (fun i => ?_) ((hsum L hL).mul_right _)
    rw [show 2 * L - 1 = L + (L - 1) by omega, pow_add]
    exact mul_le_mul_of_nonneg_left (hri i) (pow_nonneg (hr0 i) L)
  exact h2.trans (mul_le_mul_of_nonneg_right hxε (Real.sqrt_nonneg _))

theorem card_slab (n : ℕ) [NeZero n] :
    (Fintype.card (SPlaq fun _ => n) : ℝ) + Fintype.card (SLink fun _ => n) = 6 * (n : ℝ) ^ 3 := by
  have h1 : Fintype.card (SSite fun _ => n) = n ^ 3 := by simp [SSite, ZMod.card]
  have h2 : Fintype.card {d : Fin 3 × Fin 3 // d.1 < d.2} = 3 := by decide
  rw [Fintype.card_prod, Fintype.card_prod, h1, h2, Fintype.card_fin]
  push_cast; ring

variable (G)

/-- The derivative of the defect as a difference of mean actions per time step. -/
theorem hasDerivAt_defect_two {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} [NeZero (2 * L)] [NeZero (4 * L)] :
    HasDerivAt (fun b => defect G b (2 * L))
      (4 * L * (meanAct G (fun _ => 4 * L) (4 * L) β / ((4 * L : ℕ) : ℝ)
        - meanAct G (fun _ => 4 * L) (2 * L) β / ((2 * L : ℕ) : ℝ))) β := by
  have hF : ∀ (t : ℕ) [NeZero t] (b : ℝ), FwG G b t (4 * L) (4 * L) (4 * L) =
      Real.log (partitionG G (Site := RTorus t fun _ => 4 * L) b) := fun t _ b => by
    rw [partition_rtorus_eq_Zq]
    unfold FwG
    congr 2
    funext i; fin_cases i <;> rfl
  have e : (fun b => defect G b (2 * L)) = fun b =>
      2 * Real.log (partitionG G (Site := RTorus (2 * L) fun _ => 4 * L) b) -
        Real.log (partitionG G (Site := RTorus (4 * L) fun _ => 4 * L) b) := by
    funext b
    rw [← hF, ← hF]
    show 2 * FwG G b (2 * L) (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) -
      FwG G b (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) = _
    rw [show 2 * (2 * L) = 4 * L by ring]
  rw [e]
  have hL : (L : ℝ) ≠ 0 := by
    have := NeZero.ne (2 * L); exact_mod_cast (by omega : L ≠ 0)
  refine (((hasDerivAt_log_partition hβ).const_mul 2).sub (hasDerivAt_log_partition hβ)).congr_deriv ?_
  push_cast
  field_simp
  ring

/-- **The local scale bound.** Where the defect at scale `L` is at most `0.008`, the `β`-derivative
at scale `2L` is at most `2·10⁶ L⁴ defect(L)^{3/2}`. Every gauge group, every `β ≥ 0`, `L ≥ 2`. -/
theorem abs_deriv_defect_le {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L)
    (hd : defect G β L ≤ 0.008) :
    |deriv (fun b => defect G b (2 * L)) β| ≤
      2 * 10 ^ 6 * (L : ℝ) ^ 4 * (defect G β L * Real.sqrt (defect G β L)) := by
  haveI : NeZero (2 * L) := ⟨by omega⟩
  haveI : NeZero (4 * L) := ⟨by omega⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hδ0 : 0 ≤ defect G β L := defect_nonneg G hβ (by omega)
  set δ := defect G β L with hδ
  obtain ⟨ι, μ, j0, q, h0, hmax, hpos, hZ, hm⟩ := meanAct_spectral G (fun _ => 4 * L) hβ
  have hZ' : ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (ZqG G β ![t, 4 * L, 4 * L, 4 * L]) := by
    intro t ht
    have e1 : (![t, 4 * L, 4 * L, 4 * L] : Fin 4 → ℕ) = Fin.cons t (fun _ => 4 * L) := by
      funext i; fin_cases i <;> rfl
    rw [e1]; exact hZ t ht
  obtain ⟨hX, hmono⟩ := excited_bound hL h0 hmax hpos hZ' (slab_defect G hβ hL hd)
    (by linarith)
  set x := RPrime.X (exRatio μ j0) (2 * L - 1) with hx
  have h2 := hm (2 * L) (by omega)
  have h4 := hm (4 * L) (by omega)
  rw [card_slab] at h2 h4
  have m1 := hmono (2 * L - 1) (2 * L) (by omega) (by omega)
  have m2 := hmono (2 * L - 1) (4 * L - 1) (by omega) (by omega)
  have m3 := hmono (2 * L - 1) (4 * L) (by omega) (by omega)
  rw [← hx] at m1 m2 m3
  have hC : (0 : ℝ) ≤ 2 * (6 * ((4 * L : ℕ) : ℝ) ^ 3) := by positivity
  have b2 := h2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl m1) hC)
  have b4 := h4.trans (mul_le_mul_of_nonneg_left (add_le_add m2 m3) hC)
  rw [(hasDerivAt_defect_two G hβ).deriv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * L)]
  have b := abs_sub_le (meanAct G (fun _ => 4 * L) (4 * L) β / ((4 * L : ℕ) : ℝ)) q
    (meanAct G (fun _ => 4 * L) (2 * L) β / ((2 * L : ℕ) : ℝ))
  rw [abs_sub_comm q] at b
  have hs : Real.sqrt (2 * (8.1456 * δ)) ≤ 4.05 * Real.sqrt δ := by
    rw [show 2 * (8.1456 * δ) = 16.2912 * δ by ring, Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hx' : x ≤ 66 * (δ * Real.sqrt δ) := by
    refine hX.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
    have := mul_nonneg hδ0 (Real.sqrt_nonneg δ)
    nlinarith
  have hfin : |meanAct G (fun _ => 4 * L) (4 * L) β / ((4 * L : ℕ) : ℝ) -
      meanAct G (fun _ => 4 * L) (2 * L) β / ((2 * L : ℕ) : ℝ)| ≤ 3072 * (L : ℝ) ^ 3 * x := by
    refine b.trans ((add_le_add b4 b2).trans (le_of_eq ?_))
    push_cast; ring
  calc _ ≤ 4 * (L : ℝ) * (3072 * (L : ℝ) ^ 3 * x) := mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 12288 * (L : ℝ) ^ 4 * x := by ring
    _ ≤ 12288 * (L : ℝ) ^ 4 * (66 * (δ * Real.sqrt δ)) := by gcongr
    _ ≤ _ := by
        have : 0 ≤ (L : ℝ) ^ 4 * (δ * Real.sqrt δ) := by positivity
        nlinarith

end YangMills.TrackBD

#print axioms YangMills.TrackBD.abs_deriv_defect_le
