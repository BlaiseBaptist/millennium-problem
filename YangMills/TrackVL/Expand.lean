import YangMills.TrackVL.Valley

/-!
# Track VL, part 8 (lemma V5, first half): the twisted determinant near the trivial holonomies

`qN N φ = Σ_μ φ_μ² / N_μ²`. `rho_expand`: `|log rho N φ - log (N₀² qN N φ)| ≤ K₅ |φ|²` for `0 < |φ|² ≤ 1/4`, with one constant for all
boxes with sides between `L` and `2 L`, `L ≥ 4`. So `rho = φ₀² + Σ_j (N₀/N_j)² φ_j²` up to a relative error `O(|φ|²)`, uniformly in the
box.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset YangMillsMassGap YangMillsMassGap.R5 YangMills.TrackWC

namespace YangMills.TrackVL

/-! ## The nonzero modes -/

/-- The constant of `Fk_le`. -/
def K6 : ℝ := 64 * K1 * A0 ^ 3

theorem K6_nonneg : 0 ≤ K6 := by unfold K6; have := K1_pos; have := A0_nonneg; positivity

theorem sum_small {M : Fin 3 → ℕ} [∀ j, NeZero (M j)] {n : ℕ} {θ : Fin 3 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hθ : ∀ j, |θ j| ≤ Real.pi) (hM4 : ∀ j, 4 ≤ M j) (hM : ∀ j, M j ≤ 2 * n) :
    0 ≤ ∑ k ∈ (Rm M).erase 0, Fk n M θ c k ∧ ∑ k ∈ (Rm M).erase 0, Fk n M θ c k ≤ K6 * c := by
  have hK := K1_pos
  refine ⟨sum_nonneg fun k _ => Fk_nonneg n M θ hc k, ?_⟩
  have one : ∀ k ∈ (Rm M).erase 0, Fk n M θ c k ≤ 64 * K1 * c * gm k := fun k hk => by
    obtain ⟨h0, h1⟩ := mem_erase.1 hk
    have hu := um_le hθ hM4 h1
    obtain ⟨s1, s2⟩ := nV_ge (n := n) hθ hM h0
    have h2 := inv_PC_le hu (by linarith) hc
    have hP : 0 ≤ c / PC n (X (um M θ k)) := div_nonneg hc (PC_nonneg (X_nonneg _) _)
    have h3 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + c / PC n (X (um M θ k)))
    set s := n * Vn (um M θ k)
    have h4 : (s ^ 10)⁻¹ ≤ (s ^ 6)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ s1 (by norm_num))
    have h5 := h4.trans (inv_le_gm (by linarith) s2)
    unfold Fk
    calc _ ≤ c * K1 * (s ^ 10)⁻¹ := by linarith
      _ ≤ c * K1 * (64 * gm k) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ k ∈ (Rm M).erase 0, 64 * K1 * c * gm k := sum_le_sum one
    _ ≤ ∑ k ∈ Rm M, 64 * K1 * c * gm k :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun k _ _ => mul_nonneg (by positivity) (gm_nonneg k)
    _ = 64 * K1 * c * ∑ k ∈ Rm M, gm k := by rw [mul_sum]
    _ ≤ 64 * K1 * c * A0 ^ 3 := mul_le_mul_of_nonneg_left (sum_gm _) (by positivity)
    _ = _ := by unfold K6; ring

/-! ## The zero mode -/

theorem cw_near {φ : ℝ} (h : φ ^ 2 ≤ 1) : φ ^ 2 * (1 - φ ^ 2) ≤ cw φ := by
  have h1 : |φ| ≤ 4 := by nlinarith [abs_nonneg φ, sq_abs φ]
  have := (two_sub_cos_ge h1).2
  unfold cw; nlinarith [sq_nonneg (φ ^ 2)]

/-- `PC` at a small momentum. -/
theorem PC_near {n : ℕ} {u : Fin 3 → ℝ} {t : ℝ} (hu : ∀ j, |u j| ≤ 4) (ht : t ≤ 1 / 4) (h1 : (n * Vn u) ^ 2 ≤ 4 * t)
    (h2 : Vn u ^ 2 ≤ t) : (n * Vn u) ^ 2 * (1 - 2 * t) ≤ PC n (X u) ∧ PC n (X u) ≤ (n * Vn u) ^ 2 * (1 + 2 * t) := by
  have hV := Vn_nonneg u
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : 0 ≤ n * Vn u := by positivity
  have ht0 : 0 ≤ t := (sq_nonneg _).trans h2
  constructor
  · obtain ⟨ω, hω, h⟩ := exists_cosh (X_nonneg u)
    change X u = W ω at h
    obtain ⟨a1, _, a3⟩ := om_bounds hu hω h
    rw [h, PC_W]
    refine le_trans ?_ (sq_le_W (by positivity))
    have a4 : Vn u * (1 - t) ≤ ω := by
      have : Vn u ^ 3 ≤ Vn u * t := by
        calc Vn u ^ 3 = Vn u * Vn u ^ 2 := by ring
          _ ≤ _ := by gcongr
      linarith
    calc (n * Vn u) ^ 2 * (1 - 2 * t) ≤ (n * Vn u) ^ 2 * (1 - t) ^ 2 := by gcongr; nlinarith
      _ = (n * (Vn u * (1 - t))) ^ 2 := by ring
      _ ≤ _ := by gcongr; exact mul_nonneg hn (mul_nonneg hV (by linarith))
  · refine (PC_X_le n hu).trans ((W_le hs ?_).trans ?_)
    · nlinarith
    · have : (n * Vn u) ^ 4 = (n * Vn u) ^ 2 * (n * Vn u) ^ 2 := by ring
      rw [this]; nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (n * Vn u))]

theorem log_near_one {x y e : ℝ} (hx : 0 < x) (he : e ≤ 1 / 2) (h1 : x * (1 - e) ≤ y) (h2 : y ≤ x * (1 + e)) :
    |Real.log y - Real.log x| ≤ 2 * e := by
  have he0 : 0 ≤ e := by nlinarith
  have hy : 0 < y := lt_of_lt_of_le (mul_pos hx (by linarith)) h1
  have a1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have a2 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hy.ne' hx.ne'] at a1
  rw [Real.log_div hx.ne' hy.ne'] at a2
  have b1 : y / x ≤ 1 + e := by rw [div_le_iff₀ hx]; linarith
  have b2 : x / y ≤ 1 + 2 * e := by
    rw [div_le_iff₀ hy]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + 2 * e), mul_nonneg hx.le (mul_nonneg he0 (by linarith : 0 ≤ 1 - 2 * e))]
  exact abs_le.2 ⟨by linarith, by linarith⟩

section
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The quadratic form of the valley. -/
def qN (N : Fin 4 → ℕ) (φ : Fin 4 → ℝ) : ℝ := ∑ μ, φ μ ^ 2 / (N μ : ℝ) ^ 2

theorem N_pos (μ : Fin 4) : (0 : ℝ) < N μ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))

theorem qN_nonneg (φ : Fin 4 → ℝ) : 0 ≤ qN N φ := sum_nonneg fun _ _ => by positivity

theorem qN_pos {φ : Fin 4 → ℝ} (h : φ ≠ 0) : 0 < qN N φ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have := N_pos (N := N) i
  have hi' : φ i ≠ 0 := hi
  exact sum_pos' (fun μ _ => by positivity) ⟨i, mem_univ i, by positivity⟩

theorem qN_split (φ : Fin 4 → ℝ) (i : Fin 4) :
    qN N φ = φ i ^ 2 / (N i : ℝ) ^ 2 + qN N (Function.update φ i 0) := by
  have h1 : qN N φ = φ i ^ 2 / (N i : ℝ) ^ 2 + ∑ j : Fin 3, φ (i.succAbove j) ^ 2 / (N (i.succAbove j) : ℝ) ^ 2 :=
    Fin.sum_univ_succAbove _ i
  have h2 : qN N (Function.update φ i 0) = _ := Fin.sum_univ_succAbove _ i
  rw [h1, h2, Function.update_self]
  simp only [Function.update_of_ne (Fin.succAbove_ne i _)]
  ring

variable {L : ℕ} (hB : Bx L N) {φ : Fin 4 → ℝ} {t : ℝ} (ht : ∑ μ, φ μ ^ 2 ≤ t) (ht4 : t ≤ 1 / 4) (i : Fin 4)
include hB ht ht4

theorem small_pi (μ : Fin 4) : |φ μ| ≤ Real.pi := by
  have h : φ μ ^ 2 ≤ ∑ μ, φ μ ^ 2 := single_le_sum (f := fun μ => φ μ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ μ)
  have := Real.pi_gt_three
  nlinarith [abs_nonneg (φ μ), sq_abs (φ μ)]

/-- The zero mode when a twist is switched on: exact for the quadratic form, up to `O(|φ|²)`. -/
theorem zero_near (h : rs φ i ≠ 0) :
    |Fk (N i) (rs N i) (rs φ i) (cw (φ i)) 0 - (Real.log (qN N φ) - Real.log (qN N (Function.update φ i 0)))| ≤ 12 * t := by
  have hφ := small_pi hB ht ht4
  have hni := N_pos (N := N) i
  have hL0 : (0 : ℝ) < L := by have := hB.four; exact_mod_cast (by omega : 0 < L)
  have hS : ∑ μ, φ μ ^ 2 = φ i ^ 2 + ∑ j, rs φ i j ^ 2 := Fin.sum_univ_succAbove _ i
  have hr : 0 ≤ ∑ j, rs φ i j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hum : ∀ j, um (rs N i) (rs φ i) 0 j = rs φ i j / rs N i j := fun j => by simp [um]
  set u := um (rs N i) (rs φ i) 0 with hud
  have hu : ∀ j, |u j| ≤ 4 := um_le (M := rs N i) (fun j => hφ _) (fun j => hB.four.trans (hB.lo _))
    (mem_Rm.2 fun j => by
      have : (0 : ℤ) < (rs N i j : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      simp only [Pi.zero_apply, zero_mul, Set.mem_Ioc]
      exact ⟨by linarith, this.le⟩)
  -- `n² V²` is `N_i²` times the rest of the form
  have hq : (N i * Vn u) ^ 2 = (N i : ℝ) ^ 2 * qN N (Function.update φ i 0) := by
    have h2 : qN N (Function.update φ i 0) = _ := Fin.sum_univ_succAbove _ i
    rw [mul_pow, Vn_sq, h2, Function.update_self]
    simp only [Function.update_of_ne (Fin.succAbove_ne i _)]
    simp only [hum, rs, div_pow]
    ring
  have hV2 : Vn u ^ 2 ≤ (∑ j, rs φ i j ^ 2) / (L : ℝ) ^ 2 := by
    rw [Vn_sq, sum_div]
    refine sum_le_sum fun j _ => ?_
    rw [hum, div_pow]
    have : (L : ℝ) ≤ rs N i j := by exact_mod_cast hB.lo _
    gcongr
  have b1 : Vn u ^ 2 ≤ t := by
    refine hV2.trans ((div_le_self hr ?_).trans (by linarith [sq_nonneg (φ i)]))
    exact one_le_pow₀ (by have := hB.four; exact_mod_cast (by omega : 1 ≤ L))
  have b2 : (N i * Vn u) ^ 2 ≤ 4 * t := by
    have h2 : (N i : ℝ) ≤ 2 * L := by exact_mod_cast hB.hi i
    rw [mul_pow]
    calc _ ≤ (2 * (L : ℝ)) ^ 2 * ((∑ j, rs φ i j ^ 2) / (L : ℝ) ^ 2) := by gcongr
      _ = 4 * ∑ j, rs φ i j ^ 2 := by field_simp; ring
      _ ≤ _ := by linarith [sq_nonneg (φ i)]
  have ht0 : 0 ≤ t := (sq_nonneg _).trans b1
  obtain ⟨p1, p2⟩ := PC_near hu ht4 b2 b1
  -- the two logarithms
  have hr0 : Function.update φ i 0 ≠ 0 := fun h0 => h (funext fun j => by
    have := congrFun h0 (i.succAbove j)
    rwa [Function.update_of_ne (Fin.succAbove_ne i j)] at this)
  have q0 := qN_pos (N := N) hr0
  have q1 : 0 < qN N φ := by rw [qN_split φ i]; have : 0 ≤ φ i ^ 2 / (N i : ℝ) ^ 2 := by positivity
                             linarith
  set Y := (N i * Vn u) ^ 2 with hY
  have hY0 : 0 < Y := by rw [hq]; positivity
  have hP0 : 0 < PC (N i) (X u) := lt_of_lt_of_le (mul_pos hY0 (by linarith)) p1
  have hc0 := cw_nonneg (φ i)
  have hφi : φ i ^ 2 ≤ t := by linarith
  have c1 := cw_near (φ := φ i) (by linarith)
  have c2 := cw_le_sq (φ i)
  have l1 := log_near_one hY0 (e := 2 * t) (by linarith) p1 p2
  have hYs : 0 < Y + φ i ^ 2 := by positivity
  have l2 := log_near_one hYs (e := 2 * t) (y := PC (N i) (X u) + cw (φ i)) (by linarith)
    (by nlinarith [mul_nonneg (sq_nonneg (φ i)) (sub_nonneg.2 hφi), mul_nonneg (sq_nonneg (φ i)) ht0])
    (by nlinarith [mul_nonneg (sq_nonneg (φ i)) ht0])
  have e1 : Fk (N i) (rs N i) (rs φ i) (cw (φ i)) 0 = Real.log (PC (N i) (X u) + cw (φ i)) - Real.log (PC (N i) (X u)) := by
    unfold Fk
    rw [← hud, ← Real.log_div (by linarith) hP0.ne']
    congr 1; field_simp
  have e2 : Real.log (qN N φ) - Real.log (qN N (Function.update φ i 0)) = Real.log (Y + φ i ^ 2) - Real.log Y := by
    rw [← Real.log_div q1.ne' q0.ne', ← Real.log_div hYs.ne' hY0.ne', hq, qN_split φ i]
    congr 1; field_simp; ring
  rw [e1, e2]
  have m1 := abs_le.1 l1
  have m2 := abs_le.1 l2
  exact abs_le.2 ⟨by linarith [m1.1, m1.2, m2.1, m2.2], by linarith [m1.1, m1.2, m2.1, m2.2]⟩

end

/-- The constant of `rho_expand`. -/
def K5 : ℝ := 4 * K6 + 38

theorem K5_pos : 0 < K5 := by unfold K5; linarith [K6_nonneg]

/-- **The normalised twisted determinant near the trivial holonomies, uniformly in the box.** -/
theorem rho_expand {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {L : ℕ} (hB : Bx L N) {φ : Fin 4 → ℝ} (h0 : φ ≠ 0)
    (h4 : ∑ μ, φ μ ^ 2 ≤ 1 / 4) :
    |Real.log (rho N φ) - Real.log ((N 0 : ℝ) ^ 2 * qN N φ)| ≤ K5 * ∑ μ, φ μ ^ 2 := by
  set t := ∑ μ, φ μ ^ 2 with ht
  have hK := K6_nonneg
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have hM : ∀ (i : Fin 4) (j : Fin 3), rs N i j ≤ 2 * N i := fun i j =>
    (hB.hi _).trans (Nat.mul_le_mul_left 2 (hB.lo i))
  -- one twist
  have key : ∀ (ψ : Fin 4 → ℝ) (j : Fin 3), ψ i = φ i → ∑ μ, ψ μ ^ 2 ≤ t →
      Function.update ψ (i.succAbove j) 0 i = φ i ∧ ∑ μ, Function.update ψ (i.succAbove j) 0 μ ^ 2 ≤ t ∧
      |(Real.log (Dt N ψ) - Real.log (qN N ψ)) - (Real.log (Dt N (Function.update ψ (i.succAbove j) 0)) -
        Real.log (qN N (Function.update ψ (i.succAbove j) 0)))| ≤ (K6 + 12) * t := by
    intro ψ j h2 h3
    refine ⟨by rw [Function.update_of_ne (Fin.succAbove_ne i j).symm, h2], le_trans (sum_le_sum fun μ _ => ?_) h3, ?_⟩
    · by_cases hμ : μ = i.succAbove j
      · rw [hμ, Function.update_self]; nlinarith [sq_nonneg (ψ (i.succAbove j))]
      · rw [Function.update_of_ne hμ]
    · have hne : rs ψ (i.succAbove j) ≠ 0 := fun h => by
        obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne i j).symm
        have := congrFun h l
        rw [rs, hl, h2] at this
        exact hi this
      have hψ := small_pi hB h3 h4
      obtain ⟨_, e⟩ := step_log hB hψ (i.succAbove j) hne
      have a1 := abs_le.1 (zero_near hB h3 h4 (i.succAbove j) hne)
      have a2 := sum_small (M := rs N (i.succAbove j)) (n := N (i.succAbove j)) (θ := rs ψ (i.succAbove j))
        (cw_nonneg (ψ (i.succAbove j))) (fun _ => hψ _) (fun _ => hB.four.trans (hB.lo _)) (hM _)
      have a3 : K6 * cw (ψ (i.succAbove j)) ≤ K6 * t := by
        refine mul_le_mul_of_nonneg_left ((cw_le_sq _).trans (le_trans ?_ h3)) hK
        exact single_le_sum (f := fun μ => ψ μ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
      rw [e]
      exact abs_le.2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
  obtain ⟨a1, a2, a3⟩ := key φ 0 rfl le_rfl
  obtain ⟨b1, b2, b3⟩ := key _ 1 a1 a2
  obtain ⟨c1, c2, c3⟩ := key _ 2 b1 b2
  set ψ := Function.update (Function.update (Function.update φ (i.succAbove 0) 0) (i.succAbove 1) 0) (i.succAbove 2) 0
    with hψd
  have hr : rs ψ i = 0 := by
    funext j
    show Function.update _ (i.succAbove 2) 0 (i.succAbove j) = 0
    fin_cases j <;> simp
  have hψi : ψ i ≠ 0 := by rw [c1]; exact hi
  have hψ := small_pi hB c2 h4
  obtain ⟨_, e⟩ := last_log hB hψ i hr hψi
  have d1 := sum_small (M := rs N i) (n := N i) (θ := rs ψ i) (cw_nonneg (ψ i)) (fun _ => hψ _)
    (fun _ => hB.four.trans (hB.lo _)) (hM i)
  have hφi : ψ i ^ 2 ≤ t := (single_le_sum (f := fun μ => ψ μ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans c2
  have d2 : K6 * cw (ψ i) ≤ K6 * t := mul_le_mul_of_nonneg_left ((cw_le_sq _).trans hφi) hK
  have hs : 0 < ψ i ^ 2 := by positivity
  have d3 := abs_le.1 (log_near_one hs (e := t) (y := cw (ψ i)) (by linarith)
    ((mul_le_mul_of_nonneg_left (by linarith) hs.le).trans (cw_near (by linarith)))
    ((cw_le_sq _).trans (by nlinarith)))
  have hni := N_pos (N := N) i
  have d4 : Real.log (qN N ψ) = Real.log (ψ i ^ 2) - 2 * Real.log (N i) := by
    have h5 : qN N (Function.update ψ i 0) = 0 := by
      refine sum_eq_zero fun μ _ => ?_
      rcases Fin.eq_self_or_eq_succAbove i μ with rfl | ⟨j, rfl⟩
      · rw [Function.update_self]; simp
      · rw [Function.update_of_ne (Fin.succAbove_ne i j), show ψ (i.succAbove j) = 0 from congrFun hr j]; simp
    rw [qN_split ψ i, h5, add_zero, Real.log_div hs.ne' (by positivity), Real.log_pow (N i : ℝ) 2]
    push_cast; ring
  -- the normalisation
  have hN0 := N_pos (N := N) 0
  have hD := Dt_pos hB (small_pi hB le_rfl h4) h0
  have hA := det_Am_pos (N := N)
  have hq := qN_pos (N := N) h0
  have e1 : Real.log (rho N φ) = 2 * Real.log (N 0) + Real.log (Dt N φ) - Real.log (Am N).det := by
    rw [rho, Real.log_div (by positivity) hA.ne', Real.log_mul (by positivity) hD.ne', Real.log_pow]; push_cast; ring
  have e2 : Real.log ((N 0 : ℝ) ^ 2 * qN N φ) = 2 * Real.log (N 0) + Real.log (qN N φ) := by
    rw [Real.log_mul (by positivity) hq.ne', Real.log_pow]; push_cast; ring
  rw [e1, e2]
  have a3' := abs_le.1 a3
  have b3' := abs_le.1 b3
  have c3' := abs_le.1 c3
  have ht0 : 0 ≤ t := sum_nonneg fun _ _ => sq_nonneg _
  have e3 : K5 * t = 3 * ((K6 + 12) * t) + K6 * t + 2 * t := by unfold K5; ring
  rw [e3]
  exact abs_le.2 ⟨by linarith [a3'.1, b3'.1, c3'.1, d1.1, d3.1], by linarith [a3'.2, b3'.2, c3'.2, d1.2, d3.2]⟩

end YangMills.TrackVL
