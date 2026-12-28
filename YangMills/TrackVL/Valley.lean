import YangMills.TrackVL.Compare

/-!
# Track VL, part 5: the weight of the valley of flat connections

`rho N φ ^ (-2)` is the one-loop weight of the flat connection with charged twists `φ = 2 θ`.

* `rho_ge`: `rho N φ ≥ |φ|² / 144`, in every box.
* `valley_compare`: the integrals of `rho^(-2)` over all holonomies, in the box `N` and in the box `b N`, differ by at most
  `K₄ / L²`, for every `b`. Each of them diverges logarithmically at `φ = 0`; the integral of the difference converges.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset MeasureTheory YangMillsMassGap YangMillsMassGap.R5 YangMills.TrackWC

namespace YangMills.TrackVL

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem Fk_nonneg (n : ℕ) (M : Fin 3 → ℕ) (θ : Fin 3 → ℝ) {c : ℝ} (hc : 0 ≤ c) (k : Fin 3 → ℤ) : 0 ≤ Fk n M θ c k :=
  Real.log_nonneg (by have := div_nonneg hc (PC_nonneg (X_nonneg (um M θ k)) n); linarith)

/-- Switching off a twist lowers the determinant. -/
theorem Dt_update_le {L : ℕ} (hB : Bx L N) {φ : Fin 4 → ℝ} (hφ : ∀ μ, |φ μ| ≤ Real.pi) (i : Fin 4) (h : rs φ i ≠ 0) :
    Real.log (Dt N (Function.update φ i 0)) ≤ Real.log (Dt N φ) := by
  rw [(step_log hB hφ i h).2]
  have hc := cw_nonneg (φ i)
  have h1 := Fk_nonneg (N i) (rs N i) (rs φ i) hc 0
  have h2 : 0 ≤ ∑ k ∈ (Rm (rs N i)).erase 0, Fk (N i) (rs N i) (rs φ i) (cw (φ i)) k :=
    sum_nonneg fun k _ => Fk_nonneg _ _ _ hc k
  linarith

/-- Lower bound by one twist. -/
theorem Dt_ge {L : ℕ} (hB : Bx L N) {φ : Fin 4 → ℝ} (hφ : ∀ μ, |φ μ| ≤ Real.pi) (i : Fin 4) (hi : φ i ≠ 0) :
    Real.log (Am N).det - 2 * Real.log (N i) + Real.log (cw (φ i)) ≤ Real.log (Dt N φ) := by
  have key : ∀ (ψ : Fin 4 → ℝ) (j : Fin 3), (∀ μ, |ψ μ| ≤ Real.pi) → ψ i = φ i →
      (∀ μ, |Function.update ψ (i.succAbove j) 0 μ| ≤ Real.pi) ∧ Function.update ψ (i.succAbove j) 0 i = φ i ∧
      Real.log (Dt N (Function.update ψ (i.succAbove j) 0)) ≤ Real.log (Dt N ψ) := by
    intro ψ j h1 h2
    refine ⟨fun μ => ?_, ?_, ?_⟩
    · by_cases hμ : μ = i.succAbove j
      · rw [hμ, Function.update_self, abs_zero]; exact Real.pi_pos.le
      · rw [Function.update_of_ne hμ]; exact h1 μ
    · rw [Function.update_of_ne (Fin.succAbove_ne i j).symm, h2]
    · refine Dt_update_le hB h1 _ fun h0 => ?_
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne i j).symm
      have := congrFun h0 l
      rw [rs, hl, h2] at this
      exact hi this
  obtain ⟨a1, a2, a3⟩ := key φ 0 hφ rfl
  obtain ⟨b1, b2, b3⟩ := key _ 1 a1 a2
  obtain ⟨c1, c2, c3⟩ := key _ 2 b1 b2
  obtain ⟨_, e⟩ := last_log hB c1 i (by
    funext j
    show Function.update _ (i.succAbove 2) 0 (i.succAbove j) = 0
    fin_cases j <;> simp) (by rw [c2]; exact hi)
  rw [c2] at e
  have h2 : ∀ θ : Fin 3 → ℝ, 0 ≤ ∑ k ∈ (Rm (rs N i)).erase 0, Fk (N i) (rs N i) θ (cw (φ i)) k := fun θ =>
    sum_nonneg fun k _ => Fk_nonneg _ _ _ (cw_nonneg _) k
  have := h2 (rs (Function.update (Function.update (Function.update φ (i.succAbove 0) 0) (i.succAbove 1) 0)
    (i.succAbove 2) 0) i)
  linarith

/-- **The normalised determinant is at least `|φ|² / 144`.** -/
theorem rho_ge {L : ℕ} (hB : Bx L N) {φ : Fin 4 → ℝ} (hφ : ∀ μ, |φ μ| ≤ Real.pi) (h : φ ≠ 0) :
    (∑ μ, φ μ ^ 2) / 144 ≤ rho N φ := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun μ => φ μ ^ 2) univ_nonempty
  have hi0 : φ i ≠ 0 := fun h0 => h <| funext fun μ => by
    have := hi μ (mem_univ μ)
    rw [h0] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have hs : ∑ μ, φ μ ^ 2 ≤ 4 * φ i ^ 2 := by
    rw [Fin.sum_univ_four]
    linarith [hi 0 (mem_univ _), hi 1 (mem_univ _), hi 2 (mem_univ _), hi 3 (mem_univ _)]
  have hc : φ i ^ 2 / 9 ≤ cw (φ i) := (two_sub_cos_ge ((hφ i).trans (by linarith [Real.pi_lt_four]))).1
  have hc0 : 0 < cw (φ i) := lt_of_lt_of_le (by positivity) hc
  have hL0 : (0 : ℝ) < L := by have := hB.four; exact_mod_cast (by omega : 0 < L)
  have hn : (0 : ℝ) < N i := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h0 : (0 : ℝ) < N 0 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hA := det_Am_pos (N := N)
  have hD := Dt_pos hB hφ h
  have h1 := Dt_ge hB hφ i hi0
  have h2 : (Am N).det / (N i : ℝ) ^ 2 * cw (φ i) ≤ Dt N φ := by
    refine (Real.log_le_log_iff (by positivity) hD).1 ?_
    rw [Real.log_mul (by positivity) hc0.ne', Real.log_div hA.ne' (by positivity), Real.log_pow]
    push_cast; exact h1
  have h3 : (N i : ℝ) ≤ 2 * N 0 := by
    have a : (N i : ℝ) ≤ 2 * L := by exact_mod_cast hB.hi i
    have b : (L : ℝ) ≤ N 0 := by exact_mod_cast hB.lo 0
    linarith
  have h4 : 1 / 4 ≤ (N 0 : ℝ) ^ 2 / (N i : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  calc _ ≤ 1 / 4 * (φ i ^ 2 / 9) := by linarith
    _ ≤ (N 0 : ℝ) ^ 2 / (N i : ℝ) ^ 2 * cw (φ i) := mul_le_mul h4 hc (by positivity) (by positivity)
    _ = (N 0 : ℝ) ^ 2 * ((Am N).det / (N i : ℝ) ^ 2 * cw (φ i)) / (Am N).det := by field_simp
    _ ≤ _ := by unfold rho; gcongr

theorem continuous_rho (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Continuous (rho N) := by
  unfold rho Dt et xt
  fun_prop

/-! ## The integral -/

/-- All holonomies: `|φ μ| ≤ π`. -/
def Hb : Set (Fin 4 → ℝ) := Set.univ.pi fun _ => Set.Icc (-Real.pi) Real.pi

theorem mem_Hb {φ : Fin 4 → ℝ} : φ ∈ Hb ↔ ∀ μ, |φ μ| ≤ Real.pi := by
  simp only [Hb, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, abs_le]

theorem measurableSet_Hb : MeasurableSet Hb := MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- Majorant of `1 / |φ|²`. -/
def mj (φ : Fin 4 → ℝ) : ℝ := ∏ μ, (√|φ μ|)⁻¹

theorem mj_nonneg (φ : Fin 4 → ℝ) : 0 ≤ mj φ := prod_nonneg fun _ _ => by positivity

theorem inv_le_mj {φ : Fin 4 → ℝ} (h : ∀ μ, φ μ ≠ 0) : (∑ μ, φ μ ^ 2)⁻¹ ≤ mj φ := by
  have hp : ∀ μ, 0 < √|φ μ| := fun μ => Real.sqrt_pos.2 (abs_pos.2 (h μ))
  have e : ∀ μ, φ μ ^ 2 = √|φ μ| ^ 4 := fun μ => by
    rw [show √|φ μ| ^ 4 = (√|φ μ| ^ 2) ^ 2 by ring, Real.sq_sqrt (abs_nonneg _), sq_abs]
  unfold mj
  rw [prod_inv_distrib]
  refine inv_anti₀ (prod_pos fun μ _ => hp μ) ?_
  rw [sum_congr rfl fun μ _ => e μ, Fin.sum_univ_four, Fin.prod_univ_four]
  set a := √|φ 0|
  set b := √|φ 1|
  set c := √|φ 2|
  set d := √|φ 3|
  have ha := hp 0
  have hb := hp 1
  have hc := hp 2
  have hd := hp 3
  have : 0 < a * b * c * d := by positivity
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2), sq_nonneg (a * b - c * d)]

theorem integrableOn_one : IntegrableOn (fun x : ℝ => (√|x|)⁻¹) (Set.Icc (-Real.pi) Real.pi) := by
  have h0 : IntegrableOn (fun x : ℝ => (√|x|)⁻¹) (Set.Ioc 0 Real.pi) := by
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).1
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := Real.pi) (r := -(1 / 2)) (by norm_num))
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioc
    dsimp only
    rw [abs_of_pos hx.1, Real.sqrt_eq_rpow, Real.rpow_neg hx.1.le]
  have h1 : IntegrableOn (fun x : ℝ => (√|x|)⁻¹) (Set.Ico (-Real.pi) 0) := by
    have := (integrable_indicator_iff measurableSet_Ioc).2 h0
    have h2 := this.comp_neg
    refine (integrable_indicator_iff measurableSet_Ico).1 (h2.congr (Filter.Eventually.of_forall fun x => ?_))
    by_cases hx : x ∈ Set.Ico (-Real.pi) 0
    · have hx' : -x ∈ Set.Ioc 0 Real.pi := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx', abs_neg]
    · have hx' : -x ∉ Set.Ioc 0 Real.pi := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
      simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  have h3 : IntegrableOn (fun x : ℝ => (√|x|)⁻¹) {0} := integrableOn_singleton (by simp) (by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)
  refine (h1.union (h3.union h0)).mono_set fun x hx => ?_
  rcases lt_trichotomy x 0 with h | h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h, hx.2⟩)

theorem integrableOn_mj : IntegrableOn mj Hb := by
  unfold IntegrableOn Hb mj
  rw [volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod fun _ => integrableOn_one

theorem ae_ne : ∀ᵐ φ : Fin 4 → ℝ, ∀ μ, φ μ ≠ 0 := by
  rw [ae_all_iff]
  intro μ
  have := Measure.pi_hyperplane (fun _ : Fin 4 => (volume : Measure ℝ)) μ 0
  rw [ae_iff]
  simpa [volume_pi] using this

/-- The change of the one-loop weight of the valley between two boxes. -/
def dB (N N' : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] : ℝ :=
  ∫ φ in Hb, ((rho N' φ ^ 2)⁻¹ - (rho N φ ^ 2)⁻¹)

/-- The constant of `valley_compare`. -/
def K4 : ℝ := 2 * 144 ^ 2 * K3 * ∫ φ in Hb, mj φ

theorem K4_nonneg : 0 ≤ K4 := by
  have := K3_pos
  have h : 0 ≤ ∫ φ in Hb, mj φ := integral_nonneg fun φ => mj_nonneg φ
  unfold K4; positivity

theorem inv_sq_sub {x y m t : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) (h : |Real.log y - Real.log x| ≤ t) :
    |(y ^ 2)⁻¹ - (x ^ 2)⁻¹| ≤ (m ^ 2)⁻¹ * (2 * t) := by
  have key : ∀ {x y : ℝ}, m ≤ x → m ≤ y → |Real.log y - Real.log x| ≤ t → (y ^ 2)⁻¹ - (x ^ 2)⁻¹ ≤ (m ^ 2)⁻¹ * (2 * t) := by
    intro x y hx hy h
    have hx0 := hm.trans_le hx
    have hy0 := hm.trans_le hy
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < y ^ 2 / x ^ 2)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have h2 : 1 - y ^ 2 / x ^ 2 ≤ 2 * t := by linarith [(abs_le.1 h).1]
    have e : (y ^ 2)⁻¹ - (x ^ 2)⁻¹ = (y ^ 2)⁻¹ * (1 - y ^ 2 / x ^ 2) := by field_simp
    have ht : 0 ≤ t := (abs_nonneg _).trans h
    rw [e]
    calc _ ≤ (y ^ 2)⁻¹ * (2 * t) := by gcongr
      _ ≤ _ := by gcongr
  rw [abs_le]
  have h1 := key hx hy h
  have h2 := key hy hx (by rwa [abs_sub_comm])
  constructor <;> linarith

theorem dB_bound {L b : ℕ} [NeZero b] [∀ μ, NeZero ((fun μ => b * N μ) μ)] (hB : Bx L N) :
    ∀ᵐ φ ∂(volume.restrict Hb), ‖(rho (fun μ => b * N μ) φ ^ 2)⁻¹ - (rho N φ ^ 2)⁻¹‖ ≤
      2 * 144 ^ 2 * K3 / (L : ℝ) ^ 2 * mj φ := by
  filter_upwards [ae_restrict_mem measurableSet_Hb, ae_restrict_of_ae ae_ne] with φ h1 h2
  have h3 := mem_Hb.1 h1
  have h0 : φ ≠ 0 := fun h => h2 0 (congrFun h 0)
  set S := ∑ μ, φ μ ^ 2 with hS
  have hS0 : 0 < S := lt_of_lt_of_le (by have := h2 0; positivity)
    (single_le_sum (f := fun μ => φ μ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 0))
  have hL0 : (0 : ℝ) < L := by have := hB.four; exact_mod_cast (by omega : 0 < L)
  have hK := K3_pos
  rw [Real.norm_eq_abs]
  refine (inv_sq_sub (m := S / 144) (by positivity) (rho_ge hB h3 h0)
    (rho_ge (hB.scale (NeZero.ne b)) h3 h0) (rho_compare hB h3 h0)).trans ?_
  calc _ = 2 * 144 ^ 2 * K3 / (L : ℝ) ^ 2 * S⁻¹ := by rw [← hS]; field_simp
    _ ≤ _ := by gcongr; exact inv_le_mj h2

/-- **The weight of the valley, in a box and in the box enlarged by any factor.** -/
theorem valley_compare {L b : ℕ} [NeZero b] [∀ μ, NeZero ((fun μ => b * N μ) μ)] (hB : Bx L N) :
    |dB N fun μ => b * N μ| ≤ K4 / (L : ℝ) ^ 2 := by
  have h := norm_integral_le_of_norm_le (integrableOn_mj.const_mul (2 * 144 ^ 2 * K3 / (L : ℝ) ^ 2)) (dB_bound (b := b) hB)
  rw [integral_const_mul] at h
  refine h.trans (le_of_eq ?_)
  unfold K4; ring

theorem dB_integrable {L b : ℕ} [NeZero b] [∀ μ, NeZero ((fun μ => b * N μ) μ)] (hB : Bx L N) :
    IntegrableOn (fun φ => (rho (fun μ => b * N μ) φ ^ 2)⁻¹ - (rho N φ ^ 2)⁻¹) Hb := by
  refine Integrable.mono' (integrableOn_mj.const_mul (2 * 144 ^ 2 * K3 / (L : ℝ) ^ 2)) ?_ (dB_bound (b := b) hB)
  exact ((((continuous_rho _).measurable.pow_const 2).inv).sub (((continuous_rho _).measurable.pow_const 2).inv)).aestronglyMeasurable

end YangMills.TrackVL
