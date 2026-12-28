import DobTV

/-!
# Track D (iii): Dobrushin comparison in a metric (Wasserstein) form

The vendor's `Dob.compare_tv` measures influence in total variation. Here the oscillation at a
coordinate is replaced by a Lipschitz constant for a function `d : S → S → ℝ`, `d ≤ 2`, and the
influence of `j` on `i` is a bound on the change of `∫ f k_i` for `d`-Lipschitz `f`.

`compare_metric` is adapted from `Dob.compare_tv` in `vendor/seed-bridge/Dob/DobTV.lean`
(MIT, José Cláudio da Silva Junior); only the propagation step and the final constant change.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Function

namespace YangMills.TrackD

open Dob

variable {I : Type*} [Fintype I] [DecidableEq I] {S : Type*}
variable {d : S → S → ℝ}

/-- `δ i` is a Lipschitz constant of `g` in coordinate `i`. -/
def LipBound (d : S → S → ℝ) (g : (I → S) → ℝ) (δ : I → ℝ) : Prop :=
  ∀ x i s, |g (update x i s) - g x| ≤ δ i * d s (x i)

theorem LipBound.osc {g : (I → S) → ℝ} {δ : I → ℝ} (h : LipBound d g δ) (hd2 : ∀ s t, d s t ≤ 2)
    (hδ : ∀ i, 0 ≤ δ i) : OscBound g fun i => 2 * δ i := fun x i s =>
  (h x i s).trans (by have := mul_le_mul_of_nonneg_left (hd2 s (x i)) (hδ i); linarith)

variable [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- Single-site kernels with influence measured on `d`-Lipschitz functions. -/
structure KerDataW (d : S → S → ℝ) (σ : Measure S) (k : I → (I → S) → S → ℝ) (J : Finset I)
    (c : I → I → ℝ) : Prop where
  cont : ∀ i ∈ J, Continuous (k i).uncurry
  nonneg : ∀ i ∈ J, ∀ x s, 0 ≤ k i x s
  norm : ∀ i ∈ J, ∀ x, ∫ s, k i x s ∂σ = 1
  indep : ∀ i ∈ J, ∀ x t, k i (update x i t) = k i x
  infl : ∀ i ∈ J, ∀ x j t, j ≠ i → ∀ (f : S → ℝ) (M : ℝ), Continuous f → 0 ≤ M →
    (∀ s s', |f s - f s'| ≤ M * d s s') →
    |∫ s, f s * k i (update x j t) s ∂σ - ∫ s, f s * k i x s ∂σ| ≤ c i j * M * d t (x j)
  cnonneg : ∀ i j, 0 ≤ c i j

/-- **Propagation of Lipschitz constants.** -/
theorem lipBound_Kop (σ : Measure S) [IsProbabilityMeasure σ]
    {k : I → (I → S) → S → ℝ} {J : Finset I} {c : I → I → ℝ} (hK : KerDataW d σ k J c)
    {i : I} (hi : i ∈ J) {g : (I → S) → ℝ} (hg : Continuous g) {δ : I → ℝ} (hδ0 : ∀ j, 0 ≤ δ j)
    (hδ : LipBound d g δ) :
    LipBound d (Kop σ (k i) i g) (fun j => if j = i then 0 else δ j + c i j * δ i) := by
  intro x j t
  by_cases hji : j = i
  · subst hji
    have : Kop σ (k j) j g (update x j t) = Kop σ (k j) j g x := by
      simp only [Kop, update_idem, hK.indep j hi]
    simp [this]
  · simp only [hji, if_false]
    set y := update x j t with hy
    have hcont : ∀ z : I → S, Continuous (fun s => g (update z i s)) := fun z =>
      hg.comp (continuous_const.update i continuous_id)
    have hkz : ∀ z : I → S, Continuous (k i z) := fun z =>
      (hK.cont i hi).comp (continuous_const.prodMk continuous_id)
    have hupd : ∀ s, update y i s = update (update x i s) j t := by
      intro s; rw [hy]; exact update_comm hji t s x
    have iA : Integrable (fun s => g (update y i s) * k i y s) σ :=
      integrable_cont_S' ((hcont y).mul (hkz y))
    have iC : Integrable (fun s => g (update x i s) * k i y s) σ :=
      integrable_cont_S' ((hcont x).mul (hkz y))
    have b1 : |∫ s, (g (update y i s) - g (update x i s)) * k i y s ∂σ| ≤ δ j * d t (x j) := by
      calc _ ≤ ∫ s, |(g (update y i s) - g (update x i s)) * k i y s| ∂σ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ s, δ j * d t (x j) * k i y s ∂σ := by
            apply integral_mono
              (integrable_cont_S' (((hcont y).sub (hcont x)).mul (hkz y)).abs)
              ((integrable_cont_S' (hkz y)).const_mul _)
            intro s
            show |(g (update y i s) - g (update x i s)) * k i y s| ≤ δ j * d t (x j) * k i y s
            rw [abs_mul, abs_of_nonneg (hK.nonneg i hi y s), hupd s]
            have := hδ (update x i s) j t
            rw [update_of_ne hji] at this
            exact mul_le_mul_of_nonneg_right this (hK.nonneg i hi y s)
        _ = _ := by rw [integral_const_mul, hK.norm i hi y, mul_one]
    have b2 := hK.infl i hi x j t hji (fun s => g (update x i s)) (δ i) (hcont x) (hδ0 i) (by
      intro s s'
      have := hδ (update x i s') i s
      simpa [update_idem] using this)
    have e1 : Kop σ (k i) i g y - Kop σ (k i) i g x
        = ∫ s, (g (update y i s) - g (update x i s)) * k i y s ∂σ
          + (∫ s, g (update x i s) * k i y s ∂σ - ∫ s, g (update x i s) * k i x s ∂σ) := by
      have : ∫ s, (g (update y i s) - g (update x i s)) * k i y s ∂σ
          = ∫ s, g (update y i s) * k i y s ∂σ - ∫ s, g (update x i s) * k i y s ∂σ := by
        rw [← integral_sub iA iC]; congr 1; funext s; ring
      rw [this]; simp only [Kop]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    ring

theorem lipBound_Kavg (σ : Measure S) [IsProbabilityMeasure σ]
    {k : I → (I → S) → S → ℝ} {J : Finset I} {c : I → I → ℝ} (hK : KerDataW d σ k J c)
    {g : (I → S) → ℝ} (hg : Continuous g) {δ : I → ℝ} (hδ0 : ∀ j, 0 ≤ δ j)
    (hδ : LipBound d g δ) : LipBound d (Kavg σ k J g) (Avec c J δ) := by
  intro x j t
  have hn : 0 ≤ (J.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  unfold Kavg Avec
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hn, mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => lipBound_Kop σ hK hi hg hδ0 hδ x j t)) hn

/-- **Metric Dobrushin comparison.** -/
theorem compare_metric (hd2 : ∀ s t, d s t ≤ 2)
    (σ : Measure S) [IsProbabilityMeasure σ] {k : I → (I → S) → S → ℝ}
    {J : Finset I} (hJ : J.Nonempty) {c : I → I → ℝ} (hK : KerDataW d σ k J c)
    {w : I → ℝ} {θ : ℝ} (hθ1 : θ < 1) (hθ : ∀ i ∈ J, ∑ j, c i j * w j ≤ θ * w i)
    (hwpos : ∀ j, 0 < w j) (hwb : ∀ j ∉ J, 1 ≤ w j)
    (μ ν : Measure (I → S)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ i ∈ J, ∀ g : (I → S) → ℝ, Continuous g →
      ∫ x, Kop σ (k i) i g x ∂μ = ∫ x, g x ∂μ)
    (hν : ∀ i ∈ J, ∀ g : (I → S) → ℝ, Continuous g →
      ∫ x, Kop σ (k i) i g x ∂ν = ∫ x, g x ∂ν)
    {g : (I → S) → ℝ} (hg : Continuous g) {δ : I → ℝ} (hδ0 : ∀ j, 0 ≤ δ j)
    (hδ : LipBound d g δ) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ 2 * Phi w δ := by
  have hw0 : ∀ j, 0 ≤ w j := fun j => (hwpos j).le
  let gs : ℕ → (I → S) → ℝ := fun m => (Kavg σ k J)^[m] g
  let ds : ℕ → I → ℝ := fun m => (Avec c J)^[m] δ
  have gs_succ : ∀ m, gs (m + 1) = Kavg σ k J (gs m) := fun m =>
    Function.iterate_succ_apply' _ _ _
  have ds_succ : ∀ m, ds (m + 1) = Avec c J (ds m) := fun m =>
    Function.iterate_succ_apply' _ _ _
  have gs_cont : ∀ m, Continuous (gs m) := by
    intro m; induction m with
    | zero => exact hg
    | succ m ih => rw [gs_succ]; exact continuous_Kavg' σ hK.cont ih
  have ds_nonneg : ∀ m j, 0 ≤ ds m j := by
    intro m; induction m with
    | zero => exact hδ0
    | succ m ih => rw [ds_succ]; exact Avec_nonneg hK.cnonneg J ih
  have osc : ∀ m, LipBound d (gs m) (ds m) := by
    intro m; induction m with
    | zero => exact hδ
    | succ m ih => rw [gs_succ, ds_succ]; exact lipBound_Kavg σ hK (gs_cont m) (ds_nonneg m) ih
  have invK : ∀ (ρ : Measure (I → S)) [IsProbabilityMeasure ρ],
      (∀ i ∈ J, ∀ g : (I → S) → ℝ, Continuous g →
        ∫ x, Kop σ (k i) i g x ∂ρ = ∫ x, g x ∂ρ) →
      ∀ g : (I → S) → ℝ, Continuous g → ∫ x, Kavg σ k J g x ∂ρ = ∫ x, g x ∂ρ := by
    intro ρ _ hρ g hg
    have hn : (J.card : ℝ) ≠ 0 := by exact_mod_cast hJ.card_pos.ne'
    unfold Kavg
    rw [integral_const_mul, integral_finsetSum _ (fun i hi =>
      integrable_of_continuous' (continuous_Kop' σ (hK.cont i hi) i hg))]
    rw [Finset.sum_congr rfl (fun i hi => hρ i hi g hg), Finset.sum_const, nsmul_eq_mul]
    field_simp
  have inv_iter : ∀ (ρ : Measure (I → S)) [IsProbabilityMeasure ρ],
      (∀ i ∈ J, ∀ g : (I → S) → ℝ, Continuous g →
        ∫ x, Kop σ (k i) i g x ∂ρ = ∫ x, g x ∂ρ) →
      ∀ m, ∫ x, gs m x ∂ρ = ∫ x, g x ∂ρ := by
    intro ρ _ hρ m
    induction m with
    | zero => rfl
    | succ m ih => rw [gs_succ, invK ρ hρ _ (gs_cont m), ih]
  have step : ∀ m, |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ 2 * ∑ j, ds m j := by
    intro m
    rw [← inv_iter μ hμ m, ← inv_iter ν hν m]
    rw [Finset.mul_sum]
    exact integral_diff_le' (gs_cont m) (diff_le_sum ((osc m).osc hd2 (ds_nonneg m)))
  set n : ℝ := (J.card : ℝ) with hndef
  have hn : 0 < n := by rw [hndef]; exact_mod_cast hJ.card_pos
  set PJ : ℕ → ℝ := fun m => ∑ i ∈ J, w i * ds m i with hPJ
  have PJ_nonneg : ∀ m, 0 ≤ PJ m := fun m =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (ds_nonneg m i)
  have Phi_step : ∀ m, Phi w (ds (m + 1)) ≤ Phi w (ds m) - (1 - θ) / n * PJ m := by
    intro m; rw [ds_succ]; exact Phi_Avec_le hK.cnonneg hJ hθ hw0 (ds_nonneg m)
  have Phi_tele : ∀ M, Phi w (ds M) + (1 - θ) / n * ∑ m ∈ Finset.range M, PJ m
      ≤ Phi w δ := by
    intro M; induction M with
    | zero => simp [ds]
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := Phi_step M
      linarith
  have Phi_nonneg : ∀ m, 0 ≤ Phi w (ds m) := fun m =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (ds_nonneg m j)
  have hc1 : 0 < (1 - θ) / n := div_pos (by linarith) hn
  have Phi_mono : ∀ m, Phi w (ds m) ≤ Phi w δ := fun m => by
    have := Phi_tele m
    have : 0 ≤ (1 - θ) / n * ∑ k ∈ Finset.range m, PJ k :=
      mul_nonneg hc1.le (Finset.sum_nonneg fun k _ => PJ_nonneg k)
    linarith
  obtain ⟨wm, hwm0, hwm⟩ : ∃ wm : ℝ, 0 < wm ∧ ∀ j, wm ≤ w j := by
    haveI : Nonempty I := ⟨hJ.choose⟩
    obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
    exact ⟨w j0, hwpos j0, fun j => hj0 j (Finset.mem_univ j)⟩
  have raw : ∀ m, ∑ j, ds m j ≤ Phi w (ds m) + PJ m / wm := by
    intro m
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ J)
      (fun j => ds m j)).symm
    have hb : ∑ j ∈ Finset.univ.filter (fun j => j ∉ J), ds m j
        ≤ ∑ j ∈ Finset.univ.filter (fun j => j ∉ J), w j * ds m j := by
      apply Finset.sum_le_sum; intro j hj
      have := hwb j (Finset.mem_filter.mp hj).2
      nlinarith [ds_nonneg m j]
    have hi : ∑ j ∈ Finset.univ.filter (fun j => j ∈ J), ds m j ≤ PJ m / wm := by
      rw [le_div_iff₀ hwm0, Finset.sum_mul]
      have hfJ : Finset.univ.filter (fun j => j ∈ J) = J := by ext; simp
      rw [hfJ]
      apply Finset.sum_le_sum; intro j _
      nlinarith [ds_nonneg m j, hwm j]
    have hPhi : ∑ j ∈ Finset.univ.filter (fun j => j ∉ J), w j * ds m j ≤ Phi w (ds m) := by
      unfold Phi
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => mul_nonneg (hw0 j) (ds_nonneg m j))
    linarith
  apply le_of_forall_pos_le_add
  intro ε' hε'
  obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℝ, 0 < ε ∧ ε' = 2 * ε := ⟨ε' / 2, by linarith, by ring⟩
  set B := Phi w δ / ((1 - θ) / n) with hB
  have hB0 : 0 ≤ B := div_nonneg (by
    have := Phi_mono 0; have := Phi_nonneg 0; linarith) hc1.le
  obtain ⟨M, hM⟩ := exists_nat_gt (B / (ε * wm))
  have hMpos : 0 < (M : ℝ) := lt_of_le_of_lt (div_nonneg hB0 (mul_pos hε hwm0).le) hM
  have hMne : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr (by exact_mod_cast hMpos.ne')
  have hsum : ∑ m ∈ Finset.range M, PJ m ≤ ∑ _m ∈ Finset.range M, B / M := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hMpos.ne']
    have := Phi_tele M
    have h0 := Phi_nonneg M
    rw [hB, le_div_iff₀ hc1]
    nlinarith
  obtain ⟨m, -, hm⟩ := Finset.exists_le_of_sum_le hMne hsum
  have hPJm : PJ m / wm ≤ ε := by
    rw [div_le_iff₀ hwm0]
    have : B / M < ε * wm := by
      rw [div_lt_iff₀ hMpos]
      rw [div_lt_iff₀ (mul_pos hε hwm0)] at hM
      linarith
    linarith
  have h1 := step m
  have h2 := raw m
  have h3 := Phi_mono m
  linarith

end YangMills.TrackD
