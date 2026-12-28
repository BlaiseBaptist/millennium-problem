import MassGap.Excursion

/-! # Referee: the criterion that allows rough boundaries

**The mass gap is not proved or refuted here.** `RefereeExcursion.md` has the arguments.

* `Heals.sum_le`, `Heals.amplify`: if a configuration has roughness at most `M` near `y`, and the blocks of a set `A` raise
  the mean roughness at `y` to `M'`, then `#A * M' ≤ #(touch y) * (C + c₀ * M)`. So a roughness that amplifies at a seam
  must grow slowly.
* `Heals.mean_le`: `Heals` bounds the mean of the roughness by `C / (1 - c₀)`.
* `exists_not_rough`: so the hypotheses of the criterion always leave configurations with `h ≤ K` near every box. The first
  hypothesis is never vacuous.
* `blockContracts_of_pair`: if nothing is rough, `PairContracts` implies `BlockContracts`.
* `not_pairContracts_of_faceOrder`: so under `FaceOrder` no roughness bounded by `K` can be used. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset
open YangMills.Transfer
open scoped InnerProductSpace ComplexConjugate

section Abstract
variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [MeasurableSpace X]
  {μ : Measure X} {cell : T → Q} {touch : Q → Finset ι} {reach : Q → Q → Prop} {h : Q → (T → X) → ℝ}

/-! ## Amplification at a seam -/

theorem Heals.sum_le {w : (T → X) → ℝ} {Λ : ι → Finset Q} {C c₀ M : ℝ} (H : Heals μ cell w Λ touch reach h C c₀)
    (hM : 0 ≤ M) {y : Q} {U : T → X} (hU : 0 < w U) (near : ∀ j, reach y j → h j U ≤ M) :
    ∑ i ∈ touch y, heatR μ cell w (Λ i) (h y) U ≤ #(touch y) * (C + c₀ * M) := by
  obtain ⟨c, c0, c1, c2, c3⟩ := H
  refine (c3 y U hU).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Nat.cast_nonneg _))
  calc ∑ j, c y j * h j U ≤ ∑ j, c y j * M := sum_le_sum fun j _ => by
        by_cases hj : c y j = 0
        · simp [hj]
        · exact mul_le_mul_of_nonneg_left (near j (c1 y j hj)) (c0 y j)
    _ = (∑ j, c y j) * M := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (c2 y) hM

/-- **A roughness that jumps at a seam must grow slowly.** -/
theorem Heals.amplify {w : (T → X) → ℝ} {Λ : ι → Finset Q} {C c₀ M M' : ℝ}
    (H : Heals μ cell w Λ touch reach h C c₀) (hM : 0 ≤ M) {y : Q} {U : T → X} (hU : 0 < w U)
    (near : ∀ j, reach y j → h j U ≤ M) (pos : ∀ i, 0 ≤ heatR μ cell w (Λ i) (h y) U) {A : Finset ι}
    (hA : A ⊆ touch y) (jump : ∀ i ∈ A, M' ≤ heatR μ cell w (Λ i) (h y) U) :
    #A * M' ≤ #(touch y) * (C + c₀ * M) := by
  refine le_trans ?_ (H.sum_le hM hU near)
  rw [← nsmul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ jump).trans (sum_le_sum_of_subset_of_nonneg hA fun i _ _ => pos i)

/-! ## The mean of the roughness -/

variable [IsProbabilityMeasure μ] {w : Weight T μ} {Λ Λ' : ι → Finset Q}

/-- The mean of a real function. -/
def Weight.meanR (w : Weight T μ) (f : (T → X) → ℝ) : ℝ := (w.mean fun U => (f U : ℂ)).re

theorem Weight.meanR_eq (w : Weight T μ) (f : (T → X) → ℝ) :
    w.meanR f = (∫ U, f U * w.toFun U ∂(Measure.pi fun _ : T => μ)) / ∫ U, w.toFun U ∂(Measure.pi fun _ : T => μ) := by
  unfold Weight.meanR Weight.mean
  have : (∫ U, (f U : ℂ) * (w.toFun U : ℂ) ∂(Measure.pi fun _ : T => μ)) =
      ((∫ U, f U * w.toFun U ∂(Measure.pi fun _ : T => μ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; congr 1; funext U; push_cast; rfl
  rw [this, ← Complex.ofReal_div, Complex.ofReal_re]

theorem Weight.intR (w : Weight T μ) {f : (T → X) → ℝ} (hm : Measurable f) {H : ℝ} (hH : ∀ U, |f U| ≤ H) :
    Integrable (fun U => f U * w.toFun U) (Measure.pi fun _ : T => μ) := by
  have := (w.integrable (F := fun U => (f U : ℂ)) ⟨Complex.measurable_ofReal.comp hm, H, fun U => by
    rw [Complex.norm_real]; exact hH U⟩).re
  refine this.congr (Eventually.of_forall fun U => ?_)
  simp

theorem Weight.meanR_mono (w : Weight T μ) {f f' : (T → X) → ℝ}
    (hf : Integrable (fun U => f U * w.toFun U) (Measure.pi fun _ : T => μ))
    (hf' : Integrable (fun U => f' U * w.toFun U) (Measure.pi fun _ : T => μ))
    (h : ∀ U, 0 < w.toFun U → f U ≤ f' U) : w.meanR f ≤ w.meanR f' := by
  rw [w.meanR_eq, w.meanR_eq]
  refine div_le_div_of_nonneg_right (integral_mono hf hf' fun U => ?_) w.pos.le
  rcases (w.nonneg U).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_right (h U h0) h0.le

theorem Rough.abs_le {f : (T → X) → ℝ} (r : Rough f) : ∃ H, ∀ U, |f U| ≤ H := by
  obtain ⟨H, hH⟩ := r.bdd
  exact ⟨H, fun U => by rw [abs_of_nonneg (r.nonneg U)]; exact hH U⟩

/-- Resampling a block does not change the mean. -/
theorem meanR_bath (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hsub : ∀ i, Λ i ⊆ Λ' i) (i : ι)
    {f : (T → X) → ℝ} (r : Rough f) :
    Integrable (fun U => ((s i).bath μ (fun W => (f W : ℂ)) U).re * w.toFun U) (Measure.pi fun _ : T => μ) ∧
      w.meanR (fun U => ((s i).bath μ (fun W => (f W : ℂ)) U).re) = w.meanR f := by
  let F : Obs w := ⟨_, r.mem⟩
  have e : w.mean ((s i).map w F) = w.mean F := by
    rw [← Obs.one_inner, ← Obs.one_inner, ← (s i).map_sym w rfl, bath_one s hsub]
  have I := w.integrable ((s i).map w F).2
  have ptw : ∀ U, ((s i).bath μ (fun W => (f W : ℂ)) U).re * w.toFun U =
      RCLike.re (((s i).map w F).1 U * (w.toFun U : ℂ)) := fun U => by
    show _ = (((s i).map w F).1 U * (w.toFun U : ℂ)).re
    rw [Complex.re_mul_ofReal]; rfl
  refine ⟨I.re.congr (Eventually.of_forall fun U => (ptw U).symm), ?_⟩
  rw [w.meanR_eq]
  simp_rw [ptw]
  rw [integral_re I]
  have : w.meanR f = (w.mean ((s i).map w F)).re := by rw [e]; rfl
  rw [this]
  unfold Weight.mean
  rw [Complex.div_ofReal_re]; rfl

/-- **`Heals` bounds the mean roughness.** -/
theorem Heals.mean_le (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hsub : ∀ i, Λ i ⊆ Λ' i) (rough : ∀ y, Rough (h y))
    {C c₀ : ℝ} (hc1 : c₀ < 1) (ht : ∀ y, (touch y).Nonempty) (H : Heals μ cell w.toFun Λ touch reach h C c₀) (y : Q) :
    w.meanR (h y) ≤ C / (1 - c₀) := by
  classical
  obtain ⟨c, c0, -, c2, c3⟩ := H
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun y => w.meanR (h y)) ⟨y, mem_univ y⟩
  have int : ∀ j, Integrable (fun U => h j U * w.toFun U) (Measure.pi fun _ : T => μ) := fun j => by
    obtain ⟨H, hH⟩ := (rough j).abs_le; exact w.intR (rough j).meas hH
  have M0 : 0 ≤ w.meanR (h m) := by
    rw [w.meanR_eq]
    exact div_nonneg (integral_nonneg fun U => mul_nonneg ((rough m).nonneg U) (w.nonneg U)) w.pos.le
  have hn : (0 : ℝ) < #(touch m) := by exact_mod_cast card_pos.2 (ht m)
  have key : #(touch m) * w.meanR (h m) ≤ #(touch m) * (C + ∑ j, c m j * w.meanR (h j)) := by
    have l : w.meanR (fun U => ∑ i ∈ touch m, ((s i).bath μ (fun W => (h m W : ℂ)) U).re) =
        #(touch m) * w.meanR (h m) := by
      rw [w.meanR_eq]
      simp_rw [sum_mul]
      rw [integral_finsetSum _ fun i _ => (meanR_bath s hsub i (rough m)).1, sum_div]
      simp_rw [← w.meanR_eq, (meanR_bath s hsub _ (rough m)).2]
      rw [sum_const, nsmul_eq_mul]
    have ii : Integrable (fun U => (#(touch m) * (C + ∑ j, c m j * h j U)) * w.toFun U)
        (Measure.pi fun _ : T => μ) := by
      have := ((w.integrable_self.const_mul C).add (integrable_finsetSum univ fun j _ =>
        (int j).const_mul (c m j))).const_mul (#(touch m) : ℝ)
      refine this.congr (Eventually.of_forall fun U => ?_)
      simp only [Pi.add_apply, mul_assoc, add_mul, sum_mul]
    have r : w.meanR (fun U => #(touch m) * (C + ∑ j, c m j * h j U)) =
        #(touch m) * (C + ∑ j, c m j * w.meanR (h j)) := by
      have e : ∀ U, (#(touch m) * (C + ∑ j, c m j * h j U)) * w.toFun U =
          #(touch m) * (C * w.toFun U + ∑ j, c m j * (h j U * w.toFun U)) := fun U => by
        simp only [mul_assoc, add_mul, sum_mul]
      rw [w.meanR_eq]
      simp_rw [e]
      rw [integral_const_mul, integral_add (w.integrable_self.const_mul C)
        (integrable_finsetSum univ fun j _ => (int j).const_mul (c m j)), integral_const_mul,
        integral_finsetSum _ fun j _ => (int j).const_mul (c m j)]
      simp_rw [integral_const_mul, w.meanR_eq]
      have hp := w.pos.ne'
      rw [mul_div_assoc, add_div, mul_div_cancel_right₀ _ hp, sum_div]
      simp_rw [mul_div_assoc]
    rw [← l, ← r]
    refine w.meanR_mono ?_ ii fun U hU => ?_
    · simp_rw [sum_mul]
      exact integrable_finsetSum _ fun i _ => (meanR_bath s hsub i (rough m)).1
    · refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (c3 m U hU)
      unfold heatR; rw [(s i).heat_eq _ hU]
  have k2 := le_of_mul_le_mul_left key hn
  have k3 : ∑ j, c m j * w.meanR (h j) ≤ c₀ * w.meanR (h m) := by
    calc _ ≤ ∑ j, c m j * w.meanR (h m) := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j (mem_univ j)) (c0 m j)
      _ = (∑ j, c m j) * w.meanR (h m) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (c2 m) M0
  refine (hm y (mem_univ y)).trans ?_
  rw [le_div_iff₀ (by linarith)]; linarith

/-- Some configuration is rough at no cell of `A`. -/
theorem Heals.exists_smooth (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hsub : ∀ i, Λ i ⊆ Λ' i)
    (rough : ∀ y, Rough (h y)) {C c₀ K : ℝ} (hc1 : c₀ < 1) (ht : ∀ y, (touch y).Nonempty)
    (H : Heals μ cell w.toFun Λ touch reach h C c₀) (A : Finset Q) (big : #A * (C / (1 - c₀)) < K) :
    ∃ U, 0 < w.toFun U ∧ ∀ j ∈ A, h j U ≤ K := by
  by_contra no
  push Not at no
  have int : ∀ j, Integrable (fun U => h j U * w.toFun U) (Measure.pi fun _ : T => μ) := fun j => by
    obtain ⟨H, hH⟩ := (rough j).abs_le; exact w.intR (rough j).meas hH
  have e1 : w.meanR (fun U => ∑ j ∈ A, h j U) = ∑ j ∈ A, w.meanR (h j) := by
    rw [w.meanR_eq]
    simp_rw [sum_mul]
    rw [integral_finsetSum _ fun j _ => int j, sum_div]
    simp_rw [← w.meanR_eq]
  have e2 : w.meanR (fun _ => K) = K := by
    rw [w.meanR_eq, integral_const_mul, mul_div_assoc, div_self w.pos.ne', mul_one]
  have l : K ≤ w.meanR (fun U => ∑ j ∈ A, h j U) := by
    rw [← e2]
    refine w.meanR_mono (w.integrable_self.const_mul K) ?_ fun U hU => ?_
    · simp_rw [sum_mul]; exact integrable_finsetSum _ fun j _ => int j
    · obtain ⟨j, hj, hK⟩ := no U hU
      exact hK.le.trans (single_le_sum (f := fun j => h j U) (fun j _ => (rough j).nonneg U) hj)
  have u : ∑ j ∈ A, w.meanR (h j) ≤ #A * (C / (1 - c₀)) := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun j _ => H.mean_le s hsub rough hc1 ht j
  linarith

/-! ## If nothing is rough -/

/-- One-cell bounds add up along a path of one-cell changes. -/
theorem osc_all {v : (T → X) → ℝ} (hv : ∀ U, 0 < v U) {f : (T → X) → ℂ} {a : Q → ℝ} (ho : Osc cell v f a)
    (U V : T → X) : ‖f U - f V‖ ≤ ∑ z, a z * dis cell z U V := by
  classical
  have key : ∀ Y : Finset Q, ‖f U - f (glue cell Y U V)‖ ≤ ∑ z ∈ Y, a z * dis cell z U V := fun Y => by
    induction Y using Finset.induction_on with
    | empty => rw [show glue cell ∅ U V = U by funext e; simp [glue], sub_self, norm_zero, sum_empty]
    | insert y Y hy ih =>
      rw [sum_insert hy, add_comm]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (f (glue cell Y U V)) _).trans (add_le_add ih ?_)
      by_cases hd : ∃ e, cell e = y ∧ U e ≠ V e
      · obtain ⟨e, he, hne⟩ := hd
        rw [← he, dis_eq_one hne, mul_one, he]
        exact ho y _ _ (hv _) (hv _) fun e he => by simp [glue, he]
      · push Not at hd
        have : glue cell Y U V = glue cell (insert y Y) U V := by
          funext e
          by_cases he : cell e = y
          · simp [glue, he, hy, hd e he]
          · simp [glue, he]
        rw [this, sub_self, norm_zero, dis_eq_zero (cell := cell) hd, mul_zero]
  have := key univ
  rwa [show glue cell univ U V = V by funext e; simp [glue]] at this

/-- **If no configuration is rough, the first hypothesis is at least as strong as `BlockContracts`.** -/
theorem blockContracts_of_pair [MeasurableEq X] {v : (T → X) → ℝ} (hv : ∀ U, 0 < v U) {J : ι → Finset Q} {K δ : ℝ}
    (hK : ∀ j U, h j U ≤ K) (H : PairContracts μ cell v Λ J h K δ) : BlockContracts μ cell v Λ δ := by
  classical
  obtain ⟨k, k0, k1, k2⟩ := H
  refine ⟨k, k0, fun i f hf a ha osc y U V hU hV hUV => ?_, k2⟩
  obtain ⟨γ, c, hγ⟩ := k1 i U V hU hV fun j _ => ⟨hK j U, hK j V⟩
  have d0 : ∀ z, z ≠ y → dis cell z U V = 0 := fun z hz =>
    dis_eq_zero (cell := cell) fun e he => hUV e fun h => hz (he.symm.trans h)
  have h1 := c.sub_le hf (a := a) (b := fun _ => 0) (τ := fun _ => 0) (g := fun _ _ _ => 0) (hh := fun _ _ => 0) ha
    (fun _ => le_rfl) (fun _ => ⟨measurable_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩)
    (fun U V _ _ => by simpa using osc_all hv osc U V) (Eventually.of_forall fun _ _ => le_rfl) hγ
  refine h1.trans ?_
  simp only [zero_mul, sum_const_zero, add_zero]
  have e1 : ∀ z, (if z ∈ Λ i then a z * ∑ y, k i y z * dis cell y U V else a z * dis cell z U V) ≤
      (if z ∈ Λ i then k i y z * a z else 0) + if z = y then (if y ∈ Λ i then 0 else a y) else 0 := fun z => by
    have s1 : ∑ x, k i x z * dis cell x U V ≤ k i y z := by
      rw [sum_eq_single y (fun x _ hx => by rw [d0 x hx, mul_zero]) (fun h => absurd (mem_univ y) h)]
      exact mul_le_of_le_one_right (k0 i y z) dis_le_one
    by_cases hz : z ∈ Λ i
    · rw [if_pos hz, if_pos hz]
      have := mul_le_mul_of_nonneg_left s1 (ha z)
      split_ifs with h1 h2
      · linarith
      · exact absurd (h1 ▸ hz) h2
      · linarith
    · rw [if_neg hz, if_neg hz]
      by_cases hy : z = y
      · subst hy
        rw [if_pos rfl, if_neg hz, zero_add]
        exact mul_le_of_le_one_right (ha z) dis_le_one
      · rw [d0 z hy, if_neg hy]; simp
  refine (sum_le_sum fun z _ => e1 z).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_ite_eq' univ y, if_pos (mem_univ y), add_comm]

end Abstract

/-! ## On the torus -/

variable {g : GaugeGroup}

/-- **The first hypothesis is never vacuous.** Under the two hypotheses and the lower bound for `K`, for every box there is an
allowed configuration that is not rough near it. -/
theorem exists_not_rough {T X : Type*} [Fintype T] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {P : ℕ+} {cell : T → Site P} {w : Weight T μ} {h : Site P → (T → X) → ℝ} {R : ℕ}
    (s : ∀ i : Site P, Split cell w.toFun (ball i R) (thick (ball i R))) (rough : ∀ y, Rough (h y))
    {K C δ c₀ : ℝ} (hδ : 0 < δ) (hc1 : c₀ < 1) (hC : 0 < C) (hK : healing R δ c₀ * C ≤ K)
    (h1 : PairContracts μ cell w.toFun (fun i : Site P => ball i R) (fun i => ball i (R + 2)) h K δ)
    (h2 : Heals μ cell w.toFun (fun i : Site P => ball i R) (touching R) (Reaches R) h C c₀) (i : Site P) :
    ∃ U, 0 < w.toFun U ∧ ∀ j ∈ ball i (R + 2), h j U ≤ K := by
  classical
  have u : 0 < 1 - c₀ := by linarith
  refine h2.exists_smooth s (fun i => subset_thick _) rough hc1 (fun y => ⟨y, mem_ball.2 fun a => by simp [cdist]⟩) _
    (lt_of_lt_of_le ?_ hK)
  obtain ⟨k, k0, -, k2⟩ := h1
  have d1 : δ ≤ (2 * R + 1) ^ 4 := by
    have a1 := k2 i
    have a2 : (0 : ℝ) ≤ ∑ i' with i ∈ ball i' R, ∑ y, k i' y i := sum_nonneg fun _ _ => sum_nonneg fun _ _ => k0 _ _ _
    have a3 : (#{i' | i ∈ ball i' R} : ℝ) ≤ (2 * R + 1) ^ 4 := by
      refine le_trans ?_ (card_ball' i R _ rfl)
      exact_mod_cast card_le_card fun i' hi => mem_ball_comm.1 (mem_filter.1 hi).2
    linarith
  have t1 : (1 : ℝ) ≤ tail R c₀ := by
    have := power_pos R hc1
    unfold tail
    refine one_le_pow₀ ?_
    have : 0 ≤ 2 / (power R c₀ * (8 * R + 12 : ℝ)⁻¹) := by positivity
    linarith
  have b1 := card_ball' i (R + 2) (2 * R + 5) (by push_cast; ring)
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have b3 : (1 : ℝ) ≤ (2 * R + 3) ^ 4 := one_le_pow₀ (by linarith)
  set N : ℝ := (2 * R + 5) ^ 4 with hN
  have N0 : 0 < N := by positivity
  have low : 96 * N / (1 - c₀) ≤ healing R δ c₀ := by
    unfold healing
    rw [← hN, div_le_div_iff₀ u (mul_pos u hδ)]
    have t2 : 1 ≤ (2 * (R : ℝ) + 3) ^ 4 * tail R c₀ := one_le_mul_of_one_le_of_one_le b3 t1
    have t3 : δ ≤ (2 * (R : ℝ) + 3) ^ 4 * tail R c₀ * (2 * R + 1) ^ 4 :=
      d1.trans (le_mul_of_one_le_left (by positivity) t2)
    have := mul_le_mul_of_nonneg_left t3 (show 0 ≤ 96 * N * (1 - c₀) by positivity)
    linarith
  calc _ ≤ N * (C / (1 - c₀)) := mul_le_mul_of_nonneg_right b1 (by positivity)
    _ < 96 * N / (1 - c₀) * C := by
      have : 0 < N * (C / (1 - c₀)) := by positivity
      have e : 96 * N / (1 - c₀) * C = 96 * (N * (C / (1 - c₀))) := by ring
      rw [e]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right low hC.le

/-- **Under `FaceOrder` a roughness that never exceeds `K` is useless.** In particular a constant one. -/
theorem not_pairContracts_of_faceOrder {C : WilsonFamily g} (order : FaceOrder C) {R : ℕ} {δ K : ℝ} (hδ : 0 < δ) :
    ¬ ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ h : Site (C.period p) → Configuration g (side C N p) → ℝ,
      (∀ y U, h y U ≤ K) ∧ PairContracts C.haar (linkCell (C.period p) (C.denominator N)) (boltzmann (C.beta N p))
        (fun i : Site (C.period p) => ball i R) (fun i => ball i (R + 2)) h K δ := fun H => by
  haveI := C.probability
  haveI := measurableEq_image g
  refine not_boxCondition_of_faceOrder order ⟨R, δ, hδ, H.mono fun p hp => hp.mono fun N hN j => ?_⟩
  obtain ⟨h, hK, hP⟩ := hN
  rw [density_whole]
  exact blockContracts_of_pair (fun _ => Real.exp_pos _) hK hP

end YangMills.LocalBox

#print axioms YangMills.LocalBox.Heals.amplify
#print axioms YangMills.LocalBox.Heals.mean_le
#print axioms YangMills.LocalBox.exists_not_rough
#print axioms YangMills.LocalBox.blockContracts_of_pair
#print axioms YangMills.LocalBox.not_pairContracts_of_faceOrder
