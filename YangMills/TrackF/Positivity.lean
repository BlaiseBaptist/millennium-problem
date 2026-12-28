import YangMills.TrackF.Coefficients

/-!
# Track F: bounds, positivity, flow and monotonicity of the SU(2) coefficients

`Nn f`: `f` is a uniform limit of finite nonnegative combinations of characters.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B Filter Topology
open scoped NNReal

noncomputable section

namespace YangMills.TrackF

/-- Continuous, and a uniform limit of nonnegative combinations of characters. -/
def Nn (f : S2 → ℝ) : Prop :=
  Continuous f ∧ ∀ ε > 0, ∃ g ∈ cone, ∀ x, |f x - g x| ≤ ε

theorem Nn.of_cone {f : S2 → ℝ} (h : f ∈ cone) : Nn f :=
  ⟨cone_cont h, fun ε hε => ⟨f, h, fun x => by simpa using hε.le⟩⟩

theorem Nn.bdd {f : S2 → ℝ} (h : Nn f) : ∃ C, 0 < C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.1.continuousOn
  exact ⟨max C 1, by positivity, fun x => (hC x trivial).trans (le_max_left _ _)⟩

theorem Nn.add {f g : S2 → ℝ} (hf : Nn f) (hg : Nn g) : Nn (f + g) := by
  refine ⟨hf.1.add hg.1, fun ε hε => ?_⟩
  obtain ⟨f', hf', h1⟩ := hf.2 (ε / 2) (half_pos hε)
  obtain ⟨g', hg', h2⟩ := hg.2 (ε / 2) (half_pos hε)
  refine ⟨f' + g', cone.add_mem hf' hg', fun x => ?_⟩
  have := abs_add_le (f x - f' x) (g x - g' x)
  simp only [Pi.add_apply]
  rw [show f x + g x - (f' x + g' x) = (f x - f' x) + (g x - g' x) by ring]
  linarith [h1 x, h2 x]

theorem Nn.smul {f : S2 → ℝ} (hf : Nn f) {a : ℝ} (ha : 0 ≤ a) : Nn (fun x => a * f x) := by
  refine ⟨continuous_const.mul hf.1, fun ε hε => ?_⟩
  obtain ⟨g, hg, h⟩ := hf.2 (ε / (a + 1)) (by positivity)
  refine ⟨(⟨a, ha⟩ : ℝ≥0) • g, cone.smul_mem _ hg, fun x => ?_⟩
  show |a * f x - a * g x| ≤ ε
  rw [← mul_sub, abs_mul, abs_of_nonneg ha]
  calc a * |f x - g x| ≤ a * (ε / (a + 1)) := mul_le_mul_of_nonneg_left (h x) ha
    _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

/-- The two product estimates share this approximation. -/
theorem Nn.approx {f g : S2 → ℝ} (hf : Nn f) (hg : Nn g) {ε : ℝ} (hε : 0 < ε) :
    ∃ f' ∈ cone, ∃ g' ∈ cone, ∀ x y, |f x * g y - f' x * g' y| ≤ ε := by
  obtain ⟨C, hC, hfC⟩ := hf.bdd
  obtain ⟨D, hD, hgD⟩ := hg.bdd
  have hδ : 0 < min 1 (ε / (C + D + 1)) := by positivity
  obtain ⟨f', hf', h1⟩ := hf.2 _ hδ
  obtain ⟨g', hg', h2⟩ := hg.2 _ hδ
  refine ⟨f', hf', g', hg', fun x y => ?_⟩
  set δ := min 1 (ε / (C + D + 1))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (C + D + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hg'D : |g' y| ≤ D + 1 := by
    have := abs_sub_abs_le_abs_sub (g' y) (g y)
    rw [abs_sub_comm] at this
    linarith [hgD y, h2 y]
  calc |f x * g y - f' x * g' y| = |f x * (g y - g' y) + (f x - f' x) * g' y| := by ring_nf
    _ ≤ |f x| * |g y - g' y| + |f x - f' x| * |g' y| := by
      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ C * δ + δ * (D + 1) := by
      gcongr
      exacts [hfC x, h2 y, h1 x]
    _ ≤ ε := by linarith

theorem Nn.mul {f g : S2 → ℝ} (hf : Nn f) (hg : Nn g) : Nn (f * g) := by
  refine ⟨hf.1.mul hg.1, fun ε hε => ?_⟩
  obtain ⟨f', hf', g', hg', h⟩ := hf.approx hg hε
  exact ⟨f' * g', cone_mul hf' hg', fun x => h x x⟩

theorem Nn.conv {f g : S2 → ℝ} (hf : Nn f) (hg : Nn g) : Nn (TrackF.conv hS f g) := by
  refine ⟨continuous_conv hS hf.1 hg.1, fun ε hε => ?_⟩
  obtain ⟨f', hf', g', hg', h⟩ := hf.approx hg hε
  refine ⟨TrackF.conv hS f' g', cone_conv hf' hg', fun z => ?_⟩
  have cf := hf.1; have cg := hg.1; have cf' := cone_cont hf'; have cg' := cone_cont hg'
  have e : TrackF.conv hS f g z - TrackF.conv hS f' g' z =
      ∫ x, (f x * g (x⁻¹ * z) - f' x * g' (x⁻¹ * z)) ∂hS :=
    (integral_sub (integrable_of_cont _ (by fun_prop)) (integrable_of_cont _ (by fun_prop))).symm
  rw [e]
  have := norm_integral_le_of_norm_le_const (μ := hS)
    (f := fun x => f x * g (x⁻¹ * z) - f' x * g' (x⁻¹ * z)) (C := ε)
    (Eventually.of_forall fun x => h x (x⁻¹ * z))
  simpa using this

theorem Nn.one : Nn (fun _ => 1) := by
  have : (fun _ : S2 => (1 : ℝ)) = chi 0 := by funext u; rw [chi_zero]
  rw [this]; exact Nn.of_cone (chi_mem 0)

theorem Nn.pow {f : S2 → ℝ} (hf : Nn f) (m : ℕ) : Nn (fun x => f x ^ m) := by
  induction m with
  | zero => simpa using Nn.one
  | succ m ih =>
    have := ih.mul hf
    have e : ((fun x => f x ^ m) * f) = fun x => f x ^ (m + 1) := by funext x; exact (pow_succ _ _).symm
    rwa [e] at this

theorem Nn.limit {f : S2 → ℝ} (hc : Continuous f) (h : ∀ ε > 0, ∃ g, Nn g ∧ ∀ x, |f x - g x| ≤ ε) :
    Nn f := by
  refine ⟨hc, fun ε hε => ?_⟩
  obtain ⟨g, hg, h1⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨k, hk, h2⟩ := hg.2 (ε / 2) (half_pos hε)
  exact ⟨k, hk, fun x => (abs_sub_le _ (g x) _).trans (by linarith [h1 x, h2 x])⟩

theorem abs_ht_le (u : S2) : |ht u| ≤ 1 := by
  have := abs_re_trace_div_le u
  simpa [ht] using this

/-- `exp (β cos θ)` has nonnegative character coefficients. -/
theorem Nn.exp {β : ℝ} (hβ : 0 ≤ β) : Nn (fun u => Real.exp (β * ht u)) := by
  have hh : Nn (fun u => β * ht u) := by
    have h := (Nn.of_cone (chi_mem 1)).smul (a := β / 2) (by positivity)
    have e : (fun u : S2 => β / 2 * chi 1 u) = fun u => β * ht u := by
      funext u; rw [chi_one_eq]; ring
    rwa [e] at h
  have hsum : ∀ N : ℕ, Nn (fun u => ∑ k ∈ Finset.range N, (β * ht u) ^ k / (k.factorial : ℝ)) := by
    intro N
    induction N with
    | zero =>
      have e : (fun u : S2 => ∑ k ∈ Finset.range 0, (β * ht u) ^ k / (k.factorial : ℝ)) = 0 := by
        funext u; simp
      rw [e]; exact Nn.of_cone cone.zero_mem
    | succ N ih =>
      have h := ih.add ((hh.pow N).smul (a := ((N.factorial : ℝ))⁻¹) (by positivity))
      have e : ((fun u : S2 => ∑ k ∈ Finset.range N, (β * ht u) ^ k / (k.factorial : ℝ)) +
          fun u => ((N.factorial : ℝ))⁻¹ * (β * ht u) ^ N) =
          fun u => ∑ k ∈ Finset.range (N + 1), (β * ht u) ^ k / (k.factorial : ℝ) := by
        funext u
        simp only [Pi.add_apply, Finset.sum_range_succ]; ring
      rwa [e] at h
  refine Nn.limit (Real.continuous_exp.comp (continuous_const.mul cont_ht)) fun ε hε => ?_
  have hs := Real.summable_pow_div_factorial β
  obtain ⟨N, hN⟩ := ((tendsto_order.1 (tendsto_sum_nat_add fun k => β ^ k / (k.factorial : ℝ))).2
    ε hε).exists
  refine ⟨_, hsum N, fun u => ?_⟩
  have hb : |β * ht u| ≤ β := by
    rw [abs_mul, abs_of_nonneg hβ]; exact mul_le_of_le_one_right hβ (abs_ht_le u)
  have hs' := Real.summable_pow_div_factorial (β * ht u)
  have hexp : Real.exp (β * ht u) = ∑' k : ℕ, (β * ht u) ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, ← hs'.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hs2 := (summable_nat_add_iff N).2 hs
  refine le_trans ?_ hN.le
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hs2.hasSum fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  gcongr

theorem Nn.wilson {β : ℝ} (hβ : 0 ≤ β) : Nn (wilsonW UGroup.su2 β) := by
  have h := (Nn.exp hβ).smul (Real.exp_pos (-β)).le
  have e : (fun u : S2 => Real.exp (-β) * Real.exp (β * ht u)) = wilsonW UGroup.su2 β := by
    funext u; rw [wilsonW_su2]; congr 2; unfold ht; ring
  rwa [e] at h

theorem Nn.convPow {g : S2 → ℝ} (hg : Nn g) (j : ℕ) : Nn (TrackF.convPow hS g j) := by
  induction j with
  | zero => exact hg
  | succ j ih => exact ih.conv hg

theorem Nn.mkStep {f : S2 → ℝ} (hf : Nn f) (hf0 : ∀ x, 0 < f x) (b ζ : ℕ) :
    Nn (TrackF.mkStep hS b ζ f) := by
  have hZ : 0 < (∫ y, f y ^ ζ ∂hS) ^ (b ^ 2) :=
    pow_pos (integral_pos_of_cont hS (hf.1.pow ζ) fun x => pow_pos (hf0 x) _) _
  have h := ((hf.pow ζ).convPow (b ^ 2 - 1)).smul (inv_pos.2 hZ).le
  have e : (fun x => ((∫ y, f y ^ ζ ∂hS) ^ (b ^ 2))⁻¹ *
      TrackF.convPow hS (fun y => f y ^ ζ) (b ^ 2 - 1) x) = TrackF.mkStep hS b ζ f := by
    funext x; unfold TrackF.mkStep; rw [div_eq_inv_mul]
  rwa [e] at h

theorem Nn.mkFlow {f : S2 → ℝ} (hf : Nn f) (hf0 : ∀ x, 0 < f x) (b d n : ℕ) :
    Nn (TrackF.mkFlow hS b d f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.mkStep (mkFlow_cont_pos hS hf.1 hf0 b d n).2 _ _

/-! ## Consequences for the coefficients -/

theorem Nn.integral_nonneg {f : S2 → ℝ} (hf : Nn f) : 0 ≤ ∫ u, f u ∂hS := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, h⟩ := hf.2 ε hε
  have h1 : ∫ u, g u ∂hS ≤ ∫ u, (f u + ε) ∂hS :=
    integral_mono (integrable_of_cont _ (cone_cont hg))
      (integrable_of_cont _ (hf.1.add continuous_const)) fun x => by
        show g x ≤ f x + ε
        linarith [(abs_le.1 (h x)).1]
  rw [integral_add (integrable_of_cont _ hf.1) (integrable_const _)] at h1
  have := cone_integral_nonneg hg
  simp at h1; linarith

theorem Nn.coef_nonneg {f : S2 → ℝ} (hf : Nn f) (n : ℕ) : 0 ≤ coef f n :=
  div_nonneg (hf.mul (Nn.of_cone (chi_mem n))).integral_nonneg
    (mul_nonneg (by positivity) hf.integral_nonneg)

/-- Strict bound for positive weights. -/
theorem coef_lt_one {f : S2 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) {n : ℕ} (hn : 1 ≤ n) :
    coef f n < 1 := by
  have hχ := cont_chi n
  have hI := integral_pos_of_cont hS hf hf0
  have hn' : (0 : ℝ) < n + 1 := by positivity
  unfold coef
  rw [div_lt_one (mul_pos hn' hI), ← integral_const_mul, ← sub_pos,
    ← integral_sub (integrable_of_cont _ (by fun_prop)) (integrable_of_cont _ (by fun_prop))]
  obtain ⟨y, hy⟩ := chi_has_zero hn
  have hc : Continuous fun u => ((n : ℝ) + 1) * f u - f u * chi n u := by fun_prop
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun u => ?_) (x := y) ?_
  · have := (abs_le.1 (abs_chi_le n u)).2
    show 0 ≤ ((n : ℝ) + 1) * f u - f u * chi n u
    nlinarith [hf0 u]
  · rw [hy, mul_zero, sub_zero]; exact (mul_pos hn' (hf0 y)).ne'

/-- **The SU(2) coefficients stay in `[0, 1)`** along the whole flow, in every dimension. -/
theorem su2_coef_mem {β : ℝ} (hβ : 0 ≤ β) (b d n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    coef (mkFlow hS b d (wilsonW UGroup.su2 β) n) k ∈ Set.Ico (0 : ℝ) 1 := by
  have h := mkFlow_cont_pos hS (continuous_wilsonW UGroup.su2 β) (wilsonW_pos _ β) b d n
  exact ⟨((Nn.wilson hβ).mkFlow (wilsonW_pos _ β) b d n).coef_nonneg k, coef_lt_one h.1 h.2 hk⟩

theorem isClass_wilson (β : ℝ) : IsClass (wilsonW UGroup.su2 β) := fun g u => by
  have e : ∀ v : S2, wilsonW UGroup.su2 β v = Real.exp (-(β * (1 - ht v))) := fun v => by
    simp [wilsonW, ht]
  rw [e, e, ht_conj]

theorem abs_coef_le {f : S2 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (h1 : ∫ x, f x ∂hS = 1) {ε : ℝ} (h : ∀ x, |Real.log (f x)| ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    |coef f k| ≤ Real.exp ε - 1 := by
  have hχ := cont_chi k
  have hk' : (0 : ℝ) < k + 1 := by positivity
  have hs : ∀ x, |f x - 1| ≤ Real.exp ε - 1 := fun x => by
    have a := (abs_le.1 (h x))
    have e := Real.exp_log (hf0 x)
    have u1 : f x ≤ Real.exp ε := by rw [← e]; exact Real.exp_le_exp.2 a.2
    have u2 : Real.exp (-ε) ≤ f x := by rw [← e]; exact Real.exp_le_exp.2 a.1
    have u3 : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (Real.exp ε - 1), Real.exp_pos ε, Real.exp_pos (-ε),
      Real.add_one_le_exp ε, Real.add_one_le_exp (-ε)], by linarith⟩
  have e : ∫ x, f x * chi k x ∂hS = ∫ x, (f x - 1) * chi k x ∂hS := by
    have : ∀ x, (f x - 1) * chi k x = f x * chi k x - chi k x := fun x => by ring
    simp only [this]
    rw [integral_sub (integrable_of_cont _ (by fun_prop)) (integrable_of_cont _ hχ),
      integral_chi hk, sub_zero]
  unfold coef
  rw [h1, mul_one, abs_div, abs_of_pos hk', div_le_iff₀ hk', e]
  have := norm_integral_le_of_norm_le_const (μ := hS) (f := fun x => (f x - 1) * chi k x)
    (C := (Real.exp ε - 1) * (k + 1)) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hs x) (abs_chi_le k x) (abs_nonneg _) ((abs_nonneg _).trans (hs x)))
  simpa using this

/-- **Every SU(2) coupling flows to the strong coupling fixed point `c = 0`**, for `d ≤ 4`. -/
theorem su2_coef_tendsto_zero {β : ℝ} (hβ : 0 ≤ β) {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4) {k : ℕ}
    (hk : 1 ≤ k) :
    Tendsto (fun n => coef (mkFlow hS b d (wilsonW UGroup.su2 β) n) k) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hc := continuous_wilsonW UGroup.su2 β
  have hp := wilsonW_pos UGroup.su2 β
  have hr : Tendsto (fun n : ℕ => rate b β ^ (n + 1) * β * Real.pi ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (rate_nonneg (b := b) hβ)
      (rate_lt_one b β)).comp (tendsto_add_atTop_nat 1)).mul_const β |>.mul_const (Real.pi ^ 2)
    simpa using this
  have hE : Tendsto (fun n : ℕ => Real.exp (rate b β ^ (n + 1) * β * Real.pi ^ 2) - 1) atTop
      (𝓝 0) := by
    simpa using ((Real.continuous_exp.tendsto 0).comp hr).sub_const 1
  refine squeeze_zero_norm (fun n => ?_) hE
  have h := mkFlow_cont_pos hS hc hp b d n
  have h' := mkFlow_cont_pos hS hc hp b d (n + 1)
  exact abs_coef_le h'.1 h'.2 (integral_mkStep hS h.1 h.2 (by omega) _)
    (su2_flows_to_strong_coupling hβ hb hd n) hk

/-! ## Monotonicity of the unnormalized step -/

/-- `f^ζ` convolved `b²` times, not normalized. -/
def rawStep (b ζ : ℕ) (f : S2 → ℝ) : S2 → ℝ := convPow hS (fun y => f y ^ ζ) (b ^ 2 - 1)

theorem pow_mono {f g : S2 → ℝ} (hf : Nn f) (hg : Nn g) (h : Nn (g - f)) (m : ℕ) :
    Nn ((fun x => g x ^ m) - fun x => f x ^ m) := by
  induction m with
  | zero =>
    have : ((fun x : S2 => g x ^ 0) - fun x => f x ^ 0) = 0 := by funext x; simp
    rw [this]; exact Nn.of_cone cone.zero_mem
  | succ m ih =>
    have := ((hg.pow m).mul h).add (ih.mul hf)
    convert this using 1
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring

theorem convPow_mono {f g : S2 → ℝ} (hf : Nn f) (hg : Nn g) (h : Nn (g - f)) (j : ℕ) :
    Nn (convPow hS g j - convPow hS f j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have cg := (hg.convPow j).1
    have cf := (hf.convPow j).1
    have := ((hg.convPow j).conv h).add (ih.conv hf)
    have e1 : conv hS (convPow hS g j) g = conv hS (convPow hS g j) (g - f) +
        conv hS (convPow hS g j) f := by
      rw [← conv_add_right cg h.1 hf.1, sub_add_cancel]
    have e2 : conv hS (convPow hS g j) f = conv hS (convPow hS g j - convPow hS f j) f +
        conv hS (convPow hS f j) f := by
      rw [← conv_add_left ih.1 cf hf.1, sub_add_cancel]
    convert this using 1
    show conv hS (convPow hS g j) g - conv hS (convPow hS f j) f = _
    rw [e1, e2]; abel

/-- **Raising character coefficients raises all unnormalized coefficients after a step**,
including the constant term. -/
theorem raw_step_mono {f g : S2 → ℝ} (hf : Nn f) (hg : Nn g) (h : Nn (g - f)) (b ζ : ℕ) :
    Nn (rawStep b ζ g - rawStep b ζ f) :=
  convPow_mono (hf.pow ζ) (hg.pow ζ) (pow_mono hf hg h ζ) _

end YangMills.TrackF

#print axioms YangMills.TrackF.su2_coef_mem
#print axioms YangMills.TrackF.su2_coef_tendsto_zero
#print axioms YangMills.TrackF.raw_step_mono
#print axioms YangMills.TrackF.isClass_wilson
