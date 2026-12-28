import YangMills.TrackTD.Main

/-!
# Track RT: referee checks of `TunedStep`

`f_n = orbit … n` is the tuned orbit, `N = steps k₀ M L₀ β`.

* `TunedStep.mono`: a larger `δ` asks for less, so `δ = 0.0385` is the weakest case the theorem allows.
* `orbit_passes_of_tunedStep`: `TunedStep` says more than T3: EVERY weight `f_n` passes at the box `2^(N-n) L₀`.
* `WilsonLine`: the case `n = 0` of that. `scalingSeed_iff_wilsonLine`: for SU(2), some `k₀` gives `WilsonLine` if and only
  if T3 holds, whatever `M > 0`, `L₀ ≥ 8` and `0 < δ ≤ 0.0385` are. So the extra content of `TunedStep` is the weights
  `f_n`, `n ≥ 1`, and the small boxes.
* `lastSteps_iff_orbit_passes`: the steps with `n + m + 1 = N`, the only ones that the proof of T3 uses, say
  exactly that every `f_n` passes.
* `orbit_margin_le`: the margin of a step is at most `M` times the density of the slack.
* `tune_close`: a tuned step from width `κ` gives `|f' - 1| ≤ (e^(8 π² κ) - 1)⁴` WHATEVER the target width is, because the
  power is capped at `8`. So at small `κ` the slack `M` does not slow the flow down.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMills.TrackF
  YangMills.TrackME YangMills.TrackTD

namespace YangMills.TrackRT

variable {d : ℕ} {G : UGroup d} {T : MaxTorus G.carrier}

/-! ## What `TunedStep` gives -/

theorem TunedStep.mono {k₀ L₀ : ℕ} {M δ δ' : ℝ} (hδ : δ ≤ δ') (h : TunedStep G T k₀ M δ L₀) :
    TunedStep G T k₀ M δ' L₀ :=
  Filter.Eventually.mono h fun _ hβ n m hnm => (hβ n m hnm).trans (max_le_max_left _ hδ)

/-- The steps with `n + m + 1 = N`: the only ones used in the proof of T3. -/
def LastSteps (G : UGroup d) (T : MaxTorus G.carrier) (k₀ : ℕ) (M δ : ℝ) (L₀ : ℕ) : Prop :=
  ∀ᶠ β in atTop, ∀ n m : ℕ, n + m + 1 = steps k₀ M L₀ β →
    StepAt G T δ (orbit G T k₀ M β n) (width k₀ M β (n + 1)) (2 ^ m * L₀)

/-- Every weight of the orbit passes at its own box. -/
def OrbitPasses (G : UGroup d) (T : MaxTorus G.carrier) (k₀ : ℕ) (M δ : ℝ) (L₀ : ℕ) : Prop :=
  ∀ᶠ β in atTop, ∀ n m : ℕ, n + m = steps k₀ M L₀ β →
    defectW G (orbit G T k₀ M β n) (2 ^ m * L₀) ≤ δ

theorem lastSteps_of_tunedStep {k₀ L₀ : ℕ} {M δ : ℝ} (h : TunedStep G T k₀ M δ L₀) :
    LastSteps G T k₀ M δ L₀ :=
  Filter.Eventually.mono h fun _ hβ n m hnm => hβ n m hnm.le

/-- **The last steps say exactly that every `f_n` passes** (at `δ = 0.0385`, the weakest allowed value). -/
theorem lastSteps_iff_orbit_passes (hT : ∀ β, 0 ≤ β → Curv T (wilsonW G β) β) {k₀ L₀ : ℕ} {M : ℝ}
    (hM : 0 < M) : LastSteps G T k₀ M 0.0385 L₀ ↔ OrbitPasses G T k₀ M 0.0385 L₀ := by
  have e (m : ℕ) : 2 * (2 ^ m * L₀) = 2 ^ (m + 1) * L₀ := by ring
  constructor
  · intro h
    filter_upwards [h, eventually_ge_atTop 1] with β h1 hβ
    have hend := orbit_end (k₀ := k₀) hM hβ (hT β (by linarith)) L₀
    intro n m
    induction m generalizing n with
    | zero => intro hn; rw [Nat.add_zero] at hn; subst hn; simpa using hend
    | succ m ih =>
      intro hn
      have := h1 n m (by omega)
      unfold StepAt at this
      rw [← e]
      exact this.trans (max_le (ih (n + 1) (by omega)) le_rfl)
  · intro h
    filter_upwards [h] with β h1 n m hnm
    unfold StepAt
    rw [e]
    exact (h1 n (m + 1) (by omega)).trans (le_max_right _ _)

/-- **`TunedStep` contains a seed for every weight of the orbit**, not only for the Wilson weight. -/
theorem orbit_passes_of_tunedStep (hT : ∀ β, 0 ≤ β → Curv T (wilsonW G β) β) {k₀ L₀ : ℕ} {M δ : ℝ}
    (hM : 0 < M) (hδ : δ ≤ 0.0385) (h : TunedStep G T k₀ M δ L₀) :
    OrbitPasses G T k₀ M 0.0385 L₀ :=
  (lastSteps_iff_orbit_passes hT hM).1 (lastSteps_of_tunedStep (TunedStep.mono hδ h))

/-! ## The case `n = 0` is T3 -/

/-- The Wilson weight passes at the box `2^N L₀`. -/
def WilsonLine (k₀ : ℕ) (M δ : ℝ) (L₀ : ℕ) : Prop :=
  ∀ᶠ β in atTop, defect UGroup.su2 β (2 ^ steps k₀ M L₀ β * L₀) ≤ δ

/-- `2^N` is at least a constant times the two-loop length. -/
theorem le_two_pow_steps {k₀ : ℕ} {M β : ℝ} (hM : 0 < M) (hβ : 1 ≤ β) (L₀ : ℕ) :
    2 ^ k₀ * Real.exp (-Psi (endWidth L₀)) * twoLoopLength β ≤ (2 : ℝ) ^ steps k₀ M L₀ β := by
  have h0 : 0 < β := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := endWidth_pos L₀
  have hξ := twoLoopLength_pos h0
  set s := endWidth L₀ with hs
  have hsβ : s ≤ β := (endWidth_lt_one L₀).le.trans hβ
  have h1 := Nat.le_ceil ((Pot M β β - Pot M β s) / Real.log 2)
  rw [div_le_iff₀ hl] at h1
  have h2 := (mul_nonneg (dens_pos h0.le h0).le (sub_nonneg.2 hsβ)).trans (Slk_diff h0.le he hsβ)
  have h3 : Psi β - Psi s ≤ Pot M β β - Pot M β s := by
    have := mul_nonneg hM.le h2
    unfold Pot; linarith
  have h4 := log_twoLoop_le hβ
  have h5 : Real.exp (-Psi s) * twoLoopLength β ≤
      2 ^ ⌈(Pot M β β - Pot M β s) / Real.log 2⌉₊ := by
    calc Real.exp (-Psi s) * twoLoopLength β
        = Real.exp (-Psi s + Real.log (twoLoopLength β)) := by rw [Real.exp_add, Real.exp_log hξ]
      _ ≤ Real.exp (⌈(Pot M β β - Pot M β s) / Real.log 2⌉₊ * Real.log 2) :=
          Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  unfold steps
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left h5 (by positivity)

/-- **T3 is the case `n = 0` of the last steps**, for every slack, box and threshold. -/
theorem scalingSeed_iff_wilsonLine {L₀ : ℕ} {M δ : ℝ} (hM : 0 < M) (hL₀ : 8 ≤ L₀) (hδ0 : 0 < δ)
    (hδ : δ ≤ 0.0385) : SU2ScalingSeed ↔ ∃ k₀, WilsonLine k₀ M δ L₀ := by
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  constructor
  · rintro ⟨K, β₀, hK, hβ₀, H⟩
    set c := Real.exp (-Psi (endWidth L₀)) * L₀ with hc
    have hc0 : 0 < c := by positivity
    set R := K * (1 + 100 * |Real.log (2 / δ)|) / c with hR
    obtain ⟨k₀, hk⟩ := pow_unbounded_of_one_lt R (one_lt_two (α := ℝ))
    refine ⟨k₀, ?_⟩
    filter_upwards [eventually_ge_atTop β₀, eventually_ge_atTop 1] with β h1 hβ
    obtain ⟨L, hs, hLK⟩ := H β h1
    have hξ := twoLoopLength_pos (show 0 < β by linarith)
    have h2 := le_two_pow_steps (k₀ := k₀) hM hβ L₀
    set S := 2 ^ steps k₀ M L₀ β * L₀ with hS
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by have := hs.1; omega : 0 < L)
    have h3 : (1 + 100 * |Real.log (2 / δ)|) * L ≤ (S : ℝ) := by
      rw [hR, div_lt_iff₀ hc0] at hk
      calc _ ≤ (1 + 100 * |Real.log (2 / δ)|) * (K * twoLoopLength β) := by gcongr
        _ = K * (1 + 100 * |Real.log (2 / δ)|) * twoLoopLength β := by ring
        _ ≤ 2 ^ k₀ * c * twoLoopLength β := by gcongr
        _ = 2 ^ k₀ * Real.exp (-Psi (endWidth L₀)) * twoLoopLength β * L₀ := by rw [hc]; ring
        _ ≤ 2 ^ steps k₀ M L₀ β * L₀ := by gcongr
        _ = _ := by rw [hS]; push_cast; ring
    have ha := abs_nonneg (Real.log (2 / δ))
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
  · rintro ⟨k₀, h⟩
    refine TrackTS.su2ScalingSeed_of_eventually (K := 2 ^ (k₀ + 1) * (2 * c₀) ^ (51 / 121 : ℝ) *
      Real.exp (3 * M - Psi (endWidth L₀) - M * Real.log (endWidth L₀ / (1 + endWidth L₀))) * L₀)
      (by have := c₀_pos; positivity) ?_
    filter_upwards [h, eventually_ge_atTop 1] with β h1 hβ
    refine ⟨_, hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, h1.trans hδ⟩
    have := mul_le_mul_of_nonneg_right (two_pow_steps_le (k₀ := k₀) hM hβ L₀) hL.le
    push_cast
    linarith

/-! ## The slack is at most `M` times a density -/

/-- The slack from above; `TrackTD.Slk_diff` is the bound from below, with the density at the other end. -/
theorem Slk_diff_le {β κ κ' : ℝ} (hβ : 0 ≤ β) (h' : 0 < κ') (h : κ' ≤ κ) :
    Slk β κ - Slk β κ' ≤ dens β κ' * (κ - κ') := by
  have hκ : 0 < κ := h'.trans_le h
  have hd : 0 ≤ κ - κ' := sub_nonneg.2 h
  have l0 := one_le_log hβ
  have l1 := one_le_log hκ.le
  have l2 := one_le_log h'.le
  have a1 : Real.log (κ / (1 + κ)) - Real.log (κ' / (1 + κ')) ≤ 1 / (κ' * (1 + κ')) * (κ - κ') := by
    refine (log_sub_le (div_pos hκ (by linarith)) (div_pos h' (by linarith))).trans ?_
    have e : (κ / (1 + κ) - κ' / (1 + κ')) / (κ' / (1 + κ')) = (κ - κ') / (κ' * (1 + κ)) := by
      field_simp; ring
    rw [e, one_div_mul_eq_div]
    gcongr
  have a2 : 1 / Real.log (3 + κ') - 1 / Real.log (3 + κ) ≤
      1 / ((3 + κ') * Real.log (3 + κ') ^ 2) * (κ - κ') := by
    have h1 := log_sub_le (show 0 < 3 + κ by linarith) (show 0 < 3 + κ' by linarith)
    have h2 : Real.log (3 + κ') ≤ Real.log (3 + κ) := Real.log_le_log (by linarith) (by linarith)
    have e : 1 / Real.log (3 + κ') - 1 / Real.log (3 + κ) =
        (Real.log (3 + κ) - Real.log (3 + κ')) / (Real.log (3 + κ') * Real.log (3 + κ)) := by
      field_simp
    have e' : 1 / ((3 + κ') * Real.log (3 + κ') ^ 2) * (κ - κ') =
        ((3 + κ - (3 + κ')) / (3 + κ')) / (Real.log (3 + κ') * Real.log (3 + κ')) := by
      field_simp; ring
    rw [e, e']
    refine div_le_div₀ (div_nonneg (by linarith) (by linarith)) h1 (by nlinarith) ?_
    exact mul_le_mul_of_nonneg_left h2 (by linarith)
  have a3 : Real.log (1 + κ) / Real.log (3 + β) - Real.log (1 + κ') / Real.log (3 + β) ≤
      1 / ((1 + κ') * Real.log (3 + β)) * (κ - κ') := by
    have h1 := log_sub_le (show 0 < 1 + κ by linarith) (show 0 < 1 + κ' by linarith)
    rw [← sub_div]
    have e : 1 / ((1 + κ') * Real.log (3 + β)) * (κ - κ') =
        ((1 + κ - (1 + κ')) / (1 + κ')) / Real.log (3 + β) := by field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right h1 (by linarith)
  have a4 : 1 / (1 + β) * (κ - κ') = κ / (1 + β) - κ' / (1 + β) := by ring
  unfold dens Slk
  rw [add_mul, add_mul, add_mul, a4]
  linarith

/-- **The margin of a step after the free ones is at most `M · dens β κ' · (κ - κ')`.** So if the true theory coarsens
faster than two loops at some fixed width, `M` must be large; `k₀` and `L₀` do not enter. -/
theorem orbit_margin_le {k₀ : ℕ} {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) {n : ℕ} (hn : k₀ ≤ n) :
    margin (width k₀ M β n) (width k₀ M β (n + 1)) ≤
      M * (dens β (width k₀ M β (n + 1)) * (width k₀ M β n - width k₀ M β (n + 1))) := by
  have h1 := width_step hM hβ hn
  have h2 := mul_le_mul_of_nonneg_left
    (Slk_diff_le hβ.le (width_spec (k₀ := k₀) hM hβ (n + 1)).1 (width_anti hM hβ n)) hM.le
  unfold Pot at h1
  unfold margin
  linarith

/-! ## The cap on the power -/

section cap

variable {H : Type*} [Group H] [TopologicalSpace H] [CompactSpace H] [IsTopologicalGroup H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  [μ.IsInvInvariant]

/-- Convolution multiplies the distances from the means. -/
theorem conv_sub_mean {g h : H → ℝ} (hg : Continuous g) (hh : Continuous h) {A B : ℝ}
    (hA : ∀ x, |g x - ∫ y, g y ∂μ| ≤ A) (hB : ∀ x, |h x - ∫ y, h y ∂μ| ≤ B) (z : H) :
    |conv μ g h z - (∫ y, g y ∂μ) * ∫ y, h y ∂μ| ≤ A * B := by
  set a := ∫ y, g y ∂μ
  set b := ∫ y, h y ∂μ
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA z)
  have hz : Continuous fun x => h (x⁻¹ * z) := by fun_prop
  have ib : ∫ x, h (x⁻¹ * z) ∂μ = b := integral_inv_mul' μ h z
  have key : ∫ x, (g x - a) * (h (x⁻¹ * z) - b) ∂μ = conv μ g h z - a * b := by
    have e : ∀ x, (g x - a) * (h (x⁻¹ * z) - b) =
        g x * h (x⁻¹ * z) - (b * g x + (a * h (x⁻¹ * z) - a * b)) := fun x => by ring
    simp only [e]
    rw [integral_sub (integrable_of_cont μ (by fun_prop)) (integrable_of_cont μ (by fun_prop)),
      integral_add (integrable_of_cont μ (by fun_prop)) (integrable_of_cont μ (by fun_prop)),
      integral_sub (integrable_of_cont μ (by fun_prop)) (integrable_const _),
      integral_const_mul, integral_const_mul, ib]
    simp only [integral_const, probReal_univ, one_smul]
    unfold conv
    ring
  rw [← key]
  calc _ ≤ ∫ x, |(g x - a) * (h (x⁻¹ * z) - b)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _x, A * B ∂μ := by
        refine integral_mono (integrable_of_cont μ (by fun_prop)) (integrable_const _) fun x => ?_
        simp only [abs_mul]
        exact mul_le_mul (hA x) (hB _) (abs_nonneg _) hA0
    _ = _ := by simp

theorem convPow_sub_mean {h : H → ℝ} (hh : Continuous h) (h0 : ∀ x, 0 < h x) {B : ℝ}
    (hB : ∀ x, |h x - ∫ y, h y ∂μ| ≤ B) (j : ℕ) (z : H) :
    |convPow μ h j z - (∫ y, h y ∂μ) ^ (j + 1)| ≤ B ^ (j + 1) := by
  induction j generalizing z with
  | zero => simpa [convPow] using hB z
  | succ j ih =>
    have hi := integral_convPow μ hh h0 j
    have := conv_sub_mean μ (convPow_cont_pos μ hh h0 j).1 hh (A := B ^ (j + 1))
      (fun x => by rw [hi]; exact ih x) hB z
    rw [hi] at this
    simpa [convPow, pow_succ] using this

/-- A positive function with small logarithmic oscillation is close to its mean. -/
theorem sub_mean_le {h : H → ℝ} (hh : Continuous h) (h0 : ∀ x, 0 < h x) {ε : ℝ}
    (hε : ∀ x y, Real.log (h x) - Real.log (h y) ≤ ε) (x : H) :
    |h x - ∫ y, h y ∂μ| ≤ (Real.exp ε - 1) * ∫ y, h y ∂μ := by
  have hle : ∀ x y, h x ≤ Real.exp ε * h y := fun x y => by
    rw [← Real.log_le_log_iff (h0 x) (mul_pos (Real.exp_pos _) (h0 y)),
      Real.log_mul (Real.exp_pos _).ne' (h0 y).ne', Real.log_exp]
    linarith [hε x y]
  set c := ∫ y, h y ∂μ with hc
  have hc0 : 0 < c := integral_pos_of_cont μ hh h0
  have hε0 : 1 ≤ Real.exp ε := Real.one_le_exp (by have := hε x x; linarith)
  have h1 : h x ≤ Real.exp ε * c := by
    have := integral_mono (μ := μ) (integrable_const (h x))
      ((integrable_of_cont μ hh).const_mul (Real.exp ε)) (hle x)
    rwa [integral_const_mul, integral_const, probReal_univ, one_smul] at this
  have h2 : c ≤ Real.exp ε * h x := by
    have := integral_mono (μ := μ) (integrable_of_cont μ hh)
      (integrable_const (Real.exp ε * h x)) (fun y => hle y x)
    rwa [integral_const, probReal_univ, one_smul] at this
  rw [abs_le]
  constructor
  · by_contra! hcon
    have h3 : h x < (2 - Real.exp ε) * c := by linarith
    have h4 : Real.exp ε * h x < Real.exp ε * ((2 - Real.exp ε) * c) :=
      mul_lt_mul_of_pos_left h3 (by linarith)
    nlinarith [mul_nonneg (sq_nonneg (Real.exp ε - 1)) hc0.le]
  · linarith

variable {f : H → ℝ}

/-- **The cap.** One tuned step from width `κ` ends within `(e^(8 π² κ) - 1)⁴` of the constant weight, for EVERY target
width `κ'`. The slack `M` enters only through `κ'`. -/
theorem tune_close (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (T : MaxTorus H) {κ κ' : ℝ} (hκ : 0 ≤ κ)
    (hκ' : 0 ≤ κ') (C : Curv T f κ) (x : H) :
    |tune μ T f κ' x - 1| ≤ (Real.exp (8 * (κ * Real.pi ^ 2)) - 1) ^ 4 := by
  obtain ⟨⟨z0, z8⟩, -⟩ := zeta_mem μ hf hf0 T hκ'
  set ζ := zeta μ T f κ'
  have hh := cont_rpow hf hf0 ζ
  have h0 : ∀ x, 0 < f x ^ ζ := fun x => Real.rpow_pos_of_pos (hf0 x) _
  have hw : 0 ≤ κ * Real.pi ^ 2 := by positivity
  have hosc : ∀ x y, Real.log (f x ^ ζ) - Real.log (f y ^ ζ) ≤ 8 * (κ * Real.pi ^ 2) := fun x y => by
    rw [Real.log_rpow (hf0 _), Real.log_rpow (hf0 _), ← mul_sub]
    calc _ ≤ ζ * (κ * Real.pi ^ 2) := mul_le_mul_of_nonneg_left (C.osc hκ hf hf0 x y) z0
      _ ≤ _ := mul_le_mul_of_nonneg_right z8 hw
  have hc0 : 0 < ∫ y, f y ^ ζ ∂μ := integral_pos_of_cont μ hh h0
  have h1 := convPow_sub_mean μ hh h0 (sub_mean_le μ hh h0 hosc) 3 x
  have e : tune μ T f κ' x - 1 = (convPow μ (fun y => f y ^ ζ) 3 x - (∫ y, f y ^ ζ ∂μ) ^ 4) /
      (∫ y, f y ^ ζ ∂μ) ^ 4 := by
    rw [sub_div, div_self (pow_pos hc0 4).ne']; rfl
  rw [e, abs_div, abs_of_pos (pow_pos hc0 4), div_le_iff₀ (pow_pos hc0 4), ← mul_pow]
  exact h1

end cap

end YangMills.TrackRT

#print axioms YangMills.TrackRT.scalingSeed_iff_wilsonLine
#print axioms YangMills.TrackRT.lastSteps_iff_orbit_passes
#print axioms YangMills.TrackRT.orbit_passes_of_tunedStep
#print axioms YangMills.TrackRT.orbit_margin_le
#print axioms YangMills.TrackRT.tune_close
