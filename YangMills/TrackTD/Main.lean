import YangMills.TrackTD.Budget
import YangMills.TrackTD.Tune
import YangMills.TrackTS.Cells
import YangMills.TrackBF.Seed

/-!
# Track TD, part 3: T3 from one open inequality

`orbit G T k₀ M β`: start from the Wilson weight; at step `n` apply the tuned step with target width `width k₀ M β (n+1)`. The
first `k₀` steps are free: the target width does not fall. After them each step lowers `Pot M β` by `log 2`.
`k₀` and `M` are arbitrary; they change the final box only by a constant factor.

`StepAt G T δ g κ' L`: one weight `g`, one target width, one pair of boxes.
`TunedStep`: `StepAt` along the orbit, for large `β`, for boxes that the remaining steps can reach. **OPEN for SU(2).**

* `su2ScalingSeed_of_tunedStep`: `TunedStep` for SU(2) gives T3, with no other hypothesis.
* `scaling_of_tunedStep`: the same for every group with a covering torus. So `TunedStep` is false for U(1) if U(1) has
  no seed at arbitrarily large `β` (its Coulomb phase): `u1_not_tunedStep`.
* `step_fails_of_noSeed`: for ANY sequence of weights that starts at Wilson and ends at strong coupling, the
  one-step inequality fails somewhere if the theory has no seed. For ℤ₂ this is unconditional at `β ≥ 1`: `z2_step_fails`.
* `orbit_zeta_ge`: on the SU(2) orbit the power is `4 - O(1/κ)`; `orbit_margin`: the margin of each step.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMills.TrackF
  YangMills.TrackME

namespace YangMills.TrackTD

variable {d : ℕ}

/-! ## The scheme -/

/-- The value of the potential after `n` steps. -/
def level (k₀ : ℕ) (M β : ℝ) (n : ℕ) : ℝ := Pot M β β - ((n - k₀ : ℕ) : ℝ) * Real.log 2

open Classical in
/-- The target width after `n` steps. -/
def width (k₀ : ℕ) (M β : ℝ) (n : ℕ) : ℝ :=
  if h : ∃ κ, 0 < κ ∧ κ ≤ β ∧ Pot M β κ = level k₀ M β n then h.choose else β

/-- The tuned decimation of the Wilson weight. -/
def orbit (G : UGroup d) (T : MaxTorus G.carrier) (k₀ : ℕ) (M β : ℝ) : ℕ → G.carrier → ℝ
  | 0 => wilsonW G β
  | n + 1 => tune (haarG G) T (orbit G T k₀ M β n) (width k₀ M β (n + 1))

/-- Plaquette count entering the defect of the box `L₀`. -/
def plaq (L₀ : ℕ) : ℝ :=
  2 * nP ![L₀, 2 * L₀, 2 * L₀, 2 * L₀] + nP ![2 * L₀, 2 * L₀, 2 * L₀, 2 * L₀]

/-- A width at which the box `L₀` passes trivially. -/
def endWidth (L₀ : ℕ) : ℝ := 0.0385 / (Real.pi ^ 2 * (plaq L₀ + 1))

/-- The number of steps. -/
def steps (k₀ : ℕ) (M : ℝ) (L₀ : ℕ) (β : ℝ) : ℕ :=
  k₀ + ⌈(Pot M β β - Pot M β (endWidth L₀)) / Real.log 2⌉₊

/-- **One step for one weight `g`, one target width `κ'` and one pair of boxes.** -/
def StepAt (G : UGroup d) (T : MaxTorus G.carrier) (δ : ℝ) (g : G.carrier → ℝ) (κ' : ℝ) (L : ℕ) :
    Prop := defectW G g (2 * L) ≤ max (defectW G (tune (haarG G) T g κ') L) δ

/-- **OPEN for SU(2).** The one-step inequality for the tuned decimation. -/
def TunedStep (G : UGroup d) (T : MaxTorus G.carrier) (k₀ : ℕ) (M δ : ℝ) (L₀ : ℕ) : Prop :=
  ∀ᶠ β in atTop, ∀ n m : ℕ, n + m + 1 ≤ steps k₀ M L₀ β →
    StepAt G T δ (orbit G T k₀ M β n) (width k₀ M β (n + 1)) (2 ^ m * L₀)

/-! ## The flow -/

section flow

variable {k₀ : ℕ} {M β : ℝ}

theorem width_spec (hM : 0 < M) (hβ : 0 < β) (n : ℕ) :
    0 < width k₀ M β n ∧ width k₀ M β n ≤ β ∧ Pot M β (width k₀ M β n) = level k₀ M β n := by
  have h : ∃ κ, 0 < κ ∧ κ ≤ β ∧ Pot M β κ = level k₀ M β n := by
    refine exists_width hM hβ ?_
    have : 0 ≤ ((n - k₀ : ℕ) : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    unfold level; linarith
  unfold width
  rw [dif_pos h]
  exact h.choose_spec

/-- The first `k₀` target widths are `β`. -/
theorem width_free (hM : 0 < M) (hβ : 0 < β) {n : ℕ} (hn : n ≤ k₀) : width k₀ M β n = β := by
  have h := width_spec (k₀ := k₀) hM hβ n
  refine Pot_inj hM.le hβ.le h.1 hβ ?_
  rw [h.2.2, level, Nat.sub_eq_zero_of_le hn]; simp

/-- After them each step lowers the potential by `log 2`. -/
theorem width_step (hM : 0 < M) (hβ : 0 < β) {n : ℕ} (hn : k₀ ≤ n) :
    Pot M β (width k₀ M β (n + 1)) = Pot M β (width k₀ M β n) - Real.log 2 := by
  rw [(width_spec hM hβ _).2.2, (width_spec hM hβ _).2.2, level, level, Nat.sub_add_comm hn]
  push_cast; ring

theorem width_anti (hM : 0 < M) (hβ : 0 < β) (n : ℕ) :
    width k₀ M β (n + 1) ≤ width k₀ M β n := by
  refine le_of_Pot_le hM.le hβ.le (width_spec hM hβ n).1 ?_
  rw [(width_spec hM hβ _).2.2, (width_spec hM hβ _).2.2, level, level]
  have : ((n - k₀ : ℕ) : ℝ) ≤ ((n + 1 - k₀ : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have := mul_le_mul_of_nonneg_right this (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
  linarith

variable {G : UGroup d} {T : MaxTorus G.carrier}

theorem orbit_cont_pos (n : ℕ) :
    Continuous (orbit G T k₀ M β n) ∧ ∀ x, 0 < orbit G T k₀ M β n x := by
  induction n with
  | zero => exact ⟨continuous_wilsonW G β, wilsonW_pos G β⟩
  | succ n ih => exact tune_cont_pos _ ih.1 ih.2 T _

/-- **The flow**: after `n` steps the weight has width at most `width n`. -/
theorem orbit_curv (hM : 0 < M) (hβ : 0 < β) (hT : Curv T (wilsonW G β) β) (n : ℕ) :
    Curv T (orbit G T k₀ M β n) (width k₀ M β n) := by
  cases n with
  | zero => rw [width_free hM hβ (Nat.zero_le _)]; exact hT
  | succ n =>
    have h := orbit_cont_pos (G := G) (T := T) (k₀ := k₀) (M := M) (β := β) n
    exact tune_curv _ h.1 h.2 T (width_spec hM hβ _).1.le

theorem plaq_nonneg (L₀ : ℕ) : 0 ≤ plaq L₀ := by
  have := nP_nonneg ![L₀, 2 * L₀, 2 * L₀, 2 * L₀]
  have := nP_nonneg ![2 * L₀, 2 * L₀, 2 * L₀, 2 * L₀]
  unfold plaq; positivity

theorem endWidth_pos (L₀ : ℕ) : 0 < endWidth L₀ := by
  have := plaq_nonneg L₀
  unfold endWidth; positivity

theorem endWidth_lt_one (L₀ : ℕ) : endWidth L₀ < 1 := by
  have h := plaq_nonneg L₀
  have hp := Real.pi_gt_three
  unfold endWidth
  rw [div_lt_one (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg Real.pi) h]

theorem width_steps (hM : 0 < M) (hβ : 0 < β) (L₀ : ℕ) :
    width k₀ M β (steps k₀ M L₀ β) ≤ endWidth L₀ := by
  refine le_of_Pot_le hM.le hβ.le (endWidth_pos L₀) ?_
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [(width_spec hM hβ _).2.2, level, steps, Nat.add_sub_cancel_left]
  have := Nat.le_ceil ((Pot M β β - Pot M β (endWidth L₀)) / Real.log 2)
  rw [div_le_iff₀ hl] at this
  linarith

/-- **The last weight passes on the box `L₀`.** -/
theorem orbit_end (hM : 0 < M) (hβ : 1 ≤ β) (hT : Curv T (wilsonW G β) β) (L₀ : ℕ) :
    defectW G (orbit G T k₀ M β (steps k₀ M L₀ β)) L₀ ≤ 0.0385 := by
  have h0 : 0 < β := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hV := plaq_nonneg L₀
  have he := endWidth_pos L₀
  obtain ⟨n, hn⟩ : ∃ n, steps k₀ M L₀ β = n + 1 := by
    refine ⟨steps k₀ M L₀ β - 1, ?_⟩
    have : 0 < ⌈(Pot M β β - Pot M β (endWidth L₀)) / Real.log 2⌉₊ := Nat.ceil_pos.2
      (div_pos (sub_pos.2 (Pot_lt hM.le h0.le he ((endWidth_lt_one L₀).trans_le hβ))) hl)
    unfold steps; omega
  have hC := (orbit_curv (k₀ := k₀) hM h0 hT (steps k₀ M L₀ β)).mono (width_steps hM h0 L₀)
  rw [hn] at hC ⊢
  have h1 := orbit_cont_pos (G := G) (T := T) (k₀ := k₀) (M := M) (β := β) n
  have h2 := orbit_cont_pos (G := G) (T := T) (k₀ := k₀) (M := M) (β := β) (n + 1)
  have hlog := abs_log_le_of_osc (haarG G) h2.1 h2.2 (integral_rstep (haarG G) h1.1 h1.2 _)
    (hC.osc he.le h2.1 h2.2)
  refine (TrackSF.defectW_le h2.1 h2.2 (by positivity) hlog L₀).trans ?_
  change plaq L₀ * _ ≤ _
  have e : plaq L₀ * (endWidth L₀ * Real.pi ^ 2) = 0.0385 * (plaq L₀ / (plaq L₀ + 1)) := by
    unfold endWidth; field_simp
  rw [e]
  exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by linarith)).2 (by linarith))

/-- **The size of the box**: `2 ^ steps` is at most a constant times the two-loop length. -/
theorem two_pow_steps_le (hM : 0 < M) (hβ : 1 ≤ β) (L₀ : ℕ) :
    (2 : ℝ) ^ steps k₀ M L₀ β ≤ 2 ^ (k₀ + 1) * (2 * c₀) ^ (51 / 121 : ℝ) *
      Real.exp (3 * M - Psi (endWidth L₀) - M * Real.log (endWidth L₀ / (1 + endWidth L₀))) *
      twoLoopLength β := by
  have h0 : 0 < β := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := endWidth_pos L₀
  set s := endWidth L₀
  have hP : 0 ≤ (Pot M β β - Pot M β s) / Real.log 2 := div_nonneg
    (sub_nonneg.2 (Pot_lt hM.le h0.le he ((endWidth_lt_one L₀).trans_le hβ)).le) hl.le
  have h1 := (Nat.ceil_lt_add_one hP).le
  have h2 : (2 : ℝ) ^ ⌈(Pot M β β - Pot M β s) / Real.log 2⌉₊ ≤
      2 * Real.exp (Pot M β β - Pot M β s) := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1).trans (le_of_eq ?_)
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_def_of_pos (by norm_num),
      mul_div_cancel₀ _ hl.ne', mul_comm]
  have h3 : Pot M β β - Pot M β s ≤ Psi β + (3 * M - Psi s - M * Real.log (s / (1 + s))) := by
    have a1 := (Slk_le_two h0 le_rfl).trans (add_le_add_left (log_ratio_nonpos h0) 2)
    have a2 := le_Slk h0.le he
    have a3 := mul_le_mul_of_nonneg_left (sub_le_sub a1 a2) hM.le
    unfold Pot; linarith
  have h4 := exp_Psi_le h0
  have h5 := Real.exp_le_exp.2 h3
  rw [Real.exp_add] at h5
  set E := Real.exp (3 * M - Psi s - M * Real.log (s / (1 + s)))
  have hE : 0 < E := Real.exp_pos _
  calc (2 : ℝ) ^ steps k₀ M L₀ β = 2 ^ k₀ * 2 ^ ⌈(Pot M β β - Pot M β s) / Real.log 2⌉₊ := by
        unfold steps; rw [pow_add]
    _ ≤ 2 ^ k₀ * (2 * ((2 * c₀) ^ (51 / 121 : ℝ) * twoLoopLength β * E)) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left (h5.trans (by gcongr)) (by norm_num))
    _ = _ := by rw [pow_succ]; ring

end flow

/-! ## The theorem -/

/-- Telescoping for one coupling and any weights. -/
theorem defect_of_steps {G : UGroup d} {f : ℕ → G.carrier → ℝ} {β ε δ : ℝ} {N L₀ : ℕ}
    (h0 : f 0 = wilsonW G β) (hN : defectW G (f N) L₀ ≤ ε)
    (h : ∀ n m, n + m + 1 ≤ N → defectW G (f n) (2 * (2 ^ m * L₀)) ≤
      max (defectW G (f (n + 1)) (2 ^ m * L₀)) δ) : defect G β (2 ^ N * L₀) ≤ max ε δ := by
  have := telescope (W := fun n L => defectW G (f n) L) (N := N) (L₀ := L₀) (δ := δ)
    (fun n m hnm => by rw [show 2 ^ (m + 1) * L₀ = 2 * (2 ^ m * L₀) by ring]; exact h n m hnm)
    N 0 (by omega)
  rw [← defectW_wilson, ← h0]
  exact this.trans (max_le_max_right _ hN)

/-- **`TunedStep` gives a seed at a bounded multiple of the two-loop length**, for every group with a covering torus. -/
theorem scaling_of_tunedStep {G : UGroup d} {T : MaxTorus G.carrier}
    (hT : ∀ β, 0 ≤ β → Curv T (wilsonW G β) β) {k₀ L₀ : ℕ} {M δ : ℝ} (hM : 0 < M) (hL₀ : 8 ≤ L₀)
    (hδ : δ ≤ 0.0385) (h : TunedStep G T k₀ M δ L₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ β in atTop, ∃ L : ℕ, SeedAt G β L ∧ (L : ℝ) ≤ K * twoLoopLength β := by
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hc := c₀_pos
  refine ⟨32 * L₀ * (2 ^ (k₀ + 1) * (2 * c₀) ^ (51 / 121 : ℝ) *
      Real.exp (3 * M - Psi (endWidth L₀) - M * Real.log (endWidth L₀ / (1 + endWidth L₀)))),
    by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with β h1 hβ
  have h0 : 0 ≤ β := by linarith
  have hd := defect_of_steps (f := orbit G T k₀ M β) rfl (orbit_end hM hβ (hT β h0) L₀) h1
  refine ⟨32 * (2 ^ steps k₀ M L₀ β * L₀), seedAt_of_8 h0
    (hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))) (hd.trans (max_le le_rfl hδ)), ?_⟩
  have := mul_le_mul_of_nonneg_left (two_pow_steps_le (k₀ := k₀) hM hβ L₀)
    (show (0 : ℝ) ≤ 32 * L₀ by positivity)
  push_cast
  calc _ = 32 * L₀ * (2 : ℝ) ^ steps k₀ M L₀ β := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- **T3 from the tuned one-step inequality alone.** `TunedStep` is open; nothing else is assumed. The number `k₀` of
free steps, the slack `M` and the starting box `L₀ ≥ 8` are arbitrary. -/
theorem su2ScalingSeed_of_tunedStep {k₀ L₀ : ℕ} {M δ : ℝ} (hM : 0 < M) (hL₀ : 8 ≤ L₀)
    (hδ : δ ≤ 0.0385) (h : TunedStep UGroup.su2 torusSU2 k₀ M δ L₀) : SU2ScalingSeed := by
  obtain ⟨K, hK, H⟩ := scaling_of_tunedStep (fun β hβ => curv_wilson_su2 hβ) hM hL₀ hδ h
  obtain ⟨b, hb⟩ := eventually_atTop.1 H
  exact ⟨K, max b 1, hK, by positivity, fun β hβ => hb β ((le_max_left _ _).trans hβ)⟩

/-! ## The size of the tuning and the margin -/

theorem orbit_class {k₀ : ℕ} {M β : ℝ} (n : ℕ) : IsClass (orbit UGroup.su2 torusSU2 k₀ M β n) := by
  induction n with
  | zero => exact isClass_wilson β
  | succ n ih => exact isClass_rstep ih _

/-- **The margin of step `n ≥ k₀`**: at least `log 2 · q/(1+q)`, `q = M · dens β κ_n / c₀`.
It concerns the target widths; below `κ ≈ 0.40` the cap on the power binds and the weight is narrower than its target. -/
theorem orbit_margin {k₀ : ℕ} {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) {n : ℕ} (hn : k₀ ≤ n) :
    Real.log 2 * (M * dens β (width k₀ M β n) / (c₀ + M * dens β (width k₀ M β n))) ≤
      margin (width k₀ M β n) (width k₀ M β (n + 1)) :=
  margin_ge hM.le hβ.le (width_spec hM hβ _).1 (width_anti hM hβ n) (width_step hM hβ hn)

/-- **On the SU(2) orbit the power stays within `O(1/κ)` of the Migdal-Kadanoff value `4`.** For `κ_n ≥ 50` it is at
least `4 - 0.1/κ_n`. (For U(1) a power `4 - 1.03/κ` would be needed; paper.) -/
theorem orbit_zeta_ge {k₀ : ℕ} {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (n : ℕ)
    (hκ : 50 ≤ width k₀ M β n) : 4 - 0.1 / width k₀ M β n ≤
      zeta hS torusSU2 (orbit UGroup.su2 torusSU2 k₀ M β n) (width k₀ M β (n + 1)) := by
  have hc := orbit_cont_pos (G := UGroup.su2) (T := torusSU2) (k₀ := k₀) (M := M) (β := β) n
  have hC := orbit_curv (k₀ := k₀) hM hβ (curv_wilson_su2 hβ.le) n
  have ha := width_anti (k₀ := k₀) hM hβ n
  have hp := (width_spec (k₀ := k₀) hM hβ (n + 1)).1
  have hPsi : Psi (width k₀ M β n) - Psi (width k₀ M β (n + 1)) ≤ Real.log 2 := by
    rcases lt_or_ge n k₀ with hn | hn
    · rw [width_free hM hβ hn.le, width_free hM hβ hn, sub_self]
      exact Real.log_nonneg (by norm_num)
    · have h1 := orbit_margin hM hβ hn
      have h2 := dens_pos hβ.le (width_spec (k₀ := k₀) hM hβ n).1
      have h3 := c₀_pos
      have h4 : 0 ≤ Real.log 2 * (M * dens β (width k₀ M β n) /
          (c₀ + M * dens β (width k₀ M β n))) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
        positivity
      unfold margin at h1; linarith
  set κ := width k₀ M β n
  set κ' := width k₀ M β (n + 1)
  have hl := Real.log_two_lt_d9
  have h1 : κ - κ' ≤ 0.32 := by linarith [le_Psi_diff' hp.le ha]
  have h2 : κ - κ' ≤ 0.2595 := by
    have h3 := le_Psi_diff hp.le ha
    have h4 : 51 / 121 / (1 + κ') ≤ (0.0085 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; norm_num; linarith
    have h5 := mul_le_mul_of_nonneg_right
      (show (2.681 : ℝ) ≤ c₀ - 51 / 121 / (1 + κ') by linarith [c₀_gt]) (sub_nonneg.2 ha)
    linarith
  refine le_trans ?_ (zeta_ge hc.1 hc.2 (orbit_class n) hC (by linarith) ha (by linarith))
  have hk : 0 < κ := by linarith
  have h6 : 7 / (3 * κ ^ 2) ≤ 0.047 / κ := by
    rw [div_le_div_iff₀ (by positivity) hk]; nlinarith
  have h7 : (4 * (κ - κ') - 1) / κ ≤ 0.038 / κ := by gcongr; linarith
  have h8 : 0.1 / κ = 0.038 / κ + 0.047 / κ + 0.015 / κ := by ring
  have h9 : 0 < 0.015 / κ := by positivity
  linarith

/-! ## Controls -/

/-- **U(1).** If U(1) has no seed at arbitrarily large `β` (its Coulomb phase; hypothesis here), then `TunedStep` is false. -/
theorem u1_not_tunedStep (hC : ∃ᶠ β in atTop, ∀ L, ¬ SeedAt u1 β L) {k₀ L₀ : ℕ} {M δ : ℝ}
    (hM : 0 < M) (hL₀ : 8 ≤ L₀) (hδ : δ ≤ 0.0385) : ¬ TunedStep u1 torusU1 k₀ M δ L₀ := fun h => by
  obtain ⟨K, -, H⟩ := scaling_of_tunedStep (fun β hβ => curv_wilson_u1 hβ) hM hL₀ hδ h
  obtain ⟨β, h1, L, h2, -⟩ := (hC.and_eventually H).exists
  exact h1 L h2

/-- **No seed, no scheme.** Any weights from Wilson to strong coupling break the one-step inequality somewhere. -/
theorem step_fails_of_noSeed {G : UGroup d} {β δ : ℝ} (hβ : 0 ≤ β) (hno : ∀ L, ¬ SeedAt G β L)
    {f : ℕ → G.carrier → ℝ} {N L₀ : ℕ} (hL₀ : 8 ≤ L₀) (hδ : δ ≤ 0.0385) (h0 : f 0 = wilsonW G β)
    (hN : defectW G (f N) L₀ ≤ 0.0385) : ∃ n m, n + m + 1 ≤ N ∧
      max (defectW G (f (n + 1)) (2 ^ m * L₀)) δ < defectW G (f n) (2 * (2 ^ m * L₀)) := by
  by_contra! h
  exact hno _ (seedAt_of_8 hβ (hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    ((defect_of_steps h0 hN h).trans (max_le le_rfl hδ)))

/-- **ℤ₂**, at every `β ≥ 1`, for every such sequence of weights. -/
theorem z2_step_fails {β δ : ℝ} (hβ : 1 ≤ β) {f : ℕ → TrackE.z2.carrier → ℝ} {N L₀ : ℕ}
    (hL₀ : 8 ≤ L₀) (hδ : δ ≤ 0.0385) (h0 : f 0 = wilsonW TrackE.z2 β)
    (hN : defectW TrackE.z2 (f N) L₀ ≤ 0.0385) : ∃ n m, n + m + 1 ≤ N ∧
      max (defectW TrackE.z2 (f (n + 1)) (2 ^ m * L₀)) δ < defectW TrackE.z2 (f n) (2 * (2 ^ m * L₀)) :=
  step_fails_of_noSeed (by linarith) (TrackBF.z2_no_seed hβ) hL₀ hδ h0 hN

end YangMills.TrackTD

#print axioms YangMills.TrackTD.su2ScalingSeed_of_tunedStep
#print axioms YangMills.TrackTD.orbit_zeta_ge
#print axioms YangMills.TrackTD.orbit_margin
#print axioms YangMills.TrackTD.u1_not_tunedStep
#print axioms YangMills.TrackTD.z2_step_fails
