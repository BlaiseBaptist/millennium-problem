import YangMills.TrackY.Entire
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Track Y, steps 2 and 3: a volume-uniform zero-free neighbourhood implies the seed

* `ZeroFree G β₁ δ L`: neither `Z_{L×(2L)³}` nor `Z_{(2L)⁴}` has a zero within distance `δ`
  (in the complex `β`-plane) of the real interval `[0, β₁]`.
* `UniformZeroFree G β₁`: for some `δ > 0`, `ZeroFree G β₁ δ L` holds for arbitrarily large `L`.
* `defect_bound_of_zeroFree`: explicit bound. With `δ ≤ 1`, `L ≥ 5`, for `β ≤ 1/40 + k δ/128`,
  `|defect G β L| ≤ 384 L⁴ (2δ + 3β₁ + 1) exp(3 − (L − 4)/4/4^k)`.
* `seed_of_uniformZeroFree`: `UniformZeroFree G β₁` gives one `L` with the seed on all of `[0, β₁]`.
* `seedUpTo_of_uniformZeroFree` (T1 on `[0, β₁]`), `su2AllCouplings_of_uniformZeroFree` (T2).

The only unproved input is the zero-free hypothesis. The strong-coupling input is
`Dob.Seed.seed0_bound` (vendored, real `β ≤ 1/40`).
-/

set_option autoImplicit false

noncomputable section

open Metric Filter Topology
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackY

variable {d : ℕ} {G : UGroup d}

/-- No zero of the two seed partition functions within `δ` of `[0, β₁]`. -/
def ZeroFree (G : UGroup d) (β₁ δ : ℝ) (L : ℕ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → c ≤ β₁ → ∀ z ∈ ball (c : ℂ) δ,
    ZqC G z ![L, 2 * L, 2 * L, 2 * L] ≠ 0 ∧ ZqC G z ![2 * L, 2 * L, 2 * L, 2 * L] ≠ 0

/-- **The zero-free hypothesis.** The zeros of the seed partition functions stay a fixed distance
from `[0, β₁]` along a sequence of boxes `L → ∞`. -/
def UniformZeroFree (G : UGroup d) (β₁ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ L : ℕ in atTop, ZeroFree G β₁ δ L

theorem ZeroFree.mono {β₁ δ δ' : ℝ} {L : ℕ} (h : ZeroFree G β₁ δ L) (hδ : δ' ≤ δ) :
    ZeroFree G β₁ δ' L := fun c hc hc1 z hz => h c hc hc1 z (ball_subset_ball hδ hz)

theorem volK_A (L : ℕ) : volK ![L, 2 * L, 2 * L, 2 * L] = 96 * (L : ℝ) ^ 4 := by
  simp [volK, Fin.prod_univ_four]; ring

theorem volK_B (L : ℕ) : volK ![2 * L, 2 * L, 2 * L, 2 * L] = 192 * (L : ℝ) ^ 4 := by
  simp [volK, Fin.prod_univ_four]; ring

theorem defect_eq (β : ℝ) (L : ℕ) :
    defect G β L = 2 * Real.log (ZqG G β ![L, 2 * L, 2 * L, 2 * L])
      - Real.log (ZqG G β ![2 * L, 2 * L, 2 * L, 2 * L]) := rfl

/-- Strong coupling, in the form used: `|defect| ≤ 384 L⁴ e^{−(L−4)/4}` for `0 ≤ β ≤ 1/40`. -/
theorem defect_strong {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 40) {L : ℕ} (hL : 5 ≤ L) :
    |defect G β L| ≤ 384 * (L : ℝ) ^ 4 * Real.exp (-(((L : ℝ) - 4) / 4)) := by
  haveI : NeZero L := ⟨by omega⟩
  set R : ℕ := (L - 1) / 2 with hR
  have hR2 : 2 ≤ R := by omega
  have hRL : 2 * R + 1 ≤ L := by omega
  have h := Dob.Seed.seed0_bound (G := G) (L := L) (β := β) (s := 2) hβ (by norm_num)
    (by linarith) hR2 hRL
  refine h.trans ?_
  have hhalf : ((2 : ℝ)⁻¹) ^ (R - 1) ≤ Real.exp (-(((L : ℝ) - 4) / 4)) := by
    have h1 : (2 : ℝ)⁻¹ ≤ Real.exp (-(1 / 2)) := by
      rw [Real.exp_neg, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
      have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have h3 := Real.exp_one_lt_d9
      have h4 := Real.exp_pos (1 / 2)
      nlinarith
    have h5 : Real.exp (-(1 / 2)) ^ (R - 1) = Real.exp (-(((R - 1 : ℕ) : ℝ) / 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    refine (pow_le_pow_left₀ (by norm_num) h1 _).trans ?_
    rw [h5, Real.exp_le_exp]
    have h6 : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have h7 : (L : ℝ) ≤ 2 * R + 2 := by
      have : L ≤ 2 * R + 2 := by omega
      exact_mod_cast this
    rw [h6]; linarith
  have hL0 : (0 : ℝ) ≤ (L : ℝ) ^ 4 := by positivity
  have hp : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (R - 1) := by positivity
  calc 6 * (2 * (L : ℝ)) ^ 4 * (8 * ((2 : ℝ)⁻¹) ^ (R - 1)) * β
      = 768 * (L : ℝ) ^ 4 * ((2 : ℝ)⁻¹) ^ (R - 1) * β := by ring
    _ ≤ 768 * (L : ℝ) ^ 4 * ((2 : ℝ)⁻¹) ^ (R - 1) * (1 / 40) :=
        mul_le_mul_of_nonneg_left hβ1 (by positivity)
    _ ≤ 384 * (L : ℝ) ^ 4 * ((2 : ℝ)⁻¹) ^ (R - 1) := by nlinarith [mul_nonneg hL0 hp]
    _ ≤ 384 * (L : ℝ) ^ 4 * Real.exp (-(((L : ℝ) - 4) / 4)) :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)

/-- **Explicit propagation bound.** -/
theorem defect_bound_of_zeroFree {β₁ δ : ℝ} {L : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hL : 5 ≤ L)
    (hzf : ZeroFree G β₁ δ L) (k : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ β₁)
    (hk : β ≤ 1 / 40 + k * (δ / 128)) :
    |defect G β L| ≤ 384 * (L : ℝ) ^ 4 * (2 * δ + 3 * β₁ + 1)
      * Real.exp (3 - ((L : ℝ) - 4) / 4 / 4 ^ k) := by
  have hLr : (5 : ℝ) ≤ L := by exact_mod_cast hL
  have hL4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
  have hβ₁ : 0 ≤ β₁ := hβ.trans hβ1
  set M : ℝ := 384 * (L : ℝ) ^ 4 * (2 * δ + 3 * β₁ + 1) with hM
  have hch := chain (d := fun t => defect G t L) (β₁ := β₁) (R := δ / 4) (R' := δ / 2) (M := M)
    (s := ((L : ℝ) - 4) / 4) (a₀ := 1 / 40) (by positivity) (by linarith) (by linarith)
    (by linarith) ?_ ?_ k β hβ hβ1 (by convert hk using 2; ring)
  · exact hch
  · intro c hc hc1
    obtain ⟨f, hfd, hfb, hfr⟩ := exists_defect (pf_ZqC (G := G) ![L, 2 * L, 2 * L, 2 * L])
      (pf_ZqC (G := G) ![2 * L, 2 * L, 2 * L, 2 * L]) (by rw [volK_A]; positivity)
      (by rw [volK_B]; positivity) hc hδ (fun z hz => (hzf c hc hc1 z hz).1)
      (fun z hz => (hzf c hc hc1 z hz).2)
    refine ⟨f, hfd, fun z hz => (hfb z hz).trans ?_, fun t ht htb => ?_⟩
    · rw [volK_A, volK_B, hM]
      have : (2 * (96 * (L : ℝ) ^ 4) + 192 * (L : ℝ) ^ 4) * (2 * δ + 3 * c)
          = 384 * (L : ℝ) ^ 4 * (2 * δ + 3 * c) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rw [hfr t ht htb, ZqC_ofReal, ZqC_ofReal]
      simp only [Complex.ofReal_re]
      rw [← defect_eq]
  · intro t ht ht1
    refine (defect_strong ht ht1 hL).trans ?_
    rw [hM]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have : (0 : ℝ) ≤ 2 * δ + 3 * β₁ := by positivity
    nlinarith

/-- The explicit bound tends to `0` as `L → ∞` at fixed `k`: the factor `L⁴` loses. -/
theorem eventually_small (C : ℝ) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, 384 * (L : ℝ) ^ 4 * C * Real.exp (3 - ((L : ℝ) - 4) / 4 / 4 ^ k) < η := by
  set κ : ℝ := 1 / 4 / 4 ^ k with hκ
  have hκ0 : 0 < κ := by positivity
  have h1 : Tendsto (fun L : ℕ => κ * (L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hκ0
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp h1
  have h3 := h2.const_mul (384 * C * Real.exp (3 + 4 * κ) / κ ^ 4)
  rw [mul_zero] at h3
  have h4 := (tendsto_order.1 h3).2 η hη
  filter_upwards [h4] with L hL
  have e : 384 * (L : ℝ) ^ 4 * C * Real.exp (3 - ((L : ℝ) - 4) / 4 / 4 ^ k)
      = 384 * C * Real.exp (3 + 4 * κ) / κ ^ 4
        * ((fun x : ℝ => x ^ 4 * Real.exp (-x)) ∘ fun L : ℕ => κ * (L : ℝ)) L := by
    have e1 : 3 - ((L : ℝ) - 4) / 4 / 4 ^ k = (3 + 4 * κ) + -(κ * L) := by
      rw [hκ]; field_simp; ring
    rw [e1, Real.exp_add]
    simp only [Function.comp]
    field_simp
  rw [e]; exact hL

/-- **Step 2.** A volume-uniform zero-free neighbourhood of `[0, β₁]` gives the seed on all of
`[0, β₁]` at a single scale `L`. -/
theorem seed_of_uniformZeroFree {β₁ : ℝ} (h : UniformZeroFree G β₁) :
    ∃ L : ℕ, ∀ β, 0 ≤ β → β ≤ β₁ → SeedAt G β L := by
  obtain ⟨δ₀, hδ₀, hfreq⟩ := h
  set δ : ℝ := min δ₀ 1 with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set k : ℕ := ⌈β₁ / (δ / 128)⌉₊ with hk
  have hk1 : β₁ ≤ k * (δ / 128) := by
    have := Nat.le_ceil (β₁ / (δ / 128))
    rwa [div_le_iff₀ (by positivity)] at this
  have hev := (eventually_small (2 * δ + 3 * β₁ + 1) k (η := 0.058) (by norm_num)).and
    (eventually_ge_atTop 256)
  obtain ⟨L, hzf, hsmall, hL⟩ := (hfreq.and_eventually hev).exists
  refine ⟨L, fun β hβ hβ1 => ⟨hL, ?_⟩⟩
  have hb := defect_bound_of_zeroFree hδ0 hδ1 (by omega) (hzf.mono (min_le_left _ _)) k β hβ hβ1
    (by linarith)
  exact (le_abs_self _).trans (hb.trans hsmall.le)

/-- **T1 on `[0, β₁]` from the zero-free hypothesis.** -/
theorem seedUpTo_of_uniformZeroFree {β₁ : ℝ} (h : UniformZeroFree G β₁) : SeedUpTo G β₁ := by
  obtain ⟨L, hL⟩ := seed_of_uniformZeroFree h
  exact fun β hβ hβ1 => ⟨L, hL β hβ hβ1⟩

/-- **T2 from the zero-free hypothesis at every `β₁`.** -/
theorem su2AllCouplings_of_uniformZeroFree (h : ∀ β₁ : ℝ, UniformZeroFree UGroup.su2 β₁) :
    SU2AllCouplings := fun β hβ => seedUpTo_of_uniformZeroFree (h β) β hβ le_rfl

/-- Contrapositive: wherever the seed fails at every scale, zeros pinch the real axis. -/
theorem not_uniformZeroFree_of_no_seed {β β₁ : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ β₁)
    (hno : ∀ L, ¬ SeedAt G β L) : ¬ UniformZeroFree G β₁ := fun h => by
  obtain ⟨L, hL⟩ := seed_of_uniformZeroFree h
  exact hno L (hL β hβ hβ1)

end YangMills.TrackY

#print axioms YangMills.TrackY.defect_bound_of_zeroFree
#print axioms YangMills.TrackY.seed_of_uniformZeroFree
#print axioms YangMills.TrackY.seedUpTo_of_uniformZeroFree
#print axioms YangMills.TrackY.su2AllCouplings_of_uniformZeroFree
#print axioms YangMills.TrackY.not_uniformZeroFree_of_no_seed
