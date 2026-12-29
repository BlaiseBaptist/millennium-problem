import MassGap.ReferenceSU2

/-! # A passing box of growing physical size, and which comparison brings it to a fixed size

Nothing here proves a mass gap. Decimation gives a passing box whose physical side grows with the
spacing index `M`, like a small power of `D = denominator M`. At one fixed `M` that side is finite, so
a comparison of spacing `M` with finer spacings turns it into the seed along the couplings. No
two-loop calibration is used: only the leading slope of the couplings, which is published.

* `LossyBoxes τ`: passing boxes of side at most `D^(1+τ)`. `lossyBoxes_of_decimation` gives them.
* `CarriesUpTo σ e`: the comparison `Carries R M e` at every physical side `R ≤ D^σ`. **Open.**
* `PowerCarries`, `LogCarries`: the same with the errors `C₀ R^k D^(-α)` and
  `C₀ (1 + log R)^k (log D)^(-κ)`. **Open.** They suffice if `k σ < α`, and if `k < κ`.
* `Transfers σ`: the weakest form. **Open.** `seedAlong_iff_transfers`: given lossy boxes it is
  *equivalent* to the seed. It follows from Track ME's `TwoSpacing` with calibration
  (`transfers_of_twoSpacing`).
* `power_error_diverges`, `running_error_diverges`: at the decimation box, the error `R^k D^(-α)` tends
  to infinity for `α` below the threshold, and `R^k β^(-κ)` does for every `k > 0` and `κ`. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open Filter MeasureTheory Topology
open Sanity (SU2)

/-- A constant is absorbed by any gain in the exponent. -/
theorem eventually_mul_rpow_le (c : ℝ) {a b : ℝ} (h : a < b) :
    ∀ᶠ x : ℝ in atTop, c * x ^ a ≤ x ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 h)).eventually_ge_atTop c,
    eventually_gt_atTop 0] with x h1 h2
  calc c * x ^ a ≤ x ^ (b - a) * x ^ a := by gcongr
    _ = x ^ b := by rw [← Real.rpow_add h2]; ring_nf

/-- A passing box makes `cubeDefect` at most `0.008` at 1200 times its side. -/
theorem cubeDefect_small (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β) {L n : ℕ+} (h256 : 256 ≤ (L : ℕ))
    (pass : BoxTest g haar β L) (hn : 1200 * (L : ℕ) ≤ n) : cubeDefect g haar β n ≤ 0.008 := by
  have hL : (0 : ℝ) < (L : ℕ) := by exact_mod_cast L.pos
  have hn' : (1200 : ℝ) * (L : ℕ) ≤ (n : ℕ) := by exact_mod_cast hn
  have h12 : (12 : ℝ) ≤ ((n : ℕ) : ℝ) / (100 * (L : ℕ)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have e : Real.exp (-(((n : ℕ) : ℝ) / (100 * (L : ℕ)))) ≤ 1 / 2 ^ 12 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (2 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 12
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 h12
  have h := cubeDefect_decay g haar hβ h256 pass (n := n) (by omega)
  norm_num at e ⊢
  linarith

namespace WilsonFamily

section General
variable {g : GaugeGroup} (C : WilsonFamily g)

/-- `denominator M` as a real number: the inverse spacing. -/
def spacingInv (M : ℕ) : ℝ := ((C.denominator M : ℕ) : ℝ)

/-- At every fine spacing `M` and every large period some box of side at most `D^(1+τ)`, so of
physical side at most `D^τ`, passes the box test. -/
def LossyBoxes (τ : ℝ) : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ᶠ p : ℕ in atTop, ∃ L : ℕ+, 256 ≤ (L : ℕ) ∧
    BoxTest g C.haar (C.beta M p) L ∧ ((L : ℕ) : ℝ) ≤ C.spacingInv M ^ (1 + τ)

/-- **Open.** At infinitely many spacings `M`, the comparison holds with error `e` at every physical
side `R ≤ D^σ`. It does not say that any box passes. -/
def CarriesUpTo (σ e : ℝ) : Prop :=
  ∃ᶠ M : ℕ in atTop, ∀ R : ℕ+, ((R : ℕ) : ℝ) ≤ C.spacingInv M ^ σ → C.Carries R M e

/-- **Open.** The comparison with an error `C₀ R^k D^(-α)`: a power of the physical side times a power
of the spacing. -/
def PowerCarries (σ k α C₀ : ℝ) : Prop :=
  ∃ᶠ M : ℕ in atTop, ∀ R : ℕ+, ((R : ℕ) : ℝ) ≤ C.spacingInv M ^ σ →
    C.Carries R M (C₀ * ((R : ℕ) : ℝ) ^ k * C.spacingInv M ^ (-α))

/-- **Open.** The comparison with an error `C₀ (1 + log R)^k (log D)^(-κ)`. The coupling is
proportional to `log D`, so this is a power of the running coupling. -/
def LogCarries (σ k κ C₀ : ℝ) : Prop :=
  ∃ᶠ M : ℕ in atTop, ∀ R : ℕ+, ((R : ℕ) : ℝ) ≤ C.spacingInv M ^ σ →
    C.Carries R M (C₀ * (1 + Real.log ((R : ℕ) : ℝ)) ^ k * Real.log (C.spacingInv M) ^ (-κ))

/-- **Open; the weakest form.** If a box of physical side `R ≤ D^σ` passes with room at spacing `M`,
then boxes of bounded physical size pass at infinitely many finer spacings. The bound `K` may depend
on `M`. Given lossy boxes this is equivalent to the seed (`seedAlong_iff_transfers`), so it is
exactly what is missing, not an easier statement. -/
def Transfers (σ : ℝ) : Prop :=
  ∃ᶠ M : ℕ in atTop, ∃ K : ℝ, ∀ R : ℕ+, ((R : ℕ) : ℝ) ≤ C.spacingInv M ^ σ → ∀ᶠ p : ℕ in atTop,
    C.cubeValue R M p ≤ 0.008 → ∃ᶠ N : ℕ in atTop, ∃ L : ℕ+,
      256 ≤ (L : ℕ) ∧ BoxTest g C.haar (C.beta N p) L ∧ ((L : ℕ) : ℝ) ≤ K * (C.denominator N : ℕ)

theorem spacingInv_pos (M : ℕ) : 0 < C.spacingInv M := by
  unfold spacingInv; exact_mod_cast (C.denominator M).pos

theorem tendsto_den : Tendsto C.spacingInv atTop atTop :=
  tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop

variable {C}

/-- **The reduction.** Lossy boxes and a transfer at one spacing give the seed. The side of the lossy
box may depend on the period, since at fixed `M` it takes finitely many values. -/
theorem seedAlong_of_lossy (reg : WilsonRegularity C) {τ σ : ℝ} (hσ : 0 < σ) (hτ : τ < σ)
    (lossy : C.LossyBoxes τ) (transfer : C.Transfers σ) : C.SeedAlongCouplings := by
  haveI := C.probability
  haveI := C.invariantHaar
  have room : ∀ᶠ M in atTop, 1200 * C.spacingInv M ^ τ + 1 ≤ C.spacingInv M ^ σ := by
    filter_upwards [C.tendsto_den.eventually (eventually_mul_rpow_le 2400 hτ),
      C.tendsto_den.eventually (eventually_mul_rpow_le 2 hσ)] with M h1 h2
    rw [Real.rpow_zero] at h2
    linarith
  obtain ⟨M, ⟨K, hK⟩, hbox, hroom, hβ⟩ :=
    (transfer.and_eventually (lossy.and (room.and (reg.tendsto_beta 0)))).exists
  have hD := C.spacingInv_pos M
  have fin : {R : ℕ+ | ((R : ℕ) : ℝ) ≤ C.spacingInv M ^ σ}.Finite := by
    refine (Set.finite_Iic (⌈C.spacingInv M ^ σ⌉₊.succPNat)).subset fun R hR => ?_
    have h1 : (R : ℕ) ≤ ⌈C.spacingInv M ^ σ⌉₊ := by
      exact_mod_cast (show ((R : ℕ) : ℝ) ≤ _ from hR).trans (Nat.le_ceil _)
    refine PNat.coe_le_coe _ _ |>.1 ?_
    rw [Nat.succPNat_coe]
    omega
  refine ⟨K, (hbox.and ((eventually_all_finite fin).2 hK)).mono fun p hp => ?_⟩
  obtain ⟨⟨L, h256, pass, hL⟩, hp⟩ := hp
  have hL0 : (0 : ℝ) < (L : ℕ) := by exact_mod_cast L.pos
  let R : ℕ+ := ⟨⌈1200 * ((L : ℕ) : ℝ) / C.spacingInv M⌉₊, Nat.ceil_pos.2 (by positivity)⟩
  have hR1 : 1200 * ((L : ℕ) : ℝ) / C.spacingInv M ≤ (R : ℕ) := Nat.le_ceil _
  have hR2 : ((R : ℕ) : ℝ) < 1200 * ((L : ℕ) : ℝ) / C.spacingInv M + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hLD : ((L : ℕ) : ℝ) / C.spacingInv M ≤ C.spacingInv M ^ τ := by
    rw [div_le_iff₀ hD, ← Real.rpow_add_one hD.ne', add_comm]; exact hL
  refine hp R ?_ (cubeDefect_small g C.haar (hβ p) h256 pass ?_)
  · show ((R : ℕ) : ℝ) ≤ _
    rw [mul_div_assoc] at hR2
    linarith
  · rw [div_le_iff₀ hD] at hR1
    rw [PNat.mul_coe]
    unfold spacingInv at hR1
    exact_mod_cast hR1

/-- The seed gives every transfer. So `Transfers` is necessary. -/
theorem SeedAlongCouplings.transfers (seed : C.SeedAlongCouplings) (σ : ℝ) : C.Transfers σ := by
  obtain ⟨K, h⟩ := seed
  exact (Eventually.of_forall fun M => ⟨K, fun R _ => h.mono fun p hp _ => hp⟩).frequently

/-- **Given lossy boxes, the transfer is exactly the missing statement.** -/
theorem seedAlong_iff_transfers (reg : WilsonRegularity C) {τ σ : ℝ} (hσ : 0 < σ) (hτ : τ < σ)
    (lossy : C.LossyBoxes τ) : C.SeedAlongCouplings ↔ C.Transfers σ :=
  ⟨fun h => h.transfers σ, seedAlong_of_lossy reg hσ hτ lossy⟩

/-- **Which error suffices.** Any error at most `0.05`, uniformly over the sides `R ≤ D^σ`. -/
theorem CarriesUpTo.transfers (reg : WilsonRegularity C) {σ e : ℝ} (he : e ≤ 0.05)
    (h : C.CarriesUpTo σ e) : C.Transfers σ := by
  haveI := C.probability
  haveI := C.invariantHaar
  refine h.mono fun M hM => ⟨C.spacingInv M ^ σ, fun R hR => (hM R hR).mono fun p hp small => ?_⟩
  refine (hp.and_eventually ((reg.tendsto_beta 0).and
    (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256))).mono ?_
  rintro N ⟨h1, h2, h3⟩
  have h4 : 256 ≤ ((R * C.denominator N : ℕ+) : ℕ) := by
    rw [PNat.mul_coe]; exact h3.trans (Nat.le_mul_of_pos_left _ R.pos)
  refine ⟨R * C.denominator N, h4, ?_, ?_⟩
  · refine (defectAt_le_cubeDefect g C.haar (h2 p) (by omega)).trans (h1.trans ?_)
    norm_num at small he ⊢
    linarith
  · rw [PNat.mul_coe, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg _)

/-- **A power of the side times a power of the spacing suffices**, if `k σ < α`. -/
theorem PowerCarries.carriesUpTo {σ k α C₀ : ℝ} (hk : 0 ≤ k) (hα : k * σ < α)
    (h : C.PowerCarries σ k α C₀) : C.CarriesUpTo σ 0.05 := by
  refine (h.and_eventually (C.tendsto_den.eventually
    ((eventually_mul_rpow_le (20 * |C₀|) (sub_neg.2 hα))))).mono ?_
  rintro M ⟨hM, small⟩ R hR
  have hD := C.spacingInv_pos M
  have h1 : ((R : ℕ) : ℝ) ^ k ≤ C.spacingInv M ^ (k * σ) := by
    rw [mul_comm, Real.rpow_mul hD.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hR hk
  have h2 : C₀ * ((R : ℕ) : ℝ) ^ k * C.spacingInv M ^ (-α) ≤ |C₀| * C.spacingInv M ^ (k * σ - α) := by
    rw [sub_eq_add_neg, Real.rpow_add hD, ← mul_assoc]
    gcongr
    exact le_abs_self _
  rw [Real.rpow_zero] at small
  refine (hM R hR).mono fun p hp => hp.mono fun N hN => ?_
  norm_num
  linarith

/-- **A power of the running coupling suffices against a power of `log R`**, if `k < κ`. -/
theorem LogCarries.carriesUpTo {σ k κ C₀ : ℝ} (hσ : 0 ≤ σ) (hk : 0 ≤ k) (hκ : k < κ)
    (h : C.LogCarries σ k κ C₀) : C.CarriesUpTo σ 0.05 := by
  have hlog := Real.tendsto_log_atTop.comp C.tendsto_den
  refine (h.and_eventually ((hlog.eventually (eventually_mul_rpow_le
    (20 * (|C₀| * (1 + σ) ^ k)) (sub_neg.2 hκ))).and (hlog.eventually_ge_atTop 1))).mono ?_
  rintro M ⟨hM, small, hX⟩ R hR
  simp only [Function.comp] at small hX
  set X := Real.log (C.spacingInv M)
  have hD := C.spacingInv_pos M
  have hX0 : 0 < X := by linarith
  have hR1 : (1 : ℝ) ≤ (R : ℕ) := by exact_mod_cast R.pos
  have h0 : 0 ≤ Real.log ((R : ℕ) : ℝ) := Real.log_nonneg hR1
  have h1 : 1 + Real.log ((R : ℕ) : ℝ) ≤ (1 + σ) * X := by
    have := Real.log_le_log (by linarith) hR
    rw [Real.log_rpow hD] at this
    linarith
  have h2 : (1 + Real.log ((R : ℕ) : ℝ)) ^ k ≤ (1 + σ) ^ k * X ^ k := by
    rw [← Real.mul_rpow (by linarith) hX0.le]
    exact Real.rpow_le_rpow (by linarith) h1 hk
  have h3 : C₀ * (1 + Real.log ((R : ℕ) : ℝ)) ^ k * X ^ (-κ) ≤
      |C₀| * (1 + σ) ^ k * X ^ (k - κ) := by
    calc _ ≤ |C₀| * ((1 + σ) ^ k * X ^ k) * X ^ (-κ) := by
          gcongr
          exact le_abs_self _
      _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hX0]; ring
  rw [Real.rpow_zero] at small
  refine (hM R hR).mono fun p hp => hp.mono fun N hN => ?_
  norm_num
  linarith

end General

/-! ## What the published clauses say about the couplings of SU(2) -/

section Couplings
variable {C : WilsonFamily SU2}

/-- `3π²/11`, the exponent of the two-loop length. The published slope of SU(2) is its inverse. -/
def scaleRate : ℝ := 3 * Real.pi ^ 2 / 11

theorem scaleRate_pos : 0 < scaleRate := by unfold scaleRate; positivity

theorem running_SU2 (h : Upstream.Realizes C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ p, |C.beta M p / Real.log (C.spacingInv M) - scaleRate⁻¹| < ε := by
  obtain ⟨B, -, D, -⟩ := h
  have e : 2 * Upstream.oneLoop B = scaleRate⁻¹ := by rw [oneLoop_SU2, scaleRate, inv_div]
  have := D.running ε hε
  rw [e] at this
  simpa only [WilsonFamily.mesh, inv_inv, spacingInv] using this

theorem eventually_log_den_pos (C : WilsonFamily SU2) : ∀ᶠ M in atTop, 0 < Real.log (C.spacingInv M) :=
  (Real.tendsto_log_atTop.comp C.tendsto_den).eventually_gt_atTop 0

/-- Upper bound, uniform in the period, from the leading slope alone. -/
theorem exp_beta_le (h : Upstream.Realizes C) {a u : ℝ} (ha : 0 < a) (hu : a < u * scaleRate) :
    ∀ᶠ M : ℕ in atTop, ∀ p, Real.exp (a * C.beta M p) ≤ C.spacingInv M ^ u := by
  have hr := scaleRate_pos
  have hε : 0 < u / a - scaleRate⁻¹ := by
    rw [sub_pos, inv_eq_one_div, div_lt_div_iff₀ hr ha]; linarith
  filter_upwards [running_SU2 h hε, eventually_log_den_pos C] with M h1 h2 p
  have h3 : C.beta M p / Real.log (C.spacingInv M) < u / a := by linarith [(abs_lt.1 (h1 p)).2]
  rw [div_lt_div_iff₀ h2 ha] at h3
  rw [Real.rpow_def_of_pos (C.spacingInv_pos M)]
  exact Real.exp_le_exp.2 (by linarith)

/-- Lower bound, uniform in the period, from the leading slope alone. -/
theorem le_exp_beta (h : Upstream.Realizes C) {a v : ℝ} (ha : 0 < a) (hv : v * scaleRate < a) :
    ∀ᶠ M : ℕ in atTop, ∀ p, C.spacingInv M ^ v ≤ Real.exp (a * C.beta M p) := by
  have hr := scaleRate_pos
  have hε : 0 < scaleRate⁻¹ - v / a := by
    rw [sub_pos, inv_eq_one_div, div_lt_div_iff₀ ha hr]; linarith
  filter_upwards [running_SU2 h hε, eventually_log_den_pos C] with M h1 h2 p
  have h3 : v / a < C.beta M p / Real.log (C.spacingInv M) := by linarith [(abs_lt.1 (h1 p)).1]
  rw [div_lt_div_iff₀ ha h2] at h3
  rw [Real.rpow_def_of_pos (C.spacingInv_pos M)]
  exact Real.exp_le_exp.2 (by linarith)

/-! ## The box that decimation gives -/

/-- The side `2^⌊A β⌋ L₀` of the box that `⌊A β⌋` decimation steps give at coupling `β`. -/
def decimationSide (A : ℝ) (L₀ : ℕ) (β : ℝ) : ℕ := 2 ^ ⌊A * β⌋₊ * L₀

theorem decimationSide_bounds {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 ≤ β) (L₀ : ℕ) :
    ((decimationSide A L₀ β : ℕ) : ℝ) ≤ L₀ * Real.exp (A * Real.log 2 * β) ∧
      L₀ / 2 * Real.exp (A * Real.log 2 * β) ≤ (decimationSide A L₀ β : ℕ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have f1 := Nat.floor_le (mul_nonneg hA hβ)
  have f2 := (Nat.lt_floor_add_one (A * β)).le
  have e : ((decimationSide A L₀ β : ℕ) : ℝ) = L₀ * Real.exp (⌊A * β⌋₊ * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num), decimationSide]; push_cast; ring
  rw [e]
  constructor
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
    nlinarith
  · have : Real.exp (A * Real.log 2 * β) ≤ 2 * Real.exp (⌊A * β⌋₊ * Real.log 2) := by
      calc _ ≤ Real.exp (Real.log 2 + ⌊A * β⌋₊ * Real.log 2) := Real.exp_le_exp.2 (by nlinarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    calc (L₀ : ℝ) / 2 * _ ≤ L₀ / 2 * (2 * Real.exp (⌊A * β⌋₊ * Real.log 2)) := by gcongr
      _ = _ := by ring

/-- The physical side is at most `D^τ`, for every `τ > A log 2 / scaleRate - 1`. -/
theorem decimationSide_le (h : Upstream.Realizes C) {A τ : ℝ} (hA : 0 < A)
    (hτ : A * Real.log 2 < (1 + τ) * scaleRate) (L₀ : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ p, ((decimationSide A L₀ (C.beta M p) : ℕ) : ℝ) ≤ C.spacingInv M ^ (1 + τ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨u, h1, h3⟩ := exists_between ((div_lt_iff₀ scaleRate_pos).2 hτ)
  rw [div_lt_iff₀ scaleRate_pos] at h1
  filter_upwards [exp_beta_le h (by positivity) h1, h.construction.1.tendsto_beta 0,
    C.tendsto_den.eventually (eventually_mul_rpow_le L₀ h3)] with M a1 a2 a3 p
  exact (decimationSide_bounds hA.le (a2 p) L₀).1.trans
    ((mul_le_mul_of_nonneg_left (a1 p) (Nat.cast_nonneg _)).trans a3)

/-- The physical side is at least `D^τ`, for every `τ < A log 2 / scaleRate - 1`. -/
theorem le_decimationSide (h : Upstream.Realizes C) {A τ : ℝ} (hA : 0 < A)
    (hτ : (1 + τ) * scaleRate < A * Real.log 2) {L₀ : ℕ} (hL₀ : 1 ≤ L₀) :
    ∀ᶠ M : ℕ in atTop, ∀ p, C.spacingInv M ^ τ ≤
      ((decimationSide A L₀ (C.beta M p) : ℕ) : ℝ) / C.spacingInv M := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨u, h1, h3⟩ := exists_between ((lt_div_iff₀ scaleRate_pos).2 hτ)
  rw [lt_div_iff₀ scaleRate_pos] at h3
  filter_upwards [le_exp_beta h (by positivity) h3, h.construction.1.tendsto_beta 0,
    C.tendsto_den.eventually (eventually_mul_rpow_le 2 h1)] with M a1 a2 a3 p
  have hL : (1 : ℝ) ≤ L₀ := by exact_mod_cast hL₀
  have b := (decimationSide_bounds hA.le (a2 p) L₀).2
  have e := Real.exp_pos (A * Real.log 2 * C.beta M p)
  rw [le_div_iff₀ (C.spacingInv_pos M), ← Real.rpow_add_one (C.spacingInv_pos M).ne', add_comm τ]
  nlinarith [a1 p]

/-- If the decimation boxes pass along the couplings, they are lossy boxes. -/
theorem lossyBoxes_of_decimation (h : Upstream.Realizes C) {A τ : ℝ} (hA : 0 < A)
    (hτ : A * Real.log 2 < (1 + τ) * scaleRate) {L₀ : ℕ} (hL₀ : 1 ≤ L₀)
    (pass : ∀ᶠ M : ℕ in atTop, ∀ᶠ p : ℕ in atTop,
      defect G5A.UGroup.su2 (C.beta M p) (decimationSide A L₀ (C.beta M p)) ≤ 0.058) :
    C.LossyBoxes τ := by
  haveI := C.probability
  haveI := C.invariantHaar
  filter_upwards [pass, decimationSide_le h hA hτ L₀,
    h.construction.1.tendsto_beta (8 / A)] with M h1 h2 h3
  refine h1.mono fun p hp => ?_
  have h8 : 8 ≤ ⌊A * C.beta M p⌋₊ := Nat.le_floor (by
    have := (div_le_iff₀ hA).1 (h3 p); push_cast; linarith)
  have h256 : 256 ≤ decimationSide A L₀ (C.beta M p) :=
    (Nat.pow_le_pow_right (n := 2) (by norm_num) h8).trans (Nat.le_mul_of_pos_right _ hL₀)
  have h0 : 0 < decimationSide A L₀ (C.beta M p) := by omega
  exact ⟨⟨_, h0⟩, h256, (boxTest_SU2_iff C.haar _ ⟨_, h0⟩).2 hp, h2 p⟩

/-! ## Which errors do not suffice -/

/-- **The threshold is sharp for the bound.** If `α < k τ` with `τ < A log 2 / scaleRate - 1`, the error
`R^k D^(-α)` tends to infinity at the decimation box, uniformly in the period. -/
theorem power_error_diverges (h : Upstream.Realizes C) {A τ k α : ℝ} (hA : 0 < A)
    (hτ : (1 + τ) * scaleRate < A * Real.log 2) {L₀ : ℕ} (hL₀ : 1 ≤ L₀) (hk : 0 ≤ k) (hα : α < k * τ)
    (B : ℝ) : ∀ᶠ M : ℕ in atTop, ∀ p, B ≤
      (((decimationSide A L₀ (C.beta M p) : ℕ) : ℝ) / C.spacingInv M) ^ k * C.spacingInv M ^ (-α) := by
  filter_upwards [le_decimationSide h hA hτ hL₀,
    C.tendsto_den.eventually (eventually_mul_rpow_le B (sub_pos.2 hα))] with M h1 h2 p
  have hD := C.spacingInv_pos M
  rw [Real.rpow_zero, mul_one] at h2
  refine h2.trans ?_
  rw [sub_eq_add_neg, Real.rpow_add hD, mul_comm k τ, Real.rpow_mul hD.le]
  gcongr
  exact h1 p

/-- **A power of the running coupling never suffices against a power of `R`.** For `A log 2 > scaleRate`,
which holds for every `A ≥ 4`, the error `R^k β^(-κ)` tends to infinity at the decimation box. -/
theorem running_error_diverges (h : Upstream.Realizes C) {A k : ℝ} (hA : 0 < A)
    (hr : scaleRate < A * Real.log 2) {L₀ : ℕ} (hL₀ : 1 ≤ L₀) (hk : 0 < k) (κ B : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ p, B ≤
      (((decimationSide A L₀ (C.beta M p) : ℕ) : ℝ) / C.spacingInv M) ^ k * C.beta M p ^ (-κ) := by
  have hr0 := scaleRate_pos
  obtain ⟨t, h1, h3⟩ := exists_between ((one_lt_div hr0).2 hr)
  rw [lt_div_iff₀ hr0] at h3
  set τ := t - 1 with hτ
  have hτ0 : 0 < τ := sub_pos.2 h1
  have hu : 0 < k * τ / 2 := by positivity
  have ha : 0 < k * τ / 4 * scaleRate := by positivity
  obtain ⟨b, hb⟩ := eventually_atTop.1
    ((tendsto_exp_mul_div_rpow_atTop κ _ ha).eventually_ge_atTop 1)
  filter_upwards [power_error_diverges h hA (τ := τ) (by rw [hτ]; linarith) hL₀ hk.le
      (show k * τ / 2 < k * τ by linarith) (max B 0),
    exp_beta_le h ha (show k * τ / 4 * scaleRate < k * τ / 2 * scaleRate by gcongr; linarith),
    h.construction.1.tendsto_beta (max b 1)] with M a1 a2 a3 p
  have hD := C.spacingInv_pos M
  have hβ : 0 < C.beta M p := one_pos.trans_le ((le_max_right _ _).trans (a3 p))
  have c1 : C.beta M p ^ κ ≤ C.spacingInv M ^ (k * τ / 2) := by
    have := hb _ ((le_max_left _ _).trans (a3 p))
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hβ _), one_mul] at this
    exact this.trans (a2 p)
  refine (le_max_left B 0).trans ((a1 p).trans ?_)
  have c2 : 0 ≤ (((decimationSide A L₀ (C.beta M p) : ℕ) : ℝ) / C.spacingInv M) ^ k := by positivity
  refine mul_le_mul_of_nonneg_left ?_ c2
  rw [Real.rpow_neg hD.le, Real.rpow_neg hβ.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hβ _) c1

/-! ## Comparison with `TwoSpacing` and calibration -/

/-- Copied from `YangMills/TrackME/Reference.lean:31` of the lattice project. **Open.** A box of side
`L ≥ ξ` at `βr` bounds the defect of a box of comparable size, in units of the two-loop length `ξ`,
at every finer coupling. -/
def TwoSpacing (C₀ α b K : ℝ) : Prop :=
  ∀ βr, b ≤ βr → ∀ L : ℕ, 8 ≤ L → twoLoopLength βr ≤ L → ∀ β, βr ≤ β → ∃ L' : ℕ, L ≤ L' ∧
    (L' : ℝ) ≤ K * (L / twoLoopLength βr) * twoLoopLength β ∧
    defect G5A.UGroup.su2 β L' ≤ defect G5A.UGroup.su2 βr L +
      C₀ * (L / twoLoopLength βr) ^ (4 : ℝ) * twoLoopLength βr ^ (-α)

theorem twoLoopLength_bounds {η : ℝ} (hη : 0 < η) : ∀ᶠ β : ℝ in atTop,
    0 < twoLoopLength β ∧ twoLoopLength β ≤ Real.exp (scaleRate * β) ∧
      Real.exp ((1 - η) * scaleRate * β) ≤ twoLoopLength β := by
  have hc : 0 < 2 * scaleRate := by have := scaleRate_pos; positivity
  have hx := tendsto_id.const_mul_atTop hc
  filter_upwards [hx.eventually_ge_atTop 1, hx.eventually ((tendsto_exp_mul_div_rpow_atTop
    (51 / 121) (η / 2) (by positivity)).eventually_ge_atTop 1)] with β h1 h2
  simp only [id] at h1 h2
  have h0 : 0 < 2 * scaleRate * β := by linarith
  have e : twoLoopLength β = (2 * scaleRate * β) ^ (-(51 / 121 : ℝ)) * Real.exp (scaleRate * β) := by
    unfold twoLoopLength scaleRate; congr 2 <;> ring
  have hp := Real.rpow_pos_of_pos h0 (51 / 121)
  rw [e]
  refine ⟨by positivity, ?_, ?_⟩
  · exact mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num))
  · rw [le_div_iff₀ hp, one_mul] at h2
    rw [Real.rpow_neg h0.le, inv_mul_eq_div, le_div_iff₀ hp]
    calc _ ≤ Real.exp ((1 - η) * scaleRate * β) * Real.exp (η / 2 * (2 * scaleRate * β)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- **The older route assumes more.** `TwoSpacing` and calibration together give the transfer, for
every `σ` with `4 σ < α`, the same condition as in Track ME. -/
theorem transfers_of_twoSpacing (h : Upstream.Realizes C) {C₀ α b K σ : ℝ} (hK : 0 < K)
    (hσ : 0 < σ) (hα : 4 * σ < α) (two : TwoSpacing C₀ α b K) (cal : C.Calibrated twoLoopLength) :
    C.Transfers σ := by
  haveI := C.probability
  haveI := C.invariantHaar
  have reg := h.construction.1
  have hr := scaleRate_pos
  have hα0 : 0 < α := by linarith
  obtain ⟨A, hA, cal⟩ := cal
  set η : ℝ := (α - 4 * σ) / (2 * (8 + α)) with hη
  have hη0 : 0 < η := div_pos (by linarith) (by linarith)
  have hηe : 4 * σ + 8 * η - (1 - η) * α = -((α - 4 * σ) / 2) := by
    rw [hη]; field_simp; ring
  have hη1 : η < 1 := by rw [hη, div_lt_one (by linarith)]; linarith
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.1 (twoLoopLength_bounds (half_pos hη0))
  refine Eventually.frequently ?_
  filter_upwards [reg.tendsto_beta (max (max b b₁) 0),
    exp_beta_le h hr (show scaleRate < (1 + η) * scaleRate by nlinarith),
    le_exp_beta h (show 0 < (1 - η / 2) * scaleRate by apply mul_pos <;> linarith)
      (show (1 - η) * scaleRate < (1 - η / 2) * scaleRate by gcongr; linarith),
    C.tendsto_den.eventually_ge_atTop 256,
    C.tendsto_den.eventually (eventually_mul_rpow_le 1200 hη0),
    C.tendsto_den.eventually (eventually_mul_rpow_le (20 * (16 * |C₀|))
      (show -((α - 4 * σ) / 2) < 0 by linarith))] with M hβ up lo h256 hm small
  set D := C.spacingInv M with hDdef
  have hD : 0 < D := C.spacingInv_pos M
  rw [Real.rpow_zero, mul_one] at hm
  rw [Real.rpow_zero] at small
  set m : ℕ+ := ⟨⌈D ^ η⌉₊, Nat.ceil_pos.2 (by positivity)⟩ with hmdef
  have m1 : D ^ η ≤ ((m : ℕ) : ℝ) := Nat.le_ceil _
  have m2 : ((m : ℕ) : ℝ) ≤ 2 * D ^ η := by
    have : ((m : ℕ) : ℝ) < D ^ η + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨K * (2 * D ^ (σ + 2 * η)) * A, fun R hR => cal.mono fun p hp pass => ?_⟩
  have hβb : b ≤ C.beta M p := ((le_max_left _ _).trans (le_max_left _ _)).trans (hβ p)
  have hβ₁ : b₁ ≤ C.beta M p := ((le_max_right _ _).trans (le_max_left _ _)).trans (hβ p)
  have hβ0 : 0 ≤ C.beta M p := (le_max_right _ _).trans (hβ p)
  obtain ⟨ξ0, ξ1, ξ2⟩ := hb₁ _ hβ₁
  set ξ := twoLoopLength (C.beta M p)
  have ξup : ξ ≤ D ^ (1 + η) := ξ1.trans (up p)
  have ξlo : D ^ (1 - η) ≤ ξ := (lo p).trans ξ2
  -- the box at spacing `M`, enlarged by `m`
  have hR1 : (1 : ℝ) ≤ (R : ℕ) := by exact_mod_cast R.pos
  have hDn : 256 ≤ (C.denominator M : ℕ) := by
    have : (256 : ℝ) ≤ ((C.denominator M : ℕ) : ℝ) := h256
    exact_mod_cast this
  have hn256 : 256 ≤ ((R * C.denominator M : ℕ+) : ℕ) := by
    rw [PNat.mul_coe]; exact hDn.trans (Nat.le_mul_of_pos_left _ R.pos)
  have pass' : BoxTest SU2 C.haar (C.beta M p) (R * C.denominator M) := by
    refine (defectAt_le_cubeDefect SU2 C.haar hβ0 (by omega)).trans (le_trans pass ?_)
    norm_num
  set L : ℕ+ := R * C.denominator M * m with hLdef
  have hLR : ((L : ℕ) : ℝ) = (R : ℕ) * D * (m : ℕ) := by
    rw [hLdef, PNat.mul_coe, PNat.mul_coe]; push_cast; rfl
  have hm12 : 1200 ≤ (m : ℕ) := by exact_mod_cast hm.trans m1
  have small1 : cubeDefect SU2 C.haar (C.beta M p) L ≤ 0.008 :=
    cubeDefect_small SU2 C.haar hβ0 hn256 pass' (by
      rw [hLdef, PNat.mul_coe _ m, mul_comm]; exact Nat.mul_le_mul_left _ hm12)
  have hL256 : 256 ≤ (L : ℕ) := by
    rw [hLdef, PNat.mul_coe]; exact hn256.trans (Nat.le_mul_of_pos_right _ m.pos)
  have small2 : defect G5A.UGroup.su2 (C.beta M p) L ≤ 0.008 := by
    have := (defectAt_le_cubeDefect SU2 C.haar hβ0 (n := L) (by omega)).trans small1
    rw [defectAt_eq] at this
    exact (congrArg (fun G : G5A.UGroup 2 => defect G (C.beta M p) L) toUGroup_SU2).symm.trans_le
      this
  have hξL : ξ ≤ ((L : ℕ) : ℝ) := by
    refine ξup.trans ?_
    rw [Real.rpow_add hD, Real.rpow_one, hLR]
    calc D * D ^ η ≤ 1 * D * (m : ℕ) := by rw [one_mul]; gcongr
      _ ≤ _ := by gcongr
  have ratio : ((L : ℕ) : ℝ) / ξ ≤ 2 * D ^ (σ + 2 * η) := by
    rw [div_le_iff₀ ξ0]
    calc ((L : ℕ) : ℝ) ≤ D ^ σ * D * (2 * D ^ η) := by rw [hLR]; gcongr
      _ = 2 * D ^ (σ + 2 * η) * D ^ (1 - η) := by
          rw [mul_assoc 2, ← Real.rpow_add hD,
            show σ + 2 * η + (1 - η) = σ + 1 + η by ring, Real.rpow_add hD, Real.rpow_add hD,
            Real.rpow_one]
          ring
      _ ≤ _ := by gcongr
  have hratio0 : 0 ≤ ((L : ℕ) : ℝ) / ξ := by positivity
  have err : C₀ * (((L : ℕ) : ℝ) / ξ) ^ (4 : ℝ) * ξ ^ (-α) ≤ 0.05 := by
    have e1 : (((L : ℕ) : ℝ) / ξ) ^ (4 : ℝ) ≤ 16 * D ^ (4 * σ + 8 * η) := by
      calc _ ≤ (2 * D ^ (σ + 2 * η)) ^ (4 : ℝ) := Real.rpow_le_rpow hratio0 ratio (by norm_num)
        _ = _ := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hD.le]
          norm_num
          ring_nf
    have e2 : ξ ^ (-α) ≤ D ^ (-((1 - η) * α)) := by
      calc _ ≤ (D ^ (1 - η)) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) ξlo (by linarith)
        _ = _ := by rw [← Real.rpow_mul hD.le]; ring_nf
    calc _ ≤ |C₀| * (16 * D ^ (4 * σ + 8 * η)) * D ^ (-((1 - η) * α)) := by
          gcongr
          exact le_abs_self _
      _ = 16 * |C₀| * D ^ (-((α - 4 * σ) / 2)) := by
          rw [← hηe, sub_eq_add_neg (4 * σ + 8 * η),
            Real.rpow_add hD (4 * σ + 8 * η) (-((1 - η) * α))]
          ring
      _ ≤ _ := by norm_num; linarith
  -- finer spacings
  refine (hp.and_eventually (reg.tendsto_beta (C.beta M p))).mono ?_
  rintro N ⟨hN, hNβ⟩
  obtain ⟨L', l1, l2, l3⟩ := two _ hβb L (by omega) hξL _ (hNβ p)
  refine ⟨⟨L', by omega⟩, hL256.trans l1, (boxTest_SU2_iff C.haar _ ⟨L', by omega⟩).2 ?_, ?_⟩
  · refine l3.trans ?_
    norm_num at small2 err ⊢
    linarith
  · calc (L' : ℝ) ≤ K * (((L : ℕ) : ℝ) / ξ) * twoLoopLength (C.beta N p) := l2
      _ ≤ K * (2 * D ^ (σ + 2 * η)) * (A * (C.denominator N : ℕ)) := by
          refine mul_le_mul (by gcongr) hN ?_ (by positivity)
          exact (hb₁ _ (hβ₁.trans (hNβ p))).1.le
      _ = _ := by ring

end Couplings
end WilsonFamily
end YangMills

#print axioms YangMills.WilsonFamily.seedAlong_iff_transfers
#print axioms YangMills.WilsonFamily.PowerCarries.carriesUpTo
#print axioms YangMills.WilsonFamily.LogCarries.carriesUpTo
#print axioms YangMills.WilsonFamily.lossyBoxes_of_decimation
#print axioms YangMills.WilsonFamily.power_error_diverges
#print axioms YangMills.WilsonFamily.running_error_diverges
#print axioms YangMills.WilsonFamily.transfers_of_twoSpacing
