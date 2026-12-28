import YangMills.TrackTS.Weak
import YangMills.TrackBH.Region

/-!
# Track TS, part 2: the exponent condition is sharp

The definitions of Track ME and T3, for an arbitrary function `D β L` in place of the SU(2) defect:
`ComparisonOn D E b K` (error `E βr (L/ξ βr)`), `LossyOn D s`, `ScalingOn D`.

`fam s β` is Track BH's gas `1 + h^(volume)` with `log (1/h) = ξ(β)^(-4s)`: one vacuum and one more state. It has the whole
spectral structure used by purity (`Syl.SymSpec`), and for `1 < s`:
* it passes the box test at side `ξ^s` at EVERY large `β` (`fam_lossy`);
* it satisfies the two-spacing comparison with `α = 4 (s - 1)`, `C = 8`, `K = 1` (`fam_comparison`);
* it has no seed at any bounded physical size (`fam_not_scaling`).

So `4 (s - 1) < α` in `su2ScalingSeed_of_lossy` cannot be relaxed to `≤`. An error `C (L/ξ)⁴ βr^(-κ)`, a power of the
coupling, is not enough for any `κ` (`coupling_errors_insufficient`). And a box of side `ξ^s`, `s > 1`, passing at every
`β` is not enough by itself (`lossy_everywhere_insufficient`). `fam` is not a gauge theory: this bounds what
the abstract argument can give.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology Syl YangMillsMassGap YangMillsMassGap.G5A YangMills.TrackME YangMills.TrackBH

namespace YangMills.TrackTS

def ComparisonOn (D : ℝ → ℕ → ℝ) (E : ℝ → ℝ → ℝ) (b K : ℝ) : Prop :=
  ∀ βr, b ≤ βr → ∀ L : ℕ, 8 ≤ L → twoLoopLength βr ≤ L → ∀ β, βr ≤ β → ∃ L' : ℕ, L ≤ L' ∧
    (L' : ℝ) ≤ K * (L / twoLoopLength βr) * twoLoopLength β ∧
    D β L' ≤ D βr L + E βr (L / twoLoopLength βr)

def LossyOn (D : ℝ → ℕ → ℝ) (s : ℝ) : Prop :=
  ∀ᶠ β in atTop, ∃ L : ℕ, 8 ≤ L ∧ D β L ≤ 0.02 ∧
    twoLoopLength β ≤ L ∧ (L : ℝ) ≤ twoLoopLength β ^ s

def ScalingOn (D : ℝ → ℕ → ℝ) : Prop :=
  ∃ K β₀ : ℝ, 0 < K ∧ 0 < β₀ ∧ ∀ β, β₀ ≤ β →
    ∃ L : ℕ, (256 ≤ L ∧ D β L ≤ 0.058) ∧ (L : ℝ) ≤ K * twoLoopLength β

theorem twoSpacing_iff (C α b K : ℝ) : TwoSpacing C α b K ↔
    ComparisonOn (defect UGroup.su2) (fun βr R => C * R ^ (4 : ℝ) * twoLoopLength βr ^ (-α)) b K :=
  Iff.rfl

theorem scaling_iff : SU2ScalingSeed ↔ ScalingOn (defect UGroup.su2) := Iff.rfl

/-! ## `ξ` is increasing for `β ≥ 1` -/

theorem log_twoLoopLength {β : ℝ} (hβ : 0 < β) : Real.log (twoLoopLength β) =
    c₀ * β - 51 / 121 * (Real.log (6 * Real.pi ^ 2 / 11) + Real.log β) := by
  have hk : 0 < 6 * Real.pi ^ 2 / 11 := by positivity
  unfold twoLoopLength c₀
  rw [show 6 * Real.pi ^ 2 * β / 11 = 6 * Real.pi ^ 2 / 11 * β by ring,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_rpow (by positivity), Real.log_mul hk.ne' hβ.ne']
  ring

theorem twoLoopLength_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    twoLoopLength x ≤ twoLoopLength y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [← Real.log_le_log_iff (twoLoopLength_pos hx0) (twoLoopLength_pos hy0),
    log_twoLoopLength hx0, log_twoLoopLength hy0]
  have h1 : Real.log y - Real.log x ≤ y - x := by
    rw [← Real.log_div hy0.ne' hx0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hy0 hx0)).trans ?_
    rw [div_sub_one hx0.ne']
    exact div_le_self (by linarith) hx
  have h2 : 1 ≤ c₀ := by unfold c₀; nlinarith [Real.pi_gt_three]
  nlinarith

/-! ## The function `phi` of one extra state -/

theorem phi_le_log_two {r : ℝ} (hr : 0 < r) : phi r ≤ Real.log 2 := by
  unfold phi
  rw [show 2 * Real.log (1 + r) = Real.log ((1 + r) ^ 2) by rw [Real.log_pow]; norm_num,
    sub_le_iff_le_add, ← Real.log_mul (by norm_num) (by positivity)]
  exact Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (1 - r)])

theorem log_two_sub_le_phi {x : ℝ} (hx : 0 ≤ x) : Real.log 2 - x ≤ phi (Real.exp (-x)) := by
  have hr := Real.exp_pos (-x)
  have hr1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e : Real.log 2 - x = Real.log (2 * Real.exp (-x)) := by
    rw [Real.log_mul (by norm_num) hr.ne', Real.log_exp]; ring
  unfold phi
  rw [e, show 2 * Real.log (1 + Real.exp (-x)) = Real.log ((1 + Real.exp (-x)) ^ 2) by
    rw [Real.log_pow]; norm_num, le_sub_iff_add_le, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have : Real.exp (-x) ^ 3 ≤ 1 := pow_le_one₀ hr.le hr1
  nlinarith [sq_nonneg (Real.exp (-x))]

/-! ## The family -/

/-- One vacuum and one state whose cost is `volume · ξ(β)^(-4s)`. -/
def fam (s β : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ := gas 1 (Real.exp (-(twoLoopLength β ^ (-(4 * s)))))

/-- Its defect. -/
def famD (s β : ℝ) (L : ℕ) : ℝ := iso (fam s β) L

/-- The exponent `8 L⁴ ξ^(-4s)`. -/
def cost (s β : ℝ) (L : ℕ) : ℝ := 8 * (L : ℝ) ^ 4 * twoLoopLength β ^ (-(4 * s))

theorem fam_symSpec {s β : ℝ} (hβ : 0 < β) : SymSpec (fam s β) :=
  gas_symSpec 1 (Real.exp_pos _).le (Real.exp_le_one_iff.2
    (neg_nonpos.2 (Real.rpow_nonneg (twoLoopLength_pos hβ).le _)))

theorem famD_eq (s β : ℝ) (L : ℕ) : famD s β L = phi (Real.exp (-cost s β L)) := by
  unfold famD fam
  rw [iso_gas, ← Real.exp_nat_mul]
  unfold phi cost
  rw [show ((8 * L ^ 4 : ℕ) : ℝ) * -(twoLoopLength β ^ (-(4 * s))) =
    -(8 * (L : ℝ) ^ 4 * twoLoopLength β ^ (-(4 * s))) by push_cast; ring]
  simp only [Nat.cast_one, one_mul]

theorem cost_nonneg {s β : ℝ} (hβ : 0 < β) (L : ℕ) : 0 ≤ cost s β L := by
  have := twoLoopLength_pos hβ
  unfold cost; positivity

theorem cost_eq {s β : ℝ} (hβ : 0 < β) (L : ℕ) : cost s β L =
    8 * (L / twoLoopLength β) ^ (4 : ℝ) * twoLoopLength β ^ (-(4 * (s - 1))) := by
  have hξ := twoLoopLength_pos hβ
  unfold cost
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
    show -(((4 : ℕ) : ℝ) * s) = -(((4 : ℕ) : ℝ) * (s - 1)) - ((4 : ℕ) : ℝ) by ring,
    Real.rpow_sub hξ, Real.rpow_natCast]
  field_simp

/-- **The comparison holds with `α = 4 (s - 1)`**: `C = 8`, `b = 1`, `K = 1`. -/
theorem fam_comparison (s : ℝ) : ComparisonOn (famD s)
    (fun βr R => 8 * R ^ (4 : ℝ) * twoLoopLength βr ^ (-(4 * (s - 1)))) 1 1 := by
  intro βr hβr L hL _ β hβ
  have h0 : 0 < βr := by linarith
  have hξ := twoLoopLength_pos h0
  refine ⟨L, le_rfl, ?_, ?_⟩
  · have := twoLoopLength_mono hβr hβ
    rw [one_mul, div_mul_eq_mul_div, le_div_iff₀ hξ]
    gcongr
  · have h1 := phi_le_log_two (Real.exp_pos (-cost s β L))
    have h2 := log_two_sub_le_phi (cost_nonneg (s := s) h0 L)
    rw [famD_eq, famD_eq]
    simp only [← cost_eq h0 L]
    linarith

/-- **The box of side `ξ^s` passes at every large `β`.** -/
theorem fam_lossy {s : ℝ} (hs : 1 < s) : LossyOn (famD s) s := by
  have ht := (tendsto_rpow_atTop (show 0 < s by linarith)).comp tendsto_twoLoopLength
  have ht' := (tendsto_rpow_atTop (show 0 < s - 1 by linarith)).comp tendsto_twoLoopLength
  filter_upwards [ht.eventually_ge_atTop 20, ht'.eventually_ge_atTop 2, eventually_gt_atTop 0]
    with β h20 h2 hβ
  have hξ := twoLoopLength_pos hβ
  simp only [Function.comp] at h20 h2
  set y := twoLoopLength β ^ s with hy
  have hfl := Nat.floor_le (show 0 ≤ y by linarith)
  have hfl' := Nat.lt_floor_add_one y
  have hge : 19 / 20 * y ≤ ⌊y⌋₊ := by linarith
  refine ⟨⌊y⌋₊, Nat.le_floor (by norm_num; linarith), ?_, ?_, hfl⟩
  · have hc : 5 ≤ cost s β ⌊y⌋₊ := by
      have e : twoLoopLength β ^ (-(4 * s)) = (y ^ 4)⁻¹ := by
        rw [Real.rpow_neg hξ.le, hy, ← Real.rpow_natCast, ← Real.rpow_mul hξ.le]
        congr 2; push_cast; ring
      have h4 := pow_le_pow_left₀ (by linarith : 0 ≤ 19 / 20 * y) hge 4
      have hy4 : 0 < y ^ 4 := by positivity
      unfold cost
      rw [e, ← div_eq_mul_inv, le_div_iff₀ hy4]
      nlinarith
    rw [famD_eq]
    refine (phi_le_two_mul (Real.exp_pos _).le).trans ?_
    have h5 : (2.7 : ℝ) ^ 5 ≤ Real.exp 5 := by
      rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
    have h6 : Real.exp (-cost s β ⌊y⌋₊) ≤ ((2.7 : ℝ) ^ 5)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by norm_num) (h5.trans (Real.exp_le_exp.2 hc))
    refine (mul_le_mul_of_nonneg_left h6 (by norm_num)).trans (by norm_num)
  · have e : y = twoLoopLength β ^ (s - 1) * twoLoopLength β := by
      rw [hy, Real.rpow_sub_one hξ.ne']; field_simp
    nlinarith

/-- **No seed at any bounded physical size.** In fact the defect at `L ≤ K ξ` is at least `0.6` for large `β`. -/
theorem fam_large {s : ℝ} (hs : 1 < s) (K : ℝ) (_hK : 0 < K) : ∀ᶠ β in atTop, ∀ L : ℕ,
    (L : ℝ) ≤ K * twoLoopLength β → 0.6 ≤ famD s β L := by
  have hlim : Tendsto (fun β => 8 * K ^ (4 : ℝ) * twoLoopLength β ^ (-(4 * (s - 1)))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show 0 < 4 * (s - 1) by linarith)).comp
      tendsto_twoLoopLength).const_mul (8 * K ^ (4 : ℝ))
  filter_upwards [hlim.eventually_le_const (show (0 : ℝ) < 0.09 by norm_num), eventually_gt_atTop 0]
    with β h1 hβ L hL
  have hξ := twoLoopLength_pos hβ
  have h2 := log_two_sub_le_phi (cost_nonneg (s := s) hβ L)
  have h3 : cost s β L ≤ 8 * K ^ (4 : ℝ) * twoLoopLength β ^ (-(4 * (s - 1))) := by
    rw [cost_eq hβ]
    have : (L : ℝ) / twoLoopLength β ≤ K := (div_le_iff₀ hξ).2 hL
    gcongr
  rw [famD_eq]
  have := Real.log_two_gt_d9
  have h4 := h3.trans h1
  norm_num at h4 this ⊢
  linarith

theorem fam_not_scaling {s : ℝ} (hs : 1 < s) : ¬ ScalingOn (famD s) := by
  rintro ⟨K, β₀, hK, -, H⟩
  obtain ⟨β, h1, h2⟩ := ((fam_large hs K hK).and (eventually_ge_atTop β₀)).exists
  obtain ⟨L, ⟨-, hd⟩, hL⟩ := H β h2
  have := h1 L hL
  norm_num at this hd; linarith

/-- **The condition `4 (s - 1) < α` is sharp**: at `α = 4 (s - 1)` the conclusion can fail, even with the lossy seed
at every large `β` and the full spectral structure. -/
theorem exponent_condition_sharp {s : ℝ} (hs : 1 < s) : ∃ Z : ℝ → ℕ → ℕ → ℕ → ℕ → ℝ,
    (∀ β, 0 < β → SymSpec (Z β)) ∧ LossyOn (fun β => iso (Z β)) s ∧
    ComparisonOn (fun β => iso (Z β))
      (fun βr R => 8 * R ^ (4 : ℝ) * twoLoopLength βr ^ (-(4 * (s - 1)))) 1 1 ∧
    ¬ ScalingOn (fun β => iso (Z β)) :=
  ⟨fam s, fun _ h => fam_symSpec h, fam_lossy hs, fam_comparison s, fam_not_scaling hs⟩

/-- A power of `ξ` is eventually below every power of the coupling. -/
theorem eventually_rpow_le {p κ : ℝ} (hp : 0 < p) :
    ∀ᶠ β in atTop, 8 * twoLoopLength β ^ (-p) ≤ β ^ (-κ) := by
  have hc := c₀_pos
  have h := (tendsto_exp_mul_div_rpow_atTop κ (p * (c₀ / 2)) (by positivity)).eventually_ge_atTop 8
  filter_upwards [h, eventually_exp_le (a := c₀ / 2) (s := 1) (M := 0) one_pos (by linarith),
    eventually_gt_atTop 0] with β h1 h2 hβ
  have hξ := twoLoopLength_pos hβ
  rw [zero_add, Real.rpow_one] at h2
  have h3 : Real.exp (p * (c₀ / 2) * β) ≤ twoLoopLength β ^ p := by
    rw [show p * (c₀ / 2) * β = c₀ / 2 * β * p by ring, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le h2 hp.le
  have hb : 0 < β ^ κ := Real.rpow_pos_of_pos hβ _
  rw [le_div_iff₀ hb] at h1
  rw [Real.rpow_neg hξ.le, Real.rpow_neg hβ.le, ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos hξ _), inv_mul_eq_div, le_div_iff₀ hb]
  linarith

/-- **Errors that are powers of the coupling are never enough** for a box of side `ξ^s`, `s > 1`, whatever
the power `κ`. -/
theorem coupling_errors_insufficient {s : ℝ} (hs : 1 < s) (κ : ℝ) :
    ∃ Z : ℝ → ℕ → ℕ → ℕ → ℕ → ℝ, (∀ β, 0 < β → SymSpec (Z β)) ∧ LossyOn (fun β => iso (Z β)) s ∧
      (∃ b, ComparisonOn (fun β => iso (Z β)) (fun βr R => R ^ (4 : ℝ) * βr ^ (-κ)) b 1) ∧
      ¬ ScalingOn (fun β => iso (Z β)) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (eventually_rpow_le (κ := κ) (show 0 < 4 * (s - 1) by linarith))
  refine ⟨fam s, fun _ h => fam_symSpec h, fam_lossy hs, ⟨max b 1, ?_⟩, fam_not_scaling hs⟩
  intro βr hβr L hL hξL β hβ
  have h0 : 0 < βr := by linarith [(le_max_right b 1).trans hβr]
  have hξ := twoLoopLength_pos h0
  obtain ⟨L', h1, h2, h3⟩ := fam_comparison s βr ((le_max_right _ _).trans hβr) L hL hξL β hβ
  refine ⟨L', h1, h2, h3.trans ?_⟩
  have h4 := mul_le_mul_of_nonneg_left (hb βr ((le_max_left _ _).trans hβr))
    (show 0 ≤ (L / twoLoopLength βr : ℝ) ^ (4 : ℝ) by positivity)
  simp only
  unfold famD
  linarith

/-- **A box of side `ξ^s` passing at every large `β` is not enough**, for any `s > 1`: the physical gap may
shrink to zero with the spacing. So the output of `OneStep` alone does not give T3 by an abstract argument. -/
theorem lossy_everywhere_insufficient {s : ℝ} (hs : 1 < s) : ∃ Z : ℝ → ℕ → ℕ → ℕ → ℕ → ℝ,
    (∀ β, 0 < β → SymSpec (Z β)) ∧ LossyOn (fun β => iso (Z β)) s ∧
    ∀ K, 0 < K → ∀ᶠ β in atTop, ∀ L : ℕ, (L : ℝ) ≤ K * twoLoopLength β → 0.6 ≤ iso (Z β) L :=
  ⟨fam s, fun _ h => fam_symSpec h, fam_lossy hs, fam_large hs⟩

end YangMills.TrackTS

#print axioms YangMills.TrackTS.exponent_condition_sharp
#print axioms YangMills.TrackTS.coupling_errors_insufficient
#print axioms YangMills.TrackTS.lossy_everywhere_insufficient
