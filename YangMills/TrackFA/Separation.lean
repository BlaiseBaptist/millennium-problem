import YangMills.TrackFA.Abelian
import YangMills.TrackF.Groups
import YangMills.TrackE.Z2

/-!
# Track FA, part 3: the vortex free energy at a fixed box, SU(2) against abelian groups

`twistRatio G β L m = Z_twist(m) / Z` on `L × (2L)³` (Track H). For `β ≥ 1`, `L ≥ 2`:

* `twist_cost_eater`: a group with `I J = -J I` has `log twistRatio ≥ -C L⁴ (1 + log β)`.
* `twist_cost_abelian`: an abelian group has `log twistRatio ≤ -4β + C L⁴ (1 + log β)`, if `m 0 = 1`.
* `su2_twist_cost`, `u1_twist_cost`, `z2_twist_cost`: the three cases.
* `su2_vs_abelian`: at a fixed box, `log twistRatio su2 - log twistRatio G → +∞` as `β → ∞`.

**What this is not.** Both bounds have an error proportional to the volume, so they say nothing at the
scales where `TwistOnset` is asked. They locate the first place where the group matters: the classical
energy of a centre vortex is `0` for SU(2) and at least `4β` for ℤ₂ and U(1).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackH YangMills.TrackBI

noncomputable section

namespace YangMills.TrackFA

variable {d : ℕ} {G : UGroup d}

/-! ## Balls have polynomial volume, in every gauge group -/

theorem dG_le [NeZero d] (u : G.carrier) : dG u 1 ≤ 2 * √(d : ℝ) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1 := one_sub_reTr (G := G) u
  have h2 := abs_le.1 (abs_re_trace_div_le u)
  have h3 : dG u 1 ^ 2 ≤ (2 * √(d : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hd.le]
    have e : dG u 1 ^ 2 = 2 * d * (1 - reTrG G u / d) := by rw [h1]; field_simp
    rw [e]
    unfold reTrG
    nlinarith [h2.1]
  exact (pow_le_pow_iff_left₀ (dG_nonneg _ _) (by positivity) two_ne_zero).1 h3

/-- `m(1/√β) ≥ e^{-b} β^{-a}` for `β ≥ 1`, with `a`, `b` depending on the group only. -/
theorem ball_poly [NeZero d] (G : UGroup d) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ β : ℝ, 1 ≤ β →
    0 < TrackE.m G (1 / √β) ∧ -(a * Real.log β + b) ≤ Real.log (TrackE.m G (1 / √β)) := by
  obtain ⟨K, hK1, hK⟩ := m_doubling (G := G)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hsd : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 hd
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2d : 0 ≤ Real.log (2 * √(d : ℝ)) := Real.log_nonneg (by linarith)
  refine ⟨Real.log K / (2 * Real.log 2), Real.log K * (Real.log (2 * √(d : ℝ)) / Real.log 2 + 1),
    by positivity, by positivity, fun β hβ => ?_⟩
  have hs1 : 1 ≤ √β := Real.one_le_sqrt.2 hβ
  set x := 2 * √(d : ℝ) * √β with hx
  have hx1 : 1 ≤ x := by nlinarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx1 (by norm_num : (1 : ℝ) < 2)
  have hr : 0 < 1 / √β := by positivity
  have hfull : TrackE.m G (2 ^ (n + 1) * (1 / √β)) = 1 := by
    have : {u : G.carrier | dG u 1 ≤ 2 ^ (n + 1) * (1 / √β)} = Set.univ := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      have h2 : 2 * √(d : ℝ) ≤ 2 ^ (n + 1) * (1 / √β) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]; exact hn2.le
      exact (dG_le u).trans h2
    unfold TrackE.m
    rw [this]
    simp
  have h3 := m_pow_doubling (G := G) hK (by linarith) (n + 1) hr
  rw [hfull] at h3
  have hKn : 0 < K ^ (n + 1) := by positivity
  have hm : 0 < TrackE.m G (1 / √β) := by
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨hm, ?_⟩
  have h4 := Real.log_le_log one_pos h3
  rw [Real.log_one, Real.log_mul hKn.ne' hm.ne', Real.log_pow] at h4
  have h5 : (n : ℝ) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hn1
    rwa [Real.log_pow] at this
  have h6 : Real.log x = Real.log (2 * √(d : ℝ)) + Real.log β / 2 := by
    rw [hx, Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by linarith)]
  have h7 : (n : ℝ) ≤ Real.log x / Real.log 2 := by rw [le_div_iff₀ hl2]; exact h5
  have h8 : ((n + 1 : ℕ) : ℝ) * Real.log K ≤ (Real.log x / Real.log 2 + 1) * Real.log K := by
    push_cast; exact mul_le_mul_of_nonneg_right (by linarith) hlK
  have e : Real.log K / (2 * Real.log 2) * Real.log β +
      Real.log K * (Real.log (2 * √(d : ℝ)) / Real.log 2 + 1) =
        (Real.log x / Real.log 2 + 1) * Real.log K := by
    rw [h6]; field_simp; ring
  linarith

/-! ## The two bounds on the box of the defect -/

theorem box_ne {L : ℕ} (hL : 2 ≤ L) : ∀ μ, NeZero (TrackH.box L L μ) := fun μ =>
  ⟨by fin_cases μ <;> simp [TrackH.box] <;> omega⟩

theorem log_twistRatio {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) (m : K3) :
    Real.log (twistRatio G β L m) =
      Real.log (Ztw G β (TrackH.box L L) m) - Real.log (ZqG G β (TrackH.box L L)) := by
  unfold twistRatio
  exact Real.log_div (Ztw_pos hβ _ _).ne' (Zq_pos hβ _).ne'

/-- **A group with a twist eater: the vortex costs at most `C L⁴ (1 + log β)`.** -/
theorem twist_cost_eater [NeZero d] (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier)
    {I J : G.carrier} (hIJ : I * J = zc h 1 * (J * I)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 1 ≤ β →
      ∀ L : ℕ, 2 ≤ L → ∀ m : K3,
        -(C * (L : ℝ) ^ 4 * (1 + Real.log β)) ≤ Real.log (twistRatio G β L m) := by
  obtain ⟨C₀, hC₀, hr⟩ := ratio_lower h hIJ
  obtain ⟨a, b, ha, hb, hball⟩ := ball_poly G
  refine ⟨8 * C₀ + 16 * (a + b), by positivity, fun β hβ L hL m => ?_⟩
  haveI := box_ne hL
  obtain ⟨hm, hlog⟩ := hball β hβ
  have h1 := hr β (by linarith) hm (TrackH.box L L)
    (fun μ => by fin_cases μ <;> simp [TrackH.box] <;> omega) m
  rw [log_twistRatio (by linarith)]
  have hV : (Fintype.card (QTorus (TrackH.box L L)) : ℝ) = 8 * (L : ℝ) ^ 4 := by
    rw [card_site]; simp [TrackH.box]; ring
  have hW : (((TrackH.box L L) 2 * (TrackH.box L L) 3 : ℕ) : ℝ) = 4 * (L : ℝ) ^ 2 := by
    simp [TrackH.box]; ring
  rw [hV, hW] at h1
  have hlb : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL24 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL4 : (0 : ℝ) ≤ (L : ℝ) ^ 4 := by positivity
  have hab : a * Real.log β + b ≤ (a + b) * (1 + Real.log β) := by nlinarith
  have hab0 : 0 ≤ (a + b) * (1 + Real.log β) := by positivity
  have h2 : -(16 * (L : ℝ) ^ 2 * (a * Real.log β + b)) ≤
      4 * (4 * (L : ℝ) ^ 2) * Real.log (TrackE.m G (1 / √β)) := by
    nlinarith [sq_nonneg (L : ℝ)]
  have h4 : 16 * (L : ℝ) ^ 2 * (a * Real.log β + b) ≤
      16 * (L : ℝ) ^ 4 * ((a + b) * (1 + Real.log β)) := by
    calc 16 * (L : ℝ) ^ 2 * (a * Real.log β + b)
        ≤ 16 * (L : ℝ) ^ 2 * ((a + b) * (1 + Real.log β)) := by gcongr
      _ ≤ 16 * (L : ℝ) ^ 4 * ((a + b) * (1 + Real.log β)) := by gcongr
  have h5 : C₀ * (8 * (L : ℝ) ^ 4) ≤ 8 * C₀ * (L : ℝ) ^ 4 * (1 + Real.log β) := by
    nlinarith [mul_nonneg (mul_nonneg hC₀ hL4) hlb]
  nlinarith

/-- **An abelian group: the vortex costs at least `4β - C L⁴ (1 + log β)`.** -/
theorem twist_cost_abelian [NeZero d] (hcomm : ∀ a b : G.carrier, a * b = b * a)
    (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) : ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 1 ≤ β →
      ∀ L : ℕ, 2 ≤ L → ∀ m : K3, m 0 = 1 →
        Real.log (twistRatio G β L m) ≤ -(4 * β) + C * (L : ℝ) ^ 4 * (1 + Real.log β) := by
  obtain ⟨a, b, ha, hb, hball⟩ := ball_poly G
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  refine ⟨384 + 28 * (a + b), by positivity, fun β hβ L hL m hm => ?_⟩
  haveI := box_ne hL
  obtain ⟨hball0, hlog⟩ := hball β hβ
  have h1 := ratio_upper_abelian (N := TrackH.box L L) hcomm h hm (by linarith : (0 : ℝ) < β)
    hball0
  rw [log_twistRatio (by linarith)]
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  have hV : (Fintype.card (QTorus (TrackH.box L L)) : ℝ) = 8 * (L : ℝ) ^ 4 := by
    rw [card_site]; simp [TrackH.box]; ring
  have hW : (((TrackH.box L L) 2 * (TrackH.box L L) 3 : ℕ) : ℝ) = 4 * (L : ℝ) ^ 2 := by
    simp [TrackH.box]; ring
  have hn : (((TrackH.box L L) 0 * (TrackH.box L L) 1 : ℕ) : ℝ) = 2 * (L : ℝ) ^ 2 := by
    simp [TrackH.box]; ring
  rw [hV, hW, hn] at h1
  have e4 : β * (2 * (4 * (L : ℝ) ^ 2) / (2 * (L : ℝ) ^ 2)) = 4 * β := by field_simp
  rw [e4] at h1
  have hlb : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hL24 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL4 : (0 : ℝ) ≤ (L : ℝ) ^ 4 := by positivity
  have hab : a * Real.log β + b ≤ (a + b) * (1 + Real.log β) := by nlinarith
  have hab0 : 0 ≤ (a + b) * (1 + Real.log β) := by positivity
  have h48 : 48 / (d : ℝ) * (8 * (L : ℝ) ^ 4) ≤ 384 * (L : ℝ) ^ 4 * (1 + Real.log β) := by
    have : 48 / (d : ℝ) ≤ 48 := div_le_self (by norm_num) hd
    nlinarith [mul_nonneg hL4 hlb]
  have hco : 0 ≤ 3 * (8 * (L : ℝ) ^ 4) + 4 * (L : ℝ) ^ 2 := by positivity
  have h2 : -((3 * (8 * (L : ℝ) ^ 4) + 4 * (L : ℝ) ^ 2) *
      Real.log (TrackE.m G (1 / √β))) ≤
        (3 * (8 * (L : ℝ) ^ 4) + 4 * (L : ℝ) ^ 2) * (a * Real.log β + b) := by
    nlinarith
  have h3 : (3 * (8 * (L : ℝ) ^ 4) + 4 * (L : ℝ) ^ 2) * (a * Real.log β + b) ≤
      28 * (L : ℝ) ^ 4 * ((a + b) * (1 + Real.log β)) := by
    calc (3 * (8 * (L : ℝ) ^ 4) + 4 * (L : ℝ) ^ 2) * (a * Real.log β + b)
        ≤ (3 * (8 * (L : ℝ) ^ 4) + 4 * (L : ℝ) ^ 2) * ((a + b) * (1 + Real.log β)) := by gcongr
      _ ≤ 28 * (L : ℝ) ^ 4 * ((a + b) * (1 + Real.log β)) := by
          refine mul_le_mul_of_nonneg_right ?_ hab0; linarith
  nlinarith

/-! ## The three groups -/

/-- `diag(i, -i)`. -/
def su2I : UGroup.su2.carrier :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    show _ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    · simp [Matrix.det_fin_two]⟩

/-- The rotation `[[0, 1], [-1, 0]]`. -/
def su2J : UGroup.su2.carrier :=
  ⟨!![0, 1; -1, 0], by
    show _ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    · simp [Matrix.det_fin_two]⟩

/-- **SU(2) has a twist eater**: `I J = -J I`. -/
theorem su2_anticommute : su2I * su2J = zc neg_one_mem_su2 1 * (su2J * su2I) := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_zc, Submonoid.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2I, su2J, Matrix.mul_apply, Fin.sum_univ_two]

/-- A group of `1 × 1` matrices is abelian. -/
theorem comm_of_one (G : UGroup 1) (a b : G.carrier) : a * b = b * a := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul]
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  simp [Matrix.mul_apply, mul_comm]

theorem neg_one_mem_z2 : (-1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ z2.carrier := Or.inr rfl

theorem neg_one_mem_u1 : (-1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ TrackF.u1.carrier := by
  show _ ∈ Matrix.unitaryGroup (Fin 1) ℂ
  rw [Matrix.mem_unitaryGroup_iff]
  simp

/-- **SU(2): no classical cost.** -/
theorem su2_twist_cost : ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 1 ≤ β → ∀ L : ℕ, 2 ≤ L → ∀ m : K3,
    -(C * (L : ℝ) ^ 4 * (1 + Real.log β)) ≤ Real.log (twistRatio UGroup.su2 β L m) :=
  twist_cost_eater neg_one_mem_su2 su2_anticommute

/-- **U(1): cost at least `4β`**, up to the same error. -/
theorem u1_twist_cost : ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 1 ≤ β → ∀ L : ℕ, 2 ≤ L → ∀ m : K3, m 0 = 1 →
    Real.log (twistRatio TrackF.u1 β L m) ≤ -(4 * β) + C * (L : ℝ) ^ 4 * (1 + Real.log β) :=
  twist_cost_abelian (comm_of_one _) neg_one_mem_u1

/-- **ℤ₂: cost at least `4β`**, up to the same error. (Track BF has a bound uniform in `L`.) -/
theorem z2_twist_cost : ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 1 ≤ β → ∀ L : ℕ, 2 ≤ L → ∀ m : K3, m 0 = 1 →
    Real.log (twistRatio z2 β L m) ≤ -(4 * β) + C * (L : ℝ) ^ 4 * (1 + Real.log β) :=
  twist_cost_abelian (comm_of_one _) neg_one_mem_z2

/-- **Separation at a fixed box.** For every abelian gauge group `G` containing `-1`:
`Z_twist/Z` for SU(2), divided by `Z_twist/Z` for `G`, tends to infinity with `β`. -/
theorem su2_vs_abelian [NeZero d] (hcomm : ∀ a b : G.carrier, a * b = b * a)
    (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {L : ℕ} (hL : 2 ≤ L) {m : K3}
    (hm : m 0 = 1) :
    Tendsto (fun β : ℝ => Real.log (twistRatio UGroup.su2 β L m) - Real.log (twistRatio G β L m))
      atTop atTop := by
  obtain ⟨C₁, hC₁, h1⟩ := su2_twist_cost
  obtain ⟨C₂, hC₂, h2⟩ := twist_cost_abelian hcomm h
  set c : ℝ := (C₁ + C₂) * (L : ℝ) ^ 4 + 1 with hc
  have hc0 : 0 < c := by positivity
  have hlin : Tendsto (fun β : ℝ => 3 * β - c * Real.log c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
  refine tendsto_atTop_mono' _ ?_ hlin
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
  have a1 := h1 β hβ L hL m
  have a2 := h2 β hβ L hL m hm
  have hlb : 0 ≤ Real.log β := Real.log_nonneg hβ
  -- `c log β ≤ β - c + c log c`
  have hlog : c * Real.log β ≤ β - c + c * Real.log c := by
    have hpos : 0 < β / c := div_pos (by linarith) hc0
    have := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by linarith) hc0.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left this hc0.le
    have e : c * (β / c - 1) = β - c := by field_simp
    rw [e] at h3
    linarith
  have hsum : (C₁ + C₂) * (L : ℝ) ^ 4 * (1 + Real.log β) ≤ c * (1 + Real.log β) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith); rw [hc]; linarith
  nlinarith

end YangMills.TrackFA

#print axioms YangMills.TrackFA.su2_twist_cost
#print axioms YangMills.TrackFA.u1_twist_cost
#print axioms YangMills.TrackFA.z2_twist_cost
#print axioms YangMills.TrackFA.su2_vs_abelian
