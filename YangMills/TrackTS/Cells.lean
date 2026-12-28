import YangMills.TrackTS.Sharp
import YangMills.TrackG.Reduction

/-!
# Track TS, part 4: the renormalization-group form, and decimation with a smaller box

* `carry_of_perCell`: closeness of blocked densities (Track G) with an error `c ξ^(-α)` per block gives `Carry`. The
  hypothesis `PerCell` is open; it says nothing about the size of any defect.
* `cells_blow_up`: at a rate `A log 2 > c₀` the reference box has so many blocks that an error `βr^(-κ)` per block adds up to
  something unbounded, for every `κ`.
* `su2ScalingSeed_of_orbit`: a decimation with `2^N L₀ ≤ K ξ` gives T3 with NO comparison of spacings.
* `su2ScalingSeed_of_polyOrbit`: with `2^N L₀ ≤ β^p ξ`, a comparison with error `C (L/ξ)⁴ βr^(-κ)`, `κ > 4 p`, is enough.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMills.TrackME YangMills.TrackF
  YangMills.TrackG

namespace YangMills.TrackTS

/-- **OPEN (ultraviolet).** The Wilson measures at `βr` and at every large `β`, blocked to the same block torus with
block size of order `ξ`, have close densities, with an error `c ξ(βr)^(-α)` per block. -/
def PerCell (κ : KernelFamily) (c α s A : ℝ) (L₀ : ℕ) : Prop :=
  ∃ᶠ βr in atTop, ∃ (Rr M : ℕ) (_ : NeZero Rr) (_ : NeZero M), Rr * M = side A L₀ βr ∧
    twoLoopLength βr ≤ s * Rr ∧ ∃ t : ℝ, 0 < t ∧ ∀ᶠ β in atTop, ∃ (R : ℕ) (_ : NeZero R) (v : ℝ),
      8 ≤ R * M ∧ (R : ℝ) ≤ t * twoLoopLength β ∧
      BlockedClose κ β βr R Rr (tall M) (v * (8 * (M : ℝ) ^ 4))
        (c * (M : ℝ) ^ 4 * twoLoopLength βr ^ (-α)) (c * (M : ℝ) ^ 4 * twoLoopLength βr ^ (-α)) ∧
      BlockedClose κ β βr R Rr (cube M) (v * (16 * (M : ℝ) ^ 4))
        (c * (M : ℝ) ^ 4 * twoLoopLength βr ^ (-α)) (c * (M : ℝ) ^ 4 * twoLoopLength βr ^ (-α))

/-- **An error of a power of the spacing per block gives `Carry`.** -/
theorem carry_of_perCell {κ : KernelFamily} (hκ : κ.Markov) {c α s A e : ℝ} {L₀ : ℕ} (hL₀ : 1 ≤ L₀)
    (hc : 0 ≤ c) (hs : 0 < s) (he : 0 < e) (hlo : c₀ < A * Real.log 2)
    (hhi : A * Real.log 2 < (1 + α / 4) * c₀) (h : PerCell κ c α s A L₀) :
    Carry UGroup.su2 A L₀ e := by
  have hlim := tendsto_box_error hL₀ (show 0 ≤ c * s ^ 4 by positivity) hlo hhi
  refine (h.and_eventually ((hlim.eventually_le_const (show 0 < min (e / 9) (1 / 2) by
    positivity)).and (eventually_gt_atTop 0))).mono ?_
  rintro βr ⟨⟨Rr, M, _, _, hbox, hRr, t, ht, H⟩, herr, h0⟩
  have hξ := twoLoopLength_pos h0
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  set η := c * (M : ℝ) ^ 4 * twoLoopLength βr ^ (-α) with hη
  have hηle : η ≤ min (e / 9) (1 / 2) := by
    refine le_trans ?_ herr
    have h1 : (M : ℝ) ≤ s * (side A L₀ βr / twoLoopLength βr) := by
      rw [mul_div_assoc', le_div_iff₀ hξ, ← hbox]; push_cast; nlinarith
    have h2 : (M : ℝ) ^ 4 ≤ s ^ 4 * (side A L₀ βr / twoLoopLength βr) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← mul_pow]
      exact pow_le_pow_left₀ hM.le h1 4
    have h3 : 0 ≤ twoLoopLength βr ^ (-α) := Real.rpow_nonneg hξ.le _
    calc η ≤ c * (s ^ 4 * (side A L₀ βr / twoLoopLength βr) ^ (4 : ℝ)) *
          twoLoopLength βr ^ (-α) := by rw [hη]; gcongr
      _ = _ := by ring
  refine ⟨t * M, by positivity, ?_⟩
  filter_upwards [H, eventually_gt_atTop 0] with β ⟨R, _, v, h8, hR, a1, a2⟩ hβ
  refine ⟨R * M, h8, by push_cast; nlinarith, le_trans ?_ (le_max_left _ _)⟩
  have := (abs_le.1 (defect_transfer hκ hβ.le h0.le (hηle.trans (min_le_right _ _)) a1 a2)).2
  have h9 := hηle.trans (min_le_left _ _)
  rw [← hbox]; linarith

/-- **The number of blocks beats every power of the coupling** when `A log 2 > c₀`. -/
theorem cells_blow_up {A : ℝ} {L₀ : ℕ} (hL₀ : 1 ≤ L₀) (hlo : c₀ < A * Real.log 2) (κ : ℝ) :
    Tendsto (fun β => (side A L₀ β / twoLoopLength β) ^ (4 : ℝ) * β ^ (-κ)) atTop atTop := by
  obtain ⟨a, ha1, ha2⟩ := exists_between hlo
  have hg : 0 < A * Real.log 2 - a := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := pos_of_mul_pos_left (c₀_pos.trans hlo) hl2.le
  refine tendsto_atTop_mono' _ ?_
    (tendsto_exp_mul_div_rpow_atTop κ (4 * (A * Real.log 2 - a)) (by positivity))
  filter_upwards [eventually_le_exp (M := Real.log 2) ha1, eventually_gt_atTop 0] with β h1 hβ
  have hξ := twoLoopLength_pos hβ
  have hfl' := Nat.lt_floor_add_one (A * β)
  have hS : Real.exp (A * β * Real.log 2 - Real.log 2) ≤ side A L₀ β := by
    unfold side
    rw [Nat.cast_mul, two_pow_floor]
    refine le_trans (Real.exp_le_exp.2 ?_)
      (le_mul_of_one_le_right (Real.exp_pos _).le (by exact_mod_cast hL₀))
    nlinarith
  have h2 : Real.exp ((A * Real.log 2 - a) * β) ≤ side A L₀ β / twoLoopLength β := by
    rw [le_div_iff₀ hξ]
    calc _ ≤ Real.exp ((A * Real.log 2 - a) * β) * Real.exp (a * β - Real.log 2) := by gcongr
      _ = Real.exp (A * β * Real.log 2 - Real.log 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := hS
  have h3 : Real.exp (4 * (A * Real.log 2 - a) * β) ≤ (side A L₀ β / twoLoopLength β) ^ (4 : ℝ) := by
    rw [show 4 * (A * Real.log 2 - a) * β = (A * Real.log 2 - a) * β * 4 by ring, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le h2 (by norm_num)
  rw [Real.rpow_neg hβ.le, ← div_eq_mul_inv]
  gcongr

/-! ## Decimation with a smaller box -/

/-- **OPEN.** `OneStep` for any sequence of plaquette weights `f β n` and any number of steps `N β`. -/
def OrbitStep (f : ℝ → ℕ → UGroup.su2.carrier → ℝ) (N : ℝ → ℕ) (δ : ℝ) (L₀ : ℕ) : Prop :=
  ∀ᶠ β in atTop, ∀ n m, n + m + 1 ≤ N β → defectW UGroup.su2 (f β n) (2 ^ (m + 1) * L₀) ≤
    max (defectW UGroup.su2 (f β (n + 1)) (2 ^ m * L₀)) δ

/-- The last weight is at strong coupling (one-link analysis; proved for the usual flow in Track SF). -/
def OrbitEnd (f : ℝ → ℕ → UGroup.su2.carrier → ℝ) (N : ℝ → ℕ) (ε : ℝ) (L₀ : ℕ) : Prop :=
  ∀ᶠ β in atTop, defectW UGroup.su2 (f β (N β)) L₀ ≤ ε

theorem orbit_defect {f : ℝ → ℕ → UGroup.su2.carrier → ℝ} {N : ℝ → ℕ} {δ ε : ℝ} {L₀ : ℕ}
    (h0 : ∀ β, f β 0 = wilsonW UGroup.su2 β) (h1 : OrbitStep f N δ L₀) (h2 : OrbitEnd f N ε L₀) :
    ∀ᶠ β in atTop, defect UGroup.su2 β (2 ^ N β * L₀) ≤ max ε δ := by
  filter_upwards [h1, h2] with β a1 a2
  have h := telescope (W := fun n L => defectW UGroup.su2 (f β n) L) (N := N β) a1 (N β) 0 (by omega)
  rw [← defectW_wilson, ← h0 β]
  exact h.trans (max_le_max_right _ a2)

/-- **No comparison of spacings is needed** if the decimation follows the two-loop length up to a constant. -/
theorem su2ScalingSeed_of_orbit {f : ℝ → ℕ → UGroup.su2.carrier → ℝ} {N : ℝ → ℕ} {δ ε K : ℝ}
    {L₀ : ℕ} (hL₀ : 8 ≤ L₀) (hK : 0 < K) (hδ : δ ≤ 0.0385) (hε : ε ≤ 0.0385)
    (h0 : ∀ β, f β 0 = wilsonW UGroup.su2 β)
    (hsize : ∀ᶠ β in atTop, ((2 ^ N β * L₀ : ℕ) : ℝ) ≤ K * twoLoopLength β)
    (h1 : OrbitStep f N δ L₀) (h2 : OrbitEnd f N ε L₀) : SU2ScalingSeed := by
  refine su2ScalingSeed_of_eventually hK ?_
  filter_upwards [orbit_defect h0 h1 h2, hsize] with β hd hs
  exact ⟨_, hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity)), hs, hd.trans (max_le hε hδ)⟩

/-- **OPEN (ultraviolet).** The two-spacing comparison with an error that is only a power of the coupling. -/
def CouplingSpacing (C κ b K : ℝ) : Prop :=
  ComparisonOn (defect UGroup.su2) (fun βr R => C * R ^ (4 : ℝ) * βr ^ (-κ)) b K

/-- **T3 with coupling-power errors**, if the box is at most `β^p ξ` and `4 p < κ`. -/
theorem su2ScalingSeed_of_poly {C κ b K p : ℝ} (hC : 0 ≤ C) (hK : 0 < K) (hp : 4 * p < κ)
    (h : CouplingSpacing C κ b K)
    (hbox : ∃ᶠ β in atTop, ∃ L : ℕ, 8 ≤ L ∧ defect UGroup.su2 β L ≤ 0.02 ∧ twoLoopLength β ≤ L ∧
      (L : ℝ) ≤ β ^ p * twoLoopLength β) : SU2ScalingSeed := by
  have hlim : Tendsto (fun β : ℝ => C * β ^ (-(κ - 4 * p))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.2 hp)).const_mul C
  obtain ⟨βr, ⟨L, hL, hd, hξL, hLs⟩, hsmall, hb, h0⟩ := (hbox.and_eventually
    ((hlim.eventually_le_const (show (0 : ℝ) < 0.0185 by norm_num)).and
      ((eventually_ge_atTop b).and (eventually_gt_atTop 0)))).exists
  have hξ := twoLoopLength_pos h0
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine su2ScalingSeed_of_eventually (K := K * (L / twoLoopLength βr)) (by positivity) ?_
  filter_upwards [eventually_ge_atTop βr] with β hβ
  obtain ⟨L', h1, h2, h3⟩ := h βr hb L hL hξL β hβ
  refine ⟨L', hL.trans h1, h2, h3.trans ?_⟩
  have h4 : (L / twoLoopLength βr : ℝ) ^ (4 : ℝ) ≤ βr ^ (4 * p) := by
    rw [mul_comm 4, Real.rpow_mul h0.le]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hξ).2 hLs) (by norm_num)
  have h5 : C * (L / twoLoopLength βr) ^ (4 : ℝ) * βr ^ (-κ) ≤ C * βr ^ (-(κ - 4 * p)) := by
    rw [show -(κ - 4 * p) = 4 * p + -κ by ring, Real.rpow_add h0, ← mul_assoc]
    gcongr
  simp only
  linarith

/-- The same from a decimation whose box is at most `β^p ξ`. -/
theorem su2ScalingSeed_of_polyOrbit {f : ℝ → ℕ → UGroup.su2.carrier → ℝ} {N : ℝ → ℕ}
    {δ ε C κ b K p : ℝ} {L₀ : ℕ} (hL₀ : 8 ≤ L₀) (hC : 0 ≤ C) (hK : 0 < K) (hp : 4 * p < κ)
    (hδ : δ ≤ 0.02) (hε : ε ≤ 0.02) (h0 : ∀ β, f β 0 = wilsonW UGroup.su2 β)
    (hsize : ∀ᶠ β in atTop, twoLoopLength β ≤ ((2 ^ N β * L₀ : ℕ) : ℝ) ∧
      ((2 ^ N β * L₀ : ℕ) : ℝ) ≤ β ^ p * twoLoopLength β)
    (h1 : OrbitStep f N δ L₀) (h2 : OrbitEnd f N ε L₀) (h3 : CouplingSpacing C κ b K) :
    SU2ScalingSeed := by
  refine su2ScalingSeed_of_poly hC hK hp h3 (Eventually.frequently ?_)
  filter_upwards [orbit_defect h0 h1 h2, hsize] with β hd hs
  exact ⟨_, hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity)), hd.trans (max_le hε hδ), hs.1, hs.2⟩

end YangMills.TrackTS

#print axioms YangMills.TrackTS.carry_of_perCell
#print axioms YangMills.TrackTS.cells_blow_up
#print axioms YangMills.TrackTS.su2ScalingSeed_of_orbit
#print axioms YangMills.TrackTS.su2ScalingSeed_of_polyOrbit
