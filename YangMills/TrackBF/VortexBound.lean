import YangMills.TrackBF.VortexSymm
import YangMills.TrackJ.Wilson

/-!
# Track BF, vortex part 2: the defect from one twist ratio and the neutral gap

`G` is any gauge group with `-1 ∈ G`. On `L × (2L)³`:

* `vor G β L = 1 - Z_twist/Z` for the unit twist through one temporal plane.
* `ntop G β L`: the largest transfer eigenvalue of the neutral sector, to the power `L`, written
  without choosing eigenvalues as `inf_k Z_0(2^k L)^(1/2^k)`.
* `exc G β L = 1 - ntop / Z_0(L)`: the excited weight of the neutral sector.

`defect_two_sided`: with `p = (1 - p_el)(1 - exc)`, `-log p ≤ D ≤ -2 log p`.
`seedAt_of_vor_exc`: `(3/2) vor + exc ≤ 0.0285` gives the seed.
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.TrackH

namespace YangMills.TrackBF.Vortex

variable {d : ℕ} {G : UGroup d}

variable (G) in
/-- `1 - Z_twist/Z` for the unit twist, on `L × (2L)³`. -/
def vor (β : ℝ) (L : ℕ) : ℝ := 1 - twistRatio G β L (e1 0)

variable (G) in
/-- Top of the neutral sector, to the power `L`. -/
def ntop (β : ℝ) (L : ℕ) : ℝ := ⨅ k : ℕ, Zsec G β (box (2 ^ k * L) L) 0 ^ (((2 ^ k : ℕ) : ℝ)⁻¹)

variable (G) in
/-- Excited weight of the neutral sector. -/
def exc (β : ℝ) (L : ℕ) : ℝ := 1 - ntop G β L / Zsec G β (box L L) 0

theorem chi_e1 (e : K3) (i : Fin 3) : chi e (e1 i) = sgn (e i) := by
  unfold chi e1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- The weight of the fluxes odd in direction `i`. -/
theorem one_sub_twist {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) (i : Fin 3) :
    1 - twistRatio G β L (e1 i) = ∑ e, if e i = 1 then 2 * qsec G β L e else 0 := by
  rw [twistRatio_eq, ← sum_qsec (G := G) hβ L, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [chi_e1]
  rcases zmod2_cases (e i) with h | h <;> rw [h] <;> (simp; try ring)

theorem twist_unit (β : ℝ) {L : ℕ} (hL : 1 ≤ L) (i : Fin 3) :
    twistRatio G β L (e1 i) = twistRatio G β L (e1 0) := by
  unfold twistRatio
  rw [show box L L = ![L, 2 * L, 2 * L, 2 * L] from rfl, Ztw_unit β (by omega) (by omega) i]

section Transfer

variable (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ}
  (hL : 2 ≤ L)
include h hβ hL

/-- **One twist controls all electric fluxes**: `p_el ≤ (3/2)(1 - Z_twist/Z)`. -/
theorem pel_le_vor : pel G β L ≤ 3 / 2 * vor G β L := by
  have h1 : pel G β L = ∑ e ∈ Finset.univ.erase (0 : K3), qsec G β L e :=
    (Alg.sum_erase (o := (0 : K3)) (sum_qsec (G := G) hβ L)).symm
  have h2 : ∑ e ∈ Finset.univ.erase (0 : K3), qsec G β L e ≤
      ∑ e, ∑ i : Fin 3, if e i = 1 then qsec G β L e else 0 := by
    refine (Finset.sum_le_sum fun e he => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun e _ _ => Finset.sum_nonneg fun i _ => ?_)
    · obtain ⟨i, hi⟩ : ∃ i, e i = 1 := by
        by_contra hc
        push Not at hc
        exact Finset.ne_of_mem_erase he (funext fun i => (zmod2_cases (e i)).resolve_right (hc i))
      refine le_trans (by rw [if_pos hi]) (Finset.single_le_sum
        (f := fun i : Fin 3 => if e i = 1 then qsec G β L e else 0) (fun j _ => ?_)
        (Finset.mem_univ i))
      split_ifs
      · exact qsec_nonneg h hβ hL e
      · exact le_rfl
    · split_ifs
      · exact qsec_nonneg h hβ hL e
      · exact le_rfl
  have h3 : ∀ i : Fin 3, 2 * ∑ e, (if e i = 1 then qsec G β L e else 0) = vor G β L := fun i => by
    unfold vor
    rw [← twist_unit β (by omega) i, one_sub_twist hβ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  rw [Finset.sum_comm, Fin.sum_univ_three] at h2
  linarith [h3 0, h3 1, h3 2]

theorem vor_nonneg : 0 ≤ vor G β L := by
  linarith [(twistRatio_mem h hβ hL (e1 0)).2, show vor G β L = 1 - twistRatio G β L (e1 0) from rfl]

theorem vor_le_pel : vor G β L ≤ 2 * pel G β L := by
  have := twistRatio_ge h hβ hL (e1 0); unfold vor; linarith

omit h hL in
theorem ntop_bdd : BddBelow (Set.range fun k : ℕ =>
    Zsec G β (box (2 ^ k * L) L) 0 ^ (((2 ^ k : ℕ) : ℝ)⁻¹)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact Real.rpow_nonneg (Zsec_zero_pos hβ _).le _⟩

/-- Every eigenvalue of every sector is at most the neutral top. -/
theorem sector_le_ntop (e : K3) : ∃ (ι : Type) (μ : ι → ℝ), (∀ i, 0 ≤ μ i) ∧
    (∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (Zsec G β (box t L) e)) ∧
    ∀ i, μ i ^ L ≤ ntop G β L := by
  obtain ⟨ι, μ, h0, hs⟩ := Zsec_family h hβ (b := 2 * L) (c := 2 * L) (f := 2 * L)
    (by omega) (by omega) (by omega) e
  refine ⟨ι, μ, h0, hs, fun i => le_ciInf fun k => ?_⟩
  have hk : 0 < 2 ^ k := pow_pos two_pos k
  have h1 : (μ i ^ L) ^ (2 ^ k) ≤ Zsec G β (box (2 ^ k * L) L) 0 := by
    rw [← pow_mul, mul_comm]
    exact (le_hasSum (hs (2 ^ k * L) (hL.trans (Nat.le_mul_of_pos_left L hk))) i
      fun j _ => pow_nonneg (h0 j) _).trans (Zsec_le_neutral hβ _ e)
  have h2 := Real.rpow_le_rpow (by have := h0 i; positivity) h1
    (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) (2 ^ k)))
  rwa [Real.pow_rpow_inv_natCast (pow_nonneg (h0 i) L) hk.ne'] at h2

theorem ntop_pos : 0 < ntop G β L := by
  obtain ⟨ι, μ, h0, hs, hle⟩ := sector_le_ntop h hβ hL 0
  obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 := hs L hL
    have : (fun i => μ i ^ L) = fun _ => 0 := by
      funext i; rw [hc i, zero_pow (by omega)]
    rw [this] at h1
    exact (Zsec_zero_pos (G := G) hβ (box L L)).ne (hasSum_zero.unique h1)
  exact (pow_pos (lt_of_le_of_ne (h0 i) (Ne.symm hi)) L).trans_le (hle i)

omit h hL in
theorem ntop_le : ntop G β L ≤ Zsec G β (box L L) 0 := by
  have := ciInf_le (ntop_bdd (G := G) hβ (L := L)) 0
  simpa [ntop] using this

omit h hL in
theorem ntop_sq_le (hn : 0 ≤ ntop G β L) : ntop G β L ^ 2 ≤ Zsec G β (box (2 * L) L) 0 := by
  have h1 := ciInf_le (ntop_bdd (G := G) hβ (L := L)) 1
  have h2 := pow_le_pow_left₀ hn h1 2
  have hz := (Zsec_zero_pos (G := G) hβ (box (2 * L) L)).le
  simp only [pow_one] at h2
  rwa [Real.rpow_inv_natCast_pow hz two_ne_zero] at h2

/-- `Z(2L) ≤ top · Z(L)`. -/
theorem Zq_double_le : ZqG G β (box (2 * L) L) ≤ ntop G β L * ZqG G β (box L L) := by
  rw [← sum_Zsec, ← sum_Zsec, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  obtain ⟨ι, μ, h0, hs, hle⟩ := sector_le_ntop h hβ hL e
  refine hasSum_le (fun i => ?_) (hs (2 * L) (by omega)) ((hs L hL).mul_left (ntop G β L))
  rw [two_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (hle i) (pow_nonneg (h0 i) L)

theorem exc_mem : 0 ≤ exc G β L ∧ exc G β L < 1 := by
  have hz := Zsec_zero_pos (G := G) hβ (box L L)
  have h1 := (div_le_one hz).2 (ntop_le (G := G) hβ)
  have h2 := div_pos (ntop_pos h hβ hL) hz
  unfold exc
  constructor <;> linarith

omit h hL in
theorem weight_eq : (1 - pel G β L) * (1 - exc G β L) = ntop G β L / ZqG G β (box L L) := by
  have h1 := (Zsec_zero_pos (G := G) hβ (box L L)).ne'
  have h2 := (Zq_pos (G := G) hβ (box L L)).ne'
  unfold pel exc qsec
  field_simp
  ring

/-- **The defect is `-log p` up to a factor 2**, `p = (1 - p_el)(1 - exc)` the weight of the vacuum. -/
theorem defect_two_sided :
    -Real.log ((1 - pel G β L) * (1 - exc G β L)) ≤ defect G β L ∧
      defect G β L ≤ -(2 * Real.log ((1 - pel G β L) * (1 - exc G β L))) := by
  have hz := Zq_pos (G := G) hβ (box L L)
  have hz2 := Zq_pos (G := G) hβ (box (2 * L) L)
  have hn := ntop_pos h hβ hL
  have hd : defect G β L = 2 * Real.log (ZqG G β (box L L)) - Real.log (ZqG G β (box (2 * L) L)) :=
    rfl
  rw [weight_eq hβ, Real.log_div hn.ne' hz.ne', hd]
  constructor
  · have := Real.log_le_log hz2 (Zq_double_le h hβ hL)
    rw [Real.log_mul hn.ne' hz.ne'] at this
    linarith
  · have h1 : ntop G β L ^ 2 ≤ ZqG G β (box (2 * L) L) := (ntop_sq_le hβ hn.le).trans (by
      rw [← sum_Zsec]
      exact Finset.single_le_sum (fun e _ => Zsec_nonneg h hβ (by omega) (by omega) (by omega)
        (by omega) e) (Finset.mem_univ (0 : K3)))
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at this
    push_cast at this
    linarith

/-- **Upper bound from one twist ratio and the neutral gap.** -/
theorem defect_le_vor_exc (hv : 3 / 2 * vor G β L < 1) :
    defect G β L ≤ -(2 * Real.log ((1 - 3 / 2 * vor G β L) * (1 - exc G β L))) := by
  have hx := (exc_mem h hβ hL).2
  have h1 : (1 - 3 / 2 * vor G β L) * (1 - exc G β L) ≤ (1 - pel G β L) * (1 - exc G β L) :=
    mul_le_mul_of_nonneg_right (by linarith [pel_le_vor h hβ hL]) (by linarith)
  have := Real.log_le_log (mul_pos (by linarith) (by linarith)) h1
  linarith [(defect_two_sided h hβ hL).2]

theorem defect_le_058 (hv : 3 / 2 * vor G β L + exc G β L ≤ 0.0285) : defect G β L ≤ 0.058 := by
  have h0 := vor_nonneg h hβ hL
  obtain ⟨hx0, hx1⟩ := exc_mem h hβ hL
  refine (defect_le_vor_exc h hβ hL (by linarith)).trans ?_
  have h1 : (0.9715 : ℝ) ≤ (1 - 3 / 2 * vor G β L) * (1 - exc G β L) := by nlinarith
  have h2 : Real.exp (-0.029) ≤ 0.9715 := by
    rw [Real.exp_neg]
    have : (1.02942 : ℝ) ≤ Real.exp 0.029 := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := 0.029) (by norm_num) 3)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    calc (Real.exp 0.029)⁻¹ ≤ (1.02942 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
      _ ≤ _ := by norm_num
  have h3 := (Real.le_log_iff_exp_le (by linarith)).2 (h2.trans h1)
  linarith

/-- Conversely the seed bound forces both to be small. -/
theorem vor_exc_of_defect (hD : defect G β L ≤ 0.058) :
    vor G β L ≤ 0.0582 ∧ exc G β L ≤ 0.0564 := by
  have h1 := (necessary_of_defect h hβ hL hD).2
  have h2 := vor_le_pel h hβ hL
  obtain ⟨hx0, hx1⟩ := exc_mem h hβ hL
  have hp0 : 0 ≤ pel G β L := by linarith [vor_nonneg h hβ hL]
  refine ⟨by linarith, ?_⟩
  have hw : 0 < (1 - pel G β L) * (1 - exc G β L) := mul_pos (by linarith) (by linarith)
  have h3 : -0.058 ≤ Real.log ((1 - pel G β L) * (1 - exc G β L)) := by
    linarith [(defect_two_sided h hβ hL).1]
  have h4 := (Real.le_log_iff_exp_le hw).1 h3
  have h5 := Alg.exp_neg_058
  nlinarith

end Transfer

/-- **Seed from the twist ratio and the neutral gap.** Both smallness conditions are hypotheses. -/
theorem seedAt_of_vor_exc (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β)
    {L : ℕ} (hL : 256 ≤ L) (hv : 3 / 2 * vor G β L + exc G β L ≤ 0.0285) : SeedAt G β L :=
  ⟨hL, defect_le_058 h hβ (by omega) hv⟩

end YangMills.TrackBF.Vortex

#print axioms YangMills.TrackBF.Vortex.pel_le_vor
#print axioms YangMills.TrackBF.Vortex.defect_two_sided
#print axioms YangMills.TrackBF.Vortex.seedAt_of_vor_exc
#print axioms YangMills.TrackBF.Vortex.vor_exc_of_defect
