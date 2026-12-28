import YangMills.TrackBH.Ladder
import YangMills.TrackBH.Region
import YangMills.TrackJ.FirstOrder

/-!
# Track BH, part 3: compactness, and what NFP does and does not follow from

* `exists_nfp_iff`: a uniform NFP is equivalent to `u' < u` for every continuum limit pair.
* `nfp_purity`: the purity theorem gives NFP on `[0.058, 0.0585]`, for every gauge group.
* `wilsonLike_not_nfp`: the shared properties of Wilson theories do not give NFP for `U ≥ log 2`.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A

namespace YangMills.TrackBH

variable {d : ℕ}

theorem defect_eq_iso (G : UGroup d) (β : ℝ) (L : ℕ) :
    defect G β L = iso (TrackJ.wilsonZ G β) L := rfl

theorem defect_nonneg (G : UGroup d) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L) :
    0 ≤ defect G β L := iso_nonneg (TrackJ.wilsonZ_symSpec G hβ) hL

/-- `defect(2L) ≤ 27 defect(L)` for every gauge group, `β ≥ 0` and `L ≥ 2`. -/
theorem defect_double_le (G : UGroup d) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L) :
    defect G β (2 * L) ≤ 27 * defect G β L := iso_double_le (TrackJ.wilsonZ_symSpec G hβ) hL

/-- `(u, u')` is a continuum limit pair of the step-scaling sets over `[0.058, U]`: a limit of
`(uₙ, uₙ')` with `uₙ' ∈ Σ(uₙ, Lₙ)`, `uₙ ∈ [0.058, U]` and `Lₙ → ∞`. The inputs `uₙ` may vary. -/
def LimitPair (G : UGroup d) (b U u u' : ℝ) : Prop :=
  ∃ (L : ℕ → ℕ) (v v' : ℕ → ℝ), Tendsto L atTop atTop ∧
    (∀ n, 0.058 ≤ v n ∧ v n ≤ U ∧ v' n ∈ stepSet G b (v n) (L n)) ∧
    Tendsto v atTop (𝓝 u) ∧ Tendsto v' atTop (𝓝 u')

/-- **Compactness.** NFP holds with some `η > 0` and `L₀` iff every limit pair has `u' < u`. -/
theorem exists_nfp_iff (G : UGroup d) (b U : ℝ) :
    (∃ η L₀, 0 < η ∧ NFP G U η L₀ b) ↔ ∀ u u', LimitPair G b U u u' → u' < u := by
  constructor
  · rintro ⟨η, L₀, hη, h⟩ u u' ⟨L, v, v', hL, hv, h1, h2⟩
    have := le_of_tendsto_of_tendsto h2 (h1.sub_const η) (by
      filter_upwards [hL.eventually_ge_atTop L₀] with n hn
      exact h _ hn _ (hv n).1 (hv n).2.1 _ (hv n).2.2)
    linarith
  · intro h
    by_contra hc
    have hbad : ∀ n : ℕ, ∃ (L : ℕ) (v v' : ℝ), n + 2 ≤ L ∧ (0.058 ≤ v ∧ v ≤ U ∧ v' ∈ stepSet G b v L) ∧
        v - 1 / ((n : ℝ) + 1) < v' := by
      intro n
      by_contra hn
      refine hc ⟨1 / ((n : ℝ) + 1), n + 2, by positivity, fun L hL v h1 h2 v' h3 => ?_⟩
      by_contra h4
      exact hn ⟨L, v, v', hL, ⟨h1, h2, h3⟩, not_le.1 h4⟩
    choose L v v' hL hv hlt using hbad
    have hmem : ∀ n, (v n, v' n) ∈ Set.Icc (0.058 : ℝ) U ×ˢ Set.Icc 0 (27 * U) := by
      intro n
      obtain ⟨h1, h2, β, -, hβ, h3, h4⟩ := hv n
      have hL2 : 2 ≤ L n := by have := hL n; omega
      refine ⟨⟨h1, h2⟩, ?_, ?_⟩
      · show 0 ≤ v' n
        rw [← h4]; exact defect_nonneg G hβ (by omega)
      · show v' n ≤ 27 * U
        rw [← h4]
        have := defect_double_le G hβ hL2
        rw [h3] at this; linarith
    obtain ⟨⟨u, u'⟩, -, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmem
    have l1 : Tendsto (v ∘ φ) atTop (𝓝 u) := (continuous_fst.tendsto _).comp hlim
    have l2 : Tendsto (v' ∘ φ) atTop (𝓝 u') := (continuous_snd.tendsto _).comp hlim
    have hL' : Tendsto (L ∘ φ) atTop atTop :=
      (tendsto_atTop_mono (fun n => show n ≤ L n by have := hL n; omega) tendsto_id).comp hφ.tendsto_atTop
    have h0 := h u u' ⟨L ∘ φ, v ∘ φ, v' ∘ φ, hL', fun n => hv (φ n), l1, l2⟩
    have l3 : Tendsto (fun n => v (φ n) - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (u - 0)) :=
      l1.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    have := le_of_tendsto_of_tendsto' l3 l2 fun n => (hlt (φ n)).le
    linarith

/-- **T3 from the continuum statement and UV.** Both hypotheses are open. -/
theorem su2ScalingSeed_of_limitPairs_uv {b U K β₀ : ℝ} (hK : 0 < K)
    (hσ : ∀ u u', LimitPair UGroup.su2 b U u u' → u' < u) (huv : UV U K β₀) : SU2ScalingSeed := by
  obtain ⟨η, L₀, hη, h⟩ := (exists_nfp_iff UGroup.su2 b U).2 hσ
  exact su2ScalingSeed_of_nfp_uv hη hK h huv

/-! ## What purity alone gives -/

lemma exp_bound : Real.exp 3.4912 ≤ 32.84 := by
  have h1 := Real.exp_one_lt_d9
  have h3 : Real.exp 3 ≤ 2.7182818286 ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1.le 3
  have h4 := Real.exp_bound' (x := 0.4912) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h4
  rw [show (3.4912 : ℝ) = 3 + 0.4912 by norm_num, Real.exp_add]
  have h5 : Real.exp 0.4912 ≤ 1.6343 := by norm_num at h4 ⊢; linarith
  calc _ ≤ (2.7182818286 : ℝ) ^ 3 * 1.6343 := mul_le_mul h3 h5 (Real.exp_pos _).le (by norm_num)
    _ ≤ _ := by norm_num

/-- `SymSpec` alone: for `L ≥ 1024`, a defect in `[0.058, 0.0585]` drops by `1/5000` at `2L`. -/
theorem iso_drop {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (hZ : Syl.SymSpec Z) {L : ℕ} (hL : 1024 ≤ L)
    (h1 : 0.058 ≤ iso Z L) (h2 : iso Z L ≤ 0.0585) : iso Z (2 * L) ≤ iso Z L - 1 / 5000 := by
  have hS := hZ.spec (2 * L) (2 * L) (2 * L) (by omega) (by omega) (by omega)
  have hphi : (0.0585 : ℝ) ≤ Syl.phi 0.0302 := by
    have a := Real.le_log_one_add_of_nonneg (x := 0.0302) (by norm_num)
    have b := Real.log_le_sub_one_of_pos (x := 1 + 0.0302 ^ 2) (by norm_num)
    unfold Syl.phi; norm_num at a b ⊢; linarith
  obtain ⟨hhalf, hr⟩ := hS.of_A_le (by omega) (by norm_num) (by norm_num) (h2.trans hphi)
  have hAeq := hS.A_eq_phi (by omega) hhalf.le
  have hr0 := Syl.rho_nonneg (hS.P_le_one (by omega : 2 ≤ L))
  have hAeq' : iso Z L = Syl.phi (Syl.rho (Syl.Pf (fun t => Z t (2 * L) (2 * L) (2 * L)) L)) := hAeq
  set r := Syl.rho (Syl.Pf (fun t => Z t (2 * L) (2 * L) (2 * L)) L)
  have hr1 : 0.029 ≤ r := by
    have := Syl.phi_le_two_mul hr0
    rw [← hAeq'] at this; linarith
  have hrp : 0 < r := by linarith
  have hL0 : (1024 : ℝ) ≤ L := by exact_mod_cast hL
  have hq : TrackX.q0 = 3.486 := rfl
  have hB : r ≤ Real.exp (-(TrackX.q0 + TrackX.q0 / L)) := by
    have e : TrackX.q0 + TrackX.q0 / L ≤ 3.4912 := by
      have : TrackX.q0 / L ≤ TrackX.q0 / 1024 :=
        div_le_div_of_nonneg_left (by rw [hq]; norm_num) (by norm_num) hL0
      rw [hq] at this ⊢; norm_num at this ⊢; linarith
    refine hr.trans (le_trans ?_ (Real.exp_le_exp.2 (neg_le_neg e)))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    nlinarith [exp_bound]
  have hd := TrackX.defect_doubling TrackX.barrier_q0 hZ (by omega) hrp hB hAeq'.le
  have hθ : r ^ 2 * Real.exp (TrackX.q0 + 3 * TrackX.q0 / (2 * L)) ≤ 0.992 * r := by
    have e : TrackX.q0 + 3 * TrackX.q0 / (2 * L) ≤ 3.4912 := by
      have : 3 * TrackX.q0 / (2 * L) ≤ 3 * TrackX.q0 / (2 * 1024) :=
        div_le_div_of_nonneg_left (by rw [hq]; norm_num) (by norm_num) (by linarith)
      rw [hq] at this ⊢; norm_num at this ⊢; linarith
    have e2 := (Real.exp_le_exp.2 e).trans exp_bound
    calc r ^ 2 * Real.exp (TrackX.q0 + 3 * TrackX.q0 / (2 * L)) ≤ r ^ 2 * 32.84 :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ ≤ _ := by nlinarith
  have hy : iso Z (2 * L) ≤ Syl.phi (0.992 * r) :=
    hd.trans (Syl.phi_mono (by positivity) hθ (by linarith))
  refine hy.trans ?_
  rw [hAeq']
  unfold Syl.phi
  have l1 : 0.008 * r / (1 + r) ≤ Real.log (1 + r) - Real.log (1 + 0.992 * r) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
    field_simp; ring
  have l2 : Real.log (1 + r ^ 2) - Real.log (1 + (0.992 * r) ^ 2) ≤ 0.016 * r ^ 2 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (sq_nonneg (0.992 * r))]
  have l3 : 0.0077 * r ≤ 0.008 * r / (1 + r) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  nlinarith

/-- **NFP holds on `[0.058, 0.0585]` for every gauge group** (purity, not dynamics). -/
theorem nfp_purity (G : UGroup d) : NFP G 0.0585 (1 / 5000) 1024 0 := by
  rw [nfp_iff_forall]
  intro L hL β _ hβ h1 h2
  exact iso_drop (TrackJ.wilsonZ_symSpec G hβ) hL h1 h2

/-! ## What the shared structure of Wilson theories does not give -/

/-- NFP for an abstract coupling-dependent family. At `wilsonZ G` it is `NFP G`. -/
def NFPOf (Z : TrackJ.Family) (U η : ℝ) (L₀ : ℕ) : Prop :=
  ∀ L, L₀ ≤ L → ∀ β, 0 ≤ β → 0.058 ≤ TrackJ.defectOf Z β L → TrackJ.defectOf Z β L ≤ U →
    TrackJ.defectOf Z β (2 * L) ≤ TrackJ.defectOf Z β L - η

theorem nfpOf_wilsonZ (G : UGroup d) (U η : ℝ) (L₀ : ℕ) :
    NFPOf (TrackJ.wilsonZ G) U η L₀ ↔ NFP G U η L₀ 0 := by
  rw [nfp_iff_forall]
  exact ⟨fun h L hL β _ hβ => h L hL β hβ, fun h L hL β hβ => h L hL β hβ hβ⟩

/-- **`WilsonLike` does not imply NFP for any `U ≥ log 2`**: Track J's first-order family has the
fixed point `log 2`, although it has the seed on `[0, B]`. -/
theorem wilsonLike_not_nfp (B : ℝ) : ∃ Z : TrackJ.Family, TrackJ.WilsonLike Z ∧
    (∀ β, 0 ≤ β → β ≤ B → ∀ L, 256 ≤ L → TrackJ.SeedAtOf Z β L) ∧
    ∀ U η L₀, Real.log 2 ≤ U → 0 < η → ¬ NFPOf Z U η L₀ := by
  obtain ⟨Z, hZ, hB, β, -, hβ, hlog⟩ := TrackJ.FirstOrder.exists_wilsonLike_not_allCouplings B
  refine ⟨Z, hZ, hB, fun U η L₀ hU hη h => ?_⟩
  have h2 := h (L₀ + 1) (by omega) β hβ
  rw [hlog _ (by omega), hlog _ (by omega)] at h2
  have := h2 (by have := Real.log_two_gt_d9; norm_num at this ⊢; linarith) hU
  linarith

end YangMills.TrackBH

#print axioms YangMills.TrackBH.defect_double_le
#print axioms YangMills.TrackBH.exists_nfp_iff
#print axioms YangMills.TrackBH.su2ScalingSeed_of_limitPairs_uv
#print axioms YangMills.TrackBH.nfp_purity
#print axioms YangMills.TrackBH.wilsonLike_not_nfp
