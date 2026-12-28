import YangMills.TrackE.SpectralLower

/-!
# Track E: Haar measure of small balls in a matrix group

`fr` is the Frobenius norm and `m G r` the Haar measure of `{u | fr (u - 1) ≤ r}`.

* `haar_near_le`: any set `{u | fr (u - A) ≤ r}` has measure at most `m (2r)`.
* `m_doubling`: `m (2r) ≤ K m r` with `K` independent of `r > 0`.
* `singleLink_le`: `J β ≤ C m (1/√β)` for `β > 0`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackE

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

variable {d : ℕ}

/-- Matrices as a Euclidean space. -/
def toE (A : Matrix (Fin d) (Fin d) ℂ) : EuclideanSpace ℂ (Fin d × Fin d) :=
  WithLp.toLp 2 fun p => A p.1 p.2

/-- Frobenius norm. -/
def fr (A : Matrix (Fin d) (Fin d) ℂ) : ℝ := ‖toE A‖

theorem toE_sub (A B : Matrix (Fin d) (Fin d) ℂ) : toE (A - B) = toE A - toE B := rfl

theorem fr_nonneg (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ fr A := norm_nonneg _

theorem fr_sq (A : Matrix (Fin d) (Fin d) ℂ) : fr A ^ 2 = (Matrix.trace (star A * A)).re := by
  unfold fr
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, Matrix.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rfl

theorem fr_sub_comm (A B : Matrix (Fin d) (Fin d) ℂ) : fr (A - B) = fr (B - A) := by
  unfold fr; rw [toE_sub, toE_sub, norm_sub_rev]

theorem fr_triangle (A B C : Matrix (Fin d) (Fin d) ℂ) : fr (A - C) ≤ fr (A - B) + fr (B - C) := by
  unfold fr; simp only [toE_sub]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem continuous_fr : Continuous (fr : Matrix (Fin d) (Fin d) ℂ → ℝ) := by
  have h : Continuous (toE : Matrix (Fin d) (Fin d) ℂ → _) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => continuous_id.matrix_elem p.1 p.2)
  exact h.norm

theorem eq_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b :=
  (pow_left_inj₀ ha hb two_ne_zero).1 h

variable {G : UGroup d}

theorem fr_left (u : G.carrier) (A : Matrix (Fin d) (Fin d) ℂ) :
    fr ((u : Matrix (Fin d) (Fin d) ℂ) * A) = fr A := by
  refine eq_of_sq (fr_nonneg _) (fr_nonneg _) ?_
  rw [fr_sq, fr_sq, star_mul, mul_assoc, ← mul_assoc (star (u : Matrix (Fin d) (Fin d) ℂ)),
    G.star_mul_self, one_mul]

theorem fr_right (u : G.carrier) (A : Matrix (Fin d) (Fin d) ℂ) :
    fr (A * (u : Matrix (Fin d) (Fin d) ℂ)) = fr A := by
  refine eq_of_sq (fr_nonneg _) (fr_nonneg _) ?_
  rw [fr_sq, fr_sq, star_mul, mul_assoc, Matrix.trace_mul_comm, mul_assoc, mul_assoc,
    G.mul_star_self, mul_one]

/-- Distance between two group elements. -/
def dG (u v : G.carrier) : ℝ :=
  fr ((u : Matrix (Fin d) (Fin d) ℂ) - (v : Matrix (Fin d) (Fin d) ℂ))

theorem dG_nonneg (u v : G.carrier) : 0 ≤ dG u v := fr_nonneg _

theorem dG_self (u : G.carrier) : dG u u = 0 := by
  unfold dG fr; rw [toE_sub, sub_self, norm_zero]

theorem dG_comm (u v : G.carrier) : dG u v = dG v u := fr_sub_comm _ _

theorem dG_triangle (u v w : G.carrier) : dG u w ≤ dG u v + dG v w := fr_triangle _ _ _

theorem dG_mul_left (g u v : G.carrier) : dG (g * u) (g * v) = dG u v := by
  unfold dG; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← mul_sub, fr_left]

theorem dG_mul_right (g u v : G.carrier) : dG (u * g) (v * g) = dG u v := by
  unfold dG; rw [Submonoid.coe_mul, Submonoid.coe_mul, ← sub_mul, fr_right]

theorem dG_mul (a b a' b' : G.carrier) : dG (a * b) (a' * b') ≤ dG a a' + dG b b' :=
  (dG_triangle _ (a' * b) _).trans (by rw [dG_mul_right, dG_mul_left])

theorem dG_inv (u v : G.carrier) : dG u⁻¹ v⁻¹ = dG u v := by
  rw [← dG_mul_left u, ← dG_mul_right v, dG_comm]; simp

theorem continuous_dG : Continuous fun p : G.carrier × G.carrier => dG p.1 p.2 :=
  continuous_fr.comp ((continuous_subtype_val.comp continuous_fst).sub
    (continuous_subtype_val.comp continuous_snd))

/-- The plaquette term is a squared distance. -/
theorem one_sub_reTr [NeZero d] (u : G.carrier) :
    1 - reTrG G u / (d : ℝ) = dG u 1 ^ 2 / (2 * d) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h : dG u 1 ^ 2 = 2 * d - 2 * reTrG G u := by
    unfold dG
    have h1 : star ((u : Matrix (Fin d) (Fin d) ℂ) - ((1 : G.carrier) : Matrix (Fin d) (Fin d) ℂ)) *
        ((u : Matrix (Fin d) (Fin d) ℂ) - ((1 : G.carrier) : Matrix (Fin d) (Fin d) ℂ)) =
        1 + 1 - star (u : Matrix (Fin d) (Fin d) ℂ) - (u : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Submonoid.coe_one, star_sub, star_one, sub_mul, mul_sub, mul_sub, G.star_mul_self]
      simp only [mul_one, one_mul]; abel
    rw [fr_sq, h1]
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Complex.sub_re, Complex.add_re,
      Fintype.card_fin, Complex.natCast_re, Matrix.star_eq_conjTranspose,
      Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re, reTrG]
    ring
  rw [h]; field_simp

/-! ## Balls -/

variable (G) in
/-- Haar measure of the ball of radius `r` about `1`. -/
def m (r : ℝ) : ℝ := (haarG G).real {u | dG u 1 ≤ r}

theorem m_nonneg (r : ℝ) : 0 ≤ m G r := measureReal_nonneg

theorem m_mono {r s : ℝ} (h : r ≤ s) : m G r ≤ m G s :=
  measureReal_mono fun _ hu => le_trans hu h

theorem haar_ball (v : G.carrier) (r : ℝ) : (haarG G).real {u | dG u v ≤ r} = m G r := by
  have h := measure_preimage_mul (haarG G) v⁻¹ {u | dG u 1 ≤ r}
  have hs : (fun u : G.carrier => v⁻¹ * u) ⁻¹' {u | dG u 1 ≤ r} = {u | dG u v ≤ r} := by
    ext u
    show dG (v⁻¹ * u) 1 ≤ r ↔ dG u v ≤ r
    rw [← dG_mul_left v, mul_inv_cancel_left, mul_one]
  rw [hs] at h
  simp only [m, Measure.real, h]

theorem haar_near_le (A : Matrix (Fin d) (Fin d) ℂ) (r : ℝ) :
    (haarG G).real {u | fr ((u : Matrix (Fin d) (Fin d) ℂ) - A) ≤ r} ≤ m G (2 * r) := by
  by_cases h : ∃ v : G.carrier, fr ((v : Matrix (Fin d) (Fin d) ℂ) - A) ≤ r
  · obtain ⟨v, hv⟩ := h
    rw [← haar_ball v]
    refine measureReal_mono fun u hu => ?_
    have := fr_triangle (u : Matrix (Fin d) (Fin d) ℂ) A v
    rw [fr_sub_comm A] at this
    have hu : fr ((u : Matrix (Fin d) (Fin d) ℂ) - A) ≤ r := hu
    show fr _ ≤ 2 * r
    linarith
  · have : {u : G.carrier | fr ((u : Matrix (Fin d) (Fin d) ℂ) - A) ≤ r} = ∅ := by
      ext u; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hu => h ⟨u, hu⟩
    rw [this, measureReal_empty]; exact m_nonneg _

theorem toE_surj (e : EuclideanSpace ℂ (Fin d × Fin d)) : ∃ A, toE A = e :=
  ⟨fun i j => e (i, j), rfl⟩

theorem m_doubling : ∃ K : ℝ, 1 ≤ K ∧ ∀ r : ℝ, 0 < r → m G (2 * r) ≤ K * m G r := by
  classical
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin d × Fin d)) 2).totallyBounded (1 / 2)
      (by norm_num)
  refine ⟨(ht.toFinset.card : ℝ) + 1, by simp, fun r hr => ?_⟩
  have hsub : {u : G.carrier | dG u 1 ≤ 2 * r} ⊆ ⋃ e ∈ ht.toFinset,
      {u : G.carrier | ‖toE (u : Matrix (Fin d) (Fin d) ℂ) - (toE 1 + (r : ℂ) • e)‖ ≤ r / 2} := by
    intro u hu
    have hu : ‖toE (u : Matrix (Fin d) (Fin d) ℂ) - toE 1‖ ≤ 2 * r := hu
    set w := toE (u : Matrix (Fin d) (Fin d) ℂ) - toE 1 with hw
    have hrc : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have hmem : ((r : ℂ)⁻¹ • w) ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin d × Fin d)) 2 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, hrc, inv_mul_le_iff₀ hr]; linarith
    obtain ⟨e, he, hb⟩ := Set.mem_iUnion₂.1 (hcov hmem)
    refine Set.mem_iUnion₂.2 ⟨e, ht.mem_toFinset.2 he, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hb
    show ‖_‖ ≤ r / 2
    have : toE (u : Matrix (Fin d) (Fin d) ℂ) - (toE 1 + (r : ℂ) • e) =
        (r : ℂ) • ((r : ℂ)⁻¹ • w - e) := by
      rw [smul_sub, smul_inv_smul₀ hr0, hw]; abel
    rw [this, norm_smul, hrc]
    nlinarith
  calc m G (2 * r) ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ e ∈ ht.toFinset, (haarG G).real
        {u : G.carrier | ‖toE (u : Matrix (Fin d) (Fin d) ℂ) - (toE 1 + (r : ℂ) • e)‖ ≤ r / 2} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _e ∈ ht.toFinset, m G r := by
        refine Finset.sum_le_sum fun e _ => ?_
        obtain ⟨A, hA⟩ := toE_surj (toE 1 + (r : ℂ) • e)
        rw [← hA]
        have := haar_near_le (G := G) A (r / 2)
        rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at this
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        nlinarith [m_nonneg (G := G) r]

theorem m_pow_doubling {K : ℝ} (hK : ∀ r : ℝ, 0 < r → m G (2 * r) ≤ K * m G r) (hK0 : 0 ≤ K)
    (k : ℕ) {r : ℝ} (hr : 0 < r) : m G (2 ^ k * r) ≤ K ^ k * m G r := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc m G (2 ^ (k + 1) * r) = m G (2 * (2 ^ k * r)) := by congr 1; ring
      _ ≤ K * m G (2 ^ k * r) := hK _ (by positivity)
      _ ≤ K * (K ^ k * m G r) := mul_le_mul_of_nonneg_left ih hK0
      _ = _ := by ring

theorem measurableSet_ball (r : ℝ) : MeasurableSet {u : G.carrier | dG u 1 ≤ r} :=
  (isClosed_le (continuous_dG.comp (continuous_id.prodMk continuous_const))
    continuous_const).measurableSet

/-- **The single-link integral is at most a constant times a ball of radius `1/√β`.** -/
theorem singleLink_le [NeZero d] : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 < β →
    singleLink G β ≤ C * m G (1 / √β) := by
  obtain ⟨K, hK1, hK⟩ := m_doubling (G := G)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * K) (by norm_num : (1 : ℝ) < 4)
  -- `exp(-s²/2d) ≤ B (s²)^{-n}`
  set B : ℝ := n.factorial * (2 * d) ^ n with hB
  have hB0 : 0 < B := by positivity
  have hexp : ∀ s : ℝ, 0 < s → Real.exp (-(s ^ 2 / (2 * d))) ≤ B / (s ^ 2) ^ n := fun s hs => by
    have h := Real.pow_div_factorial_le_exp (s ^ 2 / (2 * d)) (by positivity) n
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) h
    rw [hB, div_pow]; field_simp
  refine ⟨1 + 2 * (B * 4 ^ n), by positivity, fun β hβ => ?_⟩
  set r := 1 / √β with hr
  have hsβ : 0 < √β := Real.sqrt_pos.2 hβ
  have hr0 : 0 < r := by positivity
  have hrβ : β * r ^ 2 = 1 := by rw [hr, div_pow, one_pow, Real.sq_sqrt hβ.le]; field_simp
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ u : G.carrier, dG u 1 ≤ 2 ^ M * r := by
    obtain ⟨c, hc⟩ := (isCompact_univ (X := G.carrier)).bddAbove_image
      (f := fun u => dG u 1) (continuous_dG.comp (continuous_id.prodMk continuous_const)).continuousOn
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (c / r) (by norm_num : (1 : ℝ) < 2)
    exact ⟨M, fun u => (hc ⟨u, trivial, rfl⟩).trans ((div_lt_iff₀ hr0).1 hM).le⟩
  let a : ℕ → ℝ := fun k => if k = 0 then 1 else B * 4 ^ n / (4 ^ n) ^ k
  have ha : ∀ k, 0 ≤ a k := fun k => by simp only [a]; split_ifs <;> positivity
  let ind : ℕ → G.carrier → ℝ := fun k => Set.indicator {u | dG u 1 ≤ 2 ^ k * r} 1
  have hind : ∀ k u, 0 ≤ ind k u := fun k u => Set.indicator_nonneg (fun _ _ => zero_le_one) u
  have hpt : ∀ u : G.carrier, Real.exp (-β * (1 - reTrG G u / (d : ℝ))) ≤
      ∑ k ∈ Finset.range (M + 1), a k * ind k u := by
    intro u
    classical
    have hex : ∃ k, dG u 1 ≤ 2 ^ k * r := ⟨M, hM u⟩
    set k := Nat.find hex with hk
    have hk1 : dG u 1 ≤ 2 ^ k * r := Nat.find_spec hex
    have hkM : k ≤ M := Nat.find_min' hex (hM u)
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => mul_nonneg (ha j) (hind j u))
      (Finset.mem_range.2 (by omega : k < M + 1)))
    have hi : ind k u = 1 := Set.indicator_of_mem (s := {u : G.carrier | dG u 1 ≤ 2 ^ k * r}) hk1 1
    rw [hi, mul_one, one_sub_reTr]
    by_cases h0 : k = 0
    · simp only [a, h0, if_true]
      refine Real.exp_le_one_iff.2 ?_
      have : 0 ≤ dG u 1 ^ 2 / (2 * d) := by positivity
      nlinarith
    · simp only [a, h0, if_false]
      obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hlt : 2 ^ j * r < dG u 1 := not_le.1 (Nat.find_min hex (by omega))
      calc Real.exp (-β * (dG u 1 ^ 2 / (2 * d)))
          ≤ Real.exp (-((2 ^ j) ^ 2 / (2 * d))) := by
            refine Real.exp_le_exp.2 ?_
            have h2 : (2 ^ j * r) ^ 2 ≤ dG u 1 ^ 2 := pow_le_pow_left₀ (by positivity) hlt.le 2
            have h3 : (2 ^ j) ^ 2 ≤ β * dG u 1 ^ 2 := by
              calc ((2 : ℝ) ^ j) ^ 2 = β * (2 ^ j * r) ^ 2 := by
                    rw [mul_pow, mul_left_comm, hrβ, mul_one]
                _ ≤ _ := mul_le_mul_of_nonneg_left h2 hβ.le
            rw [neg_mul, neg_le_neg_iff, ← mul_div_assoc]
            gcongr
        _ ≤ B / ((2 ^ j) ^ 2) ^ n := hexp _ (by positivity)
        _ = B * 4 ^ n / (4 ^ n) ^ k := by
            have e : (((2 : ℝ) ^ j) ^ 2) ^ n = (4 ^ n) ^ j := by
              rw [← pow_mul, ← pow_mul, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
              congr 1; ring
            rw [e, hj, pow_succ]; field_simp
  have hii : ∀ k, Integrable (fun u => a k * ind k u) (haarG G) := fun k =>
    ((integrable_const (1 : ℝ)).indicator (measurableSet_ball _)).const_mul _
  calc singleLink G β ≤ ∫ u, ∑ k ∈ Finset.range (M + 1), a k * ind k u ∂(haarG G) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)
          (integrable_finsetSum _ fun k _ => hii k) (Filter.Eventually.of_forall hpt)
    _ = ∑ k ∈ Finset.range (M + 1), a k * m G (2 ^ k * r) := by
        rw [integral_finsetSum _ fun k _ => hii k]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul]
        congr 1
        exact integral_indicator_one (measurableSet_ball _)
    _ ≤ ∑ k ∈ Finset.range (M + 1), (if k = 0 then 1 else B * 4 ^ n * (1 / 2) ^ k) * m G r := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (mul_le_mul_of_nonneg_left (m_pow_doubling hK (by linarith) k hr0) (ha k)).trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (m_nonneg _)
        simp only [a]
        split_ifs with h0
        · simp [h0]
        · rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity)
          rw [div_le_iff₀ (by positivity)]; linarith
    _ ≤ (1 + 2 * (B * 4 ^ n)) * m G r := by
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (m_nonneg _)
        have hb : ∀ k : ℕ, (if k = 0 then (1 : ℝ) else B * 4 ^ n * (1 / 2) ^ k) ≤
            (if k = 0 then 1 else 0) + B * 4 ^ n * (1 / 2) ^ k := fun k => by
          split_ifs <;> (simp; try positivity)
        refine (Finset.sum_le_sum fun k _ => hb k).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h2 : ∑ k ∈ Finset.range (M + 1), ((1 : ℝ) / 2) ^ k ≤ 2 := sum_geometric_two_le _
        have h3 : ∑ k ∈ Finset.range (M + 1), (if k = 0 then (1 : ℝ) else 0) ≤ 1 := by
          rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
        have : 0 < B * 4 ^ n := by positivity
        nlinarith

end YangMills.TrackE
