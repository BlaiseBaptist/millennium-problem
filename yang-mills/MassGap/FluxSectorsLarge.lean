import MassGap.FluxSectorsChess
import MassGap.BoxSpectral
import MassGap.TransferWord

/-! # Large plaquettes are rare, for the Wilson law of any gauge group

`large_field`: at even side and `β ≥ 1`, the probability that every plaquette of `S` has action at least `t` is at
most `(A β^k e^{-βt})^|S|`, with `A` and `k` depending only on the group. This is `large_field_general` with a lower
bound on the partition function from small balls, whose Haar measure is at least a power of the radius
(`m_lower`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxChess
open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped ENNReal

/-! ## Small balls

Excerpts from `TrackE/{Balls,LowerZ}.lean`, same project and commit as `FluxSectorsChess.lean`, namespace
renamed. SHA-256 of the sources:

- `TrackE/Balls.lean`: `663f328ebdd5ad679de53ff5334dce1ee21f468b60d8456f336285cdf5508aac`
- `TrackE/LowerZ.lean`: `1052124693cb01c6d40356ade0c8d0d594fbc127e91e8479c54fcfe5d1c963b6` -/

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

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

theorem isClosed_near (v : G.carrier) (r : ℝ) : IsClosed {u : G.carrier | dG u v ≤ r} := by
  have h : Continuous fun u : G.carrier => dG u v :=
    continuous_fr.comp (continuous_subtype_val.sub continuous_const)
  exact isClosed_le h continuous_const

/-- Configurations within `r` of the constant configuration `h`. -/
def box (N : Fin 4 → ℕ) (h : Fin 4 → G.carrier) (r : ℝ) : Set (GaugeConfig G (QTorus N)) :=
  {U | ∀ ℓ, dG (U ℓ) (h ℓ.dir) ≤ r}

omit [∀ μ, NeZero (N μ)] in
theorem plaq_near [NeZero d] {h : Fin 4 → G.carrier} (hc : ∀ μ ν, h μ * h ν = h ν * h μ) {r : ℝ}
    {U : GaugeConfig G (QTorus N)} (hU : U ∈ box N h r) (p : Plaquette (QTorus N)) :
    plaqTerm U p ≤ (4 * r) ^ 2 / (2 * d) := by
  have h1 : plaqTerm U p = dG (plaquetteHolonomy U p) 1 ^ 2 / (2 * d) := one_sub_reTr _
  have h2 : dG (plaquetteHolonomy U p) 1 ≤ 4 * r := by
    have e : (1 : G.carrier) = h p.dir1 * h p.dir2 * (h p.dir1)⁻¹ * (h p.dir2)⁻¹ := by
      rw [hc]; group
    rw [e]
    have i1 := hU ⟨p.site, p.dir1⟩
    have i2 := hU ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩
    have i3 := hU ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩
    have i4 := hU ⟨p.site, p.dir2⟩
    rw [← dG_inv] at i3 i4
    unfold plaquetteHolonomy
    refine (dG_mul _ _ _ _).trans ?_
    refine (add_le_add ((dG_mul _ _ _ _).trans (add_le_add (dG_mul _ _ _ _) le_rfl)) le_rfl).trans ?_
    simp only at i1 i2 i3 i4 ⊢
    linarith
  rw [h1]
  gcongr
  exact dG_nonneg _ _

theorem haar_box (h : Fin 4 → G.carrier) (r : ℝ) :
    haarConfigG G (Site := QTorus N) (box N h r) =
      ENNReal.ofReal (m G r) ^ (4 * Fintype.card (QTorus N)) := by
  have : box N h r = Set.univ.pi fun ℓ : Link (QTorus N) => {u | dG u (h ℓ.dir) ≤ r} := by
    ext U; simp [box, Set.mem_pi]
  rw [this, haarConfigG, Measure.pi_pi]
  have hb : ∀ v : G.carrier, haarG G {u | dG u v ≤ r} = ENNReal.ofReal (m G r) := fun v => by
    rw [← haar_ball v, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp only [hb, Finset.prod_const, Finset.card_univ, card_link]

omit [∀ μ, NeZero (N μ)] in
theorem isClosed_box (h : Fin 4 → G.carrier) (r : ℝ) : IsClosed (box N h r) := by
  have : box N h r = ⋂ ℓ, {U : GaugeConfig G (QTorus N) | dG (U ℓ) (h ℓ.dir) ≤ r} := by
    ext U; simp [box]
  rw [this]
  refine isClosed_iInter fun ℓ => ?_
  have hc : Continuous fun U : GaugeConfig G (QTorus N) => U ℓ := continuous_apply ℓ
  exact (isClosed_near (h ℓ.dir) r).preimage hc

/-! ## A lower bound on the partition function -/

/-- Large balls are everything. -/
theorem m_large : ∃ R : ℝ, 1 ≤ R ∧ ∀ s, R ≤ s → m G s = 1 := by
  have hc : Continuous fun u : G.carrier => dG u 1 :=
    continuous_fr.comp (continuous_subtype_val.sub continuous_const)
  obtain ⟨R, hR⟩ := (isCompact_univ (X := G.carrier)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max R 1, le_max_right _ _, fun s hs => ?_⟩
  have : {u : G.carrier | dG u 1 ≤ s} = Set.univ := by
    ext u; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ((le_abs_self _).trans (hR u trivial)).trans ((le_max_left _ _).trans hs)
  rw [m, this, probReal_univ]

/-- The Haar measure of a small ball is at least a power of its radius. -/
theorem m_lower : ∃ (c : ℝ) (k : ℕ), 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → c * r ^ k ≤ m G r := by
  obtain ⟨K, hK1, hK⟩ := m_doubling (G := G)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt K (one_lt_two (α := ℝ))
  obtain ⟨R', hR1, hm⟩ := m_large (G := G)
  refine ⟨((2 * R') ^ k)⁻¹, k, by positivity, fun r hr hr1 => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := R' / r) (y := 2)
    ((one_le_div hr).2 (hr1.trans hR1)) one_lt_two
  have h1 : (1 : ℝ) ≤ K ^ (n + 1) * m G r := by
    have := m_pow_doubling (G := G) hK (by linarith) (n + 1) hr
    rwa [hm _ ((div_le_iff₀ hr).1 hn2.le)] at this
  have h2 : K ^ (n + 1) ≤ ((2 * R') / r) ^ k := by
    calc K ^ (n + 1) ≤ (2 ^ k) ^ (n + 1) := pow_le_pow_left₀ (by linarith) hk.le _
      _ = (2 * 2 ^ n) ^ k := by rw [← pow_mul, mul_comm, pow_mul, pow_succ']
      _ ≤ _ := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [mul_div_assoc]; linarith
  have h3 : 1 ≤ ((2 * R') / r) ^ k * m G r :=
    h1.trans (mul_le_mul_of_nonneg_right h2 (m_nonneg _))
  rw [div_pow, div_mul_eq_mul_div, one_le_div (by positivity)] at h3
  rw [inv_mul_le_iff₀ (by positivity)]; exact h3

/-- Configurations near `1` alone give a lower bound. -/
theorem partition_ge [NeZero d] {r β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-(β * (6 * Fintype.card (QTorus N) * ((4 * r) ^ 2 / (2 * d))))) *
      m G r ^ (4 * Fintype.card (QTorus N)) ≤ partitionG G (Site := QTorus N) β := by
  set E := Real.exp (-(β * (6 * Fintype.card (QTorus N) * ((4 * r) ^ 2 / (2 * d)))))
  have hB := (isClosed_box (N := N) (fun _ => (1 : G.carrier)) r).measurableSet
  have hv : (haarConfigG G (Site := QTorus N)).real (box N (fun _ => (1 : G.carrier)) r) =
      m G r ^ (4 * Fintype.card (QTorus N)) := by
    rw [Measure.real, haar_box, ENNReal.toReal_pow, ENNReal.toReal_ofReal (m_nonneg _)]
  rw [← hv, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine (setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) (integrable_boltz hβ).integrableOn hB
    fun U hU => ?_).trans (setIntegral_le_integral (integrable_boltz hβ)
      (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le))
  refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ))
  refine (Finset.sum_le_sum fun p _ => plaq_near (fun _ _ => rfl) hU p).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, card_plaquette, nsmul_eq_mul]
  push_cast; ring

variable (G) in
/-- **Large-field estimate for every gauge group**, uniform in the volume. -/
theorem large_field_all [NeZero d] : ∃ (A : ℝ) (k : ℕ), 0 < A ∧ ∀ β : ℝ, 1 ≤ β →
    ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (∀ μ, Even (N μ)) →
    ∀ (S : Finset (Plaquette (QTorus N))) (t : ℝ),
      (ymMeasureG G (Site := QTorus N) β).real {U | ∀ p ∈ S, t ≤ plaqTerm U p} ≤
        (A * β ^ k * Real.exp (-(β * t))) ^ S.card := by
  obtain ⟨c, k, hc, hm⟩ := m_lower (G := G)
  refine ⟨Real.exp (192 - 16 * Real.log c), 8 * k, Real.exp_pos _, fun β hβ N _ he S t => ?_⟩
  have hβ0 : (0 : ℝ) < β := by linarith
  refine (large_field_general G he hβ0.le zero_le_one le_rfl S t).trans ?_
  have hX : (0 : ℝ) < Fintype.card (QTorus N) := Nat.cast_pos.2 Fintype.card_pos
  set X : ℝ := (Fintype.card (QTorus N) : ℝ) with hXd
  have hs : 0 < √β := Real.sqrt_pos.2 hβ0
  have hr : 0 < 1 / √β := by positivity
  have hr1 : 1 / √β ≤ 1 := by rw [div_le_one hs]; exact Real.one_le_sqrt.2 hβ
  have hball := hm _ hr hr1
  have hpos : 0 < c * (1 / √β) ^ k := by positivity
  have h1 := Real.log_le_log (by have := hpos.trans_le hball; positivity)
    (partition_ge (G := G) (N := N) (r := 1 / √β) hβ0.le)
  have h2 := Real.log_le_log hpos hball
  rw [Real.log_mul hc.ne' (by positivity), Real.log_pow, one_div, Real.log_inv, Real.log_sqrt hβ0.le] at h2
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ (hpos.trans_le hball).ne'), Real.log_exp,
    Real.log_pow] at h1
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have e1 : β * (6 * X * ((4 * (1 / √β)) ^ 2 / (2 * d))) ≤ 48 * X := by
    have : (4 * (1 / √β)) ^ 2 = 16 / β := by rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hβ0.le]; ring
    rw [this]
    have : β * (6 * X * (16 / β / (2 * d))) = 48 * X / d := by field_simp; ring
    rw [this]; exact div_le_self (by positivity) hd
  have h3 : -Real.log (partitionG G (Site := QTorus N) β) ≤
      X * (48 - 4 * Real.log c + 2 * k * Real.log β) := by
    rw [← one_div] at h2
    push_cast at h1
    rw [← hXd] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hX.le]
  have h0 : Real.log (partitionG G (Site := QTorus N) ((1 - 1) * β)) ≤ 0 :=
    Real.log_nonpos (partition_pos (by simp)).le (partition_bounds (by simp)).2
  have e : (Real.exp (192 - 16 * Real.log c) * β ^ (8 * k) * Real.exp (-(β * t))) ^ S.card =
      Real.exp (-(1 * β * t * S.card) + 4 * S.card / X *
        (X * (48 - 4 * Real.log c + 2 * k * Real.log β))) := by
    have : β ^ (8 * k) = Real.exp (8 * k * Real.log β) := by
      rw [← Real.exp_log (pow_pos hβ0 (8 * k)), Real.log_pow]; push_cast; ring_nf
    rw [this, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1; field_simp; ring
  rw [e]
  refine Real.exp_le_exp.2 (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  linarith

end YangMills.FluxChess

/-! ## The Wilson law of the project -/

namespace YangMills.LocalBox
open MeasureTheory BoxBridge YangMillsMassGap.G5A YangMillsMassGap.G5B YangMills.Transfer
open scoped ENNReal
variable {g : GaugeGroup} {l : ℕ+}

/-- The action of one plaquette. -/
def pterm (U : Configuration g l) (p : Site l × Directions) : ℝ :=
  1 - ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ)

/-- Plaquettes in the two notations. -/
def plaqTo (p : Site l × Directions) : Plaquette (Torus fun _ => l) :=
  (plaqEquiv (Torus fun _ => l)).symm p

theorem pterm_eq (U : Configuration g l) (p : Site l × Directions) :
    plaqTerm (configE g (fun _ => l) U) (plaqTo p) = pterm U p := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have hhol : plaquetteHolonomy (configE g (fun _ => l) U) (plaqTo (x, ⟨(i, j), hij⟩)) =
      imageEquiv g (plaquette U x i j) := by
    simp only [plaqTo, plaquetteHolonomy, plaqEquiv, Equiv.coe_fn_symm_mk, configE_apply, shift_eq,
      plaquette, map_mul, map_inv, mul_assoc]
  unfold plaqTerm
  rw [hhol]; rfl

theorem wilsonLaw_real (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    {β : ℝ} (hβ : 0 ≤ β) {E : Set (GaugeConfig (toUGroup g) (Torus fun _ => l))} (hE : MeasurableSet E) :
    (wilsonLaw g l β haar).real (configE g (fun _ => l) ⁻¹' E) =
      (ymMeasureG (toUGroup g) (Site := Torus fun _ => l) β).real E := by
  have mp := measurePreserving_configE g (fun _ => l) haar
  have hb : ∀ U : Configuration g l, Real.exp (-β * wilsonEnergy U) =
      boltz β (configE g (fun _ => l) U) := fun U => by
    rw [boltz, wilsonAction, ← boxEnergy_eq, neg_mul]; rfl
  have hZ : ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V) ∂(Measure.pi fun _ => haar) =
      partitionG (toUGroup g) (Site := Torus fun _ => l) β := by
    simp only [hb]; exact mp.integral_comp' (boltz β)
  have hZ0 := partition_pos (G := toUGroup g) (Site := Torus fun _ => l) hβ
  have hE' : MeasurableSet (configE g (fun _ => l) ⁻¹' E) := (configE g (fun _ => l)).measurable hE
  unfold Measure.real wilsonLaw ymMeasureG
  congr 1
  rw [Measure.smul_apply, smul_eq_mul]
  erw [withDensity_apply _ hE']
  rw [withDensity_apply _ hE, hZ, ← lintegral_const_mul' _ _ (by simpa using hZ0),
    ← mp.setLIntegral_comp_preimage_emb (configE g (fun _ => l)).measurableEmbedding]
  refine lintegral_congr fun U => ?_
  change ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / _) = _
  rw [hb U, ENNReal.ofReal_div_of_pos hZ0, ENNReal.div_eq_inv_mul]

/-- **Large plaquettes are rare**, for the Wilson law at even side. -/
theorem large_field (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ (A : ℝ) (k : ℕ), 0 < A ∧ ∀ β : ℝ, 1 ≤ β → ∀ l : ℕ+, Even l.val →
      ∀ (S : Finset (Site l × Directions)) (t : ℝ),
        (wilsonLaw g l β haar).real {U | ∀ p ∈ S, t ≤ pterm U p} ≤
          (A * β ^ k * Real.exp (-(β * t))) ^ S.card := by
  obtain ⟨A, k, hA, h⟩ := FluxChess.large_field_all (toUGroup g)
  refine ⟨A, k, hA, fun β hβ l hl S t => ?_⟩
  classical
  haveI : ∀ i : Fin 4, NeZero ((fun _ : Fin 4 => l.val) i) := fun i => ⟨l.ne_zero⟩
  have h1 := h β hβ (fun _ => l.val) (fun _ => hl) (S.map (plaqEquiv (Torus fun _ => l)).symm.toEmbedding) t
  rw [Finset.card_map] at h1
  refine le_trans (le_of_eq ?_) h1
  have hE : MeasurableSet {V : GaugeConfig (toUGroup g) (Torus fun _ => l) |
      ∀ p ∈ S.map (plaqEquiv (Torus fun _ => l)).symm.toEmbedding, t ≤ plaqTerm V p} := by
    have : {V : GaugeConfig (toUGroup g) (Torus fun _ => l) |
      ∀ p ∈ S.map (plaqEquiv (Torus fun _ => l)).symm.toEmbedding, t ≤ plaqTerm V p} =
        ⋂ p ∈ S.map (plaqEquiv (Torus fun _ => l)).symm.toEmbedding, {V | t ≤ plaqTerm V p} := by ext; simp
    rw [this]
    exact (isClosed_biInter fun p _ => isClosed_le continuous_const (continuous_plaqTerm p)).measurableSet
  refine Eq.trans ?_ (wilsonLaw_real haar (by linarith) hE)
  congr 1
  ext U
  simp only [Set.mem_setOf_eq, Set.mem_preimage, Finset.mem_map_equiv, Equiv.symm_symm]
  constructor
  · intro hU p hp
    have := hU _ hp
    rw [← pterm_eq] at this
    simpa [plaqTo] using this
  · intro hU p hp
    rw [← pterm_eq]
    exact hU _ (by simpa [plaqTo] using hp)

end YangMills.LocalBox

#print axioms YangMills.FluxChess.large_field_all
#print axioms YangMills.LocalBox.large_field
