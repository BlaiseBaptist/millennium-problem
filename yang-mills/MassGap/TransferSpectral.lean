import MassGap.Clustering

/-! # Clustering of periodic traces, with convergent moments only

`K` is a normalized transfer operator with gap `ρ` (`Clustering.Gapped`) and `A` any bounded
operator. On a period `n + 2J`, let `P S = Tr(K^{n-S} A† K^S A)/Z`, `e = Tr(K^{n+J} A)/Z`. Then
`paired_sub_single_le`:

`|P S - |e|²| ≤ ρ^{S-D} P D + 4 √θ P D + √θ √M`,

where `θ` bounds the thermal corrections `Z - 1` and `M = Tr(K^u B K^v B)/Z`, `B = A† K^S A`, is a
four-block moment **on the same period**. This differs from `clustering_by_correlations`, whose
thermal term lives on a shorter period and so is not controlled by the continuum limit. No norm
of `A` occurs. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Transfer
open Clustering
open scoped InnerProductSpace ComplexConjugate

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {b : HilbertBasis ι ℂ E} {K : E →L[ℂ] E} {w : ι → ℝ} {i₀ : ι} {ρ : ℝ}

/-- `⟪x, K^k x⟫` is real and at least each of its spectral terms. -/
theorem heat_ge (h : Gapped b K w i₀ 1 ρ) (k : ℕ) (x : E) (i : ι) :
    (⟪x, (K ^ k) x⟫_ℂ).im = 0 ∧ w i ^ k * ‖⟪b i, x⟫_ℂ‖ ^ 2 ≤ (⟪x, (K ^ k) x⟫_ℂ).re := by
  have h1 := b.hasSum_inner_mul_inner x ((K ^ k) x)
  have e : ∀ j, ⟪x, b j⟫_ℂ * ⟪b j, (K ^ k) x⟫_ℂ = ((w j ^ k * ‖⟪b j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [h.inner_pow, ← inner_conj_symm x (b j), mul_left_comm, Complex.conj_mul']
    push_cast; rfl
  simp_rw [e] at h1
  have h2 := Complex.hasSum_re h1
  have h3 := Complex.hasSum_im h1
  simp only [Complex.ofReal_re, Complex.ofReal_im] at h2 h3
  exact ⟨h3.unique hasSum_zero, le_hasSum h2 i fun j _ =>
    mul_nonneg (pow_nonneg (h.nonneg j) k) (by positivity)⟩

theorem inner_adjoint_word (h : Gapped b K w i₀ 1 ρ) (r S : ℕ) (A : E →L[ℂ] E) (i : ι) :
    ⟪b i, (K ^ r * A.adjoint * K ^ S * A) (b i)⟫_ℂ =
      ((w i ^ r : ℝ) : ℂ) * ⟪A (b i), (K ^ S) (A (b i))⟫_ℂ := by
  show ⟪b i, (K ^ r) (A.adjoint ((K ^ S) (A (b i))))⟫_ℂ = _
  rw [h.inner_pow, ContinuousLinearMap.adjoint_inner_right]

/-- Cauchy–Schwarz away from the top state. -/
theorem thermal_cs {β g : ι → ℝ} (h : Gapped b K w i₀ 1 ρ) (hβ : ∀ i, 0 ≤ β i) {l q k : ℕ}
    (hk : 2 * k = l + q) (hg : ∀ i, w i ^ q * β i ^ 2 ≤ g i) {G Z : ℝ} (hG : HasSum g G)
    (hZ : HasSum (fun i => w i ^ l) Z) {T : ℝ} (hT : HasSum (fun i => w i ^ k * β i) T) :
    0 ≤ T - β i₀ ∧ T - β i₀ ≤ √(Z - 1) * √G := by
  classical
  have w0 : w i₀ = 1 := h.top
  have hT' : HasSum (Function.update (fun i => w i ^ k * β i) i₀ 0) (T - β i₀) := by
    have := hT.update i₀ 0
    rw [w0, one_pow, one_mul] at this
    rwa [show T - β i₀ = 0 - β i₀ + T by ring]
  have hZ' : HasSum (Function.update (fun i => w i ^ l) i₀ 0) (Z - 1) := by
    have := hZ.update i₀ 0
    rw [w0, one_pow] at this
    rwa [show Z - 1 = 0 - 1 + Z by ring]
  have zn : ∀ i, 0 ≤ Function.update (fun i => w i ^ l) i₀ 0 i := fun i => by
    by_cases hi : i = i₀
    · simp [hi]
    · rw [Function.update_of_ne hi]; exact pow_nonneg (h.nonneg i) l
  have gn : ∀ i, 0 ≤ g i := fun i =>
    (mul_nonneg (pow_nonneg (h.nonneg i) q) (sq_nonneg _)).trans (hg i)
  refine ⟨hT'.nonneg fun i => ?_, hasSum_le_of_sum_le hT' fun s => ?_⟩
  · by_cases hi : i = i₀
    · simp [hi]
    · rw [Function.update_of_ne hi]; exact mul_nonneg (pow_nonneg (h.nonneg i) k) (hβ i)
  · have e : ∀ i, Function.update (fun i => w i ^ k * β i) i₀ 0 i ≤
        √(Function.update (fun i => w i ^ l) i₀ 0 i) * √(g i) := fun i => by
      by_cases hi : i = i₀
      · simp [hi]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi,
          ← Real.sqrt_mul (pow_nonneg (h.nonneg i) l)]
        refine Real.le_sqrt_of_sq_le ?_
        calc (w i ^ k * β i) ^ 2 = w i ^ l * (w i ^ q * β i ^ 2) := by
              rw [mul_pow, ← pow_mul, mul_comm k 2, hk, pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hg i) (pow_nonneg (h.nonneg i) l)
    refine (Finset.sum_le_sum fun i _ => e i).trans ((Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans ?_)
    refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) <;> refine Real.sqrt_le_sqrt ?_
    · rw [Finset.sum_congr rfl fun i _ => Real.sq_sqrt (zn i)]
      exact sum_le_hasSum s (fun i _ => zn i) hZ'
    · rw [Finset.sum_congr rfl fun i _ => Real.sq_sqrt (gn i)]
      exact sum_le_hasSum s (fun i _ => gn i) hG

/-- The numerical end of the argument. -/
theorem scalar_end {a e x : ℂ} {Z θ P V T PS : ℝ} (hZ : 1 ≤ Z) (hθ : Z - 1 ≤ θ) (hθ1 : θ ≤ 1)
    (hP : 0 ≤ P) (ha : ‖a‖ ^ 2 ≤ Z * P) (hx : ‖x‖ ≤ √θ * √(Z * P)) (he : (Z : ℂ) * e = a + x)
    (hV0 : 0 ≤ V) (hT0 : 0 ≤ T) (hS : Z * PS = ‖a‖ ^ 2 + V + T) :
    |PS - ‖e‖ ^ 2| ≤ V / Z + 4 * √θ * P + T / Z := by
  have hZ0 : 0 < Z := by linarith
  have hθ0 : 0 ≤ θ := by linarith
  have ne : Z * ‖e‖ = ‖a + x‖ := by
    rw [← he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ0.le]
  have q : √θ ^ 2 = θ := Real.sq_sqrt hθ0
  have q1 : √θ ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by simpa using hθ1⟩
  have q0 := Real.sqrt_nonneg θ
  have p2 : √(Z * P) ^ 2 = Z * P := Real.sq_sqrt (by positivity)
  have p0 := Real.sqrt_nonneg (Z * P)
  have ha' : ‖a‖ ≤ √(Z * P) := Real.le_sqrt_of_sq_le ha
  have up : ‖a + x‖ ≤ ‖a‖ + √θ * √(Z * P) := (norm_add_le _ _).trans (by linarith)
  have lo : ‖a‖ - √θ * √(Z * P) ≤ ‖a + x‖ := by
    have := norm_sub_le (a + x) x
    rw [add_sub_cancel_right] at this
    linarith
  have n0 := norm_nonneg a
  have m0 := norm_nonneg (a + x)
  -- compare the two squares
  have d : |‖a‖ ^ 2 - ‖a + x‖ ^ 2| ≤ 3 * √θ * (Z * P) := by
    have h1 : |‖a‖ - ‖a + x‖| ≤ √θ * √(Z * P) := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |‖a‖ + ‖a + x‖| ≤ 3 * √(Z * P) := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    calc |‖a‖ ^ 2 - ‖a + x‖ ^ 2| = |‖a‖ - ‖a + x‖| * |‖a‖ + ‖a + x‖| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ (√θ * √(Z * P)) * (3 * √(Z * P)) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 3 * √θ * (√(Z * P) ^ 2) := by ring
      _ = _ := by rw [p2]
  have key : |Z * ‖a‖ ^ 2 - ‖a + x‖ ^ 2| ≤ 4 * √θ * P * Z ^ 2 := by
    have h1 : |(Z - 1) * ‖a‖ ^ 2| ≤ √θ * (Z * P) := by
      rw [abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _))]
      refine mul_le_mul (hθ.trans ?_) ha (sq_nonneg _) q0
      nlinarith
    have h2 := abs_add_le ((Z - 1) * ‖a‖ ^ 2) (‖a‖ ^ 2 - ‖a + x‖ ^ 2)
    rw [show (Z - 1) * ‖a‖ ^ 2 + (‖a‖ ^ 2 - ‖a + x‖ ^ 2) = Z * ‖a‖ ^ 2 - ‖a + x‖ ^ 2 by ring] at h2
    have h3 : √θ * P * Z ≤ √θ * P * Z ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have hPS : PS = (‖a‖ ^ 2 + V + T) / Z := by rw [← hS]; field_simp
  have hE : ‖e‖ ^ 2 = ‖a + x‖ ^ 2 / Z ^ 2 := by rw [← ne]; field_simp
  have e1 : PS - ‖e‖ ^ 2 = V / Z + T / Z + (Z * ‖a‖ ^ 2 - ‖a + x‖ ^ 2) / Z ^ 2 := by
    rw [hPS, hE]; field_simp; ring
  rw [e1]
  have k2 : |(Z * ‖a‖ ^ 2 - ‖a + x‖ ^ 2) / Z ^ 2| ≤ 4 * √θ * P := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Z ^ 2), div_le_iff₀ (by positivity)]
    exact key
  have v1 : 0 ≤ V / Z := by positivity
  have t1 : 0 ≤ T / Z := by positivity
  have := abs_le.1 k2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The one-point trace is its top term up to `√θ` times the paired moment. -/
theorem one_point (h : Gapped b K w i₀ 1 ρ) (A : E →L[ℂ] E) {n J D : ℕ} (hDJ : D ≤ n + J)
    (hDn : D ≤ n) (hs : Summable fun i => w i ^ n) {Z θ : ℝ}
    (hθJ : ∑' i, w i ^ (n + J) ≤ 1 + θ) {PD e : ℂ}
    (he : HasSum (fun i => ⟪b i, (K ^ (n + J) * A) (b i)⟫_ℂ) (Z * e))
    (hD : HasSum (fun i => ⟪b i, (K ^ (n - D) * A.adjoint * K ^ D * A) (b i)⟫_ℂ) (Z * PD)) :
    ∃ y : ℂ, (Z : ℂ) * e = ⟪b i₀, A (b i₀)⟫_ℂ + y ∧ ‖y‖ ≤ √θ * √(Z * PD.re) := by
  have hsJ : Summable fun i => w i ^ (n + J) :=
    Summable.of_nonneg_of_le (fun i => pow_nonneg (h.nonneg i) _)
      (fun i => pow_le_pow_of_le_one (h.nonneg i) (h.le_one i) (by omega)) hs
  have e1 : (Z : ℂ) * e = ⟪b i₀, A (b i₀)⟫_ℂ +
      ⟪vec b h.nonneg hDJ hsJ (regW i₀) 1, vec b h.nonneg hDJ hsJ (regW i₀) A⟫_ℂ := by
    rw [← he.tsum_eq, show (∑' i, ⟪b i, (K ^ (n + J) * A) (b i)⟫_ℂ) = dtr b (K ^ (n + J) * A)
      from rfl, dtr_right hDJ hsJ h, trace_split hDJ hsJ h]
  refine ⟨_, e1, (norm_inner_le_norm _ _).trans ?_⟩
  have m1 : ‖vec b h.nonneg hDJ hsJ (regW i₀) (1 : E →L[ℂ] E)‖ ≤ √θ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mass_eq, mass_W_one hDJ hsJ h]; linarith
  have m2 : ‖vec b h.nonneg hDJ hsJ (regW i₀) A‖ ≤ √(Z * PD.re) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mass_eq]
    have m3 := mass_le (b := b) h.nonneg hDJ hsJ hDn hs (Set.subset_univ (regW i₀)) (c := 1)
      (fun p _ => by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (h.nonneg _) (h.le_one _)
          (by omega)) (pow_nonneg (h.nonneg _) _))
      zero_le_one A
    rw [one_mul] at m3
    refine m3.trans (le_of_eq ?_)
    have m4 := (hasSum_trace hDn hs h A A).unique hD
    rw [inner_self_c, mass_eq] at m4
    have := congrArg Complex.re m4
    rwa [Complex.ofReal_re, Complex.re_ofReal_mul] at this
  exact mul_le_mul m1 m2 (norm_nonneg _) (Real.sqrt_nonneg _)

set_option maxHeartbeats 1000000 in
/-- **Clustering of a periodic trace, with convergent moments only.** -/
theorem paired_sub_single_le (h : Gapped b K w i₀ 1 ρ) (A : E →L[ℂ] E) {n J S D u v : ℕ}
    (hDS : D ≤ S) (hSn : S ≤ n) (huv : u + v + 2 * S + 2 * J = n)
    (hs : Summable fun i => w i ^ n) {Z θ : ℝ} (hZ : HasSum (fun i => w i ^ (n + 2 * J)) Z)
    (hθ : Z ≤ 1 + θ) (hθJ : ∑' i, w i ^ (n + J) ≤ 1 + θ) (hθ1 : θ ≤ 1) {PS PD e M : ℂ}
    (hS : HasSum (fun i => ⟪b i, (K ^ (n - S) * A.adjoint * K ^ S * A) (b i)⟫_ℂ) (Z * PS))
    (hD : HasSum (fun i => ⟪b i, (K ^ (n - D) * A.adjoint * K ^ D * A) (b i)⟫_ℂ) (Z * PD))
    (he : HasSum (fun i => ⟪b i, (K ^ (n + J) * A) (b i)⟫_ℂ) (Z * e))
    (hM : HasSum (fun i => ((w i ^ u : ℝ) : ℂ) * ⟪(A.adjoint * K ^ S * A) (b i),
      (K ^ v) ((A.adjoint * K ^ S * A) (b i))⟫_ℂ) (Z * M)) :
    ‖PS - star e * e‖ ≤ ρ ^ (S - D) * ‖PD‖ + (4 * √θ * ‖PD‖ + √θ * √‖M‖) := by
  have le_pow : ∀ {p q : ℕ}, p ≤ q → ∀ i, w i ^ q ≤ w i ^ p := fun hpq i =>
    pow_le_pow_of_le_one (h.nonneg i) (h.le_one i) hpq
  have summ : ∀ {q : ℕ}, n ≤ q → Summable fun i => w i ^ q := fun hq =>
    Summable.of_nonneg_of_le (fun i => pow_nonneg (h.nonneg i) _) (le_pow hq) hs
  have hZ1 : 1 ≤ Z := by
    have := one_le_Z (b := b) (Nat.zero_le _) (summ (by omega : n ≤ n + 2 * J)) h
    rwa [hZ.tsum_eq] at this
  have hZ0 : 0 < Z := by linarith
  have hDn : D ≤ n := hDS.trans hSn
  -- traces of the paired words are real sums
  have word : ∀ {t : ℕ} {P : ℂ}, HasSum (fun i => ⟪b i, (K ^ (n - t) * A.adjoint * K ^ t * A)
      (b i)⟫_ℂ) (Z * P) → HasSum (fun i => w i ^ (n - t) *
        (⟪A (b i), (K ^ t) (A (b i))⟫_ℂ).re) (Z * P.re) ∧ P.im = 0 ∧ 0 ≤ P.re := by
    intro t P hP
    simp_rw [inner_adjoint_word h] at hP
    have h1 := Complex.hasSum_re hP
    have h2 := Complex.hasSum_im hP
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h1 h2
    have h3 : Z * P.im = 0 := h2.unique (by
      simp only [(heat_ge h t _ i₀).1, mul_zero]; exact hasSum_zero)
    refine ⟨h1, (mul_eq_zero.1 h3).resolve_left hZ0.ne', ?_⟩
    have h4 := h1.nonneg fun i => mul_nonneg (pow_nonneg (h.nonneg i) _)
      ((mul_nonneg (pow_nonneg (h.nonneg i₀) t) (sq_nonneg _)).trans (heat_ge h t _ i₀).2)
    exact nonneg_of_mul_nonneg_right h4 hZ0
  obtain ⟨sS, iS, pS⟩ := word hS
  obtain ⟨sD, iD, pD⟩ := word hD
  have nPD : ‖PD‖ = PD.re := by
    rw [← Complex.re_add_im PD, iD]; simp [abs_of_nonneg pD]
  set x := A (b i₀) with hx
  set a := ⟪b i₀, x⟫_ℂ with ha
  -- the top state
  have top : (⟪x, (K ^ D) x⟫_ℂ).re ≤ Z * PD.re := by
    have := le_hasSum sD i₀ fun i _ => mul_nonneg (pow_nonneg (h.nonneg i) _)
      ((mul_nonneg (pow_nonneg (h.nonneg i₀) D) (sq_nonneg _)).trans (heat_ge h D _ i₀).2)
    rwa [h.top, one_pow, one_mul] at this
  have aD : ‖a‖ ^ 2 ≤ Z * PD.re := by
    have := (heat_ge h D x i₀).2
    rw [h.top, one_pow, one_mul] at this
    exact this.trans top
  have aS : 0 ≤ (⟪x, (K ^ S) x⟫_ℂ).re - ‖a‖ ^ 2 := by
    have := (heat_ge h S x i₀).2
    rw [h.top, one_pow, one_mul] at this
    linarith
  have decay : (⟪x, (K ^ S) x⟫_ℂ).re - ‖a‖ ^ 2 ≤ ρ ^ (S - D) * (Z * PD.re) := by
    have := vacuum_refinement h x D (S - D)
    rw [Nat.add_sub_cancel' hDS] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg h.rate_nonneg _))
    linarith [sq_nonneg ‖a‖]
  -- the one-point function
  obtain ⟨y, hy, hyn⟩ := one_point h A (by omega) hDn hs hθJ he hD
  -- the thermal part
  have sM : HasSum (fun i => w i ^ u * (⟪(A.adjoint * K ^ S * A) (b i),
      (K ^ v) ((A.adjoint * K ^ S * A) (b i))⟫_ℂ).re) (Z * M.re) := by
    have := Complex.hasSum_re hM
    simpa only [Complex.re_ofReal_mul] using this
  have bn : ∀ i, 0 ≤ (⟪A (b i), (K ^ S) (A (b i))⟫_ℂ).re := fun i =>
    (mul_nonneg (pow_nonneg (h.nonneg i₀) S) (sq_nonneg _)).trans (heat_ge h S _ i₀).2
  obtain ⟨t0, t1⟩ := thermal_cs h bn (l := n + 2 * J) (q := u + v) (k := n - S) (by omega)
    (fun i => by
      have h1 := (heat_ge h v ((A.adjoint * K ^ S * A) (b i)) i).2
      have h2 : ⟪b i, (A.adjoint * K ^ S * A) (b i)⟫_ℂ = ⟪A (b i), (K ^ S) (A (b i))⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
      rw [h2] at h1
      have h3 : (⟪A (b i), (K ^ S) (A (b i))⟫_ℂ).re ^ 2 ≤
          ‖⟪A (b i), (K ^ S) (A (b i))⟫_ℂ‖ ^ 2 :=
        pow_le_pow_left₀ (bn i) (Complex.re_le_norm _) 2
      rw [pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3
        (pow_nonneg (h.nonneg i) v)).trans h1) (pow_nonneg (h.nonneg i) u)) sM hZ sS
  have M0 : 0 ≤ M.re := by
    refine nonneg_of_mul_nonneg_right (sM.nonneg fun i => mul_nonneg (pow_nonneg (h.nonneg i) _)
      ((mul_nonneg (pow_nonneg (h.nonneg i₀) v) (sq_nonneg _)).trans (heat_ge h v _ i₀).2)) hZ0
  have t2 : (Z * PS.re - (⟪x, (K ^ S) x⟫_ℂ).re) / Z ≤ √θ * √‖M‖ := by
    rw [div_le_iff₀ hZ0]
    refine t1.trans ?_
    have z1 : √(Z * M.re) ≤ √‖M‖ * Z := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (norm_nonneg _)]
      have := Complex.re_le_norm M
      nlinarith [mul_le_mul_of_nonneg_left this hZ0.le, norm_nonneg M,
        mul_nonneg (norm_nonneg M) (mul_nonneg hZ0.le (sub_nonneg.2 hZ1))]
    calc √(Z - 1) * √(Z * M.re) ≤ √θ * (√‖M‖ * Z) :=
          mul_le_mul (Real.sqrt_le_sqrt (by linarith)) z1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have fin := scalar_end hZ1 (by linarith) hθ1 pD aD hyn hy aS t0
    (show Z * PS.re = _ by ring)
  have e1 : PS - star e * e = ((PS.re - ‖e‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : star e * e = ((‖e‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [h1, Complex.ofReal_sub]
    congr 1
    exact Complex.ext rfl (by simp [iS])
  rw [e1, Complex.norm_real, Real.norm_eq_abs, nPD]
  refine fin.trans ?_
  have v1 : ((⟪x, (K ^ S) x⟫_ℂ).re - ‖a‖ ^ 2) / Z ≤ ρ ^ (S - D) * PD.re := by
    rw [div_le_iff₀ hZ0]; linarith
  linarith

end YangMills.Transfer

#print axioms YangMills.Transfer.paired_sub_single_le
