import YangMills.TrackCV.Seed

/-!
# Track GU, part 1: hypercube free energies are controlled by the vacuum energies of cubic slices

`vac hβ n = log ‖T_n‖`, the log of the top eigenvalue of the transfer operator on `(ℤ/n)³`.
`bulk G β` is the infinite-volume free energy per site. `exc G β n = log Z(n⁴) - n⁴ bulk ≥ 0`.

`exc_double`: `exc (2n) ≤ exc n + 15 n (vac n - n³ bulk)`, for every gauge group, `β ≥ 0`, `n ≥ 2`,
with no hypothesis on the gap. Only one number per slice enters: excited states have dropped out.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackGU

open YangMillsMassGap MeasureTheory YangMills.TrackA YangMills.TrackCV

variable {d : ℕ} {G : G5A.UGroup d}

/-- Log of the top eigenvalue of the transfer operator on `(ℤ/n)³` (`0` for `n = 0`). -/
def vac {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : ℝ :=
  if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    Real.log ‖R5.transferOpG G (S := fun _ => n) hβ‖

theorem vac_eq {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) [NeZero n] :
    vac (G := G) hβ n = Real.log ‖R5.transferOpG G (S := fun _ => n) hβ‖ :=
  dif_neg (NeZero.ne n)

/-- `t vac ≤ log Z(t × n³) ≤ t vac + C`, with `C` independent of `t`. -/
theorem vac_bounds {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : n ≠ 0) :
    (∀ t, 2 ≤ t → t * vac (G := G) hβ n ≤ R5.FwG G β t n n n) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 2 ≤ t → R5.FwG G β t n n n ≤ t * vac (G := G) hβ n + C := by
  haveI : NeZero n := ⟨hn⟩
  obtain ⟨ι, B, μ, j0, e, c, h0, hmax, hj0, hpos, hB, hZ, -⟩ :=
    spectral_data (G := G) (S := fun _ => n) hβ
  have key : ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (R5.ZqG G β ![t, n, n, n]) := by
    intro t ht
    have e1 : (![t, n, n, n] : Fin 4 → ℕ) = Fin.cons t (fun _ => n) := by
      funext i; fin_cases i <;> rfl
    rw [e1]; exact hZ t ht
  have low : ∀ t, 2 ≤ t → μ j0 ^ t ≤ R5.ZqG G β ![t, n, n, n] := fun t ht =>
    le_hasSum (key t ht) j0 fun i _ => pow_nonneg (h0 i) t
  have low' : ∀ t, 2 ≤ t → t * vac (G := G) hβ n ≤ R5.FwG G β t n n n := by
    intro t ht
    rw [vac_eq, ← hj0, ← Real.log_pow]
    exact Real.log_le_log (pow_pos hpos t) (low t ht)
  refine ⟨low', R5.FwG G β 2 n n n - 2 * vac (G := G) hβ n, ?_, fun t ht => ?_⟩
  · have := low' 2 le_rfl; push_cast at this; linarith
  · have h2 := (pow_pos hpos 2).trans_le (low 2 le_rfl)
    have up : R5.ZqG G β ![t, n, n, n] ≤ μ j0 ^ (t - 2) * R5.ZqG G β ![2, n, n, n] := by
      refine hasSum_le (fun i => ?_) (key t ht) ((key 2 le_rfl).mul_left _)
      calc μ i ^ t = μ i ^ (t - 2) * μ i ^ 2 := by rw [← pow_add]; congr 1; omega
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (hmax i) _)
          (pow_nonneg (h0 i) _)
    have := Real.log_le_log ((pow_pos hpos t).trans_le (low t ht)) up
    rw [Real.log_mul (pow_pos hpos _).ne' h2.ne', Real.log_pow, Nat.cast_sub ht, hj0,
      ← vac_eq] at this
    unfold R5.FwG
    push_cast at this
    linarith

theorem mono {β : ℝ} (hβ : 0 ≤ β) : RPrime.MonoSite (R5.FwG G β) :=
  RPrime.monoSite_of_spectral (R5.ordSpectralRep_wilson (G := G) hβ).toSpectralRep

/-- Free energy per site decreases when all four sides grow. -/
theorem fsite_le {β : ℝ} (hβ : 0 ≤ β) {a b c e a' b' c' e' : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (he : 2 ≤ e) (ha' : a ≤ a') (hb' : b ≤ b') (hc' : c ≤ c') (he' : e ≤ e') :
    RPrime.fsite (R5.FwG G β) a' b' c' e' ≤ RPrime.fsite (R5.FwG G β) a b c e := by
  have H := mono (G := G) hβ
  exact (H.m0 a a' b' c' e' ha ha' (hb.trans hb') (hc.trans hc') (he.trans he')).trans <|
    (H.m1 a b b' c' e' ha hb hb' (hc.trans hc') (he.trans he')).trans <|
      (H.m2 a b c c' e' ha hb hc hc' (he.trans he')).trans (H.m3 a b c e e' ha hb hc he he')

theorem F_eq (β : ℝ) {a b c e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (he : 2 ≤ e) :
    R5.FwG G β a b c e = RPrime.fsite (R5.FwG G β) a b c e * ((a : ℝ) * b * c * e) :=
  RPrime.F_eq_fsite _ (by omega) (by omega) (by omega) (by omega)

/-- **Doubling a torus in one direction** costs at most the vacuum energy density of any smaller
cubic slice. Excited states only help: `log Σ λᵢᵗ` grows no faster than `t log λ₀`. -/
theorem double_le {β : ℝ} (hβ : 0 ≤ β) {T n b c e : ℕ} (hT : 2 ≤ T) (hn : 2 ≤ n)
    (hb : n ≤ b) (hc : n ≤ c) (he : n ≤ e) :
    R5.FwG G β (2 * T) b c e - R5.FwG G β T b c e ≤
      T * ((b : ℝ) * c * e / (n : ℝ) ^ 3) * vac (G := G) hβ n := by
  obtain ⟨ι, μ, j0, h0, hmax, hpos, key⟩ :=
    R5.eigen_family (G := G) hβ (hn.trans hb) (hn.trans hc) (hn.trans he)
  have low : ∀ t, 2 ≤ t → μ j0 ^ t ≤ R5.ZqG G β ![t, b, c, e] := fun t ht =>
    le_hasSum (key t ht) j0 fun i _ => pow_nonneg (h0 i) t
  have hT0 := (pow_pos hpos T).trans_le (low T hT)
  have h2T0 := (pow_pos hpos (2 * T)).trans_le (low (2 * T) (by omega))
  have step : R5.FwG G β (2 * T) b c e - R5.FwG G β T b c e ≤ T * Real.log (μ j0) := by
    have up : R5.ZqG G β ![2 * T, b, c, e] ≤ μ j0 ^ T * R5.ZqG G β ![T, b, c, e] := by
      refine hasSum_le (fun i => ?_) (key (2 * T) (by omega)) ((key T hT).mul_left _)
      rw [two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (hmax i) _) (pow_nonneg (h0 i) _)
    have := Real.log_le_log h2T0 up
    rw [Real.log_mul (pow_pos hpos _).ne' hT0.ne', Real.log_pow] at this
    unfold R5.FwG
    linarith
  obtain ⟨C, hC, hup⟩ := (vac_bounds (G := G) hβ (by omega : n ≠ 0)).2
  have pn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set R : ℝ := (b : ℝ) * c * e / (n : ℝ) ^ 3 with hR
  have hR0 : 0 ≤ R := by positivity
  have main : Real.log (μ j0) ≤ R * vac (G := G) hβ n := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨A, hA⟩ := exists_nat_gt (R * C / δ)
    set t := A + 2 with ht
    have t2 : 2 ≤ t := by omega
    have pt : (0 : ℝ) < t := by positivity
    have a1 : t * Real.log (μ j0) ≤ R5.FwG G β t b c e := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hpos t) (low t t2)
    have a2 : R5.FwG G β t b c e ≤ R * R5.FwG G β t n n n := by
      rw [F_eq β t2 (hn.trans hb) (hn.trans hc) (hn.trans he), F_eq β t2 hn hn hn]
      have h := mul_le_mul_of_nonneg_right
        (fsite_le (G := G) hβ t2 hn hn hn le_rfl hb hc he)
        (by positivity : (0 : ℝ) ≤ (t : ℝ) * b * c * e)
      refine h.trans (le_of_eq ?_)
      rw [hR]; field_simp
    have a3 := mul_le_mul_of_nonneg_left (hup t t2) hR0
    have a4 : R * C ≤ t * δ := by
      rw [div_lt_iff₀ hδ] at hA
      have : (A : ℝ) ≤ t := by rw [ht]; push_cast; linarith
      nlinarith
    have : t * Real.log (μ j0) ≤ t * (R * vac (G := G) hβ n + δ) := by nlinarith
    exact le_of_mul_le_mul_left this pt
  calc _ ≤ _ := step
    _ ≤ T * (R * vac (G := G) hβ n) := mul_le_mul_of_nonneg_left main (Nat.cast_nonneg T)
    _ = _ := by ring

/-- **Doubling a hypercube**: `log Z((2n)⁴) - log Z(n⁴) ≤ 15 n log ‖T_n‖`. -/
theorem cube_double {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) :
    R5.FwG G β (2 * n) (2 * n) (2 * n) (2 * n) - R5.FwG G β n n n n ≤
      15 * n * vac (G := G) hβ n := by
  have S := symSpec G hβ
  have s1 : ∀ a b c e, R5.FwG G β a b c e = R5.FwG G β b a c e := fun a b c e =>
    congrArg Real.log (S.s01 a b c e)
  have s2 : ∀ a b c e, R5.FwG G β a b c e = R5.FwG G β a c b e := fun a b c e =>
    congrArg Real.log (S.s12 a b c e)
  have s3 : ∀ a b c e, R5.FwG G β a b c e = R5.FwG G β a b e c := fun a b c e =>
    congrArg Real.log (S.s23 a b c e)
  have h2 : n ≤ 2 * n := by omega
  have pn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have k1 := double_le (G := G) hβ hn hn le_rfl le_rfl le_rfl
  have k2 := double_le (G := G) hβ hn hn h2 le_rfl le_rfl
  have k3 := double_le (G := G) hβ hn hn h2 h2 le_rfl
  have k4 := double_le (G := G) hβ hn hn h2 h2 h2
  rw [s1 n (2 * n) n n] at k2
  rw [s1 n (2 * n) (2 * n) n, s2 (2 * n) n (2 * n) n] at k3
  rw [s1 n (2 * n) (2 * n) (2 * n), s2 (2 * n) n (2 * n) (2 * n),
    s3 (2 * n) (2 * n) n (2 * n)] at k4
  have e1 : (n : ℝ) * ((n : ℝ) * n * n / (n : ℝ) ^ 3) = n := by field_simp
  have e2 : (n : ℝ) * (((2 * n : ℕ) : ℝ) * n * n / (n : ℝ) ^ 3) = 2 * n := by
    push_cast; field_simp
  have e3 : (n : ℝ) * (((2 * n : ℕ) : ℝ) * (2 * n : ℕ) * n / (n : ℝ) ^ 3) = 4 * n := by
    push_cast; field_simp; ring
  have e4 : (n : ℝ) * (((2 * n : ℕ) : ℝ) * (2 * n : ℕ) * (2 * n : ℕ) / (n : ℝ) ^ 3) = 8 * n := by
    push_cast; field_simp; ring
  rw [e1] at k1; rw [e2] at k2; rw [e3] at k3; rw [e4] at k4
  linarith

/-! ## The bulk free energy -/

variable (G) in
/-- Infinite-volume free energy per site: the infimum over hypercubes. -/
def bulk (β : ℝ) : ℝ := ⨅ n : ℕ, RPrime.fsite (R5.FwG G β) (n + 2) (n + 2) (n + 2) (n + 2)

theorem bulk_bdd {β : ℝ} (hβ : 0 ≤ β) : BddBelow (Set.range fun n : ℕ =>
    RPrime.fsite (R5.FwG G β) (n + 2) (n + 2) (n + 2) (n + 2)) := by
  refine ⟨-(12 * β), ?_⟩
  rintro _ ⟨n, rfl⟩
  have h := ((TrackJ.wilson_wilsonLike G).elementary (n + 2) (n + 2) (n + 2) (n + 2))
  have b := (Real.le_log_iff_exp_le (h.2.1 β)).2 (h.2.2.1 β hβ).2
  show _ ≤ R5.FwG G β (n + 2) (n + 2) (n + 2) (n + 2) / _
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) b
  push_cast; ring

theorem bulk_le {β : ℝ} (hβ : 0 ≤ β) {a b c e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (he : 2 ≤ e) : bulk G β ≤ RPrime.fsite (R5.FwG G β) a b c e := by
  refine (ciInf_le (bulk_bdd (G := G) hβ) (a + b + c + e)).trans ?_
  exact fsite_le hβ ha hb hc he (by omega) (by omega) (by omega) (by omega)

/-- Large hypercubes reach the bulk value. -/
theorem exists_fsite_le {β : ℝ} (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, 2 ≤ N ∧ ∀ n, N ≤ n →
    RPrime.fsite (R5.FwG G β) n n n n ≤ bulk G β + δ := by
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (show bulk G β < bulk G β + δ by linarith)
  exact ⟨k + 2, by omega, fun n hn => (fsite_le hβ (by omega) (by omega) (by omega) (by omega)
    hn hn hn hn).trans hk.le⟩

variable (G) in
/-- `log Z(n⁴)` minus its bulk value. -/
def exc (β : ℝ) (n : ℕ) : ℝ := R5.FwG G β n n n n - (n : ℝ) ^ 4 * bulk G β

/-- **Finite-size vacuum energy** (Casimir energy) of the slice `(ℤ/n)³`: `log ‖T_n‖ - n³ bulk`.
One number per slice; no excited state enters. -/
def cas {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : ℝ := vac (G := G) hβ n - (n : ℝ) ^ 3 * bulk G β

theorem exc_eq (β : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    exc G β n = (n : ℝ) ^ 4 * (RPrime.fsite (R5.FwG G β) n n n n - bulk G β) := by
  unfold exc; rw [F_eq β hn hn hn hn]; ring

theorem exc_nonneg {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) : 0 ≤ exc G β n := by
  rw [exc_eq β hn]
  exact mul_nonneg (by positivity) (sub_nonneg.2 (bulk_le hβ hn hn hn hn))

/-- `exc / volume` decreases. -/
theorem exc_le_scale {β : ℝ} (hβ : 0 ≤ β) {a n : ℕ} (ha : 2 ≤ a) (hn : a ≤ n) :
    (a : ℝ) ^ 4 * exc G β n ≤ (n : ℝ) ^ 4 * exc G β a := by
  rw [exc_eq β ha, exc_eq β (ha.trans hn)]
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right
    (fsite_le (G := G) hβ ha ha ha ha hn hn hn hn) (bulk G β))
    (by positivity : (0 : ℝ) ≤ (a : ℝ) ^ 4 * (n : ℝ) ^ 4)
  linarith

theorem cas_nonneg {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) : 0 ≤ cas (G := G) hβ n := by
  obtain ⟨C, hC, hup⟩ := (vac_bounds (G := G) hβ (by omega : n ≠ 0)).2
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨A, hA⟩ := exists_nat_gt (C / δ)
  have t2 : 2 ≤ A + 2 := by omega
  have a := mul_le_mul_of_nonneg_right (bulk_le (G := G) hβ t2 hn hn hn)
    (by positivity : (0 : ℝ) ≤ ((A + 2 : ℕ) : ℝ) * n * n * n)
  rw [← F_eq β t2 hn hn hn] at a
  have b := hup (A + 2) t2
  rw [div_lt_iff₀ hδ] at hA
  have pt : (0 : ℝ) < ((A + 2 : ℕ) : ℝ) := by positivity
  have hAt : (A : ℝ) * δ ≤ ((A + 2 : ℕ) : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) hδ.le
  have : ((A + 2 : ℕ) : ℝ) * 0 ≤ ((A + 2 : ℕ) : ℝ) * (cas (G := G) hβ n + δ) := by
    unfold cas; nlinarith
  exact le_of_mul_le_mul_left this pt

/-- `n (log ‖T_n‖ - n³ bulk) ≤ exc n`. -/
theorem cas_le_exc {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) :
    n * cas (G := G) hβ n ≤ exc G β n := by
  have := (vac_bounds (G := G) hβ (by omega : n ≠ 0)).1 n hn
  unfold cas exc
  nlinarith

/-- **The recursion.** No gap, no hypothesis: `exc (2n) ≤ exc n + 15 n cas n`. -/
theorem exc_double {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) :
    exc G β (2 * n) ≤ exc G β n + 15 * n * cas (G := G) hβ n := by
  have := cube_double (G := G) hβ hn
  unfold exc cas
  push_cast
  nlinarith

theorem cubeDef_le_exc {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) :
    cubeDef G β n ≤ 256 * exc G β n := by
  have := exc_nonneg (G := G) hβ (by omega : 2 ≤ 4 * n)
  unfold exc at *
  unfold cubeDef
  push_cast at this
  nlinarith

end YangMills.TrackGU

#print axioms YangMills.TrackGU.exc_double
