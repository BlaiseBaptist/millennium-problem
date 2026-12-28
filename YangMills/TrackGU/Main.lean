import YangMills.TrackGU.Volume

/-!
# Track GU, part 2: the seed is a uniform gap plus additivity of the vacuum energy

`VacAdd hβ`: `log ‖T_n‖ - log ‖T_{2n}‖ / 8 → 0`. The volume of the slice of side `2n` is 8 times
that of side `n`, so this says the ground-state energy is volume times a constant, plus `o(1)`.

* `subUV_of_vacAdd`: `VacAdd` implies Track CV's `SubUV`. No gap is used.
* `seed_iff_gap_vac`, `t2_iff_vac`: seed iff uniform gap and `VacAdd`; the same for T2.
* `gap_dichotomy`: a uniform gap `m` with no seed forces a finite-size vacuum energy of at least
  `m / 5000` on arbitrarily large slices.
* `t3_iff_vac`: T3 iff `ScalingGap`, `ScalingVac` and `UVOne`.

`UniformGap`, `VacAdd`, `ScalingGap`, `ScalingVac` and `UVOne` are **open** for SU(2) at large `β`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackGU

open YangMillsMassGap MeasureTheory YangMills.TrackA YangMills.TrackCV

variable {d : ℕ} {G : G5A.UGroup d}

/-- `log ‖T_n‖ - log ‖T_{2n}‖ / 8`: failure of the vacuum energy to be additive in the volume. -/
def vacDef {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : ℝ := vac (G := G) hβ n - vac (G := G) hβ (2 * n) / 8

theorem cas_step {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    cas (G := G) hβ n = vacDef (G := G) hβ n + cas (G := G) hβ (2 * n) / 8 := by
  unfold cas vacDef; push_cast; ring

theorem vacDef_le_cas {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) :
    vacDef (G := G) hβ n ≤ cas (G := G) hβ n := by
  have := cas_nonneg (G := G) hβ (by omega : 2 ≤ 2 * n)
  rw [cas_step hβ n]; linarith

/-- Telescoping: a bound on `x j - x (j+1) / r` along the whole sequence bounds `x 0`. -/
theorem telescope {x : ℕ → ℝ} {r ε : ℝ} (hr : 1 < r) (h : ∀ j, x j ≤ ε + x (j + 1) / r)
    (hx : ∀ δ : ℝ, 0 < δ → ∃ j, x j / r ^ j ≤ δ) (hε : 0 ≤ ε) : x 0 ≤ ε * (r / (r - 1)) := by
  have r0 : 0 < r := by linarith
  have r1 : 0 < r - 1 := by linarith
  have key : ∀ j, x 0 ≤ ε * (r / (r - 1)) * (1 - 1 / r ^ j) + x j / r ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have a := div_le_div_of_nonneg_right (h j) (pow_pos r0 j).le
      refine ih.trans ((add_le_add_right a _).trans (le_of_eq ?_))
      rw [pow_succ]; field_simp; ring
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨j, hj⟩ := hx δ hδ
  have p : 0 ≤ ε * (r / (r - 1)) := by positivity
  have q : 0 ≤ 1 / r ^ j := by positivity
  nlinarith [key j, mul_nonneg p q]

/-- `cas` is recovered from `vacDef` along the doubling sequence of `n`. -/
theorem cas_le_of_vacDef {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ j, vacDef (G := G) hβ (2 ^ j * n) ≤ ε) : cas (G := G) hβ n ≤ ε * (8 / 7) := by
  have pn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have := telescope (x := fun j => cas (G := G) hβ (2 ^ j * n)) (r := 8) (ε := ε) (by norm_num)
    (fun j => ?_) (fun δ hδ => ?_) hε
  · norm_num at this; linarith
  · rw [cas_step hβ (2 ^ j * n), show 2 ^ (j + 1) * n = 2 * (2 ^ j * n) by ring]
    linarith [h j]
  · obtain ⟨N, hN2, hN⟩ := exists_fsite_le (G := G) hβ (show 0 < δ / (n : ℝ) ^ 3 by positivity)
    refine ⟨N, ?_⟩
    set M := 2 ^ N * n with hM
    have hNM : N ≤ M := (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ (by omega))
    have M2 : 2 ≤ M := hN2.trans hNM
    have pM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have a := cas_le_exc (G := G) hβ M2
    rw [exc_eq β M2] at a
    have b : RPrime.fsite (R5.FwG G β) M M M M - bulk G β ≤ δ / (n : ℝ) ^ 3 := by
      linarith [hN M hNM]
    have c := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 4)
    have e : cas (G := G) hβ M ≤ (M : ℝ) ^ 3 * (δ / (n : ℝ) ^ 3) := by
      refine le_of_mul_le_mul_left ((a.trans c).trans (le_of_eq ?_)) pM
      ring
    rw [div_le_iff₀ (by positivity)]
    refine e.trans (le_of_eq ?_)
    rw [hM]; push_cast
    have : ((2 : ℝ) ^ N) ^ 3 = 8 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, this]; field_simp

/-- Iterated recursion: with `cas ≤ c` along the doubling sequence, `exc` grows at most linearly,
with slope `15 c`. -/
theorem exc_le_linear {β : ℝ} (hβ : 0 ≤ β) {a : ℕ} (ha : 2 ≤ a) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, cas (G := G) hβ (2 ^ j * a) ≤ c) (k : ℕ) :
    exc G β (2 ^ k * a) ≤ exc G β a + 15 * c * ((2 ^ k * a : ℕ) : ℝ) := by
  induction k with
  | zero => simp only [pow_zero, one_mul]; nlinarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) a)]
  | succ k ih =>
    have h2 : 2 ≤ 2 ^ k * a := ha.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have s := exc_double (G := G) hβ h2
    have t := mul_le_mul_of_nonneg_left (h k)
      (by positivity : (0 : ℝ) ≤ 15 * ((2 ^ k * a : ℕ) : ℝ))
    rw [show 2 ^ (k + 1) * a = 2 * (2 ^ k * a) by ring]
    push_cast at *
    linarith

/-! ## Fixed coupling -/

/-- **Additive vacuum energy. Open for SU(2).** One number per slice: no excited state enters. -/
def VacAdd {β : ℝ} (hβ : 0 ≤ β) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → vacDef (G := G) hβ n ≤ ε

/-- Hypercube defect along a doubling sequence, from a bound on the finite-size vacuum energy. -/
theorem cubeDef_le_linear {β : ℝ} (hβ : 0 ≤ β) {a : ℕ} (ha : 2 ≤ a) {c : ℝ} (hc : 0 < c)
    (h : ∀ j, cas (G := G) hβ (2 ^ j * a) ≤ c) (N : ℕ) :
    ∃ T, N ≤ T ∧ cubeDef G β T ≤ 4000 * c * T := by
  obtain ⟨A, hA⟩ := exists_nat_gt (256 * exc G β a / (160 * c))
  set k := N + A with hk
  have hkT : k ≤ 2 ^ k * a := (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨2 ^ k * a, by omega, ?_⟩
  have h1 := cubeDef_le_exc (G := G) hβ (ha.trans (Nat.le_mul_of_pos_left a
    (by positivity : 0 < 2 ^ k)))
  have h2 := exc_le_linear hβ ha hc.le h k
  have h3 : (A : ℝ) ≤ ((2 ^ k * a : ℕ) : ℝ) := by exact_mod_cast (by omega : A ≤ 2 ^ k * a)
  rw [div_lt_iff₀ (by positivity)] at hA
  nlinarith

/-- **Additive vacuum energy gives Track CV's ultraviolet bound**, with no gap assumed. -/
theorem subUV_of_vacAdd {β : ℝ} (hβ : 0 ≤ β) (h : VacAdd (G := G) hβ) : SubUV G β := by
  intro ε hε N
  obtain ⟨M, hM⟩ := h (ε / 5000) (by positivity)
  have ha : ∀ j, M + 2 ≤ 2 ^ j * (M + 2) := fun j => Nat.le_mul_of_pos_left _ (by positivity)
  have hcas : ∀ j, cas (G := G) hβ (2 ^ j * (M + 2)) ≤ ε / 4000 := by
    intro j
    have hj := ha j
    exact (cas_le_of_vacDef hβ (by omega) (by positivity) fun i => hM _
      ((by omega : M ≤ 2 ^ j * (M + 2)).trans (Nat.le_mul_of_pos_left _ (by positivity)))).trans
        (by linarith)
  obtain ⟨T, hT, hc⟩ := cubeDef_le_linear (G := G) hβ (by omega : 2 ≤ M + 2) (by positivity) hcas N
  exact ⟨T, hT, hc.trans (le_of_eq (by ring))⟩

/-- After a seed the hypercube excess is bounded at every large side. -/
theorem exc_of_seed {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (h : SeedAt G β L) {n : ℕ}
    (hn : 2201 * L ≤ n) : exc G β n ≤ 16 := by
  have hL := h.1
  have H := RPrime.hyp_of_ordSpectral (R5.ordSpectralRep_wilson (G := G) hβ)
  have key : ∀ S, 1100 * L ≤ S → E8.Ddef (R5.FwG G β) (2 * S) ≤ 0.005 := by
    intro S hS
    have hD : E8.seed0 (R5.FwG G β) S ≤ 0.008 :=
      (defect_decay hβ h (by omega : L ≤ S)).trans (small_defect (by omega) hS)
    refine (E8.E8_step2 H S (by omega) le_rfl hD (by rw [seed1_eq]; exact hD)
      (by rw [seed2_eq]; exact hD) (by rw [seed3_eq]; exact hD)).trans (by norm_num)
  have even : ∀ S, 1100 * L ≤ S → exc G β (2 * S) ≤ 1 := by
    intro S hS
    have pS : (0 : ℝ) < ((2 * S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * S)
    have := telescope (x := fun j => exc G β (2 ^ j * (2 * S))) (r := 16) (ε := 0.005)
      (by norm_num) (fun j => ?_) (fun δ hδ => ?_) (by norm_num)
    · norm_num at this ⊢; linarith
    · have hj : S ≤ 2 ^ j * S := Nat.le_mul_of_pos_left _ (by positivity)
      have k := key (2 ^ j * S) (hS.trans hj)
      unfold E8.Ddef at k
      rw [show 2 ^ (j + 1) * (2 * S) = 2 * (2 * (2 ^ j * S)) by ring,
        show 2 ^ j * (2 * S) = 2 * (2 ^ j * S) by ring]
      unfold exc
      push_cast at k ⊢
      linarith
    · obtain ⟨N, hN2, hN⟩ := exists_fsite_le (G := G) hβ
        (show 0 < δ / ((2 * S : ℕ) : ℝ) ^ 4 by positivity)
      refine ⟨N, ?_⟩
      set M := 2 ^ N * (2 * S) with hM
      have hNM : N ≤ M := (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ (by omega))
      show exc G β M / 16 ^ N ≤ δ
      rw [exc_eq β (hN2.trans hNM), div_le_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left (by linarith [hN M hNM] :
        RPrime.fsite (R5.FwG G β) M M M M - bulk G β ≤ δ / ((2 * S : ℕ) : ℝ) ^ 4)
        (by positivity)).trans (le_of_eq ?_)
      have : ((2 : ℝ) ^ N) ^ 4 = 16 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hM]; push_cast
      rw [mul_pow, this]
      have pS' : (S : ℝ) ≠ 0 := by push_cast at pS; intro h; rw [h] at pS; simp at pS
      field_simp
  set S := n / 2 with hS
  have hS1 : 1100 * L ≤ S := by omega
  have a := exc_le_scale (G := G) hβ (by omega : 2 ≤ 2 * S) (by omega : 2 * S ≤ n)
  have b := even S hS1
  have pS : (0 : ℝ) < ((2 * S : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * S)
  have c : (n : ℝ) ≤ 2 * ((2 * S : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (2 * S))
  have e : (n : ℝ) ^ 4 ≤ 16 * ((2 * S : ℕ) : ℝ) ^ 4 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg n) c 4).trans (le_of_eq (by ring))
  have f : ((2 * S : ℕ) : ℝ) ^ 4 * exc G β n ≤ ((2 * S : ℕ) : ℝ) ^ 4 * 16 := by
    refine a.trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans ?_)
    linarith
  exact le_of_mul_le_mul_left f (by positivity)

/-- After a seed the finite-size vacuum energy is at most `16 / n`. -/
theorem cas_of_seed {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (h : SeedAt G β L) {n : ℕ}
    (hn : 2201 * L ≤ n) : n * cas (G := G) hβ n ≤ 16 := by
  have hL := h.1
  exact (cas_le_exc hβ (by omega)).trans (exc_of_seed hβ h hn)

theorem vacAdd_of_seed {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (h : SeedAt G β L) : VacAdd (G := G) hβ := by
  intro ε hε
  have hL := h.1
  obtain ⟨A, hA⟩ := exists_nat_gt (16 / ε)
  refine ⟨2201 * L + A, fun n hn => (vacDef_le_cas hβ (by omega)).trans ?_⟩
  have pn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a := cas_of_seed (G := G) hβ h (by omega : 2201 * L ≤ n)
  rw [div_lt_iff₀ hε] at hA
  have b : (A : ℝ) ≤ n := by exact_mod_cast (by omega : A ≤ n)
  exact le_of_mul_le_mul_left (by nlinarith : (n : ℝ) * cas (G := G) hβ n ≤ n * ε) pn

/-- **The seed is a uniform gap plus an additive vacuum energy, exactly.** Every gauge group,
every `β ≥ 0`. -/
theorem seed_iff_gap_vac {β : ℝ} (hβ : 0 ≤ β) :
    (∃ L, SeedAt G β L) ↔ UniformGap G hβ ∧ VacAdd (G := G) hβ :=
  ⟨fun ⟨_, h⟩ => ⟨uniform_gap_of_seed hβ h, vacAdd_of_seed hβ h⟩,
    fun h => seed_of_gap_uv hβ h.1 (subUV_of_vacAdd hβ h.2)⟩

/-- **T2 is a uniform SU(2) gap and an additive vacuum energy at every coupling.** -/
theorem t2_iff_vac : SU2AllCouplings ↔ ∀ β (hβ : 0 ≤ β),
    UniformGap G5A.UGroup.su2 hβ ∧ VacAdd (G := G5A.UGroup.su2) hβ :=
  forall₂_congr fun _ hβ => seed_iff_gap_vac hβ

/-- Quantitative form: finite-size vacuum energy below `m / 4000` along one doubling sequence. -/
theorem seed_of_gap_cas {β : ℝ} (hβ : 0 ≤ β) {m : ℝ} (hm : 0 < m)
    (hg : ∀ (n : ℕ) [NeZero n], HasGap G hβ n m) {a : ℕ} (ha : 2 ≤ a)
    (h : ∀ j, cas (G := G) hβ (2 ^ j * a) ≤ m / 4000) : ∃ L, SeedAt G β L := by
  obtain ⟨A, hA⟩ := exists_nat_gt (8 / m)
  obtain ⟨T, hT, hc⟩ := cubeDef_le_linear (G := G) hβ ha (by positivity) h (A + 256)
  haveI : NeZero (2 * (2 * T)) := ⟨by omega⟩
  have hs := slab_four_le (G := G) hβ (by omega : 2 ≤ T)
  rw [show 4 * T = 2 * (2 * T) by ring] at hs
  refine ⟨2 * T, seed_of_gap hβ (by omega) (hg _) (by omega : 2 ≤ T) (by omega)
    (hs.trans (by linarith : _ ≤ m * T / 2)) ?_⟩
  rw [div_lt_iff₀ hm] at hA
  have : (A : ℝ) ≤ T := by exact_mod_cast (by omega : A ≤ T)
  push_cast
  nlinarith

/-- **What a gap without a seed would look like.** If all slices have gap `m` and there is no seed,
the vacuum energy misses additivity by at least `m / 5000` on arbitrarily large slices. -/
theorem gap_dichotomy {β : ℝ} (hβ : 0 ≤ β) {m : ℝ} (hm : 0 < m)
    (hg : ∀ (n : ℕ) [NeZero n], HasGap G hβ n m) (hs : ¬ ∃ L, SeedAt G β L) (N : ℕ) :
    ∃ n, N ≤ n ∧ m / 5000 < vacDef (G := G) hβ n := by
  by_contra hc
  push Not at hc
  refine hs (seed_of_gap_cas hβ hm hg (by omega : 2 ≤ N + 2) fun j => ?_)
  have hj : N + 2 ≤ 2 ^ j * (N + 2) := Nat.le_mul_of_pos_left _ (by positivity)
  exact (cas_le_of_vacDef hβ (by omega) (by positivity) fun i => hc _
    ((by omega : N ≤ 2 ^ j * (N + 2)).trans (Nat.le_mul_of_pos_left _ (by positivity)))).trans
      (by linarith)

/-! ## Scaling -/

/-- **Additive vacuum energy in physical units. Open.** -/
def ScalingVac : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K β₁ : ℝ, ∀ (β : ℝ) (hβ : 0 ≤ β), β₁ ≤ β → ∀ n : ℕ,
    K * twoLoopLength β ≤ n → vacDef (G := G5A.UGroup.su2) hβ n * twoLoopLength β ≤ ε

/-- **An ultraviolet bound at one physical size. Open.** The free energy of one hypercube of
physical size of order one differs from its bulk value by at most `U`, uniformly in `β`. -/
def UVOne : Prop :=
  ∃ U K₀ K₁ β₁ : ℝ, 0 < K₀ ∧ ∀ β, β₁ ≤ β → ∃ T : ℕ, K₀ * twoLoopLength β ≤ T ∧
    (T : ℝ) ≤ K₁ * twoLoopLength β ∧ exc G5A.UGroup.su2 β T ≤ U

theorem scalingUV_of_vac (hv : ScalingVac) (hu : UVOne) : ScalingUV := by
  obtain ⟨U, K₀, K₁, β₁, hK₀, hu⟩ := hu
  intro ε K hε
  obtain ⟨K₂, β₂, hv⟩ := hv (ε / 10000) (by positivity)
  obtain ⟨A, hA⟩ := exists_nat_gt (|K₂| / K₀)
  set V : ℝ := 16 ^ A * |U| with hV
  have hV0 : 0 ≤ V := by positivity
  obtain ⟨B, hB⟩ := exists_nat_gt (|K| / K₀ + 512 * V / (ε * K₀))
  refine ⟨2 ^ B * (2 ^ A * K₁), max β₁ (max β₂ (9 + 18 / K₀)), fun β hβ => ?_⟩
  have b1 : β₁ ≤ β := (le_max_left _ _).trans hβ
  have b2 : β₂ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have b3 : 9 + 18 / K₀ ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have q0 : 0 < 2 / K₀ := by positivity
  have q1 : 0 < 18 / K₀ := by positivity
  have b0 : 0 ≤ β := by linarith
  have hl : 2 / K₀ ≤ twoLoopLength β := by
    have h1 := TrackV.exp_le_twoLoop (by linarith : 1 ≤ β)
    have h2 : 18 / K₀ = 9 * (2 / K₀) := by ring
    linarith [Real.add_one_le_exp β]
  obtain ⟨T, t1, t2, t3⟩ := hu β b1
  set ℓ := twoLoopLength β with hℓ
  have hl0 : 0 < ℓ := by linarith
  have T2 : 2 ≤ T := by
    rw [div_le_iff₀ hK₀] at hl
    exact_mod_cast (by linarith : (2 : ℝ) ≤ T)
  have pA : (A : ℝ) ≤ 2 ^ A := by exact_mod_cast (Nat.lt_two_pow_self (n := A)).le
  have pB : (B : ℝ) ≤ 2 ^ B := by exact_mod_cast (Nat.lt_two_pow_self (n := B)).le
  set a := 2 ^ A * T with ha
  have hTa : T ≤ a := Nat.le_mul_of_pos_left _ (by positivity)
  have ha1 : |K₂| * ℓ ≤ a := by
    rw [div_lt_iff₀ hK₀] at hA
    rw [ha]; push_cast
    calc _ ≤ 2 ^ A * K₀ * ℓ := mul_le_mul_of_nonneg_right
          (hA.le.trans (mul_le_mul_of_nonneg_right pA hK₀.le)) hl0.le
      _ = 2 ^ A * (K₀ * ℓ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t1 (by positivity)
  -- the excess at `a`: at most the volume factor `16 ^ A`
  have exc_a : exc G5A.UGroup.su2 β a ≤ V := by
    have s := exc_le_scale (G := G5A.UGroup.su2) b0 T2 hTa
    have pT : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have e : (a : ℝ) ^ 4 = (T : ℝ) ^ 4 * 16 ^ A := by
      have : ((2 : ℝ) ^ A) ^ 4 = 16 ^ A := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [ha]; push_cast; rw [mul_pow, this]; ring
    rw [e, mul_assoc] at s
    exact (le_of_mul_le_mul_left s (by positivity)).trans
      (mul_le_mul_of_nonneg_left (t3.trans (le_abs_self U)) (by positivity))
  have hc : ∀ j, cas (G := G5A.UGroup.su2) b0 (2 ^ j * a) ≤ ε / (7680 * ℓ) := by
    intro j
    have hj : a ≤ 2 ^ j * a := Nat.le_mul_of_pos_left _ (by positivity)
    refine (cas_le_of_vacDef b0 (by omega) (ε := ε / 10000 / ℓ) (by positivity) fun i => ?_).trans ?_
    · rw [le_div_iff₀ hl0]
      refine hv β b0 b2 _ ?_
      have h1 : a ≤ 2 ^ i * (2 ^ j * a) := hj.trans (Nat.le_mul_of_pos_left _ (by positivity))
      have h2 : (a : ℝ) ≤ ((2 ^ i * (2 ^ j * a) : ℕ) : ℝ) := by exact_mod_cast h1
      exact ((mul_le_mul_of_nonneg_right (le_abs_self K₂) hl0.le).trans ha1).trans h2
    · have : 0 < ε / ℓ := by positivity
      have e1 : ε / 10000 / ℓ * (8 / 7) = ε / ℓ * (1 / 8750) := by field_simp; norm_num
      have e2 : ε / (7680 * ℓ) = ε / ℓ * (1 / 7680) := by field_simp
      rw [e1, e2]; exact mul_le_mul_of_nonneg_left (by norm_num) this.le
  have a2 : 2 ≤ a := by omega
  have h1 := exc_le_linear b0 a2 (by positivity) hc B
  set n := 2 ^ B * a with hn
  have h2 := cubeDef_le_exc (G := G5A.UGroup.su2) b0
    (a2.trans (Nat.le_mul_of_pos_left a (by positivity : 0 < 2 ^ B)))
  have hBn : B * K₀ * ℓ ≤ n := by
    have h3 : (T : ℝ) ≤ a := by exact_mod_cast hTa
    calc B * K₀ * ℓ = B * (K₀ * ℓ) := by ring
      _ ≤ 2 ^ B * (a : ℝ) := mul_le_mul pB (t1.trans h3) (by positivity) (by positivity)
      _ = n := by rw [hn]; push_cast; ring
  have hB' : |K| + 512 * V / ε < B * K₀ := by
    have e : |K| / K₀ + 512 * V / (ε * K₀) = (|K| + 512 * V / ε) / K₀ := by field_simp
    rwa [e, div_lt_iff₀ hK₀] at hB
  have pV : 0 ≤ 512 * V / ε := by positivity
  refine ⟨n, ?_, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right ?_ hl0.le).trans hBn
    linarith [le_abs_self K]
  · rw [hn, ha]; push_cast
    calc (2 : ℝ) ^ B * (2 ^ A * T) ≤ 2 ^ B * (2 ^ A * (K₁ * ℓ)) := by gcongr
      _ = _ := by ring
  · have h4 : 512 * V / ε ≤ n / ℓ := by
      rw [le_div_iff₀ hl0]
      exact (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg K]) hl0.le).trans hBn
    rw [div_le_iff₀ hε] at h4
    have e3 : 15 * (ε / (7680 * ℓ)) * (n : ℝ) = n / ℓ * ε / 512 := by field_simp; ring
    rw [e3] at h1
    have e4 : ε * ((n : ℝ) / ℓ) = n / ℓ * ε := by ring
    rw [e4]; linarith

theorem scalingVac_of_t3 (h : SU2ScalingSeed) : ScalingVac := by
  obtain ⟨K₀, β₀, hK₀, hβ₀, H⟩ := h
  intro ε hε
  refine ⟨2201 * K₀ + 16 / ε, max β₀ 9, fun β hβ hb n hn => ?_⟩
  have hl := one_le_twoLoop ((le_max_right _ _).trans hb)
  obtain ⟨L, hL, hLK⟩ := H β ((le_max_left _ _).trans hb)
  set ℓ := twoLoopLength β
  have hl0 : 0 < ℓ := by linarith
  have q : 0 ≤ 16 / ε * ℓ := by positivity
  have hnL : 2201 * L ≤ n := by
    have : (2201 : ℝ) * L ≤ n := by linarith
    exact_mod_cast this
  have h2 : 2 ≤ n := by have := hL.1; omega
  have pn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a := cas_of_seed hβ hL hnL
  have b : 16 * ℓ ≤ n * ε := by
    have : 16 / ε * ℓ ≤ n := by nlinarith [mul_pos hK₀ hl0]
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at this
    exact this
  have c := mul_le_mul_of_nonneg_right a hl0.le
  refine (mul_le_mul_of_nonneg_right (vacDef_le_cas hβ h2) hl0.le).trans ?_
  refine le_of_mul_le_mul_left ?_ pn
  linarith

theorem uvOne_of_t3 (h : SU2ScalingSeed) : UVOne := by
  obtain ⟨K₀, β₀, hK₀, hβ₀, H⟩ := h
  refine ⟨16, 2201 * K₀, 2201 * K₀ + 1, max β₀ 9, by positivity, fun β hb => ?_⟩
  have h9 := (le_max_right _ _).trans hb
  have hl := one_le_twoLoop h9
  obtain ⟨L, hL, hLK⟩ := H β ((le_max_left _ _).trans hb)
  have s1 := Nat.le_ceil (2201 * K₀ * twoLoopLength β)
  have s2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2201 * K₀ * twoLoopLength β)
  refine ⟨⌈2201 * K₀ * twoLoopLength β⌉₊, s1, by linarith, exc_of_seed (by linarith) hL ?_⟩
  have : (2201 : ℝ) * L ≤ ⌈2201 * K₀ * twoLoopLength β⌉₊ := by linarith
  exact_mod_cast this

/-- **T3 is a physical gap, an additive vacuum energy in physical units, and an ultraviolet bound
at one physical size, exactly.** -/
theorem t3_iff_vac : SU2ScalingSeed ↔ ScalingGap ∧ ScalingVac ∧ UVOne :=
  ⟨fun h => ⟨scaling_gap_of_T3 h, scalingVac_of_t3 h, uvOne_of_t3 h⟩,
    fun h => t3_of_gap_uv h.1 (scalingUV_of_vac h.2.1 h.2.2)⟩

end YangMills.TrackGU

#print axioms YangMills.TrackGU.subUV_of_vacAdd
#print axioms YangMills.TrackGU.seed_iff_gap_vac
#print axioms YangMills.TrackGU.t2_iff_vac
#print axioms YangMills.TrackGU.gap_dichotomy
#print axioms YangMills.TrackGU.t3_iff_vac
