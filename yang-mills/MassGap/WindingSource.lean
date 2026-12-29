import MassGap.Winding
import MassGap.ReferenceSource

/-! # `CouplingMatch` and `VacuumDifference` from per-step locality

`ReferenceSource` compares two cutoffs, and needs that the coupling seen at a fixed period, and the
difference of two vacuum constants, converge in the cutoff **uniformly in the period** `p` of the tuning.
The source has convergence at each fixed period only. The uniformity comes from winding:

* `offset_period`: for two tuning periods `p ≥ p₀` and one cutoff, the couplings seen at period `q` are
  close, since the two bare couplings are nearly the same on the torus of period `p₀`;
* `offset_mesh`: at one tuning period, they converge in the cutoff;
* `couplingMatch`: both together. `vacuumDifference`: the sum over all levels has a tail that is small
  uniformly, and each term converges.

In both, a comparison at a deep level `n` is carried down to level 0. This costs `(denominator n)^a`, and
the winding at level `n` is smaller than that. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open Filter MeasureTheory Topology Set

namespace WilsonFamily
variable {g : GaugeGroup} {C : WilsonFamily g}
namespace TorusFlow
variable (F : C.TorusFlow)

/-- **Convergence facts on one torus** (hypothesis; all in the source except `cost_cauchy`).

* `track`: `Contest.track`, `YM/FullVolume/Gain/Resolve.lean:31`: the whole run depends on the unit-scale
  coupling in a Lipschitz way, uniformly in cutoff and period. `Tr n` absorbs the units at level `n`.
* `covers`: `Contest.born`, same file, line 66.
* `cauchy`: `Winter.analytic`, `YM/FullVolume/Glide/Vac.lean` (couplings and activities converge, uniformly
  in the offset on compact sets, **at fixed period and level**).
* `cost_cauchy`: the same for the vacuum constant added by one step. Not stated in the source; the exact
  formula `office` writes it in terms of quantities that converge. -/
structure Limits (r : ℝ) (Tr : ℕ → ℝ) : Prop where
  pos : 0 < r
  track_nonneg : ∀ n, 0 ≤ Tr n
  track : ∀ {N q n : ℕ} {β β' : ℝ}, n ≤ N → F.Survives N q β → F.Survives N q β' →
    |F.offset N q β| ≤ r → |F.offset N q β'| ≤ r →
    dist (F.traj N q β n) (F.traj N q β' n) ≤ Tr n * |F.offset N q β - F.offset N q β'|
  covers : ∀ (N q : ℕ) (b : ℝ), |b| ≤ r → ∃ β, F.Survives N q β ∧ F.offset N q β = b
  cauchy : ∀ (q n : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, ∀ N M, M₀ ≤ N → M₀ ≤ M → ∀ β β',
    F.Survives N q β → F.Survives M q β' → |F.offset N q β| ≤ r →
    F.offset N q β = F.offset M q β' → dist (F.traj N q β n) (F.traj M q β' n) ≤ ε
  cost_cauchy : ∀ (q n : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, ∀ N M, M₀ ≤ N → M₀ ≤ M → ∀ β β',
    F.Survives N q β → F.Survives M q β' → |F.offset N q β| ≤ r →
    F.offset N q β = F.offset M q β' →
    |F.cost N n q (F.traj N q β (n + 1)) - F.cost M n q (F.traj M q β' (n + 1))| ≤ ε

/-- `L` (the scalar facts of `ReferenceSource`) is read off from the recursion `F`; see `Reads`. -/
structure ReadsLimits (L : C.TorusLimits) (r : ℝ) : Prop where
  radius : r ≤ L.radius
  bare_eq : ∀ N q β, F.Survives N q β → |F.offset N q β| ≤ r → L.bare (F.offset N q β) N q = β
  vac_eq : ∀ b N q, |b| ≤ L.radius → L.vac b N q = F.vac N q (L.bare b N q) 0

variable {F} {ρ r : ℝ} {a P : ℕ} {e Tr : ℕ → ℝ}

theorem OneTorus.den_zero (H : F.OneTorus ρ a) : C.den 0 = 1 := by
  unfold den; rw [H.unit]; norm_num

theorem OneTorus.two_pow_le (H : F.OneTorus ρ a) (n : ℕ) : (2 : ℝ) ^ n ≤ C.den n := by
  induction n with
  | zero => rw [H.den_zero, pow_zero]
  | succ n ih => rw [pow_succ]; linarith [H.block_real n]

/-- Carrying a comparison from level `n` down to level 0, on one torus at one cutoff. -/
theorem OneTorus.down (H : F.OneTorus ρ a) {N q : ℕ} {β β' : ℝ} (h : F.Survives N q β)
    (h' : F.Survives N q β') : ∀ n ≤ N, |F.offset N q β - F.offset N q β'| ≤
      C.den n ^ a * dist (F.traj N q β n) (F.traj N q β' n) := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [H.den_zero, one_pow, one_mul]
    refine le_trans (le_of_eq ?_) (H.coupling_near _ _)
    unfold offset; congr 1; ring
  | succ n ih =>
    intro hn
    refine (ih (by omega)).trans ?_
    rw [F.traj_step (show n < N from hn), F.traj_step (show n < N from hn)]
    refine (mul_le_mul_of_nonneg_left (H.step_near _ _ hn (h _ hn) (h' _ hn))
      (pow_nonneg (C.den_pos n).le a)).trans (le_of_eq ?_)
    have := (C.den_pos n).ne'
    rw [div_pow]; field_simp

section Both
variable (H : F.OneTorus ρ a) (W : F.Winding (powerErr C P e)) (he : ∀ q, 0 ≤ e q) (hP : a + 1 ≤ P)
  (Z : F.Limits r Tr)

include H he hP in
/-- The winding at a deep level survives the way down to level 0. -/
theorem down_small (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, C.den n ^ a * (5 * powerErr C P e q n) ≤ ε := by
  have h : Tendsto (fun n : ℕ => 5 * e q * (1 / 2 : ℝ) ^ n) atTop (𝓝 (5 * e q * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at h
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (h.eventually_le_const hε)
  refine ⟨n₀, fun n hn => le_trans ?_ (h n hn)⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hP
  have hd := C.den_pos n
  have h1 : C.den n ^ a * (5 * powerErr C (a + 1 + c) e q n) = 5 * e q * (1 / C.den n ^ (1 + c)) := by
    unfold powerErr
    rw [add_assoc, pow_add]; field_simp
  rw [h1, one_div_pow]
  refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    ((H.two_pow_le n).trans ?_)) (by linarith [he q])
  exact le_self_pow₀ (C.one_le_den n) (by omega)

theorem offset_own (H : F.OneTorus ρ a) (N p : ℕ) : F.offset N p (C.beta N p) = 0 := by
  unfold offset; rw [H.reaches, sub_self]

include H W he hP in
/-- States on the smaller torus are compared through the larger one. Cutoffs may differ. -/
theorem through {N M q p n : ℕ} (hqp : q ≤ p) (hN : n ≤ N) (hM : n ≤ M) {β β' : ℝ}
    (s : F.Survives N q β) (s' : F.Survives M q β') (t : F.Survives N p β) (t' : F.Survives M p β') :
    dist (F.traj N q β n) (F.traj M q β' n) ≤
      dist (F.traj N p β n) (F.traj M p β' n) + 5 * powerErr C P e q n := by
  have h1 := W.lift_dist _ _ hqp (s n hN).1 (s' n hM).1
  have h2 := compare H W he hP hqp s t n hN
  have h3 := compare H W he hP hqp s' t' n hM
  have h4 := dist_triangle4_right (W.lift q p (F.traj N q β n)) (W.lift q p (F.traj M q β' n))
    (F.traj N p β n) (F.traj M p β' n)
  have h5 := dist_triangle (W.lift q p (F.traj N q β n)) (F.traj N p β n)
    (W.lift q p (F.traj M q β' n))
  have h6 := dist_triangle (F.traj N p β n) (F.traj M p β' n) (W.lift q p (F.traj M q β' n))
  rw [dist_comm (F.traj M p β' n)] at h6
  linarith

include H W he hP Z in
/-- One cutoff, two tuning periods. -/
theorem offset_period {N q p₀ p n : ℕ} (h0 : q ≤ p₀) (h1 : p₀ ≤ p) (hn : n ≤ N)
    (small : 2 * e q ≤ ρ) (small0 : 2 * e p₀ ≤ ρ) (small1 : 2 * e p₀ ≤ r) :
    |F.offset N q (C.beta N p) - F.offset N q (C.beta N p₀)| ≤
      C.den n ^ a * (5 * powerErr C P e q n) + C.den n ^ a * (Tr n * (2 * e p₀)) := by
  have s := survives H W he hP (N := N) (h0.trans h1) small
  have s0 := survives H W he hP (N := N) h0 small
  have t := survives H W he hP (N := N) h1 small0
  have t0 := H.own_survives N p₀
  have b := offset_le H W he hP (N := N) h1 small0
  have z := offset_own H N p₀
  have h2 := Z.track hn t t0 (b.trans small1) (by rw [z, abs_zero]; exact Z.pos.le)
  rw [z, sub_zero] at h2
  have h3 := through H W he hP h0 hn hn s s0 t t0
  refine (H.down s s0 n hn).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (C.den_pos n).le a)
  linarith [mul_le_mul_of_nonneg_left b (Z.track_nonneg n)]

include H W he hP Z in
/-- One tuning period, two cutoffs. -/
theorem offset_mesh {q p : ℕ} (hqp : q ≤ p) (small : 2 * e q ≤ ρ) (small1 : 2 * e q ≤ r) {ε : ℝ}
    (hε : 0 < ε) : ∃ M₀ : ℕ, ∀ N M, M₀ ≤ N → M₀ ≤ M →
      |F.offset N q (C.beta N p) - F.offset M q (C.beta M p)| ≤ ε := by
  obtain ⟨n, hn⟩ := down_small H he hP q (half_pos hε)
  have hD : 0 < C.den n ^ a := pow_pos (C.den_pos n) a
  set δ := ε / (4 * C.den n ^ a) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨M₁, h1⟩ := Z.cauchy q n δ hδ0
  obtain ⟨M₂, h2⟩ := Z.cauchy p n δ hδ0
  refine ⟨max n (max M₁ M₂), fun N M hN hM => ?_⟩
  simp only [max_le_iff] at hN hM
  have s := survives H W he hP (N := N) hqp small
  have s' := survives H W he hP (N := M) hqp small
  have b' := (offset_le H W he hP (N := M) hqp small).trans small1
  obtain ⟨β, hβ, e1⟩ := Z.covers N q _ b'
  have k1 := h1 N M hN.2.1 hM.2.1 β _ hβ s' (by rw [e1]; exact b') e1
  have k2 := h2 N M hN.2.2 hM.2.2 _ _ (H.own_survives N p) (H.own_survives M p)
    (by rw [offset_own H, abs_zero]; exact Z.pos.le) (by rw [offset_own H, offset_own H])
  have k3 := through H W he hP hqp hN.1 hM.1 s s' (H.own_survives N p) (H.own_survives M p)
  have k4 := dist_triangle_right (F.traj N q (C.beta N p) n) (F.traj N q β n)
    (F.traj M q (C.beta M p) n)
  have k5 := H.down s hβ n hN.1
  rw [e1] at k5
  refine k5.trans ?_
  have k6 : C.den n ^ a * dist (F.traj N q (C.beta N p) n) (F.traj N q β n) ≤
      C.den n ^ a * (2 * δ + 5 * powerErr C P e q n) :=
    mul_le_mul_of_nonneg_left (by linarith) hD.le
  have k7 : C.den n ^ a * (2 * δ) = ε / 2 := by rw [hδ]; field_simp; norm_num
  have := hn n le_rfl
  rw [mul_add, k7] at k6
  linarith

include H W he hP Z in
/-- **The coupling seen at a fixed period converges in the cutoff, uniformly in the tuning period.** -/
theorem offset_cauchy (lim : Tendsto e atTop (𝓝 0)) {q : ℕ} (small : 2 * e q ≤ ρ)
    (small1 : 2 * e q ≤ r) : UniformCauchy fun N p => F.offset N q (C.beta N p) := by
  intro ε hε
  obtain ⟨n, hn⟩ := down_small H he hP q (show 0 < ε / 6 by positivity)
  have hD : 0 < C.den n ^ a := pow_pos (C.den_pos n) a
  have hT := Z.track_nonneg n
  have hρ := H.margin
  have hr := Z.pos
  set η := min (min ρ r) (ε / (6 * (C.den n ^ a * (Tr n + 1)))) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨p₀, hp0, hp1⟩ := ((lim.eventually_lt_const (half_pos hη0)).and
    (eventually_ge_atTop q)).exists
  have a1 : 2 * e p₀ ≤ η := by linarith
  have a2 : η ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have a3 : η ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have a4 : C.den n ^ a * (Tr n * (2 * e p₀)) ≤ ε / 6 := by
    calc C.den n ^ a * (Tr n * (2 * e p₀)) ≤ C.den n ^ a * ((Tr n + 1) *
          (ε / (6 * (C.den n ^ a * (Tr n + 1))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith)
            (a1.trans (min_le_right _ _)) (by linarith [he p₀]) (by linarith)) hD.le
      _ = ε / 6 := by field_simp
  have key (N p : ℕ) (hN : n ≤ N) (hp : p₀ ≤ p) :
      |F.offset N q (C.beta N p) - F.offset N q (C.beta N p₀)| ≤ ε / 3 := by
    have := offset_period H W he hP Z hp1 hp hN small (a1.trans a2) (a1.trans a3)
    linarith [hn n le_rfl]
  obtain ⟨M₀, hM⟩ := offset_mesh H W he hP Z hp1 small small1 (show 0 < ε / 3 by positivity)
  filter_upwards [eventually_ge_atTop (max n M₀)] with M hM1
  filter_upwards [eventually_ge_atTop p₀] with p hp
  filter_upwards [eventually_ge_atTop (max n M₀)] with N hN1
  have b1 := abs_le.1 (key N p ((le_max_left _ _).trans hN1) hp)
  have b2 := abs_le.1 (key M p ((le_max_left _ _).trans hM1) hp)
  have b3 := abs_le.1 (hM N M ((le_max_right _ _).trans hN1) ((le_max_right _ _).trans hM1))
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

include H W he hP Z in
/-- The vacuum constant added at one level converges in the same sense. -/
theorem cost_uniform (lim : Tendsto e atTop (𝓝 0)) {q : ℕ} (small : 2 * e q ≤ ρ)
    (small1 : 2 * e q ≤ r) (m : ℕ) :
    UniformCauchy fun N p => F.cost N m q (F.traj N q (C.beta N p) (m + 1)) := by
  intro ε hε
  set K := (C.den (m + 1) / C.den m) ^ a with hK
  have hK0 : 0 ≤ K := pow_nonneg (div_nonneg (C.den_pos _).le (C.den_pos _).le) _
  have hT := Z.track_nonneg (m + 1)
  have hη : 0 < ε / (2 * (K * Tr (m + 1) + 1)) := by positivity
  obtain ⟨M₀, hM⟩ := Z.cost_cauchy q m (ε / 2) (half_pos hε)
  filter_upwards [offset_cauchy H W he hP Z lim small small1 _ hη,
    eventually_ge_atTop (max (m + 1) M₀)] with M h1 hM1
  filter_upwards [h1, eventually_ge_atTop q] with p h1 hp
  filter_upwards [h1, eventually_ge_atTop (max (m + 1) M₀)] with N h1 hN1
  have hNm : m < N := (le_max_left _ _).trans hN1
  have s := survives H W he hP (N := N) hp small
  have s' := survives H W he hP (N := M) hp small
  have b := (offset_le H W he hP (N := N) hp small).trans small1
  have b' := (offset_le H W he hP (N := M) hp small).trans small1
  obtain ⟨β, hβ, e1⟩ := Z.covers N q _ b'
  have k1 := hM N M ((le_max_right _ _).trans hN1) ((le_max_right _ _).trans hM1) β _ hβ s'
    (by rw [e1]; exact b') e1
  have k2 := H.cost_near _ _ hNm (s _ hNm) (hβ _ hNm)
  have k3 := Z.track hNm s hβ b (by rw [e1]; exact b')
  rw [e1] at k3
  have k4 : K * dist (F.traj N q (C.beta N p) (m + 1)) (F.traj N q β (m + 1)) ≤ ε / 2 := by
    calc _ ≤ K * (Tr (m + 1) * (ε / (2 * (K * Tr (m + 1) + 1)))) :=
          mul_le_mul_of_nonneg_left (k3.trans (mul_le_mul_of_nonneg_left h1 hT)) hK0
      _ = (K * Tr (m + 1)) * (ε / (2 * (K * Tr (m + 1) + 1))) := by ring
      _ ≤ (K * Tr (m + 1) + 1) * (ε / (2 * (K * Tr (m + 1) + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = ε / 2 := by
          have : K * Tr (m + 1) + 1 ≠ 0 := by positivity
          field_simp
  have k5 := abs_le.1 (k2.trans k4)
  have k6 := abs_le.1 k1
  rw [abs_le]
  constructor <;> linarith [k5.1, k5.2, k6.1, k6.2]

/-- The vacuum constant per unit cell is the sum of what each level adds, with weight `den⁴`. -/
theorem vac_sum (H : F.OneTorus ρ a) (N q : ℕ) (β : ℝ) : F.vac N q β 0 =
    ∑ m ∈ Finset.range N, C.den m ^ 4 * F.cost N m q (F.traj N q β (m + 1)) := by
  have key : ∀ n ≤ N, F.vac N q β 0 = C.den n ^ 4 * F.vac N q β n +
      ∑ m ∈ Finset.range n, C.den m ^ 4 * F.cost N m q (F.traj N q β (m + 1)) := by
    intro n
    induction n with
    | zero => intro _; rw [H.den_zero]; simp
    | succ n ih =>
      intro hn
      have := (C.den_pos n).ne'
      rw [ih (by omega), Finset.sum_range_succ, F.vac_step (show n < N from hn)]
      field_simp
      ring
  have h := key N le_rfl
  rwa [F.vac_top, mul_zero, zero_add] at h

include H W he hP Z in
/-- **The difference of the vacuum constants of two periods converges in the cutoff, uniformly in the
tuning period**, although each constant tends to `-∞`. -/
theorem vac_uniform (hP5 : 5 ≤ P) (lim : Tendsto e atTop (𝓝 0)) {q q' : ℕ} (small : 2 * e q ≤ ρ)
    (small1 : 2 * e q ≤ r) (small' : 2 * e q' ≤ ρ) (small1' : 2 * e q' ≤ r) :
    UniformCauchy fun N p => F.vac N q (C.beta N p) 0 - F.vac N q' (C.beta N p) 0 := by
  let f : ℕ → ℕ → ℕ → ℝ := fun m N p => C.den m ^ 4 *
    (F.cost N m q (F.traj N q (C.beta N p) (m + 1)) -
      F.cost N m q' (F.traj N q' (C.beta N p) (m + 1)))
  have hf (m : ℕ) : UniformCauchy (f m) := by
    have := ((cost_uniform H W he hP Z lim small small1 m).add
      ((cost_uniform H W he hP Z lim small' small1' m).const_mul (-1))).const_mul (C.den m ^ 4)
    simpa only [neg_one_mul, ← sub_eq_add_neg] using this
  have hS (n : ℕ) : UniformCauchy fun N p => ∑ m ∈ Finset.range n, f m N p := by
    induction n with
    | zero =>
      intro ε hε
      simp [hε.le]
    | succ n ih => simpa only [Finset.sum_range_succ] using ih.add (hf n)
  set B := 2 * (e q + e q') with hB
  have hB0 : 0 ≤ B := by have := he q; have := he q'; positivity
  have bound (m N p : ℕ) (hm : m < N) (hq : q ≤ p) (hq' : q' ≤ p) :
      |f m N p| ≤ B * (1 / 2 : ℝ) ^ m := by
    have t := H.own_survives N p
    have h1 := cost_compare H W he hP hm hq (survives H W he hP hq small) t
    have h2 := cost_compare H W he hP hm hq' (survives H W he hP hq' small') t
    have h3 := (abs_sub_le (F.cost N m q (F.traj N q (C.beta N p) (m + 1)))
      (F.cost N m p (F.traj N p (C.beta N p) (m + 1)))
      (F.cost N m q' (F.traj N q' (C.beta N p) (m + 1)))).trans
        (add_le_add h1 ((abs_sub_comm _ _).trans_le h2))
    have hd := C.den_pos m
    have h4 : C.den m ^ 4 * (2 * powerErr C P e q m + 2 * powerErr C P e q' m) =
        B * (C.den m ^ 4 / C.den m ^ P) := by unfold powerErr; rw [hB]; ring
    have h5 : C.den m ^ 4 / C.den m ^ P ≤ (1 / 2 : ℝ) ^ m := by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hP5
      have : C.den m ^ 4 / C.den m ^ (5 + c) = 1 / C.den m ^ (1 + c) := by
        rw [show 5 + c = 4 + (1 + c) by omega, pow_add]; field_simp
      rw [this, one_div_pow]
      exact one_div_le_one_div_of_le (by positivity)
        ((H.two_pow_le m).trans (le_self_pow₀ (C.one_le_den m) (by omega)))
    simp only [f]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hd.le 4)]
    exact ((mul_le_mul_of_nonneg_left h3 (pow_nonneg hd.le 4)).trans h4.le).trans
      (mul_le_mul_of_nonneg_left h5 hB0)
  have tail (n p : ℕ) (hq : q ≤ p) (hq' : q' ≤ p) (N : ℕ) (hN : n ≤ N) :
      |(F.vac N q (C.beta N p) 0 - F.vac N q' (C.beta N p) 0) - ∑ m ∈ Finset.range n, f m N p| ≤
        2 * B * (1 / 2 : ℝ) ^ n := by
    have e1 : F.vac N q (C.beta N p) 0 - F.vac N q' (C.beta N p) 0 =
        ∑ m ∈ Finset.range N, f m N p := by
      rw [vac_sum H, vac_sum H, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by simp only [f]; ring
    have key : ∀ k ≤ N, n ≤ k → |∑ m ∈ Finset.range k, f m N p - ∑ m ∈ Finset.range n, f m N p| ≤
        2 * B * (1 / 2 : ℝ) ^ n - 2 * B * (1 / 2 : ℝ) ^ k := by
      intro k hk hnk
      induction k, hnk using Nat.le_induction with
      | base => simp
      | succ k hnk ih =>
        have h1 := abs_le.1 (ih (by omega))
        have h2 := abs_le.1 (bound k N p hk hq hq')
        rw [Finset.sum_range_succ, pow_succ, abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [e1]
    have : 0 ≤ 2 * B * (1 / 2 : ℝ) ^ N := by positivity
    linarith [key N le_rfl hN]
  intro ε hε
  have h : Tendsto (fun n : ℕ => 2 * B * (1 / 2 : ℝ) ^ n) atTop (𝓝 (2 * B * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually_le_const (show 0 < ε / 3 by positivity)).exists
  filter_upwards [hS n _ (show 0 < ε / 3 by positivity), eventually_ge_atTop n] with M h1 hM
  filter_upwards [h1, eventually_ge_atTop (max q q')] with p h1 hp
  filter_upwards [h1, eventually_ge_atTop n] with N h1 hN
  have hq := (le_max_left _ _).trans hp
  have hq' := (le_max_right _ _).trans hp
  have b1 := abs_le.1 ((tail n p hq hq' N hN).trans hn)
  have b2 := abs_le.1 ((tail n p hq hq' M hM).trans hn)
  have b3 := abs_le.1 h1
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-! ## The two extensions of `ReferenceSource` -/

variable {L : C.TorusLimits} (R : F.ReadsLimits L r)
include H W he hP Z R

/-- **`CouplingMatch` from per-step locality**, at every period with small enough winding. -/
theorem couplingMatch (lim : Tendsto e atTop (𝓝 0)) {q : ℕ} (small : 2 * e q ≤ ρ)
    (small1 : 2 * e q ≤ r) : L.CouplingMatch q fun N p => F.offset N q (C.beta N p) := by
  refine ⟨⟨q, Eventually.of_forall fun N p hp => ?_⟩, offset_cauchy H W he hP Z lim small small1⟩
  have b := (offset_le H W he hP (N := N) hp small).trans small1
  exact ⟨abs_le.1 (b.trans R.radius), R.bare_eq _ _ _ (survives H W he hP hp small) b⟩

/-- **`VacuumDifference` from per-step locality.** -/
theorem vacuumDifference (hP5 : 5 ≤ P) (lim : Tendsto e atTop (𝓝 0)) {q q' : ℕ}
    (small : 2 * e q ≤ ρ) (small1 : 2 * e q ≤ r) (small' : 2 * e q' ≤ ρ) (small1' : 2 * e q' ≤ r) :
    L.VacuumDifference q q' (fun N p => F.offset N q (C.beta N p))
      fun N p => F.offset N q' (C.beta N p) := by
  refine (vac_uniform H W he hP Z hP5 lim small small1 small' small1').of_close fun ε hε => ?_
  refine ⟨max q q', Eventually.of_forall fun N p hp => ?_⟩
  have hq := (le_max_left _ _).trans hp
  have hq' := (le_max_right _ _).trans hp
  have b := (offset_le H W he hP (N := N) hq small).trans small1
  have b' := (offset_le H W he hP (N := N) hq' small').trans small1'
  beta_reduce
  rw [R.vac_eq _ _ _ (b.trans R.radius), R.vac_eq _ _ _ (b'.trans R.radius),
    R.bare_eq _ _ _ (survives H W he hP hq small) b,
    R.bare_eq _ _ _ (survives H W he hP hq' small') b', sub_self, abs_zero]
  exact hε.le

/-- **The comparison between cutoffs** for all large periods `q`, `q'`. -/
theorem pairValue_of_winding (hP5 : 5 ≤ P) (lim : Tendsto e atTop (𝓝 0)) :
    ∃ q₀ : ℕ, ∀ q q', q₀ ≤ q → q₀ ≤ q' → UniformCauchy (C.pairValue q q') := by
  have hr := Z.pos
  have hρ := H.margin
  obtain ⟨q₀, h⟩ := eventually_atTop.1
    (lim.eventually_lt_const (show (0 : ℝ) < min ρ r / 2 by positivity))
  refine ⟨q₀, fun q q' hq hq' => ?_⟩
  have k (x : ℕ) (hx : q₀ ≤ x) : 2 * e x ≤ ρ ∧ 2 * e x ≤ r := by
    have h1 := h x hx
    exact ⟨by linarith [min_le_left ρ r], by linarith [min_le_right ρ r]⟩
  exact L.pairValue_cauchy (couplingMatch H W he hP Z R lim (k q hq).1 (k q hq).2)
    (couplingMatch H W he hP Z R lim (k q' hq').1 (k q' hq').2)
    (vacuumDifference H W he hP Z R hP5 lim (k q hq).1 (k q hq).2 (k q' hq').1 (k q' hq').2)

/-- The seed, if boxes pass at arbitrarily fine spacings on two tori of arbitrarily large period. -/
theorem seedAlong_of_winding_box (reg : WilsonRegularity C) (hP5 : 5 ≤ P)
    (lim : Tendsto e atTop (𝓝 0))
    (box : ∀ q₀ : ℕ, ∃ q q', q₀ ≤ q ∧ q₀ ≤ q' ∧ 2 * (C.period q : ℕ) ≤ C.period q' ∧
      ∃ᶠ M : ℕ in atTop, ∀ᶠ p : ℕ in atTop, C.pairValue q q' M p ≤ 0.057) :
    C.SeedAlongCouplings := by
  have hr := Z.pos
  have hρ := H.margin
  obtain ⟨q₀, h⟩ := eventually_atTop.1
    (lim.eventually_lt_const (show (0 : ℝ) < min ρ r / 2 by positivity))
  have k (x : ℕ) (hx : q₀ ≤ x) : 2 * e x ≤ ρ ∧ 2 * e x ≤ r := by
    have h1 := h x hx
    exact ⟨by linarith [min_le_left ρ r], by linarith [min_le_right ρ r]⟩
  obtain ⟨q, q', hq, hq', h2, hb⟩ := box q₀
  exact seedAlong_of_source reg L h2 (couplingMatch H W he hP Z R lim (k q hq).1 (k q hq).2)
    (couplingMatch H W he hP Z R lim (k q' hq').1 (k q' hq').2)
    (vacuumDifference H W he hP Z R hP5 lim (k q hq).1 (k q hq).2 (k q' hq').1 (k q' hq').2) hb

end Both
end TorusFlow
end WilsonFamily

/-- **SU(2) in the reference-box form.** Not verified by us: `published`, `L`, `H`, `Z`, `R` (one torus).
New work, ultraviolet: `W`. Open, infrared: `box`. -/
theorem su2_massGap_of_winding_box {C : WilsonFamily Sanity.SU2} (published : Upstream.Realizes C)
    {L : C.TorusLimits} {F : C.TorusFlow} {ρ r : ℝ} {a P : ℕ} {e Tr : ℕ → ℝ} (H : F.OneTorus ρ a)
    (W : F.Winding (WilsonFamily.TorusFlow.powerErr C P e)) (he : ∀ q, 0 ≤ e q) (hP : a + 1 ≤ P)
    (hP5 : 5 ≤ P) (lim : Tendsto e atTop (𝓝 0)) (Z : F.Limits r Tr) (R : F.ReadsLimits L r)
    (box : ∀ q₀ : ℕ, ∃ q q', q₀ ≤ q ∧ q₀ ≤ q' ∧ 2 * (C.period q : ℕ) ≤ C.period q' ∧
      ∃ᶠ M : ℕ in atTop, ∀ᶠ p : ℕ in atTop, C.pairValue q q' M p ≤ 0.057) :
    YangMillsMassGapFor Sanity.SU2 :=
  su2_massGap_of_family published
    (WilsonFamily.TorusFlow.seedAlong_of_winding_box H W he hP Z R published.construction.1 hP5 lim box)

end YangMills
