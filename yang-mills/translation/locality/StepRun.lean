import MassGap.WindingSource

/-! # Per-step locality without `lift_dist`

`Winding.lift_dist` says that a state is determined by its transplant. For the published recursion this forces one
transplant for all cutoffs, hence one numbering of labels, or distances up to renumbering. Here it is not needed.

* `Runs.cone`: two runs with the same cutoff and period differ, at every level, by at most a multiple of the difference of
  their **couplings**. So a run is known from its coupling, and only couplings are compared between tori.
* `Carry`: the transplant may depend on the cutoff `N`, and `step_local` is asked only for `Tame` states, a class that contains the
  start and every output of a step. `Live` is not changed.

The conclusions are those of `WindingSource`. The proofs follow the ones there. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open Filter Topology Set

namespace WilsonFamily
variable {g : GaugeGroup} {C : WilsonFamily g}
namespace TorusFlow
variable (F : C.TorusFlow)

/-- **Locality of one step on two tori**, for one cutoff at a time. No lower bound for the transplant. -/
structure Carry (err : ℕ → ℕ → ℝ) where
  Tame : ∀ (_N : ℕ) {m q : ℕ}, F.State m q → Prop
  lift : ∀ (_N : ℕ) {m : ℕ} (q p : ℕ), F.State m q → F.State m p
  start_tame : ∀ {N q : ℕ} (β : ℝ), β ∈ Icc (F.lo N) (F.hi N) → Tame N (F.start N q β)
  step_tame : ∀ {N m q : ℕ} (s : F.State (m + 1) q), m < N → F.Ready N s → Tame N (F.step N m q s)
  lift_live : ∀ {N m q p : ℕ} (s : F.State m q), q ≤ p → F.Live N s → Tame N s → F.Live N (lift N q p s)
  lift_coupling : ∀ {N m q p : ℕ} (s : F.State m q), q ≤ p → F.coupling (lift N q p s) = F.coupling s
  lift_start : ∀ {N q p : ℕ} (β : ℝ), q ≤ p → β ∈ Icc (F.lo N) (F.hi N) →
    dist (lift N q p (F.start N q β)) (F.start N p β) ≤ err q N
  step_local : ∀ {N m q p : ℕ} (s : F.State (m + 1) q), m < N → q ≤ p → F.Ready N s → Tame N s →
    dist (lift N q p (F.step N m q s)) (F.step N m p (lift N q p s)) ≤ err q m
  cost_local : ∀ {N m q p : ℕ} (s : F.State (m + 1) q), m < N → q ≤ p → F.Ready N s → Tame N s →
    |F.cost N m q s - F.cost N m p (lift N q p s)| ≤ err q m

/-- `Winding` is a special case. -/
def Winding.carry {F : C.TorusFlow} {err : ℕ → ℕ → ℝ} (W : F.Winding err) : F.Carry err where
  Tame _ _ _ _ := True
  lift _ _ q p := W.lift q p
  start_tame _ _ := trivial
  step_tame _ _ _ := trivial
  lift_live s h hs _ := W.lift_live s h hs
  lift_coupling := W.lift_coupling
  lift_start := W.lift_start
  step_local s h h' hs _ := W.step_local s h h' hs
  cost_local s h h' hs _ := W.cost_local s h h' hs

/-- **Facts on one torus** (hypothesis). As `Limits`, with two changes. `cone` is new. `cauchy` speaks of couplings
only, so it does not matter in which numbering the activities of two cutoffs are compared. -/
structure Runs (r K : ℝ) (Tr : ℕ → ℝ) : Prop where
  pos : 0 < r
  cone_nonneg : 0 ≤ K
  track_nonneg : ∀ n, 0 ≤ Tr n
  cone : ∀ {N q n : ℕ} {β β' : ℝ}, n ≤ N → F.Survives N q β → F.Survives N q β' →
    |F.offset N q β| ≤ r → |F.offset N q β'| ≤ r →
    dist (F.traj N q β n) (F.traj N q β' n) ≤ K * |F.coupling (F.traj N q β n) - F.coupling (F.traj N q β' n)|
  track : ∀ {N q n : ℕ} {β β' : ℝ}, n ≤ N → F.Survives N q β → F.Survives N q β' →
    |F.offset N q β| ≤ r → |F.offset N q β'| ≤ r →
    dist (F.traj N q β n) (F.traj N q β' n) ≤ Tr n * |F.offset N q β - F.offset N q β'|
  covers : ∀ (N q : ℕ) (b : ℝ), |b| ≤ r → ∃ β, F.Survives N q β ∧ F.offset N q β = b
  cauchy : ∀ (q n : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, ∀ N M, M₀ ≤ N → M₀ ≤ M → ∀ β β',
    F.Survives N q β → F.Survives M q β' → |F.offset N q β| ≤ r →
    F.offset N q β = F.offset M q β' →
    |F.coupling (F.traj N q β n) - F.coupling (F.traj M q β' n)| ≤ ε
  cost_cauchy : ∀ (q n : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, ∀ N M, M₀ ≤ N → M₀ ≤ M → ∀ β β',
    F.Survives N q β → F.Survives M q β' → |F.offset N q β| ≤ r →
    F.offset N q β = F.offset M q β' →
    |F.cost N n q (F.traj N q β (n + 1)) - F.cost M n q (F.traj M q β' (n + 1))| ≤ ε

variable {F} {ρ r K : ℝ} {a P : ℕ} {e Tr : ℕ → ℝ}

/-- `Limits` and the cone give `Runs`. -/
theorem Limits.runs (H : F.OneTorus ρ a) (Z : F.Limits r Tr) (hK : 0 ≤ K)
    (cone : ∀ {N q n : ℕ} {β β' : ℝ}, n ≤ N → F.Survives N q β → F.Survives N q β' →
      |F.offset N q β| ≤ r → |F.offset N q β'| ≤ r → dist (F.traj N q β n) (F.traj N q β' n) ≤
        K * |F.coupling (F.traj N q β n) - F.coupling (F.traj N q β' n)|) : F.Runs r K Tr where
  pos := Z.pos
  cone_nonneg := hK
  track_nonneg := Z.track_nonneg
  cone := cone
  track := Z.track
  covers := Z.covers
  cauchy q n ε hε := by
    obtain ⟨M₀, h⟩ := Z.cauchy q n ε hε
    exact ⟨M₀, fun N M hN hM β β' s s' b o => (H.coupling_near _ _).trans (h N M hN hM β β' s s' b o)⟩
  cost_cauchy := Z.cost_cauchy

section Compare
variable (H : F.OneTorus ρ a) (W : F.Carry (powerErr C P e)) (he : ∀ q, 0 ≤ e q) (hP : a + 1 ≤ P)

theorem Carry.tame (W : F.Carry (powerErr C P e)) {N q : ℕ} {β : ℝ} (hs : F.Survives N q β) (H : F.OneTorus ρ a) :
    ∀ m ≤ N, W.Tame N (F.traj N q β m) := by
  intro m hm
  rcases hm.eq_or_lt with rfl | h
  · have h := (hs m le_rfl).2
    rw [F.traj_top, H.start_coupling] at h
    rw [F.traj_top]; exact W.start_tame β h
  · rw [F.traj_step h]; exact W.step_tame _ h (hs _ h)

include H W he hP

theorem carry_step {N m q p : ℕ} (hm : m < N) (hqp : q ≤ p) {s : F.State (m + 1) q}
    {t : F.State (m + 1) p} (hs : F.Ready N s) (hs' : W.Tame N s) (ht : F.Ready N t)
    (h : dist (W.lift N q p s) t ≤ 2 * powerErr C P e q (m + 1)) :
    dist (W.lift N q p (F.step N m q s)) (F.step N m p t) ≤ 2 * powerErr C P e q m ∧
      |F.cost N m q s - F.cost N m p t| ≤ 2 * powerErr C P e q m := by
  have hl : F.Ready N (W.lift N q p s) :=
    ⟨W.lift_live s hqp hs.1 hs', by rw [W.lift_coupling s hqp]; exact hs.2⟩
  have hK : 0 ≤ (C.den (m + 1) / C.den m) ^ a :=
    pow_nonneg (div_nonneg (C.den_pos _).le (C.den_pos _).le) _
  have key := err_step (P := P) (C.den_pos m) (H.block_real m) (he q) hP
  have h1 := mul_le_mul_of_nonneg_left h hK
  have h2 := W.step_local s hm hqp hs hs'
  have h3 := W.cost_local s hm hqp hs hs'
  unfold powerErr at *
  exact ⟨(dist_triangle _ _ _).trans ((add_le_add h2 ((H.step_near _ t hm hl ht).trans h1)).trans key),
    (abs_sub_le _ _ _).trans ((add_le_add h3 ((H.cost_near _ t hm hl ht).trans h1)).trans key)⟩

omit H hP in
theorem carry_start {N q p : ℕ} (hqp : q ≤ p) {β : ℝ} (h : β ∈ Icc (F.lo N) (F.hi N)) :
    dist (W.lift N q p (F.traj N q β N)) (F.traj N p β N) ≤ 2 * powerErr C P e q N := by
  rw [F.traj_top, F.traj_top]
  have h2 : 0 ≤ powerErr C P e q N := div_nonneg (he q) (pow_nonneg (C.den_pos _).le _)
  linarith [W.lift_start β hqp h]

/-- Two runs from one bare coupling, on tori of periods `q ≤ p`, agree up to twice the winding. -/
theorem carry_compare {N q p : ℕ} (hqp : q ≤ p) {β : ℝ} (hs : F.Survives N q β) (ht : F.Survives N p β) :
    ∀ m ≤ N, dist (W.lift N q p (F.traj N q β m)) (F.traj N p β m) ≤ 2 * powerErr C P e q m := by
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self =>
    have h := (hs N le_rfl).2
    rw [F.traj_top, H.start_coupling] at h
    exact carry_start W he hqp h
  | of_succ m hm ih =>
    rw [F.traj_step hm, F.traj_step hm]
    exact (carry_step H W he hP hm hqp (hs _ hm) (W.tame hs H _ hm) (ht _ hm) ih).1

/-- The run on the smaller torus exists. -/
theorem carry_survives {N q p : ℕ} (hqp : q ≤ p) (small : 2 * e q ≤ ρ) : F.Survives N q (C.beta N p) := by
  have own := H.own_survives N p
  have key : ∀ m ≤ N, F.Ready N (F.traj N q (C.beta N p) m) ∧ W.Tame N (F.traj N q (C.beta N p) m) ∧
      dist (W.lift N q p (F.traj N q (C.beta N p) m)) (F.traj N p (C.beta N p) m) ≤
        2 * powerErr C P e q m := by
    intro m hm
    induction hm using Nat.decreasingInduction with
    | self =>
      have h := (own N le_rfl).2
      rw [F.traj_top, H.start_coupling] at h
      refine ⟨?_, ?_, carry_start W he hqp h⟩ <;> rw [F.traj_top]
      · exact ⟨H.start_live _ _ _ h, by rw [H.start_coupling]; exact h⟩
      · exact W.start_tame _ h
    | of_succ m hm ih =>
      have h1 := (carry_step H W he hP hm hqp ih.1 ih.2.1 (own _ hm) ih.2.2).1
      rw [← F.traj_step hm, ← F.traj_step hm] at h1
      refine ⟨⟨?_, ?_⟩, ?_, h1⟩
      · rw [F.traj_step hm]; exact H.step_live _ hm ih.1
      · have h2 := H.coupling_near (W.lift N q p (F.traj N q (C.beta N p) m)) (F.traj N p (C.beta N p) m)
        rw [W.lift_coupling _ hqp] at h2
        have h3 : powerErr C P e q m ≤ e q := div_le_self (he q) (one_le_pow₀ (C.one_le_den m))
        have h4 := abs_le.1 (h2.trans (h1.trans (by linarith : _ ≤ ρ)))
        have h5 := H.own_band N p m hm.le
        exact ⟨by linarith [h4.1, h5.1], by linarith [h4.2, h5.2]⟩
      · rw [F.traj_step hm]; exact W.step_tame _ hm ih.1
  exact fun m hm => (key m hm).1

/-- The couplings on two tori, at equal bare coupling. -/
theorem carry_coupling {N q p : ℕ} (hqp : q ≤ p) {β : ℝ} (hs : F.Survives N q β) (ht : F.Survives N p β) {m : ℕ}
    (hm : m ≤ N) : |F.coupling (F.traj N q β m) - F.coupling (F.traj N p β m)| ≤ 2 * powerErr C P e q m := by
  have h := (H.coupling_near _ _).trans (carry_compare H W he hP hqp hs ht m hm)
  rwa [W.lift_coupling _ hqp] at h

theorem carry_offset_le {N q p : ℕ} (hqp : q ≤ p) (small : 2 * e q ≤ ρ) :
    |F.offset N q (C.beta N p)| ≤ 2 * e q := by
  have h := carry_coupling H W he hP hqp (carry_survives H W he hP hqp small) (H.own_survives N p) (Nat.zero_le _)
  rw [H.reaches] at h
  unfold powerErr at h
  rwa [H.den_zero, one_pow, div_one] at h

theorem carry_cost {N m q p : ℕ} (hm : m < N) (hqp : q ≤ p) {β : ℝ} (hs : F.Survives N q β)
    (ht : F.Survives N p β) : |F.cost N m q (F.traj N q β (m + 1)) -
      F.cost N m p (F.traj N p β (m + 1))| ≤ 2 * powerErr C P e q m :=
  (carry_step H W he hP hm hqp (hs _ hm) (W.tame hs H _ hm) (ht _ hm) (carry_compare H W he hP hqp hs ht _ hm)).2

/-- Couplings on the smaller torus are compared through the larger one. Cutoffs may differ. -/
theorem carry_through {N M q p n : ℕ} (hqp : q ≤ p) (hN : n ≤ N) (hM : n ≤ M) {β β' : ℝ}
    (s : F.Survives N q β) (s' : F.Survives M q β') (t : F.Survives N p β) (t' : F.Survives M p β') :
    |F.coupling (F.traj N q β n) - F.coupling (F.traj M q β' n)| ≤
      |F.coupling (F.traj N p β n) - F.coupling (F.traj M p β' n)| + 4 * powerErr C P e q n := by
  have h1 := abs_le.1 (carry_coupling H W he hP hqp s t hN)
  have h2 := abs_le.1 (carry_coupling H W he hP hqp s' t' hM)
  have h3 := abs_le.1 (le_refl |F.coupling (F.traj N p β n) - F.coupling (F.traj M p β' n)|)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end Compare

/-- From a difference of couplings at level `n` to the difference at level 0. -/
theorem Runs.down (H : F.OneTorus ρ a) (Z : F.Runs r K Tr) {N q n : ℕ} {β β' : ℝ} (hn : n ≤ N) (h : F.Survives N q β)
    (h' : F.Survives N q β') (b : |F.offset N q β| ≤ r) (b' : |F.offset N q β'| ≤ r) :
    |F.offset N q β - F.offset N q β'| ≤
      C.den n ^ a * K * |F.coupling (F.traj N q β n) - F.coupling (F.traj N q β' n)| := by
  rw [mul_assoc]
  exact (H.down h h' n hn).trans (mul_le_mul_of_nonneg_left (Z.cone hn h h' b b') (pow_nonneg (C.den_pos n).le a))

section Both
variable (H : F.OneTorus ρ a) (W : F.Carry (powerErr C P e)) (he : ∀ q, 0 ≤ e q) (hP : a + 1 ≤ P)
  (Z : F.Runs r K Tr)
include H W he hP Z

/-- **The coupling seen at a fixed period converges in the cutoff, uniformly in the tuning period.** -/
theorem carry_offset_cauchy (lim : Tendsto e atTop (𝓝 0)) {q : ℕ} (small : 2 * e q ≤ ρ)
    (small1 : 2 * e q ≤ r) : UniformCauchy fun N p => F.offset N q (C.beta N p) := by
  intro ε hε
  have hK := Z.cone_nonneg
  obtain ⟨n, hn⟩ := down_small H he hP q (show 0 < ε / (8 * (K + 1)) by positivity)
  have hn := hn n le_rfl
  have hD : 0 < C.den n ^ a := pow_pos (C.den_pos n) a
  have hT := Z.track_nonneg n
  have hρ := H.margin
  have hr := Z.pos
  have hE : 0 ≤ powerErr C P e q n := div_nonneg (he q) (pow_nonneg (C.den_pos _).le _)
  -- `A` is the factor lost on the way down
  set A := C.den n ^ a * K with hA
  have hA0 : 0 ≤ A := by positivity
  have wind : A * (4 * powerErr C P e q n) ≤ ε / 8 := by
    have h1 : A * (4 * powerErr C P e q n) ≤ K * (C.den n ^ a * (5 * powerErr C P e q n)) := by
      rw [hA]; nlinarith [mul_nonneg (mul_nonneg hD.le hK) hE]
    have h2 := mul_le_mul_of_nonneg_left hn hK
    have h3 : K * (ε / (8 * (K + 1))) ≤ ε / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  set η := min (min ρ r) (ε / (8 * (A * Tr n + 1))) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨p₀, hp0, hp1⟩ := ((lim.eventually_lt_const (half_pos hη0)).and (eventually_ge_atTop q)).exists
  have a1 : 2 * e p₀ ≤ η := by linarith
  have a2 : 2 * e p₀ ≤ ρ := a1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have a3 : 2 * e p₀ ≤ r := a1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have a4 : A * (Tr n * (2 * e p₀)) ≤ ε / 8 := by
    have h1 := mul_le_mul_of_nonneg_left (a1.trans (min_le_right _ _)) (mul_nonneg hA0 hT)
    have h2 : A * Tr n * (ε / (8 * (A * Tr n + 1))) ≤ ε / 8 := by
      have : 0 ≤ A * Tr n := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  -- one cutoff, two tuning periods
  have key (N p : ℕ) (hN : n ≤ N) (hp : p₀ ≤ p) :
      |F.offset N q (C.beta N p) - F.offset N q (C.beta N p₀)| ≤ ε / 4 := by
    have s := carry_survives H W he hP (N := N) (hp1.trans hp) small
    have s0 := carry_survives H W he hP (N := N) hp1 small
    have b := (carry_offset_le H W he hP (N := N) (hp1.trans hp) small).trans small1
    have b0 := (carry_offset_le H W he hP (N := N) hp1 small).trans small1
    have t := carry_survives H W he hP (N := N) hp a2
    have t0 := H.own_survives N p₀
    have c := carry_offset_le H W he hP (N := N) hp a2
    have z := offset_own H N p₀
    have h2 := (H.coupling_near _ _).trans
      (Z.track hN t t0 (c.trans a3) (by rw [z, abs_zero]; exact hr.le))
    rw [z, sub_zero] at h2
    have h3 := carry_through H W he hP hp1 hN hN s s0 t t0
    have h4 := (Z.down H hN s s0 b b0).trans (mul_le_mul_of_nonneg_left
      (h3.trans (add_le_add_left (h2.trans (mul_le_mul_of_nonneg_left c hT)) _)) hA0)
    rw [mul_add] at h4
    linarith
  -- one tuning period, two cutoffs
  set δ := ε / (16 * (A + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have a5 : A * (2 * δ) ≤ ε / 8 := by
    rw [hδ, show A * (2 * (ε / (16 * (A + 1)))) = A * ε / (8 * (A + 1)) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨M₁, m1⟩ := Z.cauchy q n δ hδ0
  obtain ⟨M₂, m2⟩ := Z.cauchy p₀ n δ hδ0
  have mesh (N M : ℕ) (hN : max n (max M₁ M₂) ≤ N) (hM : max n (max M₁ M₂) ≤ M) :
      |F.offset N q (C.beta N p₀) - F.offset M q (C.beta M p₀)| ≤ ε / 4 := by
    simp only [max_le_iff] at hN hM
    have s := carry_survives H W he hP (N := N) hp1 small
    have s' := carry_survives H W he hP (N := M) hp1 small
    have b := (carry_offset_le H W he hP (N := N) hp1 small).trans small1
    have b' := (carry_offset_le H W he hP (N := M) hp1 small).trans small1
    obtain ⟨β, hβ, e1⟩ := Z.covers N q _ b'
    have k1 := abs_le.1 (m1 N M hN.2.1 hM.2.1 β _ hβ s' (by rw [e1]; exact b') e1)
    have k2 := m2 N M hN.2.2 hM.2.2 _ _ (H.own_survives N p₀) (H.own_survives M p₀)
      (by rw [offset_own H, abs_zero]; exact hr.le) (by rw [offset_own H, offset_own H])
    have k3 := abs_le.1 ((carry_through H W he hP hp1 hN.1 hM.1 s s' (H.own_survives N p₀)
      (H.own_survives M p₀)).trans (add_le_add_left k2 _))
    have k4 : |F.coupling (F.traj N q (C.beta N p₀) n) - F.coupling (F.traj N q β n)| ≤
        2 * δ + 4 * powerErr C P e q n := by
      rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k3.1, k3.2]
    have k5 := Z.down H hN.1 s hβ b (by rw [e1]; exact b')
    rw [e1] at k5
    have k6 := k5.trans (mul_le_mul_of_nonneg_left k4 hA0)
    rw [mul_add] at k6
    linarith
  set M₀ := max n (max M₁ M₂) with hM₀
  have hnM : n ≤ M₀ := le_max_left _ _
  filter_upwards [eventually_ge_atTop M₀] with M hM1
  filter_upwards [eventually_ge_atTop p₀] with p hp
  filter_upwards [eventually_ge_atTop M₀] with N hN1
  have b1 := abs_le.1 (key N p (hnM.trans hN1) hp)
  have b2 := abs_le.1 (key M p (hnM.trans hM1) hp)
  have b3 := abs_le.1 (mesh N M hN1 hM1)
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- The vacuum constant added at one level converges in the same sense. -/
theorem carry_cost_uniform (lim : Tendsto e atTop (𝓝 0)) {q : ℕ} (small : 2 * e q ≤ ρ)
    (small1 : 2 * e q ≤ r) (m : ℕ) :
    UniformCauchy fun N p => F.cost N m q (F.traj N q (C.beta N p) (m + 1)) := by
  intro ε hε
  set B := (C.den (m + 1) / C.den m) ^ a with hB
  have hB0 : 0 ≤ B := pow_nonneg (div_nonneg (C.den_pos _).le (C.den_pos _).le) _
  have hT := Z.track_nonneg (m + 1)
  have hη : 0 < ε / (2 * (B * Tr (m + 1) + 1)) := by positivity
  obtain ⟨M₀, hM⟩ := Z.cost_cauchy q m (ε / 2) (half_pos hε)
  filter_upwards [carry_offset_cauchy H W he hP Z lim small small1 _ hη,
    eventually_ge_atTop (max (m + 1) M₀)] with M h1 hM1
  filter_upwards [h1, eventually_ge_atTop q] with p h1 hp
  filter_upwards [h1, eventually_ge_atTop (max (m + 1) M₀)] with N h1 hN1
  have hNm : m < N := (le_max_left _ _).trans hN1
  have s := carry_survives H W he hP (N := N) hp small
  have s' := carry_survives H W he hP (N := M) hp small
  have b := (carry_offset_le H W he hP (N := N) hp small).trans small1
  have b' := (carry_offset_le H W he hP (N := M) hp small).trans small1
  obtain ⟨β, hβ, e1⟩ := Z.covers N q _ b'
  have k1 := hM N M ((le_max_right _ _).trans hN1) ((le_max_right _ _).trans hM1) β _ hβ s'
    (by rw [e1]; exact b') e1
  have k2 := H.cost_near _ _ hNm (s _ hNm) (hβ _ hNm)
  have k3 := Z.track hNm s hβ b (by rw [e1]; exact b')
  rw [e1] at k3
  have k4 : B * dist (F.traj N q (C.beta N p) (m + 1)) (F.traj N q β (m + 1)) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (k3.trans (mul_le_mul_of_nonneg_left h1 hT)) hB0).trans ?_
    have : 0 ≤ B * Tr (m + 1) := by positivity
    rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have k5 := abs_le.1 (k2.trans k4)
  have k6 := abs_le.1 k1
  rw [abs_le]
  constructor <;> linarith [k5.1, k5.2, k6.1, k6.2]

/-- **The difference of the vacuum constants of two periods converges in the cutoff, uniformly in the
tuning period.** -/
theorem carry_vac_uniform (hP5 : 5 ≤ P) (lim : Tendsto e atTop (𝓝 0)) {q q' : ℕ} (small : 2 * e q ≤ ρ)
    (small1 : 2 * e q ≤ r) (small' : 2 * e q' ≤ ρ) (small1' : 2 * e q' ≤ r) :
    UniformCauchy fun N p => F.vac N q (C.beta N p) 0 - F.vac N q' (C.beta N p) 0 := by
  let f : ℕ → ℕ → ℕ → ℝ := fun m N p => C.den m ^ 4 *
    (F.cost N m q (F.traj N q (C.beta N p) (m + 1)) - F.cost N m q' (F.traj N q' (C.beta N p) (m + 1)))
  have hf (m : ℕ) : UniformCauchy (f m) := by
    have := ((carry_cost_uniform H W he hP Z lim small small1 m).add
      ((carry_cost_uniform H W he hP Z lim small' small1' m).const_mul (-1))).const_mul (C.den m ^ 4)
    simpa only [neg_one_mul, ← sub_eq_add_neg] using this
  have hS (n : ℕ) : UniformCauchy fun N p => ∑ m ∈ Finset.range n, f m N p := by
    induction n with
    | zero => intro ε hε; simp [hε.le]
    | succ n ih => simpa only [Finset.sum_range_succ] using ih.add (hf n)
  set B := 2 * (e q + e q') with hB
  have hB0 : 0 ≤ B := by have := he q; have := he q'; positivity
  have bound (m N p : ℕ) (hm : m < N) (hq : q ≤ p) (hq' : q' ≤ p) : |f m N p| ≤ B * (1 / 2 : ℝ) ^ m := by
    have t := H.own_survives N p
    have h1 := abs_le.1 (carry_cost H W he hP hm hq (carry_survives H W he hP hq small) t)
    have h2 := abs_le.1 (carry_cost H W he hP hm hq' (carry_survives H W he hP hq' small') t)
    have hd := C.den_pos m
    have h3 : |F.cost N m q (F.traj N q (C.beta N p) (m + 1)) -
        F.cost N m q' (F.traj N q' (C.beta N p) (m + 1))| ≤
          2 * powerErr C P e q m + 2 * powerErr C P e q' m := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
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
    have e1 : F.vac N q (C.beta N p) 0 - F.vac N q' (C.beta N p) 0 = ∑ m ∈ Finset.range N, f m N p := by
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

variable {L : C.TorusLimits} (R : F.ReadsLimits L r)
include R

/-- The hypotheses of `ReferenceSource`, for all large periods. -/
theorem carry_facts (hP5 : 5 ≤ P) (lim : Tendsto e atTop (𝓝 0)) :
    ∃ q₀ : ℕ, (∀ q, q₀ ≤ q → L.CouplingMatch q fun N p => F.offset N q (C.beta N p)) ∧
      ∀ q q', q₀ ≤ q → q₀ ≤ q' → L.VacuumDifference q q' (fun N p => F.offset N q (C.beta N p))
        fun N p => F.offset N q' (C.beta N p) := by
  have hr := Z.pos
  have hρ := H.margin
  obtain ⟨q₀, h⟩ := eventually_atTop.1
    (lim.eventually_lt_const (show (0 : ℝ) < min ρ r / 2 by positivity))
  have k (x : ℕ) (hx : q₀ ≤ x) : 2 * e x ≤ ρ ∧ 2 * e x ≤ r := by
    have h1 := h x hx
    exact ⟨by linarith [min_le_left ρ r], by linarith [min_le_right ρ r]⟩
  have read {N p x : ℕ} (hx : q₀ ≤ x) (hp : x ≤ p) : |F.offset N x (C.beta N p)| ≤ r ∧
      L.bare (F.offset N x (C.beta N p)) N x = C.beta N p := by
    have b := (carry_offset_le H W he hP (N := N) hp (k x hx).1).trans (k x hx).2
    exact ⟨b, R.bare_eq _ _ _ (carry_survives H W he hP hp (k x hx).1) b⟩
  refine ⟨q₀, fun x hx => ⟨⟨x, Eventually.of_forall fun N p hp =>
      ⟨abs_le.1 ((read hx hp).1.trans R.radius), (read hx hp).2⟩⟩,
      carry_offset_cauchy H W he hP Z lim (k x hx).1 (k x hx).2⟩, fun q q' hq hq' => ?_⟩
  refine (carry_vac_uniform H W he hP Z hP5 lim (k q hq).1 (k q hq).2 (k q' hq').1 (k q' hq').2).of_close
    fun ε hε => ⟨max q q', Eventually.of_forall fun N p hp => ?_⟩
  obtain ⟨b, h1⟩ := read (N := N) hq ((le_max_left _ _).trans hp)
  obtain ⟨b', h2⟩ := read (N := N) hq' ((le_max_right _ _).trans hp)
  beta_reduce
  rw [R.vac_eq _ _ _ (b.trans R.radius), R.vac_eq _ _ _ (b'.trans R.radius), h1, h2, sub_self, abs_zero]
  exact hε.le

/-- **The comparison between cutoffs** for all large periods `q`, `q'`. -/
theorem pairValue_of_carry (hP5 : 5 ≤ P) (lim : Tendsto e atTop (𝓝 0)) :
    ∃ q₀ : ℕ, ∀ q q', q₀ ≤ q → q₀ ≤ q' → UniformCauchy (C.pairValue q q') := by
  obtain ⟨q₀, h1, h2⟩ := carry_facts H W he hP Z R hP5 lim
  exact ⟨q₀, fun q q' hq hq' => L.pairValue_cauchy (h1 q hq) (h1 q' hq') (h2 q q' hq hq')⟩

end Both

/-! ## `Carry` from the lemmas on one step -/

/-- **What the lemmas on one step have to provide.** Shorter than `Pieces`: the transplant may depend on the cutoff, it need not
be isometric, and only the cut at the period of the smaller torus occurs. `τ` bounds tails, `η` the error of a step on states
without tails, `ηc` the same for the vacuum constant. -/
structure Parts (F : C.TorusFlow) (τ η ηc : ℕ → ℕ → ℝ) where
  cut : ∀ {m q : ℕ} (_r : ℕ), F.State m q → F.State m q
  lift : ∀ (_N : ℕ) {m : ℕ} (q p : ℕ), F.State m q → F.State m p
  tail_nonneg : ∀ q m, 0 ≤ τ q m
  cut_live : ∀ {N m q r : ℕ} (s : F.State m q), F.Live N s → F.Live N (cut r s)
  cut_coupling : ∀ {m q r : ℕ} (s : F.State m q), F.coupling (cut r s) = F.coupling s
  lift_live : ∀ {N m q p : ℕ} (s : F.State m q), q ≤ p → F.Live N s → F.Live N (lift N q p s)
  lift_coupling : ∀ {N m q p : ℕ} (s : F.State m q), q ≤ p → F.coupling (lift N q p s) = F.coupling s
  lift_near : ∀ {N m q p : ℕ} (s t : F.State m q), q ≤ p → dist (lift N q p s) (lift N q p t) ≤ dist s t
  /-- The transplant sees the small labels only. -/
  lift_cut : ∀ {N m q p : ℕ} (s : F.State m q), q ≤ p → dist (lift N q p s) (lift N q p (cut q s)) = 0
  start_tail : ∀ {N q r : ℕ} (β : ℝ), r ≤ q → β ∈ Icc (F.lo N) (F.hi N) →
    dist (F.start N q β) (cut r (F.start N q β)) ≤ τ r N
  step_tail : ∀ {N m q r : ℕ} (s : F.State (m + 1) q), r ≤ q → m < N → F.Ready N s →
    dist (F.step N m q s) (cut r (F.step N m q s)) ≤ τ r m
  start_copy : ∀ {N q p : ℕ} (β : ℝ), q ≤ p → β ∈ Icc (F.lo N) (F.hi N) →
    dist (lift N q p (F.start N q β)) (cut q (F.start N p β)) ≤ η q N
  step_copy : ∀ {N m q p : ℕ} (s : F.State (m + 1) q), m < N → q ≤ p → F.Ready N s →
    dist (lift N q p (F.step N m q (cut q s))) (cut q (F.step N m p (lift N q p (cut q s)))) ≤ η q m
  cost_copy : ∀ {N m q p : ℕ} (s : F.State (m + 1) q), m < N → q ≤ p → F.Ready N s →
    |F.cost N m q (cut q s) - F.cost N m p (lift N q p (cut q s))| ≤ ηc q m

/-- **The lemmas on one step give `Carry`**, for the given recursion and its own live states. -/
def Parts.carry {τ η ηc err : ℕ → ℕ → ℝ} (D : F.Parts τ η ηc) (H : F.OneTorus ρ a)
    (small : ∀ q m, (C.den (m + 1) / C.den m) ^ a * τ q (m + 1) + max (η q m) (ηc q m) + τ q m ≤ err q m) :
    F.Carry err :=
  have amp (q m : ℕ) : 0 ≤ (C.den (m + 1) / C.den m) ^ a * τ q (m + 1) :=
    mul_nonneg (pow_nonneg (div_nonneg (C.den_pos _).le (C.den_pos _).le) a) (D.tail_nonneg q (m + 1))
  have cutReady {N m q : ℕ} (s : F.State m q) (h : F.Ready N s) : F.Ready N (D.cut q s) :=
    ⟨D.cut_live s h.1, by rw [D.cut_coupling]; exact h.2⟩
  have liftReady {N m q p : ℕ} (hqp : q ≤ p) (s : F.State m q) (h : F.Ready N s) : F.Ready N (D.lift N q p s) :=
    ⟨D.lift_live s hqp h.1, by rw [D.lift_coupling s hqp]; exact h.2⟩
  { Tame := fun _ {m q} s => dist s (D.cut q s) ≤ τ q m
    lift := D.lift
    start_tame := fun β h => D.start_tail β le_rfl h
    step_tame := fun s hm hs => D.step_tail s le_rfl hm hs
    lift_live := fun s h hs _ => D.lift_live s h hs
    lift_coupling := D.lift_coupling
    lift_start := fun {N q p} β hqp hβ => by
      have h1 := dist_triangle_right (D.lift N q p (F.start N q β)) (F.start N p β) (D.cut q (F.start N p β))
      linarith [D.start_copy β hqp hβ, D.start_tail (q := p) β hqp hβ, small q N, le_max_left (η q N) (ηc q N), amp q N]
    step_local := fun {N m q p} s hm hqp hs tame => by
      have hc := cutReady s hs
      have h1 := (D.lift_near (N := N) _ _ hqp).trans (H.step_near s (D.cut q s) hm hs hc)
      have h2 := mul_le_mul_of_nonneg_left tame
        (pow_nonneg (div_nonneg (C.den_pos (m + 1)).le (C.den_pos m).le) a)
      have h3 := D.step_copy s hm hqp hs
      have h4 := D.step_tail _ hqp hm (liftReady hqp _ hc)
      have h5 := H.step_near _ _ hm (liftReady hqp _ hs) (liftReady hqp _ hc)
      rw [D.lift_cut s hqp, mul_zero] at h5
      have h6 := dist_triangle4 (D.lift N q p (F.step N m q s)) (D.lift N q p (F.step N m q (D.cut q s)))
        (D.cut q (F.step N m p (D.lift N q p (D.cut q s)))) (F.step N m p (D.lift N q p (D.cut q s)))
      have h7 := dist_triangle_right (D.lift N q p (F.step N m q s)) (F.step N m p (D.lift N q p s))
        (F.step N m p (D.lift N q p (D.cut q s)))
      rw [dist_comm] at h4
      linarith [small q m, le_max_left (η q m) (ηc q m)]
    cost_local := fun {N m q p} s hm hqp hs tame => by
      have hc := cutReady s hs
      have h1 := H.cost_near s (D.cut q s) hm hs hc
      have h2 := mul_le_mul_of_nonneg_left tame
        (pow_nonneg (div_nonneg (C.den_pos (m + 1)).le (C.den_pos m).le) a)
      have h3 := D.cost_copy s hm hqp hs
      have h5 := H.cost_near _ _ hm (liftReady hqp _ hs) (liftReady hqp _ hc)
      rw [D.lift_cut s hqp, mul_zero] at h5
      have h6 := abs_sub_le (F.cost N m q s) (F.cost N m q (D.cut q s)) (F.cost N m p (D.lift N q p s))
      have h7 := abs_sub_le (F.cost N m q (D.cut q s)) (F.cost N m p (D.lift N q p (D.cut q s)))
        (F.cost N m p (D.lift N q p s))
      rw [abs_sub_comm] at h5
      linarith [small q m, le_max_right (η q m) (ηc q m), D.tail_nonneg q m] }

end TorusFlow
end WilsonFamily

/-- **SU(2) in the reference-box form.** Not verified by us: `published`, `L`, `H`, `Z`, `R` (one torus).
New work, ultraviolet: `W`. Open, infrared: `box`. -/
theorem su2_massGap_of_carry_box {C : WilsonFamily Sanity.SU2} (published : Upstream.Realizes C)
    {L : C.TorusLimits} {F : C.TorusFlow} {ρ r K : ℝ} {a P : ℕ} {e Tr : ℕ → ℝ} (H : F.OneTorus ρ a)
    (W : F.Carry (WilsonFamily.TorusFlow.powerErr C P e)) (he : ∀ q, 0 ≤ e q) (hP : a + 1 ≤ P)
    (hP5 : 5 ≤ P) (lim : Tendsto e atTop (𝓝 0)) (Z : F.Runs r K Tr) (R : F.ReadsLimits L r)
    (box : ∀ q₀ : ℕ, ∃ q q', q₀ ≤ q ∧ q₀ ≤ q' ∧ 2 * (C.period q : ℕ) ≤ C.period q' ∧
      ∃ᶠ M : ℕ in atTop, ∀ᶠ p : ℕ in atTop, C.pairValue q q' M p ≤ 0.057) :
    YangMillsMassGapFor Sanity.SU2 := by
  obtain ⟨q₀, h1, h2⟩ := WilsonFamily.TorusFlow.carry_facts H W he hP Z R hP5 lim
  obtain ⟨q, q', hq, hq', h3, hb⟩ := box q₀
  exact su2_massGap_of_family published
    (WilsonFamily.seedAlong_of_source published.construction.1 L h3 (h1 q hq) (h1 q' hq') (h2 q q' hq hq') hb)

end YangMills

#print axioms YangMills.WilsonFamily.TorusFlow.Parts.carry
#print axioms YangMills.su2_massGap_of_carry_box
#print axioms YangMills.WilsonFamily.TorusFlow.pairValue_of_carry
