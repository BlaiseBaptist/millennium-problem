import MassGap.UVAlongSource

/-! # Two periods at one bare coupling: per-step locality is enough

`UVAlongSource` needs two facts about two tori, `CouplingWindow` and `VacuumMatch`. Here both follow
from statements about **one step**: the step on a torus of period `q`, transplanted to a torus of period
`p ≥ q`, is the step there, up to terms that wind around the smaller torus (`Winding`).

The accumulation over all `N` steps is proved, not assumed (`compare`). Both runs start at the same bare
coupling, so at level `m` they differ only by winding at levels finer than `m`. Winding at level `j` is
smaller than every power of `denominator j`, so it survives any amplification by a power of the block at
each step, and the factor `(denominator m)⁴` in the vacuum constant.

Two runs **tuned separately** to the same unit-scale coupling do not have this property: they differ at
every level by the winding at unit scale, which `(denominator m)⁴` makes useless. So the comparison
has to be made at equal bare coupling, as below.

`OneTorus` and `Winding` are hypotheses on the constructed family. Paths are in `lean/` of the
published repository at `c1bb5a55` (Apache-2.0); read, not built or verified by us, nothing copied. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open Filter MeasureTheory Topology Set

namespace WilsonFamily
variable {g : GaugeGroup}

/-- Lattice sites per unit length at level `m`. -/
abbrev den (C : WilsonFamily g) (m : ℕ) : ℝ := ((C.denominator m : ℕ) : ℝ)

/-- **Data of the recursion** (definitions only). `State m q`: what is kept at level `m` on the torus of
period `q` apart from the vacuum constant, that is the coupling and the activities (`Rep`,
`YM/RG/History.lean:153`, without `v`). `step N m q` is the deterministic step from level `m + 1` to `m`
at cutoff `N` (`Contest.twines`, `YM/FullVolume/Gain/Motion.lean`; `Lyrics.deterministic`,
`YM/FullVolume/C/Songbook.lean:89`). `cost` is what the step adds to the vacuum constant per output site
(exact formula: `office`, `YM/SectorNext/VACUUM_NORMALIZATION/Ledger.lean:95`). `Live` is `Lives`
(`YM/Shoot/Criteria.lean:74`) with activities of norm at most 1/8, which every step returns (`sparkCost`,
`YM/FullVolume/Gain/Dance.lean:49`). `[lo m, hi m]` is the window `mild` where the step is Lipschitz,
`[0.7225, 1.3225] · hatBeta m` (`YM/FullVolume/Table/Atlas.lean:46`). -/
structure TorusFlow (_C : WilsonFamily g) where
  State : ℕ → ℕ → Type
  metric : ∀ m q, PseudoMetricSpace (State m q)
  coupling : ∀ {m q : ℕ}, State m q → ℝ
  start : ∀ (m q : ℕ), ℝ → State m q
  step : ∀ (_N m q : ℕ), State (m + 1) q → State m q
  cost : ∀ (_N m q : ℕ), State (m + 1) q → ℝ
  Live : ∀ (_N : ℕ) {m q : ℕ}, State m q → Prop
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  bar : ℝ

variable {C : WilsonFamily g}
namespace TorusFlow
variable (F : C.TorusFlow)

instance (m q : ℕ) : PseudoMetricSpace (F.State m q) := F.metric m q

/-- `k` steps, ending at level `m`. -/
def run (N q : ℕ) (β : ℝ) : ∀ _k m : ℕ, F.State m q
  | 0, m => F.start m q β
  | k + 1, m => F.step N m q (run N q β k (m + 1))

/-- The run from the bare coupling `β` at level `N`, seen at level `m ≤ N`. -/
def traj (N q : ℕ) (β : ℝ) (m : ℕ) : F.State m q := F.run N q β (N - m) m

/-- The vacuum constant per site after `k` steps, ending at level `m`. -/
def vacRun (N q : ℕ) (β : ℝ) : ∀ _k _m : ℕ, ℝ
  | 0, _ => 0
  | k + 1, m => (C.den (m + 1) / C.den m) ^ 4 * vacRun N q β k (m + 1) +
      F.cost N m q (F.run N q β k (m + 1))

/-- The vacuum constant per site at level `m`. -/
def vac (N q : ℕ) (β : ℝ) (m : ℕ) : ℝ := F.vacRun N q β (N - m) m

/-- A step can be made from this state. -/
def Ready (N : ℕ) {m q : ℕ} (s : F.State m q) : Prop :=
  F.Live N s ∧ F.coupling s ∈ Icc (F.lo m) (F.hi m)

/-- The run from `β` stays in the band down to level 0. -/
def Survives (N q : ℕ) (β : ℝ) : Prop := ∀ m ≤ N, F.Ready N (F.traj N q β m)

/-- The unit-scale coupling reached from `β`, relative to `bar`. -/
def offset (N q : ℕ) (β : ℝ) : ℝ := F.coupling (F.traj N q β 0) - F.bar

theorem traj_top (N q : ℕ) (β : ℝ) : F.traj N q β N = F.start N q β := by
  unfold traj; rw [Nat.sub_self]; rfl

theorem traj_step {N m : ℕ} (h : m < N) (q : ℕ) (β : ℝ) :
    F.traj N q β m = F.step N m q (F.traj N q β (m + 1)) := by
  unfold traj
  rw [show N - m = (N - (m + 1)) + 1 by omega]; rfl

theorem vac_top (N q : ℕ) (β : ℝ) : F.vac N q β N = 0 := by
  unfold vac; rw [Nat.sub_self]; rfl

theorem vac_step {N m : ℕ} (h : m < N) (q : ℕ) (β : ℝ) :
    F.vac N q β m = (C.den (m + 1) / C.den m) ^ 4 * F.vac N q β (m + 1) +
      F.cost N m q (F.traj N q β (m + 1)) := by
  unfold vac traj
  rw [show N - m = (N - (m + 1)) + 1 by omega]; rfl

/-- **Facts on one torus**, uniform in the cutoff and the period (hypothesis).

* `unit`, `block`: `YM/Lattice/Scale.lean:41`, `block_large` (blocks are at least 3).
* `start_live`, `start_coupling`: `Issues.initial`, `YM/Shoot/Criteria.lean`.
* `step_live`: `Issues.advances`, same file, at one point.
* `coupling_near`: choice of the metric on states, the larger of the coupling difference and the
  activity norm in the units of the coupling at that level.
* `own_band`: `Contest.bound`, `YM/FullVolume/Gain/Motion.lean:78`: the tuned couplings lie in
  `[3/4, 5/4] · hatBeta m`, inside the window above. So `ρ = bar / 40` serves.
* `reaches`: `YM/RG/History.lean:230`.
* `step_near`: `ticket`, `YM/FullVolume/Gain/Rate.lean:94`. There the activities even contract, and the
  coupling moves by a small multiple. Here any power `a` of the block is allowed.
* `cost_near`: not stated in the source, only continuity (`Curve.v`). It should follow from `office`. -/
structure OneTorus (ρ : ℝ) (a : ℕ) : Prop where
  margin : 0 < ρ
  unit : (C.denominator 0 : ℕ) = 1
  block : ∀ m, 2 * (C.denominator m : ℕ) ≤ C.denominator (m + 1)
  start_live : ∀ N q β, β ∈ Icc (F.lo N) (F.hi N) → F.Live N (F.start N q β)
  start_coupling : ∀ N q β, F.coupling (F.start N q β) = β
  step_live : ∀ {N m q : ℕ} (s : F.State (m + 1) q), m < N → F.Ready N s → F.Live N (F.step N m q s)
  coupling_near : ∀ {m q : ℕ} (s t : F.State m q), |F.coupling s - F.coupling t| ≤ dist s t
  own_band : ∀ N p m, m ≤ N →
    F.coupling (F.traj N p (C.beta N p) m) ∈ Icc (F.lo m + ρ) (F.hi m - ρ)
  reaches : ∀ N p, F.coupling (F.traj N p (C.beta N p) 0) = F.bar
  step_near : ∀ {N m q : ℕ} (s t : F.State (m + 1) q), m < N → F.Ready N s → F.Ready N t →
    dist (F.step N m q s) (F.step N m q t) ≤ (C.den (m + 1) / C.den m) ^ a * dist s t
  cost_near : ∀ {N m q : ℕ} (s t : F.State (m + 1) q), m < N → F.Ready N s → F.Ready N t →
    |F.cost N m q s - F.cost N m q t| ≤ (C.den (m + 1) / C.den m) ^ a * dist s t

/-- **Locality of one step on two tori** (hypothesis, the new work). `lift q p` transplants a state from
period `q` to period `p ≥ q`: same coupling, same local activities, the terms that wind around the smaller
torus dropped. `err q m` bounds what winding contributes at level `m`.

* `step_local`: the step commutes with the transplant. In the source: exact equality for truncated local
  sums (`relate`, `YM/RGComparison01/Library.lean:70`); winding bounds for each perturbative order.
* `cost_local`: the vacuum constant added per site is the same. In the source for each perturbative
  order only (`windingVault`, `YM/WilsonCoeffUV/Winding/Vacuum.lean`, whose rank 0 is the constant per site).
* `lift_dist`: a state is determined by its local terms, up to winding ones.

Nothing here mentions two scales, a tuned coupling, or a partition function. -/
structure Winding (err : ℕ → ℕ → ℝ) where
  lift : ∀ {m : ℕ} (q p : ℕ), F.State m q → F.State m p
  lift_live : ∀ {N m q p : ℕ} (s : F.State m q), q ≤ p → F.Live N s → F.Live N (lift q p s)
  lift_coupling : ∀ {m q p : ℕ} (s : F.State m q), q ≤ p → F.coupling (lift q p s) = F.coupling s
  lift_start : ∀ {N q p : ℕ} (β : ℝ), q ≤ p → β ∈ Icc (F.lo N) (F.hi N) →
    dist (lift q p (F.start N q β)) (F.start N p β) ≤ err q N
  lift_dist : ∀ {N M m q p : ℕ} (s t : F.State m q), q ≤ p → F.Live N s → F.Live M t →
    dist s t ≤ dist (lift q p s) (lift q p t) + err q m
  step_local : ∀ {N m q p : ℕ} (s : F.State (m + 1) q), m < N → q ≤ p → F.Ready N s →
    dist (lift q p (F.step N m q s)) (F.step N m p (lift q p s)) ≤ err q m
  cost_local : ∀ {N m q p : ℕ} (s : F.State (m + 1) q), m < N → q ≤ p → F.Ready N s →
    |F.cost N m q s - F.cost N m p (lift q p s)| ≤ err q m

/-- A larger error is allowed. -/
def Winding.mono {F : C.TorusFlow} {err err' : ℕ → ℕ → ℝ} (W : F.Winding err)
    (h : ∀ q m, err q m ≤ err' q m) : F.Winding err' where
  lift := W.lift
  lift_live := W.lift_live
  lift_coupling := W.lift_coupling
  lift_start β a b := (W.lift_start β a b).trans (h _ _)
  lift_dist s t a b c := (W.lift_dist s t a b c).trans (add_le_add_right (h _ _) _)
  step_local s a b c := (W.step_local s a b c).trans (h _ _)
  cost_local s a b c := (W.cost_local s a b c).trans (h _ _)

/-- The error used below: a power of the lattice spacing at each level, with a factor that tends to zero
with the period. Exponential winding bounds give it for every `P` (`Winding.of_exp`). -/
def powerErr (C : WilsonFamily g) (P : ℕ) (e : ℕ → ℝ) (q m : ℕ) : ℝ := e q / C.den m ^ P

end TorusFlow

theorem den_pos (C : WilsonFamily g) (m : ℕ) : 0 < C.den m := by
  exact_mod_cast (C.denominator m).pos

theorem one_le_den (C : WilsonFamily g) (m : ℕ) : 1 ≤ C.den m := by
  exact_mod_cast (C.denominator m).pos

/-- One step of the accumulation: inherited error, amplified by a power of the block, plus new winding. -/
theorem err_step {d d' e : ℝ} {a P : ℕ} (hd : 0 < d) (h : 2 * d ≤ d') (he : 0 ≤ e) (hP : a + 1 ≤ P) :
    e / d ^ P + (d' / d) ^ a * (2 * (e / d' ^ P)) ≤ 2 * (e / d ^ P) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hP
  have hd' : 0 < d' := by linarith
  have h1 : d ^ c ≤ d' ^ c := pow_le_pow_left₀ hd.le (by linarith) c
  have h2 : 2 * d ^ (a + 1 + c) ≤ d ^ a * (d' * d' ^ c) := by
    have h3 : 2 * d * d ^ c ≤ d' * d' ^ c := mul_le_mul h h1 (by positivity) hd'.le
    calc 2 * d ^ (a + 1 + c) = d ^ a * (2 * d * d ^ c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : (d' / d) ^ a * (2 * (e / d' ^ (a + 1 + c))) = 2 * e / (d ^ a * (d' * d' ^ c)) := by
    rw [div_pow, pow_add d' (a + 1), pow_succ d' a]; field_simp
  have h5 : 2 * e / (d ^ a * (d' * d' ^ c)) ≤ 2 * e / (2 * d ^ (a + 1 + c)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h2
  have h6 : 2 * e / (2 * d ^ (a + 1 + c)) = e / d ^ (a + 1 + c) := by field_simp
  rw [h4]
  linarith

namespace TorusFlow
variable {F : C.TorusFlow} {ρ : ℝ} {a P : ℕ} {e : ℕ → ℝ}

theorem OneTorus.block_real (H : F.OneTorus ρ a) (m : ℕ) : 2 * C.den m ≤ C.den (m + 1) := by
  exact_mod_cast H.block m

/-- The tuned runs survive. -/
theorem OneTorus.own_survives (H : F.OneTorus ρ a) (N p : ℕ) : F.Survives N p (C.beta N p) := by
  have band (m : ℕ) (hm : m ≤ N) :
      F.coupling (F.traj N p (C.beta N p) m) ∈ Icc (F.lo m) (F.hi m) := by
    have h := H.own_band N p m hm
    exact ⟨by linarith [h.1, H.margin], by linarith [h.2, H.margin]⟩
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self =>
    refine ⟨?_, band N le_rfl⟩
    have h := band N le_rfl
    rw [F.traj_top, H.start_coupling] at h
    rw [F.traj_top]
    exact H.start_live _ _ _ h
  | of_succ m hm ih =>
    refine ⟨?_, band m hm.le⟩
    rw [F.traj_step hm]
    exact H.step_live _ hm ih

section Compare
variable (H : F.OneTorus ρ a) (W : F.Winding (powerErr C P e)) (he : ∀ q, 0 ≤ e q) (hP : a + 1 ≤ P)
include H W he hP

/-- One step of the comparison between two states on tori of periods `q ≤ p`. -/
theorem step_compare {N m q p : ℕ} (hm : m < N) (hqp : q ≤ p) {s : F.State (m + 1) q}
    {t : F.State (m + 1) p} (hs : F.Ready N s) (ht : F.Ready N t)
    (h : dist (W.lift q p s) t ≤ 2 * powerErr C P e q (m + 1)) :
    dist (W.lift q p (F.step N m q s)) (F.step N m p t) ≤ 2 * powerErr C P e q m ∧
      |F.cost N m q s - F.cost N m p t| ≤ 2 * powerErr C P e q m := by
  have hl : F.Ready N (W.lift q p s) :=
    ⟨W.lift_live s hqp hs.1, by rw [W.lift_coupling s hqp]; exact hs.2⟩
  have hK : 0 ≤ (C.den (m + 1) / C.den m) ^ a :=
    pow_nonneg (div_nonneg (C.den_pos _).le (C.den_pos _).le) _
  have key := err_step (P := P) (C.den_pos m) (H.block_real m) (he q) hP
  have h1 := mul_le_mul_of_nonneg_left h hK
  unfold powerErr at *
  constructor
  · refine (dist_triangle _ _ _).trans (le_trans (add_le_add (W.step_local s hm hqp hs)
      ((H.step_near _ t hm hl ht).trans h1)) key)
  · refine (abs_sub_le _ _ _).trans (le_trans (add_le_add (W.cost_local s hm hqp hs)
      ((H.cost_near _ t hm hl ht).trans h1)) key)

/-- **Accumulation over all steps.** Two runs from the same bare coupling, on tori of periods `q ≤ p`,
agree at level `m` up to twice the winding at that level. The number of steps does not enter. -/
theorem compare {N q p : ℕ} (hqp : q ≤ p) {β : ℝ} (hs : F.Survives N q β) (ht : F.Survives N p β) :
    ∀ m ≤ N, dist (W.lift q p (F.traj N q β m)) (F.traj N p β m) ≤ 2 * powerErr C P e q m := by
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self =>
    have h := (hs N le_rfl).2
    rw [F.traj_top, H.start_coupling] at h
    rw [F.traj_top, F.traj_top]
    have h1 := W.lift_start β hqp h
    have h2 : 0 ≤ powerErr C P e q N := div_nonneg (he q) (pow_nonneg (C.den_pos _).le _)
    linarith
  | of_succ m hm ih =>
    rw [F.traj_step hm, F.traj_step hm]
    exact (step_compare H W he hP hm hqp (hs _ hm) (ht _ hm) ih).1

/-- **The run on the smaller torus exists.** If the winding at unit scale is at most `ρ / 2`, the bare
coupling tuned at period `p` can be run on the torus of any period `q ≤ p`, down to level 0. -/
theorem survives {N q p : ℕ} (hqp : q ≤ p) (small : 2 * e q ≤ ρ) :
    F.Survives N q (C.beta N p) := by
  have own := H.own_survives N p
  have key : ∀ m ≤ N, F.Ready N (F.traj N q (C.beta N p) m) ∧
      dist (W.lift q p (F.traj N q (C.beta N p) m)) (F.traj N p (C.beta N p) m) ≤
        2 * powerErr C P e q m := by
    intro m hm
    induction hm using Nat.decreasingInduction with
    | self =>
      have h := (own N le_rfl).2
      rw [F.traj_top, H.start_coupling] at h
      rw [F.traj_top, F.traj_top]
      have h1 := W.lift_start (C.beta N p) hqp h
      have h2 : 0 ≤ powerErr C P e q N := div_nonneg (he q) (pow_nonneg (C.den_pos _).le _)
      exact ⟨⟨H.start_live _ _ _ h, by rw [H.start_coupling]; exact h⟩, by linarith⟩
    | of_succ m hm ih =>
      have h1 := (step_compare H W he hP hm hqp ih.1 (own _ hm) ih.2).1
      rw [← F.traj_step hm, ← F.traj_step hm] at h1
      refine ⟨⟨?_, ?_⟩, h1⟩
      · rw [F.traj_step hm]; exact H.step_live _ hm ih.1
      · have h2 := H.coupling_near (W.lift q p (F.traj N q (C.beta N p) m))
          (F.traj N p (C.beta N p) m)
        rw [W.lift_coupling _ hqp] at h2
        have h3 : powerErr C P e q m ≤ e q :=
          div_le_self (he q) (one_le_pow₀ (C.one_le_den m))
        have h4 := abs_le.1 (h2.trans (h1.trans (by linarith : _ ≤ ρ)))
        have h5 := H.own_band N p m hm.le
        exact ⟨by linarith [h4.1, h5.1], by linarith [h4.2, h5.2]⟩
  exact fun m hm => (key m hm).1

/-- The unit-scale coupling differs from `bar` by at most twice the winding at unit scale. -/
theorem offset_le {N q p : ℕ} (hqp : q ≤ p) (small : 2 * e q ≤ ρ) :
    |F.offset N q (C.beta N p)| ≤ 2 * e q := by
  have h := compare H W he hP hqp (survives H W he hP hqp small) (H.own_survives N p) 0 (Nat.zero_le _)
  have h2 := H.coupling_near (W.lift q p (F.traj N q (C.beta N p) 0)) (F.traj N p (C.beta N p) 0)
  rw [W.lift_coupling _ hqp, H.reaches] at h2
  have h0 : C.den 0 = 1 := by unfold den; rw [H.unit]; norm_num
  unfold powerErr at h
  rw [h0, one_pow, div_one] at h
  exact h2.trans h

/-- At equal bare coupling each step adds the same vacuum constant per site, up to winding. -/
theorem cost_compare {N m q p : ℕ} (hm : m < N) (hqp : q ≤ p) {β : ℝ} (hs : F.Survives N q β)
    (ht : F.Survives N p β) : |F.cost N m q (F.traj N q β (m + 1)) -
      F.cost N m p (F.traj N p β (m + 1))| ≤ 2 * powerErr C P e q m :=
  (step_compare H W he hP hm hqp (hs _ hm) (ht _ hm) (compare H W he hP hqp hs ht _ hm)).2

end Compare

/-! ## The two extensions of `UVAlongSource` -/

/-- `T` (the scalar facts of `UVAlongSource`) is read off from the recursion `F`.
* `bare_eq`: one bare coupling leads to a given unit-scale coupling within the recursion (`wins`,
  `YM/FullVolume/Finale/Program.lean`; `Contest.one`, `YM/FullVolume/Gain/Resolve.lean`).
* `vac_eq`: definition of `vac`. -/
structure Reads (F : C.TorusFlow) (T : C.TerminalFlow) (r : ℝ) : Prop where
  pos : 0 < r
  radius : r ≤ T.radius
  bare_eq : ∀ N q β, F.Survives N q β → |F.offset N q β| < r → T.bare (F.offset N q β) N q = β
  vac_eq : ∀ b N q m, |b| < T.radius → m ≤ N → T.vac b N q m = F.vac N q (T.bare b N q) m

section UV
variable {T : C.TerminalFlow} {r : ℝ} (H : F.OneTorus ρ a) (W : F.Winding (powerErr C P e))
  (he : ∀ q, 0 ≤ e q) (hP : a + 1 ≤ P) (R : F.Reads T r)
include H W he hP R

/-- **Extension 1 of `UVAlongSource` from locality.** -/
theorem couplingWindow {q : ℕ} (small : 2 * e q ≤ ρ) (small' : 2 * e q < r) : T.CouplingWindow q := by
  filter_upwards [eventually_ge_atTop q] with p hp
  refine Eventually.of_forall fun N => ⟨F.offset N q (C.beta N p), ?_, ?_⟩
  · exact ((offset_le H W he hP hp small).trans_lt small').trans_le R.radius
  · exact R.bare_eq _ _ _ (survives H W he hP hp small)
      ((offset_le H W he hP hp small).trans_lt small')

/-- **Extension 2 of `UVAlongSource` from locality.** -/
theorem vacuumMatch (hP6 : 6 ≤ P) {q : ℕ} (small : 2 * e q ≤ ρ) : T.VacuumMatch q (2 * e q) := by
  filter_upwards [eventually_ge_atTop q] with p hp
  refine Eventually.of_forall fun N b hb hbare m hm => ?_
  have hz : |(0 : ℝ)| < T.radius := by rw [abs_zero]; exact T.radius_pos
  have h1 := (abs_le.1 (cost_compare H W he hP hm hp (survives H W he hP hp small)
    (H.own_survives N p))).2
  simp only []
  rw [R.vac_eq b N q m hb hm.le, R.vac_eq b N q (m + 1) hb hm, R.vac_eq 0 N p m hz hm.le,
    R.vac_eq 0 N p (m + 1) hz hm, hbare, T.center, F.vac_step hm, F.vac_step hm]
  have h2 : powerErr C P e q m ≤ e q / C.den m ^ 6 :=
    div_le_div_of_nonneg_left (he q) (pow_pos (C.den_pos m) 6)
      (pow_le_pow_right₀ (C.one_le_den m) hP6)
  have h3 : 2 * e q / C.den m ^ 6 = 2 * (e q / C.den m ^ 6) := by ring
  unfold den at *
  rw [h3]
  linarith

/-- **The UV bound along the couplings from per-step locality.** At every large period `q`, with an
explicit constant. -/
theorem uvAt_of_winding (reg : WilsonRegularity C) (hP6 : 6 ≤ P) (lim : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ q : ℕ in atTop, C.UVAt (C.period q)
      ((2 * ((C.period q : ℕ) : ℝ)) ^ 4 * (2 * (2 * e q) + 2 * T.error)) := by
  have hr := R.pos
  have hρ := H.margin
  filter_upwards [lim.eventually_lt_const (show (0 : ℝ) < min ρ r / 2 by positivity)] with q hq
  have h1 : 2 * e q < min ρ r := by linarith
  have h2 := h1.trans_le (min_le_left _ _)
  exact uvAt_of_cellMatch reg (T.cellMatch (by linarith [he q])
    (couplingWindow H W he hP R h2.le (h1.trans_le (min_le_right _ _)))
    (vacuumMatch H W he hP R hP6 h2.le))

theorem uvAlong_of_winding (reg : WilsonRegularity C) (hP6 : 6 ≤ P) (lim : Tendsto e atTop (𝓝 0)) :
    C.UVAlong := by
  obtain ⟨q, hq⟩ := (uvAt_of_winding H W he hP R reg hP6 lim).exists
  exact hq.uvAlong

/-- The seed: per-step locality leaves only the descent. -/
theorem seedAlong_of_winding (reg : WilsonRegularity C) (hP6 : 6 ≤ P) (lim : Tendsto e atTop (𝓝 0))
    (descent : ∀ (R : ℕ+) (U : ℝ), C.DescentAt R U) : C.SeedAlongCouplings := by
  obtain ⟨q, hq⟩ := (uvAt_of_winding H W he hP R reg hP6 lim).exists
  exact (seedAlongCouplings_iff_descentAt hq).2 (descent _ _)

end UV
end TorusFlow
end WilsonFamily

/-- **SU(2), with the infrared step as the only open lattice problem.** Not verified by us: `published`,
`T`, `H`, `R` (facts of the source on one torus). New work, ultraviolet: `W`. Open, infrared: `descent`. -/
theorem su2_massGap_of_winding {C : WilsonFamily Sanity.SU2} (published : Upstream.Realizes C)
    {T : C.TerminalFlow} {F : C.TorusFlow} {ρ r : ℝ} {a P : ℕ} {e : ℕ → ℝ} (H : F.OneTorus ρ a)
    (W : F.Winding (WilsonFamily.TorusFlow.powerErr C P e)) (he : ∀ q, 0 ≤ e q) (hP : a + 1 ≤ P)
    (hP6 : 6 ≤ P) (lim : Tendsto e atTop (𝓝 0)) (R : F.Reads T r)
    (descent : ∀ (R : ℕ+) (U : ℝ), C.DescentAt R U) : YangMillsMassGapFor Sanity.SU2 :=
  su2_massGap_of_family published
    (WilsonFamily.TorusFlow.seedAlong_of_winding H W he hP R published.construction.1 hP6 lim descent)

end YangMills
