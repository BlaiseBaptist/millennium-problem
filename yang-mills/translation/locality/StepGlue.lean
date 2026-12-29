import MassGap.WindingSource

/-! # The lemmas on one step give the interface of `Winding.lean`

`Pieces` lists what the lemmas on one step of the published recursion have to provide. `cut r` keeps the labels
of size below the length that belongs to the period `r`. `Pieces.winding` proves that they give `Winding`, not
for the given recursion but for the same recursion with a smaller set of live states (`trim`): a live state must
also have small tails, `dist s (cut r s) ≤ τ r m`. The other hypotheses on the recursion carry over
(`trim_oneTorus`, `trim_limits`), so nothing that is proved from them is lost.

The smaller set is necessary. If the transplant forgets the labels that wind around the torus, and a live state may
consist of such labels, then `lift_dist` fails (`lift_dist_fails`). -/

set_option autoImplicit false
noncomputable section
namespace YangMills.WilsonFamily.TorusFlow
open Filter Topology Set

variable {g : GaugeGroup} {C : WilsonFamily g} {F : C.TorusFlow} {ρ r₀ : ℝ} {a : ℕ} {Tr : ℕ → ℝ}
variable {err τ η ηc : ℕ → ℕ → ℝ}

/-- **`lift_dist` bounds every live state that the transplant does not see.** -/
theorem lift_dist_fails (W : F.Winding err) {N m q p : ℕ} (hqp : q ≤ p) {s t : F.State m q}
    (hs : F.Live N s) (ht : F.Live N t) (h : dist (W.lift q p s) (W.lift q p t) = 0) :
    dist s t ≤ err q m := by
  have := W.lift_dist s t hqp hs ht; rwa [h, zero_add] at this

/-- **What the lemmas on one step provide.** `τ` bounds tails, `η` the error of a step on states without
tails, `ηc` the same for the vacuum constant. -/
structure Pieces (F : C.TorusFlow) (τ η ηc : ℕ → ℕ → ℝ) where
  cut : ∀ {m q : ℕ} (_r : ℕ), F.State m q → F.State m q
  lift : ∀ {m : ℕ} (q p : ℕ), F.State m q → F.State m p
  tail_nonneg : ∀ q m, 0 ≤ τ q m
  copy_nonneg : ∀ q m, 0 ≤ η q m
  cut_live : ∀ {N m q r : ℕ} (s : F.State m q), F.Live N s → F.Live N (cut r s)
  cut_coupling : ∀ {m q r : ℕ} (s : F.State m q), F.coupling (cut r s) = F.coupling s
  cut_cut : ∀ {m q r r' : ℕ} (s : F.State m q), r ≤ r' → dist (cut r s) (cut r' (cut r s)) = 0
  lift_live : ∀ {N m q p : ℕ} (s : F.State m q), q ≤ p → F.Live N s → F.Live N (lift q p s)
  lift_coupling : ∀ {m q p : ℕ} (s : F.State m q), q ≤ p → F.coupling (lift q p s) = F.coupling s
  /-- The transplant keeps distances, for the labels it sees. -/
  lift_iso : ∀ {m q p : ℕ} (s t : F.State m q), q ≤ p →
    dist (lift q p s) (lift q p t) = dist (cut q s) (cut q t)
  cut_near : ∀ {m q r : ℕ} (s t : F.State m q), dist (cut r s) (cut r t) ≤ dist s t
  /-- The labels of the transplant are small. -/
  lift_small : ∀ {m q p r : ℕ} (s : F.State m q), q ≤ r → r ≤ p →
    dist (lift q p s) (cut r (lift q p s)) = 0
  /-- The transplant commutes with a shorter cut. -/
  lift_cut : ∀ {m q p r : ℕ} (s : F.State m q), r ≤ q → q ≤ p →
    dist (cut r (lift q p s)) (lift q p (cut r s)) = 0
  start_tail : ∀ {N q r : ℕ} (β : ℝ), r ≤ q → β ∈ Icc (F.lo N) (F.hi N) →
    dist (F.start N q β) (cut r (F.start N q β)) ≤ τ r N
  /-- The output of a step has small tails, whatever the tails of the input. -/
  step_tail : ∀ {N m q r : ℕ} (s : F.State (m + 1) q), r ≤ q → m < N → F.Ready N s →
    dist (F.step N m q s) (cut r (F.step N m q s)) ≤ τ r m
  start_copy : ∀ {N q p : ℕ} (β : ℝ), q ≤ p → β ∈ Icc (F.lo N) (F.hi N) →
    dist (lift q p (F.start N q β)) (cut q (F.start N p β)) ≤ η q N
  /-- **The copy**, for inputs without tails, seen on the small labels of the output. -/
  step_copy : ∀ {N m q p : ℕ} (s : F.State (m + 1) q), m < N → q ≤ p → F.Ready N s →
    dist (lift q p (F.step N m q (cut q s))) (cut q (F.step N m p (lift q p (cut q s)))) ≤ η q m
  cost_copy : ∀ {N m q p : ℕ} (s : F.State (m + 1) q), m < N → q ≤ p → F.Ready N s →
    |F.cost N m q (cut q s) - F.cost N m p (lift q p (cut q s))| ≤ ηc q m

/-! ## The choice of the order

A step of the source depends on a number, the order up to which short terms are removed. It is chosen for each
period separately, and only has to be large. `k` below is this number. -/

/-- **Two periods may use different orders.** `S k` is the step with order `k` and `o` the choice. If the copy
holds for equal orders, and an order above the chosen one changes the output by at most `δ`, then the copy holds
for the chosen steps, with `2 δ` added. -/
theorem copy_of_orders {N m q p : ℕ} (S : ∀ (_k q : ℕ), F.State (m + 1) q → F.State m q)
    (o : ℕ → ℕ) (cut : ∀ {q : ℕ}, F.State m q → F.State m q)
    (lift : ∀ {m : ℕ}, F.State m q → F.State m p)
    (cut_near : ∀ {q : ℕ} (s t : F.State m q), dist (cut s) (cut t) ≤ dist s t)
    (lift_near : ∀ s t : F.State m q, dist (lift s) (lift t) ≤ dist s t) {δ η : ℝ} (s : F.State (m + 1) q)
    (hs : F.Ready N s) (hl : F.Ready N (lift s))
    (order : ∀ r, r = q ∨ r = p → ∀ k ≥ o r, ∀ t : F.State (m + 1) r, F.Ready N t →
      dist (S (o r) r t) (S k r t) ≤ δ)
    (copy : ∀ k, dist (lift (S k q s)) (cut (S k p (lift s))) ≤ η) :
    dist (lift (S (o q) q s)) (cut (S (o p) p (lift s))) ≤ η + 2 * δ := by
  have h1 := (lift_near _ _).trans (order q (.inl rfl) (max (o q) (o p)) (le_max_left _ _) s hs)
  have h2 := (cut_near _ _).trans (order p (.inr rfl) (max (o q) (o p)) (le_max_right _ _) (lift s) hl)
  have h3 := dist_triangle4_right (lift (S (o q) q s)) (cut (S (o p) p (lift s)))
    (lift (S (max (o q) (o p)) q s)) (cut (S (max (o q) (o p)) p (lift s)))
  linarith [copy (max (o q) (o p))]

/-! ## Trimmed states -/

/-- The recursion with a smaller set of live states: those with small tails at every length. -/
def trim (F : C.TorusFlow) (D : F.Pieces τ η ηc) : C.TorusFlow :=
  { F with Live := fun N {m q} s => F.Live N s ∧ ∀ r ≤ q, dist s (D.cut r s) ≤ τ r m }

variable (D : F.Pieces τ η ηc)

theorem trim_run (N q : ℕ) (β : ℝ) (k m : ℕ) : (F.trim D).run N q β k m = F.run N q β k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    change F.step N m q ((F.trim D).run N q β k (m + 1)) = F.step N m q (F.run N q β k (m + 1))
    rw [ih]

theorem trim_traj (N q : ℕ) (β : ℝ) (m : ℕ) : (F.trim D).traj N q β m = F.traj N q β m :=
  trim_run D N q β _ m

theorem trim_offset (N q : ℕ) (β : ℝ) : (F.trim D).offset N q β = F.offset N q β := by
  change F.coupling ((F.trim D).traj N q β 0) - F.bar = F.coupling (F.traj N q β 0) - F.bar
  rw [trim_traj]

theorem ready_of_trim {N m q : ℕ} {s : F.State m q} (h : (F.trim D).Ready N s) : F.Ready N s :=
  ⟨h.1.1, h.2⟩

/-- The runs that survive are the same. -/
theorem trim_survives (N q : ℕ) (β : ℝ) (H : F.OneTorus ρ a) :
    (F.trim D).Survives N q β ↔ F.Survives N q β := by
  constructor
  · intro h m hm
    have := h m hm
    rw [trim_traj] at this
    exact ready_of_trim D this
  · intro h m hm
    rw [trim_traj]
    refine ⟨⟨(h m hm).1, fun r hr => ?_⟩, (h m hm).2⟩
    rcases hm.eq_or_lt with rfl | hm'
    · have hb := (h m le_rfl).2
      rw [F.traj_top, H.start_coupling] at hb
      rw [F.traj_top]
      exact D.start_tail β hr hb
    · rw [F.traj_step hm']
      exact D.step_tail _ hr hm' (h _ hm')

theorem trim_oneTorus (H : F.OneTorus ρ a) : (F.trim D).OneTorus ρ a where
  margin := H.margin
  unit := H.unit
  block := H.block
  start_live N q β hβ := ⟨H.start_live N q β hβ, fun _ hr => D.start_tail β hr hβ⟩
  start_coupling := H.start_coupling
  step_live s hm hs :=
    ⟨H.step_live s hm (ready_of_trim D hs), fun _ hr => D.step_tail s hr hm (ready_of_trim D hs)⟩
  coupling_near := H.coupling_near
  own_band N p m hm := by rw [trim_traj]; exact H.own_band N p m hm
  reaches N p := by rw [trim_traj]; exact H.reaches N p
  step_near s t hm hs ht := H.step_near s t hm (ready_of_trim D hs) (ready_of_trim D ht)
  cost_near s t hm hs ht := H.cost_near s t hm (ready_of_trim D hs) (ready_of_trim D ht)

theorem trim_limits (H : F.OneTorus ρ a) (Z : F.Limits r₀ Tr) : (F.trim D).Limits r₀ Tr where
  pos := Z.pos
  track_nonneg := Z.track_nonneg
  track {N q n β β'} hn hs hs' hb hb' := by
    rw [trim_offset] at hb hb'
    rw [trim_traj, trim_traj, trim_offset, trim_offset]
    exact Z.track hn ((trim_survives D _ _ _ H).1 hs) ((trim_survives D _ _ _ H).1 hs') hb hb'
  covers N q b hb := by
    obtain ⟨β, h1, h2⟩ := Z.covers N q b hb
    exact ⟨β, (trim_survives D _ _ _ H).2 h1, by rw [trim_offset]; exact h2⟩
  cauchy q n ε hε := by
    obtain ⟨M₀, h⟩ := Z.cauchy q n ε hε
    refine ⟨M₀, fun N M hN hM β β' hs hs' hb he => ?_⟩
    rw [trim_offset] at hb he
    rw [trim_offset] at he
    rw [trim_traj, trim_traj]
    exact h N M hN hM β β' ((trim_survives D _ _ _ H).1 hs) ((trim_survives D _ _ _ H).1 hs') hb he
  cost_cauchy q n ε hε := by
    obtain ⟨M₀, h⟩ := Z.cost_cauchy q n ε hε
    refine ⟨M₀, fun N M hN hM β β' hs hs' hb he => ?_⟩
    rw [trim_offset] at hb he
    rw [trim_offset] at he
    rw [trim_traj, trim_traj]
    exact h N M hN hM β β' ((trim_survives D _ _ _ H).1 hs) ((trim_survives D _ _ _ H).1 hs') hb he

theorem trim_vacRun (N q : ℕ) (β : ℝ) (k m : ℕ) : (F.trim D).vacRun N q β k m = F.vacRun N q β k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    change _ * (F.trim D).vacRun N q β k (m + 1) + F.cost N m q ((F.trim D).run N q β k (m + 1)) =
      _ * F.vacRun N q β k (m + 1) + F.cost N m q (F.run N q β k (m + 1))
    rw [ih, trim_run]

theorem trim_readsLimits {L : C.TorusLimits} {r : ℝ} (H : F.OneTorus ρ a) (R : F.ReadsLimits L r) :
    (F.trim D).ReadsLimits L r where
  radius := R.radius
  bare_eq N q β hs hb := by
    rw [trim_offset] at hb ⊢
    exact R.bare_eq N q β ((trim_survives D _ _ _ H).1 hs) hb
  vac_eq b N q hb := by
    rw [R.vac_eq b N q hb]
    exact (trim_vacRun D N q _ _ _).symm

/-- **The lemmas on one step give `Winding`**, with `step_local`, for the trimmed recursion. The error is the
tail of the input, amplified as in `step_near`, the error of the copy, and the tail of the output. -/
def Pieces.winding (H : F.OneTorus ρ a)
    (he : ∀ q m, (C.den (m + 1) / C.den m) ^ a * τ q (m + 1) + max (η q m) (ηc q m) + 2 * τ q m ≤ err q m) :
    (F.trim D).Winding err :=
  have amp (m : ℕ) : 0 ≤ (C.den (m + 1) / C.den m) ^ a :=
    pow_nonneg (div_nonneg (C.den_pos _).le (C.den_pos _).le) a
  have e1 (q m : ℕ) : 2 * τ q m ≤ err q m - max (η q m) (ηc q m) := by
    linarith [he q m, mul_nonneg (amp m) (D.tail_nonneg q (m + 1))]
  have cutReady {N m q : ℕ} (s : F.State m q) (h : F.Ready N s) : F.Ready N (D.cut q s) :=
    ⟨D.cut_live s h.1, by rw [D.cut_coupling]; exact h.2⟩
  have liftReady {N m q p : ℕ} (hqp : q ≤ p) (s : F.State m q) (h : F.Ready N s) :
      F.Ready N (D.lift q p s) := ⟨D.lift_live s hqp h.1, by rw [D.lift_coupling s hqp]; exact h.2⟩
  have same {m q p : ℕ} (hqp : q ≤ p) (s : F.State m q) :
      dist (D.lift q p s) (D.lift q p (D.cut q s)) = 0 := by
    rw [D.lift_iso _ _ hqp]; exact D.cut_cut s le_rfl
  have near {m q p : ℕ} (hqp : q ≤ p) (s t : F.State m q) :
      dist (D.lift q p s) (D.lift q p t) ≤ dist s t := by
    rw [D.lift_iso _ _ hqp]; exact D.cut_near s t
  have far {m q p : ℕ} (hqp : q ≤ p) (s t : F.State m q) (h2 : dist s (D.cut q s) ≤ τ q m)
      (h3 : dist t (D.cut q t) ≤ τ q m) : dist s t ≤ dist (D.lift q p s) (D.lift q p t) + err q m := by
    rw [D.lift_iso _ _ hqp]
    have h1 := dist_triangle4_right s t (D.cut q s) (D.cut q t)
    linarith [e1 q m, le_max_left (η q m) (ηc q m), D.copy_nonneg q m]
  { lift := D.lift
    lift_live := fun {N m q p} s hqp hs => ⟨D.lift_live s hqp hs.1, fun r hr => by
      rcases le_total q r with h | h
      · exact (D.lift_small s h hr).trans_le (D.tail_nonneg r m)
      · have h1 := dist_triangle_right (D.lift q p s) (D.cut r (D.lift q p s)) (D.lift q p (D.cut r s))
        rw [D.lift_cut s h hqp, add_zero] at h1
        exact h1.trans ((near hqp _ _).trans (hs.2 r h))⟩
    lift_coupling := D.lift_coupling
    lift_start := fun {N q p} β hqp hβ => by
      have h1 := dist_triangle_right (D.lift q p (F.start N q β)) (F.start N p β)
        (D.cut q (F.start N p β))
      have h2 := D.start_copy β hqp hβ
      have h3 := D.start_tail (q := p) β hqp hβ
      change dist (D.lift q p (F.start N q β)) (F.start N p β) ≤ _
      linarith [e1 q N, le_max_left (η q N) (ηc q N), D.tail_nonneg q N]
    lift_dist := fun {N M m q p} s t hqp hs ht => far hqp s t (hs.2 q le_rfl) (ht.2 q le_rfl)
    step_local := fun {N m q p} s hm hqp hs => by
      have hs' := ready_of_trim D hs
      change dist (D.lift q p (F.step N m q s)) (F.step N m p (D.lift q p s)) ≤ _
      have hc := cutReady s hs'
      have h1 := (near hqp _ _).trans (H.step_near s (D.cut q s) hm hs' hc)
      have h2 := mul_le_mul_of_nonneg_left (hs.1.2 q le_rfl) (amp m)
      have h3 := D.step_copy s hm hqp hs'
      have h4 := D.step_tail _ hqp hm (liftReady hqp _ hc)
      have h5 := H.step_near _ _ hm (liftReady hqp _ hc) (liftReady hqp _ hs')
      rw [dist_comm (D.lift q p (D.cut q s)), same hqp, mul_zero] at h5
      have h6 := dist_triangle4 (D.lift q p (F.step N m q s)) (D.lift q p (F.step N m q (D.cut q s)))
        (D.cut q (F.step N m p (D.lift q p (D.cut q s)))) (F.step N m p (D.lift q p (D.cut q s)))
      have h7 := dist_triangle (D.lift q p (F.step N m q s)) (F.step N m p (D.lift q p (D.cut q s)))
        (F.step N m p (D.lift q p s))
      rw [dist_comm] at h4
      linarith [he q m, le_max_left (η q m) (ηc q m), D.tail_nonneg q m]
    cost_local := fun {N m q p} s hm hqp hs => by
      have hs' := ready_of_trim D hs
      change |F.cost N m q s - F.cost N m p (D.lift q p s)| ≤ _
      have hc := cutReady s hs'
      have h1 := H.cost_near s (D.cut q s) hm hs' hc
      have h2 := mul_le_mul_of_nonneg_left (hs.1.2 q le_rfl) (amp m)
      have h3 := D.cost_copy s hm hqp hs'
      have h5 := H.cost_near _ _ hm (liftReady hqp _ hc) (liftReady hqp _ hs')
      rw [dist_comm (D.lift q p (D.cut q s)), same hqp, mul_zero] at h5
      have h6 := abs_sub_le (F.cost N m q s) (F.cost N m q (D.cut q s)) (F.cost N m p (D.lift q p s))
      have h7 := abs_sub_le (F.cost N m q (D.cut q s)) (F.cost N m p (D.lift q p (D.cut q s)))
        (F.cost N m p (D.lift q p s))
      linarith [he q m, le_max_right (η q m) (ηc q m), D.tail_nonneg q m] }

/-- **SU(2) from the lemmas on one step.** As `su2_massGap_of_winding_box`, with `Pieces` instead of `Winding`.
Not verified by us: `published`, `L`, `H`, `Z`, `R`. Open: `D` and `box`. -/
theorem su2_massGap_of_pieces_box {C : WilsonFamily Sanity.SU2} (published : Upstream.Realizes C)
    {L : C.TorusLimits} {F : C.TorusFlow} {ρ r : ℝ} {a P : ℕ} {e Tr : ℕ → ℝ} {τ η ηc : ℕ → ℕ → ℝ}
    (H : F.OneTorus ρ a) (D : F.Pieces τ η ηc)
    (small : ∀ q m, (C.den (m + 1) / C.den m) ^ a * τ q (m + 1) + max (η q m) (ηc q m) + 2 * τ q m ≤
      powerErr C P e q m)
    (he : ∀ q, 0 ≤ e q) (hP : a + 1 ≤ P) (hP5 : 5 ≤ P) (lim : Tendsto e atTop (𝓝 0)) (Z : F.Limits r Tr)
    (R : F.ReadsLimits L r)
    (box : ∀ q₀ : ℕ, ∃ q q', q₀ ≤ q ∧ q₀ ≤ q' ∧ 2 * (C.period q : ℕ) ≤ C.period q' ∧
      ∃ᶠ M : ℕ in atTop, ∀ᶠ p : ℕ in atTop, C.pairValue q q' M p ≤ 0.057) :
    YangMillsMassGapFor Sanity.SU2 :=
  su2_massGap_of_winding_box published (trim_oneTorus D H) (D.winding H small) he hP hP5 lim
    (trim_limits D H Z) (trim_readsLimits D H R) box

end YangMills.WilsonFamily.TorusFlow

#print axioms YangMills.WilsonFamily.TorusFlow.Pieces.winding
#print axioms YangMills.WilsonFamily.TorusFlow.copy_of_orders
#print axioms YangMills.WilsonFamily.TorusFlow.trim_limits
#print axioms YangMills.WilsonFamily.TorusFlow.trim_readsLimits
#print axioms YangMills.WilsonFamily.TorusFlow.su2_massGap_of_pieces_box
