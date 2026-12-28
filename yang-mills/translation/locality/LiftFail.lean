import StepCover
import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Song.Score

/-! # No pairing of labels fits the averaged outputs of a step

A published step averages its regular labels over all `Seat c = Signed × Site c` and keeps every summand as a label of its
own, with the weight `Rim c = 1 / |Seat c|` (`Song.choir`, `YM/PhysicalNext/RG_NEXT.../Song/Score.lean`). So the value at one
address is split into pieces whose size goes to zero with the period (`choir_small`, `rim_small`), while a transplant along a
pairing keeps the size of each label. `copy_far`: if all labels of a state on the cover are small enough, its distance to
the transplant is at least the *sum* of the two norms at a site, up to `ε`, for every pairing with `Covering`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Step
open YM YM.Lattice YM.RG YM.Wilson YM.FullVolume.Urns YM.AnalyticBridge.VerifiedReset
open YM.AnalyticBridge.VerifiedReset.Collection YM.AnalyticBridge
open YM.PhysicalNext.Repeat
open scoped Classical

/-! ## Sums -/

/-- A summable family and a family of small terms are far apart for every pairing. -/
theorem split_far {a : ℕ → ℝ} (h0 : ∀ j, 0 ≤ a j) (ha : Summable a) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ ∀ (b d : ℕ → ℝ) (φ : ℕ → Option ℕ), (∀ i, 0 ≤ b i) → Summable b → (∀ i, b i ≤ β) → Summable d →
      (∀ {i i' j}, φ i = some j → φ i' = some j → i = i') → (∀ {i j}, φ i = some j → |a j - b i| ≤ d i) →
      (∀ {i}, φ i = none → b i ≤ d i) → ∀ J : Finset ℕ, (∀ j ∈ J, ∃ i, φ i = some j) →
        ∑ j ∈ J, a j + ∑' i, b i - ε ≤ ∑' i, d i := by
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, ∑' j, a j - ε / 4 < ∑ j ∈ T, a j := by
    by_contra h
    push Not at h
    linarith [ha.tsum_le_of_sum_le h]
  refine ⟨ε / (4 * (T.card + 1)), by positivity, fun b d φ b0 hb hβ hd inj h1 h2 J hJ => ?_⟩
  set β := ε / (4 * (T.card + 1)) with hβd
  have hβ0 : 0 ≤ β := by positivity
  have hTβ : T.card * β ≤ ε / 4 := by
    rw [hβd, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hε, (Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)]
  -- the pieces paired with one label are few and small
  let f : ℕ → ℝ := fun j => if j ∈ T then β else a j
  have hf : SumBudget f (ε / 2) := by
    have s1 : HasSum (fun j => if j ∈ T then β else 0) (T.card * β) := by
      have : HasSum (fun j => if j ∈ T then β else 0) (∑ j ∈ T, if j ∈ T then β else 0) :=
        hasSum_sum_of_ne_finset_zero fun j hj => if_neg hj
      rwa [Finset.sum_congr rfl fun j hj => if_pos hj, Finset.sum_const, nsmul_eq_mul] at this
    have s2 : HasSum (fun j => a j - if j ∈ T then a j else 0) (∑' j, a j - ∑ j ∈ T, a j) := by
      refine ha.hasSum.sub ?_
      have : HasSum (fun j => if j ∈ T then a j else 0) (∑ j ∈ T, if j ∈ T then a j else 0) :=
        hasSum_sum_of_ne_finset_zero fun j hj => if_neg hj
      rwa [Finset.sum_congr rfl fun j hj => if_pos hj] at this
    have s3 : HasSum f (T.card * β + (∑' j, a j - ∑ j ∈ T, a j)) := by
      convert s1.add s2 using 2 with j
      dsimp only [f]; split <;> ring
    exact ⟨fun j => by dsimp only [f]; split <;> [exact hβ0; exact h0 j], s3.summable, by rw [s3.tsum_eq]; linarith⟩
  let g : ℕ → ℝ := fun i => (φ i).elim 0 a
  have g1 {i j} (h : φ i = some j) : g i = a j := by simp only [g, h, Option.elim]
  have g2 {i} (h : φ i = none) : g i = 0 := by simp only [g, h, Option.elim]
  have g0 (i) : 0 ≤ g i := by
    cases h : φ i with
    | none => rw [g2 h]
    | some j => rw [g1 h]; exact h0 j
  have hinj : ∀ i, (∃ j, φ i = some j) → ∀ i', (∃ j, φ i' = some j) → (φ i).getD 0 = (φ i').getD 0 → i = i' := by
    rintro i ⟨j, hj⟩ i' ⟨j', hj'⟩ e
    simp only [hj, hj', Option.getD_some] at e
    exact inj hj (e ▸ hj')
  have hn {i} (h : ¬ ∃ j, φ i = some j) : φ i = none := Option.eq_none_iff_forall_ne_some.2 fun j hj => h ⟨j, hj⟩
  have hg : Summable g := (budget_inj (f := a) ⟨h0, ha, le_rfl⟩ (fun i => ∃ j, φ i = some j) (fun i => (φ i).getD 0) hinj g0
    (fun i ⟨j, hj⟩ => by rw [g1 hj, hj]; rfl) fun i hi => g2 (hn hi)).2.1
  have hm := budget_inj (g := fun i => min (g i) (b i)) hf (fun i => ∃ j, φ i = some j) (fun i => (φ i).getD 0) hinj
    (fun i => le_min (g0 i) (b0 i)) (fun i ⟨j, hj⟩ => by
      rw [hj, Option.getD_some]
      change _ ≤ if j ∈ T then β else a j
      split
      · exact (min_le_right _ _).trans (hβ i)
      · exact (min_le_left _ _).trans (g1 hj).le) fun i hi => by rw [g2 (hn hi)]; exact min_eq_left (b0 i)
  have key (i) : g i + b i ≤ d i + 2 * min (g i) (b i) := by
    cases h : φ i with
    | none => rw [g2 h, min_eq_left (b0 i)]; linarith [h2 h]
    | some j =>
      rw [g1 h]
      have := h1 h
      rcases le_total (a j) (b i) with h3 | h3
      · rw [min_eq_left h3]; rw [abs_of_nonpos (by linarith)] at this; linarith
      · rw [min_eq_right h3]; rw [abs_of_nonneg (by linarith)] at this; linarith
  have e1 := (hg.add hb).tsum_le_tsum key (hd.add (hm.2.1.mul_left 2))
  rw [hg.tsum_add hb, hd.tsum_add (hm.2.1.mul_left 2), tsum_mul_left] at e1
  have e2 : ∑ j ∈ J, a j ≤ ∑' i, g i := by
    choose ψ hψ using hJ
    calc ∑ j ∈ J, a j = ∑ j ∈ J.attach, g (ψ j.1 j.2) := by
          rw [← Finset.sum_attach]; exact Finset.sum_congr rfl fun j _ => (g1 (hψ j.1 j.2)).symm
      _ = ∑ i ∈ J.attach.image fun j => ψ j.1 j.2, g i := (Finset.sum_image fun j _ j' _ e => by
          have h3 := hψ j.1 j.2
          rw [e, hψ j'.1 j'.2] at h3
          exact Subtype.ext (Option.some_injective _ h3).symm).symm
      _ ≤ _ := hg.sum_le_tsum _ fun i _ => g0 i
  linarith [hm.2.2]

/-! ## States -/

section States
variable {n : Side} {G : Gauge} {p : BudgetPoint} {b k : ℝ} {b0 : 0 < b} {k0 : 0 < k}

/-- The part of the norm that belongs to the regular label `i`. -/
def sizeE (f : Show (priceAt G n p b0 k0)) (i : ℕ) : ℝ :=
  p.mass ((layout G n p).reg i).support (leastE p ((layout G n p).reg i).site ((layout G n p).reg i).support ((val f).1 i))

/-- The labels at one site. -/
def sizeAt (f : Show (priceAt G n p b0 k0)) (y : Site n) (i : ℕ) : ℝ :=
  if ((layout G n p).reg i).site = y then sizeE f i else 0

theorem least_ok (f : Show (priceAt G n p b0 k0)) (i : ℕ) : p.Regular ((layout G n p).reg i).support ((val f).1 i) ∧
    p.supBounds ((layout G n p).reg i).site ((layout G n p).reg i).support ((val f).1 i)
      (leastE p ((layout G n p).reg i).site ((layout G n p).reg i).support ((val f).1 i)) := by
  have H := (Show.budget f ‖f‖).1 le_rfl
  obtain ⟨u, hu, -⟩ := H.2.2.1
  exact ⟨H.1.smooth i, leastE_spec (hu i)⟩

theorem sizeAt_budget (f : Show (priceAt G n p b0 k0)) (y : Site n) : SumBudget (sizeAt f y) (‖f‖ * b) := by
  obtain ⟨u, hu, hs⟩ := ((Show.budget f ‖f‖).1 le_rfl).2.2.1
  have nn (i) : 0 ≤ sizeAt f y i := by
    unfold sizeAt; split
    · exact mul_nonneg (Real.exp_pos _).le (least_ok f i).2.1
    · exact le_rfl
  have le (i) : sizeAt f y i ≤ if ((layout G n p).reg i).site = y then p.mass ((layout G n p).reg i).support (u i) else 0 := by
    unfold sizeAt; split
    · exact mul_le_mul_of_nonneg_left (leastE_le (hu i)) (Real.exp_pos _).le
    · exact le_rfl
  have s := (hs y).2.1.of_nonneg_of_le nn le
  exact ⟨nn, s, (s.tsum_le_tsum le (hs y).2.1).trans (hs y).2.2⟩

/-- **A transplant is far from every state with small labels**: the distance is at least the sum of the two norms at a
site, up to `ε`. The bound `β` does not depend on the cover, the pairing or the second state. -/
theorem copy_far (f : Show (priceAt G n p b0 k0)) (y : Site n) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ ∀ {N : Side} (hd : n.val ∣ N.val) (h : n.val ≤ N.val) {s : ℕ} (hr : Room p s n)
      (M : Match p s (layout G n p) (layout G N p)) (K : Covering hd M) (u : Show (priceAt G N p b0 k0)) (x : Site N),
      Further.PhysicalPeriodLimitF933.Macrame.splitter hd x = y → (∀ i, sizeAt u x i ≤ β) →
      ∀ J : Finset ℕ, (∀ j ∈ J, coverNumber p.B ((layout G n p).reg j).support < s ∧ ((layout G n p).reg j).site = y) →
        ∑ j ∈ J, sizeAt f y j + ∑' i, sizeAt u x i - ε ≤ ‖liftS M hr h f (K.counts _) - u‖ * b := by
  obtain ⟨β, hβ, far⟩ := split_far (sizeAt_budget f y).1 (sizeAt_budget f y).2.1 hε
  refine ⟨β, hβ, fun {N} hd h {s} hr M K u x hx small J hJ => ?_⟩
  let F := liftS M hr h f (K.counts _)
  have hD := sizeAt_budget (F - u) x
  refine (far (sizeAt u x) (sizeAt (F - u) x) (fun i => if ((layout G N p).reg i).site = x then M.e i else none)
    (sizeAt_budget u x).1 (sizeAt_budget u x).2.1 small hD.2.1 ?_ ?_ ?_ J ?_).trans hD.2.2
  · intro i i' j h1 h2
    split at h1 <;> split at h2 <;> try cases h1
    · rename_i a b; exact K.e_inj h1 h2 (a.trans b.symm)
    · cases h2
  · intro i j h1
    split at h1
    next hi =>
      have hj : ((layout G n p).reg j).site = y := by rw [K.e_site h1, hi, hx]
      unfold sizeAt sizeE
      rw [if_pos hj, if_pos hi, if_pos hi]
      have e1 : p.mass ((layout G N p).reg i).support 1 = p.mass ((layout G n p).reg j).support 1 := by
        unfold BudgetPoint.mass; rw [M.cover_e hr h h1]
      obtain ⟨r1, s1⟩ := least_ok F i
      obtain ⟨r2, s2⟩ := least_ok u i
      obtain ⟨r3, s3⟩ := least_ok (F - u) i
      obtain ⟨-, s4⟩ := least_ok f j
      have e2 : leastE p ((layout G N p).reg i).site ((layout G N p).reg i).support ((val F).1 i) =
          leastE p ((layout G n p).reg j).site ((layout G n p).reg j).support ((val f).1 j) :=
        congrArg sInf (Set.ext fun c => M.sup_e hr h h1 c)
      have hs : (val (F - u)).1 i = (val F).1 i - (val u).1 i := rfl
      have b1 := leastE_le (CouplingShape.sup_sub r2 r1 s2 s1)
      have b2 : leastE p ((layout G N p).reg i).site ((layout G N p).reg i).support ((val F).1 i) ≤ _ + _ :=
        leastE_le (by
          have := CouplingShape.sup_sub r3 (CouplingShape.reg_scale (-1) r2) s3 (CouplingShape.sup_scale (-1) s2)
          rw [abs_neg, abs_one, one_mul] at this
          convert this using 1
          rw [hs]; funext U; simp)
      have b3 : leastE p ((layout G N p).reg i).site ((layout G N p).reg i).support ((val u).1 i) ≤ _ + _ :=
        leastE_le (by
          have := CouplingShape.sup_sub r1 r3 s1 s3
          convert this using 1
          rw [hs]; funext U; simp)
      rw [← e2]
      have m1 (S : Support N) (c : ℝ) : p.mass S c = p.mass S 1 * c := by unfold BudgetPoint.mass; ring
      have m2 (S : Support n) (c : ℝ) : p.mass S c = p.mass S 1 * c := by unfold BudgetPoint.mass; ring
      have m0 : 0 ≤ p.mass ((layout G N p).reg i).support 1 := mul_nonneg (Real.exp_pos _).le zero_le_one
      rw [m2, ← e1, m1 _ (leastE _ _ _ ((val u).1 i)), m1 _ (leastE _ _ _ ((val (F - u)).1 i)), ← mul_sub, abs_mul,
        abs_of_nonneg m0]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) m0
    next => cases h1
  · intro i h1
    unfold sizeAt
    split at h1
    next hi =>
      rw [if_pos hi, if_pos hi]
      unfold sizeE
      refine mul_le_mul_of_nonneg_left (leastE_le ?_) (Real.exp_pos _).le
      obtain ⟨r3, s3⟩ := least_ok (F - u) i
      have := CouplingShape.sup_scale (-1) s3
      rw [abs_neg, abs_one, one_mul] at this
      convert this using 1
      have hs : (val (F - u)).1 i = (val F).1 i - (val u).1 i := rfl
      have h0 : (val F).1 i = fun _ => 0 := M.values_e0 h1
      rw [hs, h0]; funext U; simp
    next hi => rw [if_neg hi, if_neg hi]
  · intro j hj
    obtain ⟨i, hi, hs⟩ := K.e_all j (hJ j hj).1 x (hx.trans (hJ j hj).2.symm)
    exact ⟨i, by rw [if_pos hs]; exact hi⟩

end States

/-! ## The averaged labels -/

section Rim
variable {N : Side} {G : Gauge} {p : BudgetPoint}

/-- The weight of one averaged label goes to zero with the period. -/
theorem rim_small (N : Side) : Song.Rim N ≤ ((N.val : ℝ))⁻¹ := by
  have : NeZero N.val := ⟨N.pos.ne'⟩
  have h : N.val ≤ Fintype.card (Seat N) := by
    refine (ZMod.card N.val).symm.le.trans ?_
    exact Fintype.card_le_of_injective (fun z : ZMod N.val => ((1 : Signed), (fun _ => z : Site N))) fun z z' e =>
      congrFun (congrArg Prod.snd e) 0
  exact inv_anti₀ (by exact_mod_cast N.pos) (by exact_mod_cast h)

/-- **An averaged label has at most the size of its source times `Rim N`.** -/
theorem choir_small {ι : Type} (A : ι → RegularAddress N) (f : ι → Config G N → ℝ) (j : Seat N × ι) {c : ℝ}
    (hr : p.Regular (A j.2).support (f j.2)) (hc : p.supBounds (A j.2).site (A j.2).support (f j.2) c) :
    p.mass (Song.revolve A j).support
        (leastE p (Song.revolve A j).site (Song.revolve A j).support (Song.choir f j)) ≤
      Song.Rim N * (turnFee p * p.mass (A j.2).support c) := by
  have h1 := CouplingShape.sup_scale (Song.Rim N) (Song.transSup j.1 hr hc)
  rw [abs_of_nonneg (Song.rim_nn N)] at h1
  have h2 : coverNumber p.B (Song.revolve A j).support = coverNumber p.B (A j.2).support := Seat.visit_count j.1 _
  unfold BudgetPoint.mass
  rw [h2]
  calc _ ≤ Real.exp (p.supportExponent * coverNumber p.B (A j.2).support) * (Song.Rim N * (turnFee p * c)) :=
        mul_le_mul_of_nonneg_left (leastE_le h1) (Real.exp_pos _).le
    _ = _ := by ring

end Rim
end YangMills.Locality.Step

#print axioms YangMills.Locality.Step.copy_far
#print axioms YangMills.Locality.Step.choir_small
#print axioms YangMills.Locality.Step.rim_small
