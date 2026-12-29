import YM.FullVolume.Gain.Rate

/-! # A distance between states of different symmetry

The published step is Lipschitz (`ticket`) for two states that are symmetric under the **same** permutations of the labels
(`Home T`). Different runs may belong to different `T`. `Level S` is the set of all symmetric states of norm at most `1/8`, with the largest
distance that is at most the norm of the difference inside each `Home T`. Zero lies in every `Home T`, so it is finite.

* `norm_le_dist`: it is at least the norm of the difference. `dist_le_norm`: inside one `Home T` they agree.
* `out_lip`, `drum_lip`: the published step is Lipschitz for it, for any two states.

Renumbering of labels does not enter. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Step
open scoped NNReal

/-! ## The largest distance below a given function -/

section Chain
variable {α : Type*} (d : α → α → ℝ≥0) (h0 : ∀ x, d x x = 0) (hc : ∀ x y, d x y = d y x)

/-- Every pseudometric below `d` is below the chain distance of `d`. -/
theorem le_chain {ρ : α → α → ℝ} (tri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (h : ∀ x y, ρ x y ≤ d x y) (x y : α) :
    ρ x y ≤ @dist α (PseudoMetricSpace.ofPreNNDist d h0 hc).toDist x y := by
  rw [PseudoMetricSpace.dist_ofPreNNDist, NNReal.coe_iInf]
  refine le_ciInf fun l => ?_
  induction l generalizing x with
  | nil => simpa using h x y
  | cons z l ih =>
    have := ih z
    simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons, NNReal.coe_add] at this ⊢
    exact (tri x z y).trans (add_le_add (h x z) this)

end Chain

open YM YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Muse
open Function Filter Lattice RG Pressure Tree Wilson
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Animals
open MeasureTheory ProbabilityTheory Gas Ursell Trees Blaze March
open AnalyticBridge VerifiedReset Collection Quotes Next.Scheduling Extra.Iteration Song Geo RG.Shoot
open Height Input Org Supply Pane Slide
open Push.PriceCompiler Progress.DirectedRecipe Jams Apse Empire Time Roof Chord Ovens
open FullVolume.Ray FullVolume.Urns FullVolume.Amp Pass Tent
open scoped Topology BigOperators Classical Matrix.Norms.Frobenius ContDiff Interval InnerProductSpace
open UniformSpace
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

/-! ## Symmetric states -/

section Level
variable {G : Gauge} {c : Side} (S : Price G c)

/-- The states of norm at most `1/8` that are symmetric for some choice of permutations. -/
def Level : Type := {a : Show S // ‖a‖ ≤ 1 / 8 ∧ ∃ T : Team S, a ∈ Home T}

variable {S}

/-- The norm of the difference if the symmetries agree; else the sum of the norms. -/
def gap (a b : Level S) : ℝ≥0 :=
  if ∃ T : Team S, a.1 ∈ Home T ∧ b.1 ∈ Home T then ‖a.1 - b.1‖₊ else ‖a.1‖₊ + ‖b.1‖₊

theorem gap_self (a : Level S) : gap a a = 0 := by
  obtain ⟨T, h⟩ := a.2.2
  unfold gap; rw [if_pos ⟨T, h, h⟩, sub_self, nnnorm_zero]

theorem gap_comm (a b : Level S) : gap a b = gap b a := by
  unfold gap
  have e : ‖a.1 - b.1‖₊ = ‖b.1 - a.1‖₊ := NNReal.eq (norm_sub_rev _ _)
  rw [e, add_comm ‖a.1‖₊]
  simp only [and_comm]

theorem show_ext {a b : Show S} (h : a.proper = b.proper) : a = b := by
  apply Show.peek.injective; apply Subtype.ext
  exact Prod.ext (congrArg Activities.E h) (congrArg Activities.K h)

instance : PseudoMetricSpace (Level S) := .ofPreNNDist gap gap_self gap_comm

theorem norm_le_dist (a b : Level S) : ‖a.1 - b.1‖ ≤ dist a b := by
  refine le_chain gap gap_self gap_comm (ρ := fun a b => ‖a.1 - b.1‖)
    (fun x y z => norm_sub_le_norm_sub_add_norm_sub ..) (fun x y => ?_) a b
  unfold gap; split
  · exact le_rfl
  · exact norm_sub_le _ _

theorem dist_le_gap (a b : Level S) : dist a b ≤ gap a b :=
  PseudoMetricSpace.dist_ofPreNNDist_le gap gap_self gap_comm a b

theorem dist_le_norm {T : Team S} {a b : Level S} (ha : a.1 ∈ Home T) (hb : b.1 ∈ Home T) :
    dist a b ≤ ‖a.1 - b.1‖ := by
  refine (dist_le_gap a b).trans (le_of_eq ?_)
  unfold gap; rw [if_pos ⟨T, ha, hb⟩, coe_nnnorm]

/-- The empty state, for one choice of permutations; every other choice serves too. -/
def Level.zero (T : Team S) : Level S := ⟨0, by rw [norm_zero]; norm_num, T, (Home T).zero_mem⟩

end Level

/-! ## The step -/

section Out
variable {G : Gauge} {X : Metals G} {D : Rolls X.p} {A : Alloy X D} {R : Roost.Factor A}
variable (g : G.Simple) {v q d t t' : ℝ} {N n m : ℕ} (H : Chord R N m n t t)

/-- The input of the step depends on the state, not on the chosen permutations. -/
theorem invitation_eq {T T' : Team (stageP A.B.a (m + 1) n)} (x : ℝ) {a : Show (stageP A.B.a (m + 1) n)}
    (h : a ∈ Home T) (h' : a ∈ Home T') :
    (invitation H (x, (⟨a, h⟩ : Home T))).val = (invitation H (x, (⟨a, h'⟩ : Home T'))).val := by
  unfold Pass.invitation
  by_cases hx : fromLambda (A.B.a.clock.hatBeta (m + 1)) x ∈ band A.B.a (m + 1) ∧ ‖a‖ ≤ 1
  · exact (congrArg Subtype.val (dif_pos hx)).trans (Eq.trans (by rfl) (congrArg Subtype.val (dif_pos hx)).symm)
  · exact (congrArg Subtype.val (dif_neg hx)).trans (Eq.trans (by rfl) (congrArg Subtype.val (dif_neg hx)).symm)

include g in
/-- The activities made by a step, as a state. -/
theorem out_exists (x : ℝ) (a : Level (stageP A.B.a (m + 1) n)) :
    ∃ b : Show (stageP A.B.a m n), ∀ (T : Team (stageP A.B.a (m + 1) n)) (U : Team (stageP A.B.a m n))
      (hp : Passage H (T := T) (U := U)) (h : a.1 ∈ Home T),
      ((chooseR H hp (invitation H (x, (⟨a.1, h⟩ : Home T)))).val : Show (stageP A.B.a m n)) = b := by
  obtain ⟨T, h⟩ := a.2.2
  obtain ⟨U, hp⟩ := passage g H T
  refine ⟨((chooseR H hp (invitation H (x, (⟨a.1, h⟩ : Home T)))).val : Show (stageP A.B.a m n)),
    fun T' U' hp' h' => ?_⟩
  exact show_ext ((chooseR H hp' (invitation H (x, (⟨a.1, h'⟩ : Home T')))).property.trans
    ((congrArg (fun z => (H.moment z).activities) (invitation_eq H x h' h)).trans
      (chooseR H hp (invitation H (x, (⟨a.1, h⟩ : Home T)))).property.symm))

/-- The activities made by a step. -/
def outShow (x : ℝ) (a : Level (stageP A.B.a (m + 1) n)) : Show (stageP A.B.a m n) := (out_exists g H x a).choose

theorem outShow_eq (x : ℝ) (a : Level (stageP A.B.a (m + 1) n)) {T : Team (stageP A.B.a (m + 1) n)}
    {U : Team (stageP A.B.a m n)} (hp : Passage H (T := T) (U := U)) (h : a.1 ∈ Home T) :
    outShow g H x a = ((chooseR H hp (invitation H (x, (⟨a.1, h⟩ : Home T)))).val : Show (stageP A.B.a m n)) :=
  ((out_exists g H x a).choose_spec T U hp h).symm

/-- The correction to the coupling made by a step. -/
def drumLevel (x : ℝ) (a : Level (stageP A.B.a (m + 1) n)) : ℝ :=
  Delta H (invitation H (x, (⟨a.1, a.2.2.choose_spec⟩ : Home a.2.2.choose))).val

theorem drumLevel_eq (x : ℝ) (a : Level (stageP A.B.a (m + 1) n)) {T : Team (stageP A.B.a (m + 1) n)}
    (h : a.1 ∈ Home T) : drumLevel H x a = drum H (x, (⟨a.1, h⟩ : Home T)) :=
  congrArg (Delta H) (invitation_eq H x _ h)

variable (h : Degree R.shape R.scout A.delay) (hq : Savvy R.scout R.target A.delay q v d t)
  (ht : Climate (A.B.a.clock.hatBeta (m + 1))) (hC : choir q) (hd : 2 * d ≤ FullVolume.Amp.glint)
include h hq ht hC hd

theorem outShow_norm {x : ℝ} (hx : mild (A.B.a.clock.hatBeta (m + 1)) x) (a : Level (stageP A.B.a (m + 1) n)) :
    ‖outShow g H x a‖ ≤ 1 / 8 := by
  obtain ⟨T, ha⟩ := a.2.2
  obtain ⟨U, hp⟩ := passage g H T
  have h1 := (termsN g H h hq hp ht hC (x := (x, (⟨a.1, ha⟩ : Home T))) hx (le_trans a.2.1 (by norm_num))).1
  rw [outShow_eq g H x a hp ha]
  refine (Completion.norm_coe (chooseR H hp (invitation H (x, (⟨a.1, ha⟩ : Home T)))).val).symm.trans_le (h1.trans ?_)
  have : (FullVolume.Amp.glint : ℝ) = 1 / 128 := rfl
  linarith

/-- **The step on all symmetric states.** -/
def out {x : ℝ} (hx : mild (A.B.a.clock.hatBeta (m + 1)) x) (a : Level (stageP A.B.a (m + 1) n)) :
    Level (stageP A.B.a m n) :=
  ⟨outShow g H x a, outShow_norm g H h hq ht hC hd hx a, by
    obtain ⟨T, ha⟩ := a.2.2
    obtain ⟨U, hp⟩ := passage g H T
    exact ⟨U, by rw [outShow_eq g H x a hp ha]; exact (chooseR H hp _).val.2⟩⟩

/-- The source's estimate, for two states with the same symmetry. -/
theorem out_same {x y : ℝ} (hx : mild (A.B.a.clock.hatBeta (m + 1)) x) (hy : mild (A.B.a.clock.hatBeta (m + 1)) y)
    {a b : Level (stageP A.B.a (m + 1) n)} {T : Team (stageP A.B.a (m + 1) n)} (ha : a.1 ∈ Home T) (hb : b.1 ∈ Home T) :
    dist (out g H h hq ht hC hd hx a) (out g H h hq ht hC hd hy b) ≤
        8 * FullVolume.Amp.glint * max |x - y| ‖a.1 - b.1‖ ∧
      |drumLevel H x a - drumLevel H y b| ≤ 8 * fn A.B.a m v * max |x - y| ‖a.1 - b.1‖ := by
  obtain ⟨U, hp⟩ := passage g H T
  obtain ⟨h1, h2⟩ := ticket g H h hq hp ht hC hd (x := (y, (⟨b.1, hb⟩ : Home T))) hy b.2.1 (x, (⟨a.1, ha⟩ : Home T)) hx a.2.1
  have e : ‖((x, (⟨a.1, ha⟩ : Home T)) : ℝ × Home T) - (y, (⟨b.1, hb⟩ : Home T))‖ = max |x - y| ‖a.1 - b.1‖ := rfl
  rw [e] at h1 h2
  constructor
  · refine (dist_le_norm (T := U) ?_ ?_).trans ?_
    · change outShow g H x a ∈ _; rw [outShow_eq g H x a hp ha]; exact (chooseR H hp _).val.2
    · change outShow g H y b ∈ _; rw [outShow_eq g H y b hp hb]; exact (chooseR H hp _).val.2
    · change ‖outShow g H x a - outShow g H y b‖ ≤ _
      rw [outShow_eq g H x a hp ha, outShow_eq g H y b hp hb]
      refine le_trans (le_of_eq ?_) h1
      let u : Home U := (chooseR H hp (invitation H (x, (⟨a.1, ha⟩ : Home T)))).val
      let w : Home U := (chooseR H hp (invitation H (y, (⟨b.1, hb⟩ : Home T)))).val
      exact (Completion.norm_coe (u - w)).symm.trans (congrArg (fun z : Completion (Home U) => ‖z‖) (Completion.coe_sub u w))
  · rw [drumLevel_eq H x a ha, drumLevel_eq H y b hb, ← Real.norm_eq_abs]; exact h2

/-- **The published step is Lipschitz on all symmetric states**, whatever their permutations. -/
theorem out_lip {x y : ℝ} (hx : mild (A.B.a.clock.hatBeta (m + 1)) x) (hy : mild (A.B.a.clock.hatBeta (m + 1)) y)
    (a b : Level (stageP A.B.a (m + 1) n)) :
    dist (out g H h hq ht hC hd hx a) (out g H h hq ht hC hd hy b) ≤ 8 * FullVolume.Amp.glint * (|x - y| + dist a b) := by
  have hg : (0 : ℝ) < 8 * FullVolume.Amp.glint := by
    rw [show (FullVolume.Amp.glint : ℝ) = 1 / 128 from rfl]; norm_num
  obtain ⟨T, ha⟩ := a.2.2
  have h1 := (out_same g H h hq ht hC hd hx hy ha ha).1
  rw [sub_self, norm_zero, max_eq_left (abs_nonneg _)] at h1
  have h2 : (8 * FullVolume.Amp.glint)⁻¹ * dist (out g H h hq ht hC hd hy a) (out g H h hq ht hC hd hy b) ≤ dist a b := by
    refine le_chain gap gap_self gap_comm
      (ρ := fun a b => (8 * FullVolume.Amp.glint)⁻¹ * dist (out g H h hq ht hC hd hy a) (out g H h hq ht hC hd hy b))
      (fun a b c => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (inv_nonneg.2 hg.le))
      (fun a b => ?_) a b
    rw [inv_mul_le_iff₀ hg]
    have same {a b : Level (stageP A.B.a (m + 1) n)} {T} (ha : a.1 ∈ Home T) (hb : b.1 ∈ Home T) :
        dist (out g H h hq ht hC hd hy a) (out g H h hq ht hC hd hy b) ≤ 8 * FullVolume.Amp.glint * ‖a.1 - b.1‖ := by
      have := (out_same g H h hq ht hC hd hy hy ha hb).1
      rwa [sub_self, abs_zero, max_eq_right (norm_nonneg _)] at this
    unfold gap; split
    · next hT => obtain ⟨T, ha, hb⟩ := hT; exact same ha hb
    · obtain ⟨T, ha⟩ := a.2.2
      obtain ⟨T', hb⟩ := b.2.2
      have k1 := same (b := Level.zero T) ha (Home T).zero_mem
      have k2 := same (a := Level.zero T) (T := T') (Home T').zero_mem hb
      change _ ≤ _ * ‖a.1 - 0‖ at k1
      change _ ≤ _ * ‖0 - b.1‖ at k2
      rw [sub_zero] at k1; rw [zero_sub, norm_neg] at k2
      rw [NNReal.coe_add, coe_nnnorm, coe_nnnorm, mul_add]
      exact (dist_triangle _ _ _).trans (add_le_add k1 k2)
  rw [inv_mul_le_iff₀ hg] at h2
  rw [mul_add]
  exact (dist_triangle _ _ _).trans (add_le_add h1 h2)

include g in
/-- The same for the correction to the coupling. -/
theorem drum_lip {x y : ℝ} (hx : mild (A.B.a.clock.hatBeta (m + 1)) x) (hy : mild (A.B.a.clock.hatBeta (m + 1)) y)
    (a b : Level (stageP A.B.a (m + 1) n)) :
    |drumLevel H x a - drumLevel H y b| ≤ 8 * fn A.B.a m v * (|x - y| + dist a b) := by
  obtain ⟨T, ha⟩ := a.2.2
  obtain ⟨U, hp⟩ := passage g H T
  have hf : 0 ≤ 8 * fn A.B.a m v := mul_nonneg (by norm_num) ((norm_nonneg _).trans
    (termsN g H h hq hp ht hC (x := (x, (⟨a.1, ha⟩ : Home T))) hx (le_trans a.2.1 (by norm_num))).2)
  have h1 := (out_same g H h hq ht hC hd hx hy ha ha).2
  rw [sub_self, norm_zero, max_eq_left (abs_nonneg _)] at h1
  have h2 : |drumLevel H y a - drumLevel H y b| ≤ 8 * fn A.B.a m v * dist a b := by
    rcases hf.eq_or_lt with h0 | hf
    · -- the factor is zero, so all values agree
      have z {a : Level (stageP A.B.a (m + 1) n)} {T} (ha : a.1 ∈ Home T) :
          drumLevel H y a = drumLevel H y (Level.zero T) := by
        have := (out_same g H h hq ht hC hd hy hy ha (b := Level.zero T) (Home T).zero_mem).2
        rw [← h0, zero_mul] at this
        exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
      obtain ⟨T', hb⟩ := b.2.2
      have : drumLevel H y (Level.zero T) = drumLevel H y (Level.zero T') := z (a := Level.zero T) (T := T') (Home T').zero_mem
      rw [z ha, z hb, this, sub_self, abs_zero, ← h0, zero_mul]
    · rw [← inv_mul_le_iff₀ hf]
      refine le_chain gap gap_self gap_comm
        (ρ := fun a b => (8 * fn A.B.a m v)⁻¹ * |drumLevel H y a - drumLevel H y b|)
        (fun a b c => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (inv_nonneg.2 hf.le))
        (fun a b => ?_) a b
      rw [inv_mul_le_iff₀ hf]
      have same {a b : Level (stageP A.B.a (m + 1) n)} {T} (ha : a.1 ∈ Home T) (hb : b.1 ∈ Home T) :
          |drumLevel H y a - drumLevel H y b| ≤ 8 * fn A.B.a m v * ‖a.1 - b.1‖ := by
        have := (out_same g H h hq ht hC hd hy hy ha hb).2
        rwa [sub_self, abs_zero, max_eq_right (norm_nonneg _)] at this
      unfold gap; split
      · next hT => obtain ⟨T, ha, hb⟩ := hT; exact same ha hb
      · obtain ⟨T, ha⟩ := a.2.2
        obtain ⟨T', hb⟩ := b.2.2
        have k1 := same (b := Level.zero T) ha (Home T).zero_mem
        have k2 := same (a := Level.zero T) (T := T') (Home T').zero_mem hb
        change _ ≤ _ * ‖a.1 - 0‖ at k1
        change _ ≤ _ * ‖0 - b.1‖ at k2
        rw [sub_zero] at k1; rw [zero_sub, norm_neg] at k2
        rw [NNReal.coe_add, coe_nnnorm, coe_nnnorm, mul_add]
        exact (abs_sub_le _ _ _).trans (add_le_add k1 k2)
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

end Out
end YangMills.Locality.Step

#print axioms YangMills.Locality.Step.norm_le_dist
#print axioms YangMills.Locality.Step.out_lip
#print axioms YangMills.Locality.Step.drum_lip
