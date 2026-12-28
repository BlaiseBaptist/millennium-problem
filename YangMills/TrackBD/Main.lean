import YangMills.TrackBD.Local
import YangMills.TrackBD.Window
import YangMills.TrackZ.Plaquette
import YangMills.TrackD.Seed

/-!
# Track BD, part 4: the status of `PlaquetteBound`

* `plaquetteBoundOn_of_seedUpTo`: the seed on `[0, B]` gives the plaquette bound on `[0, B]`, with
  any constant `ε > 0` and with `defect(L)` alone on the right.
* `plaquetteBound_iff`: for every gauge group, `PlaquetteBound G ↔ AllCouplings G`. For SU(2) the
  hypothesis of Track Z is therefore T2 itself (`su2_plaquetteBound_iff`).
* `su2AllCouplings_of_logPlaquetteWindow`: the corrected hypothesis (part 5) as a plaquette inequality.
* `su2_plaquetteBoundOn`: unconditional for SU(2) on `[0, B]`, `B < 1/(2√3)`.
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap YangMillsMassGap.G5A Set Filter Topology
open YangMills.TrackB

namespace YangMills.TrackBD

variable {d : ℕ} (G : UGroup d)

/-- `PlaquetteBound` on one interval `[0, B]`. -/
def PlaquetteBoundOn (B : ℝ) : Prop :=
  ∃ (C : ℝ) (L₁ : ℕ), ∀ β, 0 ≤ β → β ≤ B → ∀ L, L₁ ≤ L → ∀ [NeZero (2 * L)],
    16 * ((2 * L : ℕ) : ℝ) ^ 4 * TrackI.plaqDiff G (2 * L) β
      ≤ C * (defect G β L + defect G β (2 * L))

theorem plaquetteBound_iff_on : TrackZ.PlaquetteBound G ↔ ∀ B, PlaquetteBoundOn G B := Iff.rfl

variable {G}

/-- The seeds on a compact interval can be taken at bounded scales. -/
theorem seedUpTo_uniform {B : ℝ} (h : SeedUpTo G B) :
    ∃ M : ℕ, 0 < M ∧ ∀ β, 0 ≤ β → β ≤ B → ∃ L, SeedAt G β L ∧ L ≤ M := by
  have hcov : Icc 0 B ⊆ ⋃ L : ℕ, {β | 256 ≤ L ∧ defect G β L < 0.058} := fun β hβ => by
    obtain ⟨L, hL, hd⟩ := (exists_seedAt_iff_lt G hβ.1).1 (h β hβ.1 hβ.2)
    exact mem_iUnion.2 ⟨L, hL, hd⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover _ (fun L => by
    by_cases hL : 256 ≤ L
    · simpa [hL] using isOpen_lt (continuous_defect G L) continuous_const
    · simp [hL]) hcov
  refine ⟨t.sup id + 1, by omega, fun β h0 h1 => ?_⟩
  obtain ⟨L, hLt, hL⟩ := mem_iUnion₂.1 (ht ⟨h0, h1⟩)
  exact ⟨L, ⟨hL.1, hL.2.le⟩, (Finset.le_sup (f := id) hLt).trans (Nat.le_succ _)⟩

/-- One exponential rate for the defect on a seeded compact interval. -/
theorem defect_decay_uniform {B : ℝ} (h : SeedUpTo G B) :
    ∃ M : ℕ, 0 < M ∧ ∀ β, 0 ≤ β → β ≤ B → ∀ L, M ≤ L →
      defect G β L ≤ 2 * Real.exp (-((L : ℝ) / (100 * M))) := by
  obtain ⟨M, hM, H⟩ := seedUpTo_uniform h
  refine ⟨M, hM, fun β h0 h1 L hL => ?_⟩
  obtain ⟨L₀, hs, hle⟩ := H β h0 h1
  refine (defect_decay G h0 hs (hle.trans hL)).trans ?_
  have h2 : (0 : ℝ) < L₀ := by exact_mod_cast (by have := hs.1; omega : 0 < L₀)
  gcongr

/-- **On a seeded interval the β-derivative at scale `2L` is at most `ε · defect(L)`** for every
`ε > 0` and all large `L`, in absolute value. -/
theorem abs_deriv_le_of_seedUpTo {B : ℝ} (h : SeedUpTo G B) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₁ : ℕ, 2 ≤ L₁ ∧ ∀ β, 0 ≤ β → β ≤ B → ∀ L, L₁ ≤ L →
      |deriv (fun b => defect G b (2 * L)) β| ≤ ε * defect G β L := by
  obtain ⟨M, hM, H⟩ := defect_decay_uniform h
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set c : ℝ := 1 / (200 * M) with hc
  have hc0 : 0 < c := by positivity
  -- `L⁴ e^{−cL} → 0`
  have hlim : Tendsto (fun L : ℕ => (L : ℝ) ^ 4 * Real.exp (-(c * L))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc0 : Tendsto (fun L : ℕ => c * (L : ℝ)) atTop atTop)
    have h2 := h1.const_mul (1 / c ^ 4)
    rw [mul_zero] at h2
    refine h2.congr fun L => ?_
    simp only [Function.comp_apply]
    field_simp
  have hη : 0 < min (0.004 : ℝ) (ε / (4 * 10 ^ 6)) := lt_min (by norm_num) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hη))
  refine ⟨max N (max M 2), (le_max_right _ _).trans (le_max_right _ _), fun β h0 h1 L hL => ?_⟩
  have hLN : N ≤ L := (le_max_left _ _).trans hL
  have hLM : M ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL2 : 2 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hs := hN L hLN
  have hs1 := hs.trans_le (min_le_left _ _)
  have hs2 := hs.trans_le (min_le_right _ _)
  set E := Real.exp (-(c * L)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  have hEs : E ≤ 0.004 := by nlinarith
  have hdec : defect G β L ≤ 2 * E ^ 2 := by
    refine (H β h0 h1 L hLM).trans (le_of_eq ?_)
    rw [hE, ← Real.exp_nat_mul]
    congr 2
    rw [hc]; push_cast; field_simp; norm_num
  have hδ0 : 0 ≤ defect G β L := defect_nonneg G h0 (by omega)
  have hsq : Real.sqrt (defect G β L) ≤ 2 * E := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  refine (abs_deriv_defect_le G h0 hL2 (by nlinarith)).trans ?_
  have h3 : (L : ℝ) ^ 4 * Real.sqrt (defect G β L) ≤ 2 * (ε / (4 * 10 ^ 6)) := by
    calc _ ≤ (L : ℝ) ^ 4 * (2 * E) := by gcongr
      _ ≤ _ := by linarith
  calc _ = 2 * 10 ^ 6 * ((L : ℝ) ^ 4 * Real.sqrt (defect G β L)) * defect G β L := by ring
    _ ≤ 2 * 10 ^ 6 * (2 * (ε / (4 * 10 ^ 6))) * defect G β L := by gcongr
    _ = ε * defect G β L := by ring

/-- **The seed on `[0, B]` gives the plaquette bound on `[0, B]`.** -/
theorem plaquetteBoundOn_of_seedUpTo {B : ℝ} (h : SeedUpTo G B) : PlaquetteBoundOn G B := by
  obtain ⟨L₁, hL₁, H⟩ := abs_deriv_le_of_seedUpTo h one_pos
  refine ⟨1, L₁, fun β h0 h1 L hL _ => ?_⟩
  have h2 := H β h0 h1 L hL
  rw [TrackZ.deriv_defect_eq G (2 * L) h0] at h2
  have h3 : 0 ≤ defect G β (2 * L) := defect_nonneg G h0 (by omega)
  linarith [le_abs_self (16 * ((2 * L : ℕ) : ℝ) ^ 4 * TrackI.plaqDiff G (2 * L) β)]

variable (G)

/-- **`PlaquetteBound` is equivalent to the seed at every coupling**, for every gauge group. -/
theorem plaquetteBound_iff : TrackZ.PlaquetteBound G ↔ AllCouplings G :=
  ⟨fun h => TrackZ.allCouplings_of_scaleBound G (TrackZ.scaleBound_of_plaquetteBound G h),
    fun h B => plaquetteBoundOn_of_seedUpTo (B := B) fun β h0 _ => h β h0⟩

/-- **For SU(2), Track Z's hypothesis is T2.** -/
theorem su2_plaquetteBound_iff : TrackZ.PlaquetteBound UGroup.su2 ↔ SU2AllCouplings :=
  plaquetteBound_iff _

/-- **Unconditional**: the plaquette bound for SU(2) on `[0, B]` for every `B < 1/(2√3)`. -/
theorem su2_plaquetteBoundOn {B : ℝ} (hB : B < 1 / (2 * Real.sqrt 3)) :
    PlaquetteBoundOn UGroup.su2 B :=
  plaquetteBoundOn_of_seedUpTo (TrackD.seedUpTo_su2 B hB)

theorem su2_plaquetteBoundOn_2886 : PlaquetteBoundOn UGroup.su2 0.2886 :=
  plaquetteBoundOn_of_seedUpTo TrackD.seedUpTo_su2_2886

/-- **The corrected inequality, in plaquette form.** On each `[0, B]` there are `C`, `L₁` such that,
for `L ≥ L₁`, *if* `0.037 ≤ defect(β, L) ≤ 0.058` *then* the volume times the finite-size shift of
the mean plaquette is at most `C (1 + log L)`. Not proved for SU(2) beyond `B < 1/(2√3)`. -/
def LogPlaquetteWindow : Prop :=
  ∀ B : ℝ, ∃ (C : ℝ) (L₁ : ℕ), ∀ β, 0 ≤ β → β ≤ B → ∀ L, L₁ ≤ L → ∀ [NeZero L],
    0.037 ≤ defect G β L → defect G β L ≤ 0.058 →
      16 * (L : ℝ) ^ 4 * TrackI.plaqDiff G L β ≤ C * (1 + Real.log L)

theorem logWindow_of_logPlaquetteWindow (h : LogPlaquetteWindow G) : LogWindowBound G := by
  intro B
  obtain ⟨C, L₁, H⟩ := h B
  refine ⟨C, max L₁ 1, fun β h0 h1 L hL h2 h3 => ?_⟩
  haveI : NeZero L := ⟨by have := (le_max_right L₁ 1).trans hL; omega⟩
  rw [TrackZ.deriv_defect_eq G L h0]
  exact H β h0 h1 L ((le_max_left _ _).trans hL) h2 h3

/-- **Conditional theorem: the logarithmic plaquette window for SU(2) implies T2.** -/
theorem su2AllCouplings_of_logPlaquetteWindow (h : LogPlaquetteWindow UGroup.su2) :
    SU2AllCouplings := su2AllCouplings_of_logWindow (logWindow_of_logPlaquetteWindow _ h)

/-- On a seeded interval the window is empty at large scales, so any window bound holds there. In
particular the hypothesis is implied by T2: it is equivalent to it, not weaker than it. -/
theorem windowBoundOn_of_seedUpTo {B : ℝ} (h : SeedUpTo G B) (Γ : ℕ → ℝ) :
    WindowBoundOn G B Γ := by
  obtain ⟨M, hM, H⟩ := defect_decay_uniform h
  refine ⟨400 * M, fun β h0 h1 L hL h2 _ => absurd h2 (not_le.2 ?_)⟩
  refine (H β h0 h1 L (by omega)).trans_lt (lt_of_le_of_lt ?_ two_exp_neg_four)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h4 : (4 : ℝ) ≤ (L : ℝ) / (100 * M) := by
    rw [le_div_iff₀ (by positivity)]
    have : ((400 * M : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
    push_cast at this; linarith
  have := Real.exp_le_exp.2 (neg_le_neg h4)
  linarith

theorem logWindow_iff : LogWindowBound G ↔ AllCouplings G :=
  ⟨allCouplings_of_logWindow G, fun h _ =>
    ⟨1, windowBoundOn_of_seedUpTo G (fun β h0 _ => h β h0) _⟩⟩

end YangMills.TrackBD

#print axioms YangMills.TrackBD.plaquetteBound_iff
#print axioms YangMills.TrackBD.su2_plaquetteBound_iff
#print axioms YangMills.TrackBD.su2_plaquetteBoundOn
#print axioms YangMills.TrackBD.su2AllCouplings_of_logPlaquetteWindow
#print axioms YangMills.TrackBD.logWindow_iff
