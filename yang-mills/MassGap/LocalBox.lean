import MassGap.LocalBoxWord
import MassGap.StrongAssembly

/-! # A criterion on boxes of bounded physical size that implies `LocalDecay`

Cells are the unit cubes of physical space-time. A `Sector` is a part of the configurations of a
torus, cut out by a local rule, in which any two configurations are joined by changes of one cell at
a time. For `SO(3)` the sectors are meant to be the magnetic flux classes without long monopole
lines. For simply connected groups one sector, everything, is meant to be enough (`whole`).

The criterion `BoxCriterion` has three clauses. **All three are open for every group.**

* `BoxCondition`: in cubes of `2R + 1` cells, influences of boundary cells sum to less than one, with
  a margin (`BlockContracts`). Finite box; every boundary condition allowed in the sector counts.
* `SmoothInBoxes`: averaging a smeared word over a bounded box around it, with the outside fixed,
  gives a mean square bounded uniformly in the spacing. Finite box; an ultraviolet statement.
* `SectorsInvisible`: restricting to the sectors does not change connected correlations of insertions
  in the limits. **Not a finite-box statement.** Proved for `whole`.

`localDecay_of_boxCriterion`: the criterion gives `LocalDecay` for some positive rate, for a
published family. `yangMillsMassGapStrong_of_boxCriterion`: hence the strong goal. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset Function
open YangMills.Transfer
open scoped ComplexConjugate InnerProductSpace Topology

variable {g : GaugeGroup}

/-! ## Sectors -/

/-- One sector of the torus `N, p`: a weight `chi` with values in `[0, 1]`, with the Markov property at
every cube that does not wind around the torus, with positive partition function, and connected by
changes of one cell. The number of changes may depend on the torus. -/
structure Sector (C : WilsonFamily g) (N p : ℕ) where
  chi : Configuration g (side C N p) → ℝ
  meas : Measurable chi
  nonneg : ∀ U, 0 ≤ chi U
  le_one : ∀ U, chi U ≤ 1
  split : ∀ (c : Site (C.period p)) (r : ℕ), 2 * r + 4 ≤ (C.period p : ℕ) →
    Split (linkCell (C.period p) (C.denominator N)) chi (ball c r) (thick (ball c r))
  pos : 0 < ∫ U, chi U * boltzmann (C.beta N p) U ∂(Measure.pi fun _ => C.haar)
  joined : Joined (linkCell (C.period p) (C.denominator N))
    fun U => chi U * boltzmann (C.beta N p) U

/-- Finitely many disjoint sectors. What they leave out is meant to be negligible. -/
structure Sectors (C : WilsonFamily g) (N p : ℕ) where
  J : Type
  [fintype : Fintype J]
  sector : J → Sector C N p
  disjoint : ∀ U, ∑ j, (sector j).chi U ≤ 1
attribute [instance] Sectors.fintype

section Defs
variable {C : WilsonFamily g} {N p : ℕ}

/-- The unnormalized density of a sector. -/
def Sector.density (S : Sector C N p) (U : Configuration g (side C N p)) : ℝ :=
  S.chi U * boltzmann (C.beta N p) U

/-- The probability of a sector in the Wilson law. -/
def Sector.share (S : Sector C N p) : ℝ :=
  (∫ U, S.density U ∂(Measure.pi fun _ => C.haar)) /
    ∫ U, boltzmann (C.beta N p) U ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar)

theorem measurable_boltzmann (β : ℝ) {l : ℕ+} : Measurable (boltzmann (g := g) (l := l) β) :=
  measurable_exp_energy β

/-- A sector as a weight. -/
def Sector.weight (S : Sector C N p) : Weight (Site (side C N p) × Axis) C.haar where
  toFun := S.density
  meas := S.meas.mul (measurable_boltzmann _)
  nonneg U := mul_nonneg (S.nonneg U) (Real.exp_pos _).le
  bdd := by
    let s := splitWilson (g := g) (C.period p) (C.denominator N) (C.beta N p) ∅
    obtain ⟨M, hM⟩ := s.inner_bdd
    obtain ⟨M', hM'⟩ := s.outer_bdd
    refine ⟨1 * (M * M'), fun U => mul_le_mul (S.le_one U) ((s.eq U).trans_le (mul_le_mul (hM U)
      (hM' U) (s.outer_nonneg U) ((s.inner_nonneg U).trans (hM U)))) (Real.exp_pos _).le zero_le_one⟩
  pos := S.pos

/-- The Markov property of a sector. -/
def Sector.splits (S : Sector C N p) (c : Site (C.period p)) {r : ℕ}
    (h : 2 * r + 4 ≤ (C.period p : ℕ)) :
    Split (linkCell (C.period p) (C.denominator N)) S.weight.toFun (ball c r) (thick (ball c r)) :=
  (S.split c r h).mul (splitWilson (C.period p) (C.denominator N) (C.beta N p) (ball c r))

theorem Sector.share_nonneg (S : Sector C N p) : 0 ≤ S.share :=
  div_nonneg S.pos.le (integral_nonneg fun _ => (Real.exp_pos _).le)

/-- Mean square in a normalized weight. -/
def meanSq {T : Type*} [Fintype T] {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : (T → X) → ℝ) (F : (T → X) → ℂ) : ℝ :=
  (∫ U, ‖F U‖ ^ 2 * w U ∂(Measure.pi fun _ : T => μ)) / ∫ U, w U ∂(Measure.pi fun _ : T => μ)

/-- The observable after time reflection. -/
def early (C : WilsonFamily g) (N p : ℕ) (W : Configuration g (side C N p) → ℂ)
    (U : Configuration g (side C N p)) : ℂ := W (timeMirrorLinks U)

/-- The observable moved forward by `s` physical units. -/
def late (C : WilsonFamily g) (N p : ℕ) (s : ℕ) (W : Configuration g (side C N p) → ℂ)
    (U : Configuration g (side C N p)) : ℂ :=
  W (translate (timeStep _ ((s * C.denominator N : ℕ) : ZMod (side C N p).val)) U)

/-- Heat bath of a sector in the cells of `Y`. -/
def Sector.average (S : Sector C N p) (Y : Finset (Site (C.period p)))
    (F : Configuration g (side C N p) → ℂ) : Configuration g (side C N p) → ℂ :=
  heat C.haar (linkCell (C.period p) (C.denominator N)) S.density Y F

/-- Connected correlation of a reflected and a translated observable in a sector. -/
def Sector.connected (S : Sector C N p) (s : ℕ) (W : Configuration g (side C N p) → ℂ) : ℂ :=
  (S.weight.mean fun U => conj (early C N p W U) * late C N p s W U) -
    conj (S.weight.mean (early C N p W)) * S.weight.mean (late C N p s W)

end Defs

/-! ## The criterion -/

/-- **OPEN. The finite-box condition.** One box size `R` and one margin `δ`, in physical units, work
at all large periods for infinitely many spacings, in every sector. -/
def BoxCondition (C : WilsonFamily g) (S : ∀ N p, Sectors C N p) : Prop :=
  ∃ (R : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∀ j,
    BlockContracts C.haar (linkCell (C.period p) (C.denominator N)) ((S N p).sector j).density
      (fun i : Site (C.period p) => ball i R) δ

/-- **OPEN. The ultraviolet clause.** For each word there are arbitrarily large bounded boxes such that
the word, averaged over the box with the outside fixed, has bounded mean square. The bound does not
depend on the spacing, the period or the place `s` of the word. -/
def SmoothInBoxes (C : WilsonFamily g) (S : ∀ N p, Sectors C N p) : Prop :=
  ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n), PosTime f →
    ∀ r₀ : ℕ, ∃ r ≥ r₀, ∃ B : ℝ, ∀ s : ℕ, ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∑ j, ((S N p).sector j).share * meanSq C.haar ((S N p).sector j).density
        (((S N p).sector j).average (ball 0 r) (early C N p (word C N p v f))) ≤ B ∧
      ∑ j, ((S N p).sector j).share * meanSq C.haar ((S N p).sector j).density
        (((S N p).sector j).average (ball (timeCell _ s) r) (late C N p s (word C N p v f))) ≤ B

/-- **OPEN unless there is one sector. Not a finite-box statement.** The connected correlation on
the torus is the mean of those in the sectors, up to an error that vanishes in the limits: the
configurations left out are negligible, and local means are the same in all sectors. -/
def SectorsInvisible (C : WilsonFamily g) (S : ∀ N p, Sectors C N p) : Prop :=
  ∀ star' : C.Token → C.Token, TokenLaws C star' →
    ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n) (hf : PosTime f) (s : ℕ),
      ∀ η : ℝ, 0 < η → ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        ‖(C.smear N p (pairTokens star' v) (pairTest f hf s) -
            star (C.smear N p v f) * C.smear N p v f) -
          ∑ j, (((S N p).sector j).share : ℂ) *
            ((S N p).sector j).connected s (word C N p v f)‖ ≤ η

/-- The three clauses, for some choice of sectors. -/
def BoxCriterion (C : WilsonFamily g) : Prop :=
  ∃ S : ∀ N p, Sectors C N p, BoxCondition C S ∧ SmoothInBoxes C S ∧ SectorsInvisible C S

/-! ## One sector of one torus -/

section One
variable {C : WilsonFamily g} {N p : ℕ}

theorem mem_bounded_of_continuous {l : ℕ+} {F : Configuration g l → ℂ} (hF : Continuous F) :
    F ∈ bounded (Site l × Axis) g.image := by
  haveI := compactSpace_configuration (g := g) l
  haveI := borel_configuration (g := g) l
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨hF.measurable, K, fun U => hK U (Set.mem_univ _)⟩

theorem early_mem {W : Configuration g (side C N p) → ℂ} (hW : W ∈ bounded _ g.image) :
    early C N p W ∈ bounded _ g.image := by
  haveI := C.probability; haveI := C.invariantHaar
  obtain ⟨hm, K, hK⟩ := hW
  exact ⟨hm.comp (measurePreserving_mirror C.haar).measurable, K, fun U => hK _⟩

theorem late_mem {W : Configuration g (side C N p) → ℂ} (hW : W ∈ bounded _ g.image) (s : ℕ) :
    late C N p s W ∈ bounded _ g.image := by
  obtain ⟨hm, K, hK⟩ := hW
  exact ⟨hm.comp (measurable_pi_lambda _ fun e => measurable_pi_apply _), K, fun U => hK _⟩

theorem ball_disjoint {P : ℕ+} {r s : ℕ} (h : 2 * r + 1 < s) (hs : 2 * s ≤ (P : ℕ)) :
    Disjoint (ball (0 : Site P) (r + 1)) (ball (timeCell P s) r) := by
  rw [disjoint_left]
  intro z h1 h2
  have a1 := mem_ball.1 h1 timeAxis
  have a2 := mem_ball.1 h2 timeAxis
  have a3 := cdist_triangle ((s : ℕ) : ZMod P.val) (z timeAxis) 0
  have e1 : timeCell P s timeAxis = ((s : ℕ) : ZMod P.val) := by simp [timeCell]
  have e2 : cdist ((s : ℕ) : ZMod P.val) 0 = s := by
    unfold cdist
    rw [sub_zero, ZMod.valMinAbs_natCast_of_le_half (show s ≤ P.val / 2 by omega)]
    rfl
  rw [e1, cdist_comm] at a2
  rw [e2] at a3
  change cdist (z timeAxis) 0 ≤ r + 1 at a1
  omega

theorem norm_sq_average (S : Sector C N p) {Y : Finset (Site (C.period p))}
    (σ : Split (linkCell (C.period p) (C.denominator N)) S.weight.toFun Y (thick Y))
    (F : Obs S.weight) [IsProbabilityMeasure C.haar] :
    ‖σ.map S.weight F‖ ^ 2 = meanSq C.haar S.density (S.average Y F.1) := by
  have h := Obs.norm_sq S.weight (σ.map S.weight F)
  have e : (S.weight.mean fun U => ((‖σ.map S.weight F U‖ ^ 2 : ℝ) : ℂ)) =
      ((meanSq C.haar S.density (S.average Y F.1) : ℝ) : ℂ) := by
    unfold Weight.mean meanSq
    rw [Complex.ofReal_div]
    congr 1
    refine Eq.trans ?_ integral_complex_ofReal
    congr 1; funext U
    show ((‖σ.map S.weight F U‖ ^ 2 : ℝ) : ℂ) * ((S.density U : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul]
    congr 1
    rcases (S.weight.nonneg U).eq_or_lt with h0 | h0
    · have : S.density U = 0 := h0.symm
      rw [this, mul_zero, mul_zero]
    · rw [show S.average Y F.1 U = σ.map S.weight F U from
        σ.heat_eq F.1 h0]
  rw [e] at h
  exact_mod_cast h

/-- **Decay in one sector**, with the mean squares of the averaged observables as constants. -/
theorem connected_le (S : Sector C N p) {R : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : BlockContracts C.haar (linkCell (C.period p) (C.denominator N)) S.density
      (fun i : Site (C.period p) => ball i R) δ)
    {W : Configuration g (side C N p) → ℂ} (hW : W ∈ bounded _ g.image) {r s : ℕ}
    (hs : 2 * r + 1 < s) (hp : 2 * s ≤ (C.period p : ℕ)) (hR : 2 * R + 4 ≤ (C.period p : ℕ))
    (hA : ReadsCells (C.period p) (C.denominator N) (ball 0 r) (early C N p W))
    (hB : ReadsCells (C.period p) (C.denominator N) (ball (timeCell _ s) r) (late C N p s W)) :
    ‖S.connected s W‖ ≤
      (meanSq C.haar S.density (S.average (ball 0 r) (early C N p W)) +
        meanSq C.haar S.density (S.average (ball (timeCell _ s) r) (late C N p s W))) *
      ((Real.exp δ + (2 * (r + 1 : ℕ) + 1) ^ 4 * Real.exp (2 * (r + 1 : ℕ))) *
        Real.exp (-(boxRate R δ * s))) := by
  haveI := C.probability
  let w := S.weight
  let A : Obs w := ⟨early C N p W, early_mem hW⟩
  let B : Obs w := ⟨late C N p s W, late_mem hW s⟩
  have hr : 2 * r + 4 ≤ (C.period p : ℕ) := by omega
  let Λ : Bool → Finset (Site (C.period p)) := fun b => ball (if b then timeCell _ s else 0) r
  have loc := local_bath (linkCell (C.period p) (C.denominator N)) w Λ (fun b => thick (Λ b))
    (fun b => subset_thick _) fun b => S.splits _ hr
  let κ : Bool → Obs w →ₗ[ℂ] Obs w := fun b => (S.splits (if b then timeCell _ s else 0) hr).map w
  have mono : ∀ {Y Y' : Finset (Site (C.period p))} {F : Obs w}, Y ⊆ Y' →
      F ∈ reads (linkCell (C.period p) (C.denominator N)) w Y →
      F ∈ reads (linkCell (C.period p) (C.denominator N)) w Y' :=
    fun hY hF U V hUV => hF U V fun e he => hUV e (hY he)
  have dis := ball_disjoint hs hp
  have rA : A ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball 0 r) := hA
  have rB : B ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball (timeCell _ s) r) := hB
  have rA' : κ false A ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball 0 (r + 1)) :=
    mono (union_subset (ball_mono (Nat.le_succ r)) (thick_ball _ _)) (loc.grow false _ _ rA)
  have rB' : κ true B ∈ reads (linkCell (C.period p) (C.denominator N)) w
      (ball (timeCell _ s) (r + 1)) :=
    mono (union_subset (ball_mono (Nat.le_succ r)) (thick_ball _ _)) (loc.grow true _ _ rB)
  have f1 : κ false B = B := loc.fix false _ _ rB
    (disjoint_of_subset_left (ball_mono (Nat.le_succ r)) dis).symm
  have f2 : κ true (κ false A) = κ false A := loc.fix true _ _ rA' dis
  have pair : ⟪A, B⟫_ℂ = ⟪κ false A, κ true B⟫_ℂ := by
    calc ⟪A, B⟫_ℂ = ⟪A, κ false B⟫_ℂ := by rw [f1]
      _ = ⟪κ false A, B⟫_ℂ := (loc.sym false A B).symm
      _ = ⟪κ true (κ false A), B⟫_ℂ := by rw [f2]
      _ = _ := loc.sym true _ _
  have one : ∀ b, κ b (Obs.one w) = Obs.one w := fun b =>
    loc.fix b ∅ _ (fun _ _ _ => rfl) (disjoint_empty_left _)
  have mean : ∀ b (F : Obs w), w.mean (κ b F) = w.mean F := fun b F => by
    rw [← Obs.one_inner, ← Obs.one_inner]
    calc ⟪Obs.one w, κ b F⟫_ℂ = ⟪κ b (Obs.one w), F⟫_ℂ := (loc.sym b _ _).symm
      _ = _ := by rw [one]
  have key := torus_mixing (w := w) (fun i => S.splits i hR) hδ h S.joined hp rA' rB'
  have e : S.connected s W = (w.mean fun U => conj (κ false A U) * κ true B U) -
      conj (w.mean (κ false A)) * w.mean (κ true B) := by
    rw [mean, mean, ← Obs.inner_eq, ← pair]; rfl
  rw [e]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show meanSq C.haar S.density (S.average (ball 0 r) (early C N p W)) = ‖κ false A‖ ^ 2 from
      (norm_sq_average S _ A).symm,
    show meanSq C.haar S.density (S.average (ball (timeCell _ s) r) (late C N p s W)) =
      ‖κ true B‖ ^ 2 from (norm_sq_average S _ B).symm]
  nlinarith [sq_nonneg (‖κ false A‖ - ‖κ true B‖)]

end One

/-! ## The implication -/

/-- **The criterion gives `LocalDecay`** for a published family, at the rate `boxRate R δ`. -/
theorem localDecay_of_clauses {C : WilsonFamily g} (real : Upstream.Realizes C)
    {S : ∀ N p, Sectors C N p} (box : BoxCondition C S) (smooth : SmoothInBoxes C S)
    (blind : SectorsInvisible C S) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨R, δ, hδ, box⟩ := box
  have hm := boxRate_pos R hδ
  set m := boxRate R δ with hmdef
  refine ⟨m, hm, fun star' tok n v f hf => ?_⟩
  have reg := real.construction.1
  obtain ⟨r₁, hr₁⟩ := word_reads reg v f
  obtain ⟨r, hr, B, hB⟩ := smooth n v f hf (r₁ + 2)
  choose b hb using fun s => exists_uniform_smear_bound real (pairTokens star' v) (pairTest f hf s)
  obtain ⟨b', hb'⟩ := exists_uniform_smear_bound real v f
  set G : ℝ := Real.exp δ + (2 * (r + 1 : ℕ) + 1) ^ 4 * Real.exp (2 * (r + 1 : ℕ)) with hG
  have hG0 : 0 ≤ G := by positivity
  set K₁ : ℝ := 2 * |B| * G with hK₁
  set K₂ : ℝ := ∑ s ∈ range (2 * r + 2), (|b s| + b' ^ 2) * Real.exp (m * s) with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := sum_nonneg fun s _ => by positivity
  refine ⟨K₁ + K₂, fun s _ η hη => ?_⟩
  by_cases hsr : s < 2 * r + 2
  · -- short times: the moments are bounded
    filter_upwards [hb s, hb'] with p h1 h2
    refine Eventually.frequently ?_
    filter_upwards [h1, h2] with N h1 h2
    have h3 : (|b s| + b' ^ 2) * Real.exp (m * s) ≤ K₂ :=
      single_le_sum (f := fun s : ℕ => (|b s| + b' ^ 2) * Real.exp (m * s))
        (fun s _ => by positivity) (mem_range.2 hsr)
    have h4 : |b s| + b' ^ 2 ≤ K₂ * Real.exp (-(m * s)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; exact h3
    have h5 : 0 ≤ K₁ * Real.exp (-(m * s)) := by positivity
    calc _ ≤ ‖C.smear N p (pairTokens star' v) (pairTest f hf s)‖ +
          ‖star (C.smear N p v f) * C.smear N p v f‖ := norm_sub_le _ _
      _ ≤ |b s| + b' ^ 2 := by
          refine add_le_add (h1.trans (le_abs_self _)) ?_
          rw [norm_mul, norm_star, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ _ := by rw [add_mul]; linarith
  · -- long times: the box condition
    have hper : ∀ᶠ p : ℕ in atTop, 2 * s + (2 * R + 4) ≤ (C.period p : ℕ) :=
      C.periodStrict.tendsto_atTop.eventually_ge_atTop _
    filter_upwards [box, hB s, blind star' tok n v f hf s η hη, hper] with p hbox hsm hbl hp
    refine (hbox.and_eventually (hsm.and (hbl.and hr₁))).mono ?_
    rintro N ⟨hbox, ⟨s1, s2⟩, hbl, hrd⟩
    have hW : word C N p v f ∈ bounded _ g.image :=
      mem_bounded_of_continuous (continuous_word reg v f)
    have rdA : ReadsCells (C.period p) (C.denominator N) (ball 0 r)
        (early C N p (word C N p v f)) := fun U V hUV =>
      reads_mirror (hrd p) U V fun e he => hUV e (ball_mono hr he)
    have rdB : ReadsCells (C.period p) (C.denominator N) (ball (timeCell _ s) r)
        (late C N p s (word C N p v f)) := fun U V hUV =>
      reads_translate (hrd p) s U V fun e he => hUV e (ball_mono (by omega) he)
    have hsum : ‖∑ j, (((S N p).sector j).share : ℂ) *
        ((S N p).sector j).connected s (word C N p v f)‖ ≤ K₁ * Real.exp (-(m * s)) := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ j, ‖(((S N p).sector j).share : ℂ) *
          ((S N p).sector j).connected s (word C N p v f)‖ ≤
          (((S N p).sector j).share * meanSq C.haar ((S N p).sector j).density
            (((S N p).sector j).average (ball 0 r) (early C N p (word C N p v f))) +
          ((S N p).sector j).share * meanSq C.haar ((S N p).sector j).density
            (((S N p).sector j).average (ball (timeCell _ s) r)
              (late C N p s (word C N p v f)))) * (G * Real.exp (-(m * s))) := fun j => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Sector.share_nonneg _), ← mul_add,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (connected_le _ hδ (hbox j) hW (by omega) (by omega) (by omega) rdA rdB) (Sector.share_nonneg _)
      refine (sum_le_sum fun j _ => h1 j).trans ?_
      rw [← sum_mul, sum_add_distrib]
      calc _ ≤ (|B| + |B|) * (G * Real.exp (-(m * s))) :=
            mul_le_mul_of_nonneg_right (add_le_add (s1.trans (le_abs_self _))
              (s2.trans (le_abs_self _))) (by positivity)
        _ = _ := by rw [hK₁]; ring
    have h6 : 0 ≤ K₂ * Real.exp (-(m * s)) := by positivity
    have h7 := norm_le_norm_add_norm_sub' (C.smear N p (pairTokens star' v) (pairTest f hf s) -
      star (C.smear N p v f) * C.smear N p v f) (∑ j, (((S N p).sector j).share : ℂ) *
        ((S N p).sector j).connected s (word C N p v f))
    rw [add_mul]
    linarith

theorem localDecay_of_boxCriterion {C : WilsonFamily g} (real : Upstream.Realizes C)
    (h : BoxCriterion C) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨S, h1, h2, h3⟩ := h
  exact localDecay_of_clauses real h1 h2 h3

/-- **The strong goal, all connected simple groups.** `published` is the full published existence
theorem, not verified here. `openBox` is **open** for every group. -/
theorem yangMillsMassGapStrong_of_boxCriterion (published : UpstreamFullExistence)
    (openBox : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
        BoxCriterion C) : YangMillsMassGapStrong :=
  yangMillsMassGapStrong_of_localDecay published fun g hg hc B C hC =>
    localDecay_of_boxCriterion hC.upstream (openBox g hg hc B C hC)

/-- **The strong goal with the box test for simply connected groups** and the criterion for the others.
`openSeed` and `openBox` are both **open**. -/
theorem yangMillsMassGapStrong_of_seed_or_boxCriterion (published : UpstreamFullExistence)
    (openSeed : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
        C.SeedAlongCouplings)
    (openBox : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
        BoxCriterion C) : YangMillsMassGapStrong :=
  yangMillsMassGapStrong_of_seed_or_localDecay published openSeed fun g hg hc hs B C hC =>
    localDecay_of_boxCriterion hC.upstream (openBox g hg hc hs B C hC)

/-! ## One sector: everything -/

/-- The constant weight has the Markov property. -/
def splitOne {T X Q : Type*} [MeasurableSpace X] (cell : T → Q) (Y Y' : Finset Q) :
    Split cell (fun _ : T → X => (1 : ℝ)) Y Y' where
  inner _ := 1
  outer _ := 1
  inner_meas := measurable_const
  outer_meas := measurable_const
  inner_nonneg _ := zero_le_one
  outer_nonneg _ := zero_le_one
  inner_bdd := ⟨1, fun _ => le_rfl⟩
  outer_bdd := ⟨1, fun _ => le_rfl⟩
  eq _ := by norm_num
  inner_local _ _ _ := rfl
  outer_local _ _ _ := rfl

theorem integral_boltzmann_pos (C : WilsonFamily g) (N p : ℕ) :
    0 < ∫ U, boltzmann (C.beta N p) U
      ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar) := by
  haveI := C.probability
  exact partitionFunction_pos_real g C.haar (C.beta N p) fun _ => side C N p

/-- The whole configuration space as the only sector. -/
def wholeSector (C : WilsonFamily g) (N p : ℕ) : Sector C N p where
  chi _ := 1
  meas := measurable_const
  nonneg _ := zero_le_one
  le_one _ := le_rfl
  split _ _ _ := splitOne _ _ _
  pos := by simp_rw [one_mul]; exact integral_boltzmann_pos C N p
  joined := joined_of_pos _ fun U => by rw [one_mul]; exact Real.exp_pos _

def whole (C : WilsonFamily g) (N p : ℕ) : Sectors C N p where
  J := Unit
  sector _ := wholeSector C N p
  disjoint _ := by simp [wholeSector]

theorem share_whole (C : WilsonFamily g) (N p : ℕ) : (wholeSector C N p).share = 1 := by
  unfold Sector.share Sector.density wholeSector
  simp_rw [one_mul]
  exact div_self (integral_boltzmann_pos C N p).ne'

/-- The mean in the whole sector is the Wilson expectation. -/
theorem mean_whole (C : WilsonFamily g) (N p : ℕ) (F : Configuration g (side C N p) → ℂ) :
    (wholeSector C N p).weight.mean F =
      ∫ U, F U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := by
  have hZ := integral_boltzmann_pos C N p
  set Z := ∫ U, boltzmann (C.beta N p) U
    ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar) with hZdef
  have hE := measurable_boltzmann (g := g) (l := side C N p) (C.beta N p)
  have hden : Measurable fun V : Configuration g (side C N p) =>
      ENNReal.ofReal (boltzmann (C.beta N p) V / Z) := ENNReal.measurable_ofReal.comp (hE.div_const _)
  have hw : ∫ U, F U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar =
      ∫ V, ((boltzmann (C.beta N p) V / Z : ℝ) : ℂ) * F V
        ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar) := by
    show ∫ V, F V ∂((Measure.pi fun _ : Site (side C N p) × Axis => C.haar).withDensity
      fun U => ENNReal.ofReal (boltzmann (C.beta N p) U / Z)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hden
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (show 0 ≤ boltzmann (C.beta N p) V from
      (Real.exp_pos _).le) hZ.le), Complex.real_smul]
  have e1 : ∀ U, (wholeSector C N p).weight.toFun U = boltzmann (C.beta N p) U := fun U => one_mul _
  unfold Weight.mean
  simp_rw [e1]
  rw [hw, ← hZdef, div_eq_mul_inv, ← integral_mul_const]
  congr 1; funext U
  push_cast; ring

/-- Expectations of reflected observables. -/
theorem integral_early (C : WilsonFamily g) (N p : ℕ) {W : Configuration g (side C N p) → ℂ}
    (hW : Measurable W) :
    ∫ U, early C N p W U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar =
      ∫ U, W U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := by
  haveI := C.probability; haveI := C.invariantHaar
  rw [← mean_whole, ← mean_whole]
  unfold Weight.mean
  congr 1
  have hmp := measurePreserving_mirror (g := g) (l := side C N p) C.haar
  have hm : Measurable fun U => W U * ((wholeSector C N p).weight.toFun U : ℂ) :=
    hW.mul (Complex.measurable_ofReal.comp (wholeSector C N p).weight.meas)
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
  congr 1; funext U
  have : (wholeSector C N p).weight.toFun (timeMirrorLinks U) =
      (wholeSector C N p).weight.toFun U := by
    show 1 * Real.exp (-C.beta N p * wilsonEnergy (timeMirrorLinks U)) =
      1 * Real.exp (-C.beta N p * wilsonEnergy U)
    rw [energy_mirror]
  rw [this]; rfl

/-- Expectations of translated observables. -/
theorem integral_late (C : WilsonFamily g) (N p s : ℕ) (W : Configuration g (side C N p) → ℂ) :
    ∫ U, late C N p s W U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar =
      ∫ U, W U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := by
  haveI := C.probability; haveI := C.invariantHaar
  set b := timeStep (side C N p) ((s * C.denominator N : ℕ) : ZMod (side C N p).val) with hb
  rw [← mean_whole, ← mean_whole]
  unfold Weight.mean
  congr 1
  have hmp := measurePreserving_piCongrLeft (fun _ : Site (side C N p) × Axis => C.haar)
    (shiftE b).symm
  rw [← hmp.integral_comp' (g := fun U => W U * ((wholeSector C N p).weight.toFun U : ℂ))]
  congr 1; funext U
  have : (wholeSector C N p).weight.toFun (translate b U) =
      (wholeSector C N p).weight.toFun U := by
    show 1 * Real.exp (-C.beta N p * wilsonEnergy (translate b U)) =
      1 * Real.exp (-C.beta N p * wilsonEnergy U)
    rw [wilsonEnergy_translate]
  rw [← translate_eq, this]; rfl

/-- **With one sector the third clause is a theorem.** -/
theorem sectorsInvisible_whole {C : WilsonFamily g} (reg : WilsonRegularity C) :
    SectorsInvisible C (whole C) := by
  intro star' tok n v f hf s η hη
  obtain ⟨R, hR⟩ := exists_time_bound f
  have hin : Inside f R := fun z hz => hR z (subset_tsupport _ hz)
  have hper : ∀ᶠ p : ℕ in atTop, 2 * (R + s) ≤ (C.period p : ℕ) :=
    C.periodStrict.tendsto_atTop.eventually_ge_atTop _
  filter_upwards [hper] with p hp
  filter_upwards [reg.eventually_beta_pos, eventually_all.2 fun i => tok.translate (v i),
    eventually_all.2 fun i => tok.reflection (v i)] with N hβ ht hr
  haveI := C.probability; haveI := C.invariantHaar
  have hm : Measurable (word C N p v f) :=
    (mem_bounded_of_continuous (continuous_word reg v f)).1
  have e1 : C.smear N p (pairTokens star' v) (pairTest f hf s) =
      ∫ U, conj (early C N p (word C N p v f) U) * late C N p s (word C N p v f) U
        ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := by
    rw [smear_eq_word reg (hβ p).le]
    congr 1; funext U
    exact word_pair (fun i => ht i p) (fun i => hr i p) hin s (by exact_mod_cast hp) U
  have e2 : ∑ j : (whole C N p).J, (((whole C N p).sector j).share : ℂ) *
      ((whole C N p).sector j).connected s (word C N p v f) =
        (wholeSector C N p).connected s (word C N p v f) := by
    show ∑ _j : Unit, ((wholeSector C N p).share : ℂ) *
      (wholeSector C N p).connected s (word C N p v f) = _
    simp [share_whole]
  rw [e1, smear_eq_word reg (hβ p).le v f, e2]
  unfold Sector.connected
  rw [mean_whole, mean_whole, mean_whole, integral_early C N p hm, integral_late C N p s,
    Complex.star_def, sub_self, norm_zero]
  exact hη.le

/-- **For one sector the two finite-box clauses are enough.** This is meant for simply connected
groups. -/
theorem localDecay_of_box {C : WilsonFamily g} (real : Upstream.Realizes C)
    (box : BoxCondition C (whole C)) (smooth : SmoothInBoxes C (whole C)) :
    ∃ m : ℝ, 0 < m ∧ C.LocalDecay m :=
  localDecay_of_clauses real box smooth (sectorsInvisible_whole real.construction.1)

/-- **SU(2) from the two finite-box clauses.** Both are **open**. -/
theorem su2_massGapStrong_of_box (published : UpstreamFullExistence)
    (openBox : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2),
      Strong.Realizes B C → BoxCondition C (whole C) ∧ SmoothInBoxes C (whole C)) :
    YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C hC =>
    localDecay_of_box hC.upstream (openBox B C hC).1 (openBox B C hC).2

end YangMills.LocalBox

#print axioms YangMills.LocalBox.weight_mixing
#print axioms YangMills.LocalBox.conserved_of_mixing
#print axioms YangMills.LocalBox.localDecay_of_clauses
#print axioms YangMills.LocalBox.localDecay_of_boxCriterion
#print axioms YangMills.LocalBox.yangMillsMassGapStrong_of_boxCriterion
#print axioms YangMills.LocalBox.yangMillsMassGapStrong_of_seed_or_boxCriterion
#print axioms YangMills.LocalBox.sectorsInvisible_whole
#print axioms YangMills.LocalBox.localDecay_of_box
#print axioms YangMills.LocalBox.su2_massGapStrong_of_box
