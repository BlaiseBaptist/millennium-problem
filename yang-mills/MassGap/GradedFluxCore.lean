import MassGap.GradedFluxMix
import MassGap.Graded
import MassGap.Cluster

/-! # The graded criterion for several sectors, on one torus

* `GradedCore` (**open**): the graded criterion in every sector, and `calm` pairs: any two sectors contain two configurations
  that agree within a quarter period of the origin and whose roughness is at most polynomial in the period. It replaces
  `CoreBox`.
* `CoreSlow` (**open**): a weak form of `CoreSmooth`. The mean squares may grow like `exp (ε * period)`.
* `LocalSectors.graded_estimate`: the estimate on one torus. In each sector the decay needs no core. The core enters only through
  the weight that the sectors leave out. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset Function
open YangMills.Transfer
open scoped ComplexConjugate InnerProductSpace Topology

variable {g : GaugeGroup}

/-! ## The clauses -/

/-- The two hypotheses of the graded criterion in one sector, for the roughness `h`. -/
def LocalSector.Graded {C : WilsonFamily g} {N p : ℕ} (S : LocalSector C N p) (R : ℕ) (δ c₀ B φ₀ : ℝ)
    (h : Site (C.period p) → Configuration g (side C N p) → ℝ) : Prop :=
  (∀ y, Rough (h y)) ∧ ReadsNear (linkCell (C.period p) (C.denominator N)) h ∧
    GradedContracts C.haar (linkCell (C.period p) (C.denominator N)) S.density
      (fun i : Site (C.period p) => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h δ φ₀ ∧
    Heals C.haar (linkCell (C.period p) (C.denominator N)) S.density (fun i : Site (C.period p) => ball i R)
      (touching R) (Reaches R) h B c₀

/-- Any two sectors contain configurations that agree within `q` cells of the origin and are nowhere rougher than `L`. -/
def LocalSectors.Calm {C : WilsonFamily g} {N p : ℕ} (S : LocalSectors C N p)
    (h : S.J → Site (C.period p) → Configuration g (side C N p) → ℝ) (q : ℕ) (L : ℝ) : Prop :=
  ∀ i j, ∃ U V, 0 < (S.sector i).density U ∧ 0 < (S.sector j).density V ∧
    (∀ e, linkCell (C.period p) (C.denominator N) e ∈ ball 0 q → U e = V e) ∧ ∀ y, h i y U ≤ L ∧ h j y V ≤ L

/-- **OPEN for every group at weak coupling. The graded criterion for several sectors.** It replaces `CoreBox`. The constants
are uniform in the period and the spacing. The roughness may depend on the sector. The last part says that the roughness is at
most polynomial in the period at some smooth configurations, one for each sector, that agree near the origin. -/
def GradedCore (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p) : Prop :=
  ∃ (R : ℕ) (δ c₀ B φ₀ : ℝ) (K : ℕ), 0 < δ ∧ 0 ≤ c₀ ∧ c₀ < 1 ∧ 0 < B ∧ 0 ≤ φ₀ ∧ amplify R c₀ * B * φ₀ ≤ δ ∧
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      ∃ h : (S N p).J → Site (C.period p) → Configuration g (side C N p) → ℝ,
        (∀ j, ((S N p).sector j).Graded R δ c₀ B φ₀ (h j)) ∧
          (S N p).Calm h ((C.period p : ℕ) / 4) (K * ((C.period p : ℕ) : ℝ) ^ K)

/-- **OPEN. The weak ultraviolet clause** for several sectors. The word, reflected, and the word half a period later are averaged
over cubes of radius at most `κ * period`. Their mean squares, summed over the sectors, are at most `exp (ε * period)`. -/
def CoreSlow (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p) (κ ε : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n), PosTime f →
    ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∃ r ≤ ⌊κ * (C.period p : ℕ)⌋₊,
      ∑ j, ((S N p).sector j).share * meanSq C.haar ((S N p).sector j).density
        (((S N p).sector j).average (ball 0 r) (early C N p (word C N p v f))) ≤ Real.exp (ε * (C.period p : ℕ)) ∧
      ∑ j, ((S N p).sector j).share * meanSq C.haar ((S N p).sector j).density
        (((S N p).sector j).average (ball (timeCell _ ((C.period p : ℕ) / 2)) r)
          (late C N p ((C.period p : ℕ) / 2) (word C N p v f))) ≤ Real.exp (ε * (C.period p : ℕ))

/-- **About configurations only.** At large periods and small spacings the core lies in the sectors. Of `CoreReached` only this
is used here: no number of changes, no bound for the number of sectors. -/
def CoreCovered (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p)
    (G : ∀ N p, Set (Configuration g (side C N p))) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ U ∈ G N p, ∃ j, 0 < ((S N p).sector j).density U

theorem coreCovered_of_reached {C : WilsonFamily g} {S : ∀ N p, LocalSectors C N p}
    {G : ∀ N p, Set (Configuration g (side C N p))} (h : CoreReached C S G) : CoreCovered C S G := by
  obtain ⟨_, _, h⟩ := h
  exact h.mono fun p h => h.mono fun N h => by obtain ⟨-, _, -, cov, -⟩ := h; exact cov

/-- Every box has positive partition function at every configuration of a sector. A theorem for the sectors of a rule
(`corePositive_rule`). -/
def CorePositive (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p) : Prop :=
  ∀ N p j (R : ℕ) (i : Site (C.period p)) (U : Configuration g (side C N p)), 0 < ((S N p).sector j).density U →
    0 < ∫ W, ((S N p).sector j).density (glue (linkCell (C.period p) (C.denominator N)) (ball i R) U W)
      ∂(Measure.pi fun _ => C.haar)

theorem corePositive_rule {C : WilsonFamily g} (R : ∀ N p, CellRule g (C.period p) (C.denominator N))
    (G : ∀ N p, Set (Configuration g (side C N p))) : CorePositive C fun N p => (R N p).sectors (G N p) := by
  classical
  haveI := C.probability; haveI := C.invariantHaar
  haveI := Transfer.secondCountable_image g
  intro N p j r i U hU
  haveI := borel_configuration (g := g) (side C N p)
  set w := (((R N p).sectors (G N p)).sector j).weight with hw
  have hUc := (density_pos_iff (R N p) (G N p) j U).1 hU
  let Γ : Configuration g (side C N p) → Configuration g (side C N p) :=
    fun W => glue (linkCell (C.period p) (C.denominator N)) (ball i r) U W
  have cΓ : Continuous Γ := continuous_pi fun e => by
    by_cases he : linkCell (C.period p) (C.denominator N) e ∈ ball i r
    · simpa [Γ, glue, he] using continuous_apply e
    · simpa [Γ, glue, he] using continuous_const
  have n0 : ∀ W, 0 ≤ w.toFun (Γ W) := fun W => w.nonneg _
  have int : Integrable (fun W => w.toFun (Γ W)) (Measure.pi fun _ : Site (side C N p) × Axis => C.haar) := by
    obtain ⟨M, hM⟩ := w.bdd
    exact Integrable.of_bound (w.meas.comp cΓ.measurable).aestronglyMeasurable M (Eventually.of_forall fun W => by
      rw [Real.norm_of_nonneg (n0 W)]; exact hM _)
  show 0 < ∫ W, w.toFun (Γ W) ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar)
  rw [integral_pos_iff_support_of_nonneg n0 int]
  have op : IsOpen (Γ ⁻¹' (R N p).cls j.1) := ((R N p).isOpen_cls j.2.1 j.1).preimage cΓ
  refine (op.measure_pos _ ⟨U, ?_⟩).trans_le (measure_mono fun W hW => ?_)
  · show Γ U ∈ (R N p).cls j.1
    have : Γ U = U := by funext e; simp [Γ, glue]
    rwa [this]
  · exact ((density_pos_iff (R N p) (G N p) j (Γ W)).2 hW).ne'

/-! ## One sector -/

section Sector
variable {C : WilsonFamily g} {N p : ℕ}

/-- Relaxation in one sector, without a core. -/
theorem LocalSector.graded_relax [IsProbabilityMeasure C.haar] (S : LocalSector C N p) {R : ℕ} (hR : 2 * R + 4 ≤ (C.period p : ℕ))
    (pos : ∀ (i : Site (C.period p)) U, 0 < S.density U →
      0 < ∫ W, S.density (glue (linkCell (C.period p) (C.denominator N)) (ball i R) U W) ∂(Measure.pi fun _ => C.haar))
    {δ c₀ B φ₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B) (hφ : 0 ≤ φ₀)
    (small : amplify R c₀ * B * φ₀ ≤ δ) {h : Site (C.period p) → Configuration g (side C N p) → ℝ}
    (gr : S.Graded R δ c₀ B φ₀ h) : Relaxes S.weight (fun i => S.splits i hR) (healRate δ c₀) := by
  haveI := measurableEq_image g
  obtain ⟨rough, near, h1, h2⟩ := gr
  exact graded_torus (w := S.weight) (by omega) (fun i => S.splits i hR) pos rough near hδ hc hc1 hB hφ small h1 h2

/-- **Every sector has configurations of moderate roughness**, by Markov's inequality: at most `2 P ^ 4` times the mean. So
in `Calm` only the agreement near the origin is new, and for one sector `Calm` holds. -/
theorem LocalSector.exists_calm [IsProbabilityMeasure C.haar] (S : LocalSector C N p) {R : ℕ}
    (hR : 2 * R + 4 ≤ (C.period p : ℕ)) {δ c₀ B φ₀ : ℝ} (hc1 : c₀ < 1) (hB : 0 < B)
    {h : Site (C.period p) → Configuration g (side C N p) → ℝ} (gr : S.Graded R δ c₀ B φ₀ h) :
    ∃ U, 0 < S.density U ∧ ∀ y, h y U ≤ 2 * ((C.period p : ℕ) : ℝ) ^ 4 * (B / (1 - c₀)) := by
  obtain ⟨rough, -, -, h2⟩ := gr
  have h3 : 0 < B / (1 - c₀) := div_pos hB (by linarith)
  have hP : (0 : ℝ) < ((C.period p : ℕ) : ℝ) ^ 4 := by have := (C.period p).pos; positivity
  obtain ⟨U, hU, hh⟩ := h2.exists_smooth (w := S.weight) (fun i => S.splits i hR) (fun i => subset_thick _) rough hc1
    (fun y => ⟨y, mem_ball.2 fun a => by simp [cdist]⟩) univ (K := 2 * ((C.period p : ℕ) : ℝ) ^ 4 * (B / (1 - c₀))) (by
      rw [card_univ, card_site]; nlinarith [mul_pos hP h3])
  exact ⟨U, hU, fun y => hh y (mem_univ y)⟩

/-- **Decay in one sector**, between the averages over two cubes. -/
theorem LocalSector.relaxed_le [IsProbabilityMeasure C.haar] (S : LocalSector C N p) {R : ℕ} (hR : 2 * R + 4 ≤ (C.period p : ℕ))
    {δ : ℝ} (hδ : 0 < δ) (rel : Relaxes S.weight (fun i => S.splits i hR) δ)
    {W : Configuration g (side C N p) → ℂ} (hW : W ∈ bounded _ g.image) {a r s d : ℕ} (hr : r ≤ a)
    (ha : 2 * r + 4 ≤ (C.period p : ℕ)) (hd : s = 2 * (a + 1) + d) (hp : 2 * s ≤ (C.period p : ℕ))
    (hA : ReadsCells (C.period p) (C.denominator N) (ball 0 a) (early C N p W))
    (hB : ReadsCells (C.period p) (C.denominator N) (ball (timeCell _ s) a) (late C N p s W)) :
    ‖(S.weight.mean fun U => conj (early C N p W U) * late C N p s W U) -
        conj (S.weight.mean (early C N p W)) * S.weight.mean (late C N p s W)‖ ≤
      (‖(S.splits 0 ha).map S.weight ⟨early C N p W, early_mem hW⟩‖ ^ 2 +
        ‖(S.splits (timeCell _ s) ha).map S.weight ⟨late C N p s W, late_mem hW s⟩‖ ^ 2) *
      ((Real.exp δ + (2 * (a + 1 : ℕ) + 1) ^ 4) * Real.exp (-(boxRate R δ * d))) := by
  let w := S.weight
  let A : Obs w := ⟨early C N p W, early_mem hW⟩
  let B : Obs w := ⟨late C N p s W, late_mem hW s⟩
  let Λ : Bool → Finset (Site (C.period p)) := fun b => ball (if b then timeCell _ s else 0) r
  have loc := local_bath (linkCell (C.period p) (C.denominator N)) w Λ (fun b => thick (Λ b))
    (fun b => subset_thick _) fun b => S.splits _ ha
  let κ : Bool → Obs w →ₗ[ℂ] Obs w := fun b => (S.splits (if b then timeCell _ s else 0) ha).map w
  have mono : ∀ {Y Y' : Finset (Site (C.period p))} {F : Obs w}, Y ⊆ Y' →
      F ∈ reads (linkCell (C.period p) (C.denominator N)) w Y → F ∈ reads (linkCell (C.period p) (C.denominator N)) w Y' :=
    fun hY hF U V hUV => hF U V fun e he => hUV e (hY he)
  have dis : Disjoint (ball (0 : Site (C.period p)) (a + 1)) (ball (timeCell _ s) a) := ball_disjoint (by omega) hp
  have rA : A ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball 0 a) := hA
  have rB : B ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball (timeCell _ s) a) := hB
  have grow : ∀ c : Site (C.period p), ball c a ∪ thick (ball c r) ⊆ ball c (a + 1) := fun c =>
    union_subset (ball_mono (Nat.le_succ a)) ((thick_ball _ _).trans (ball_mono (by omega)))
  have rA' : κ false A ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball 0 (a + 1)) :=
    mono (grow 0) (loc.grow false _ _ rA)
  have rB' : κ true B ∈ reads (linkCell (C.period p) (C.denominator N)) w (ball (timeCell _ s) (a + 1)) :=
    mono (grow _) (loc.grow true _ _ rB)
  have f1 : κ false B = B := loc.fix false _ _ rB
    (disjoint_of_subset_left (ball_mono (by omega)) dis).symm
  have f2 : κ true (κ false A) = κ false A := loc.fix true _ _ rA' (disjoint_of_subset_right (ball_mono hr) dis)
  have pair : ⟪A, B⟫_ℂ = ⟪κ false A, κ true B⟫_ℂ := by
    calc ⟪A, B⟫_ℂ = ⟪A, κ false B⟫_ℂ := by rw [f1]
      _ = ⟪κ false A, B⟫_ℂ := (loc.sym false A B).symm
      _ = ⟪κ true (κ false A), B⟫_ℂ := by rw [f2]
      _ = _ := loc.sym true _ _
  have mean : ∀ b (F : Obs w), w.mean (κ b F) = w.mean F := fun b F => mean_bath w (subset_thick _) _ F
  have key := ball_mixing (w := w) (fun i => S.splits i hR) hδ rel hp hd rA' rB'
  have e : (S.weight.mean fun U => conj (early C N p W U) * late C N p s W U) -
        conj (S.weight.mean (early C N p W)) * S.weight.mean (late C N p s W) =
      (w.mean fun U => conj (κ false A U) * κ true B U) - conj (w.mean (κ false A)) * w.mean (κ true B) := by
    rw [mean, mean, ← Obs.inner_eq, ← pair]; rfl
  rw [e]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  show 2 * ‖κ false A‖ * ‖κ true B‖ ≤ ‖κ false A‖ ^ 2 + ‖κ true B‖ ^ 2
  nlinarith [sq_nonneg (‖κ false A‖ - ‖κ true B‖)]

end Sector

/-! ## All sectors of one torus -/

section Torus
variable {C : WilsonFamily g} {N p : ℕ} (S : LocalSectors C N p)

/-- **Local means agree between the sectors**, with an explicit error. -/
theorem LocalSectors.graded_agree [IsProbabilityMeasure C.haar] {R : ℕ} (hR : 2 * R + 4 ≤ (C.period p : ℕ))
    (pos : ∀ j (i : Site (C.period p)) U, 0 < (S.sector j).density U →
      0 < ∫ W, (S.sector j).density (glue (linkCell (C.period p) (C.denominator N)) (ball i R) U W)
        ∂(Measure.pi fun _ => C.haar))
    {δ c₀ B φ₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B) (hφ : 0 ≤ φ₀)
    (small : amplify R c₀ * B * φ₀ ≤ δ) {h : S.J → Site (C.period p) → Configuration g (side C N p) → ℝ}
    (gr : ∀ j, (S.sector j).Graded R δ c₀ B φ₀ (h j)) {q : ℕ} {L : ℝ} (hL : 0 ≤ L) (calm : S.Calm h q L) (m : ℕ) (i j)
    {H : Configuration g (side C N p) → ℂ} (hm : Measurable H) (hH : ∀ U, ‖H U‖ ≤ 1) {Y : Finset (Site (C.period p))}
    (hY : ∀ U V : Configuration g (side C N p),
      (∀ e, linkCell (C.period p) (C.denominator N) e ∈ Y → U e = V e) → H U = H V) :
    ‖(S.sector i).weight.mean H - (S.sector j).weight.mean H‖ ≤
      2 * (2 * Fintype.card (Site (C.period p)) * Real.exp (-(healRate δ c₀ * m)) * (1 + L / B + 1 / (1 - c₀))) +
        2 * (∑ z ∈ Y, ψfar q z) * Real.exp (growth R * m) := by
  haveI := measurableEq_image g
  have hn : (0 : ℝ) < Fintype.card (Site (C.period p)) := by exact_mod_cast Fintype.card_pos
  have er : Real.exp (-(healRate δ c₀ / Fintype.card (Site (C.period p)))) ^ (Fintype.card (Site (C.period p)) * m) =
      Real.exp (-(healRate δ c₀ * m)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have cen : ∀ j (o : Configuration g (side C N p)), 0 < (S.sector j).density o → (∀ y, h j y o ≤ L) →
      ∀ f : Obs (S.sector j).weight, (∀ U, ‖f U‖ ≤ 1) →
        ‖(S.sector j).weight.mean f - ((avg fun i => ((S.sector j).splits i hR).map (S.sector j).weight) ^
          (Fintype.card (Site (C.period p)) * m)) f o‖ ≤
          2 * Fintype.card (Site (C.period p)) * Real.exp (-(healRate δ c₀ * m)) * (1 + L / B + 1 / (1 - c₀)) :=
    fun j o ho hh f hf => by
      obtain ⟨rough, near, h1, h2⟩ := gr j
      have := graded_center (w := (S.sector j).weight) (by omega) (fun i => (S.sector j).splits i hR) (pos j) rough near
        hδ hc hc1 hB hφ small h1 h2 f zero_le_one hf (Fintype.card (Site (C.period p)) * m) ho hL hh
      rwa [er, mul_one] at this
  obtain ⟨U, V, hU, hV, hUV, hh⟩ := calm i j
  exact graded_means_agree (w := (S.sector i).weight) (w' := (S.sector j).weight) (fun c => (S.sector i).splits c hR)
    (fun c => (S.sector j).splits c hR) (fun c => by
      show (fun U => ((S.sector i).split c R hR).inner U * _) = fun U => ((S.sector j).split c R hR).inner U * _
      rw [S.alike i j c R hR]) hUV hm hH hY m (cen i U hU fun y => (hh y).1) (cen j V hV fun y => (hh y).2)

variable {S} {G : Set (Configuration g (side C N p))}

/-- **One torus.** The core enters only through `offCore`. The means of the early word must agree between the sectors; for the
late word a bound of the mean squares is enough. -/
theorem LocalSectors.graded_estimate [IsProbabilityMeasure C.haar] (hG : MeasurableSet G)
    (cov : ∀ U ∈ G, ∃ j, 0 < (S.sector j).density U) {R : ℕ} (hR : 2 * R + 4 ≤ (C.period p : ℕ)) {δ : ℝ} (hδ : 0 < δ)
    (rel : ∀ j, Relaxes (S.sector j).weight (fun i => (S.sector j).splits i hR) δ)
    {W : Configuration g (side C N p) → ℂ} (hW : W ∈ bounded _ g.image) {b : ℝ} (hb1 : 1 ≤ b) (hb : ∀ U, ‖W U‖ ≤ b)
    {a r s d : ℕ} (hr : r ≤ a) (ha : 2 * r + 4 ≤ (C.period p : ℕ)) (hd : s = 2 * (a + 1) + d)
    (hp : 2 * s ≤ (C.period p : ℕ))
    (hA : ReadsCells (C.period p) (C.denominator N) (ball 0 a) (early C N p W))
    (hB : ReadsCells (C.period p) (C.denominator N) (ball (timeCell _ s) a) (late C N p s W))
    {t : ℝ} (ht : 0 < t) (agree : ∀ i j, ∀ H : Configuration g (side C N p) → ℂ, Measurable H → (∀ U, ‖H U‖ ≤ 1) →
      (∀ U V : Configuration g (side C N p),
        (∀ e, linkCell (C.period p) (C.denominator N) e ∈ ball 0 (a + 1) → U e = V e) → H U = H V) →
          ‖(S.sector i).weight.mean H - (S.sector j).weight.mean H‖ ≤ t ^ 2 / 2)
    {e : ℝ} (he : b ^ 2 * offCore C N p G ≤ e) (he1 : e ≤ 1) {B : ℝ}
    (s1 : ∑ j, (S.sector j).share * meanSq C.haar (S.sector j).density
      ((S.sector j).average (ball 0 r) (early C N p W)) ≤ B)
    (s2 : ∑ j, (S.sector j).share * meanSq C.haar (S.sector j).density
      ((S.sector j).average (ball (timeCell _ s) r) (late C N p s W)) ≤ B) :
    ‖(wholeSector C N p).connected s W‖ ≤
      2 * B * ((Real.exp δ + (2 * (a + 1 : ℕ) + 1) ^ 4) * Real.exp (-(boxRate R δ * d))) + e * (4 + 3 * B) +
        2 * t * B := by
  classical
  set ζ := 1 - ∑ j, (S.sector j).share with hζ
  have hζ0 : 0 ≤ ζ := sub_nonneg.2 (S.sum_share_le univ)
  have hζ1 : ζ ≤ offCore C N p G := LocalSectors.uncovered hG cov
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
  have hbb : b ≤ b ^ 2 := by nlinarith
  have hbζ : b ^ 2 * ζ ≤ e := (mul_le_mul_of_nonneg_left hζ1 (by positivity)).trans he
  have mX := early_mem (C := C) (N := N) (p := p) hW
  have mY := late_mem (C := C) (N := N) (p := p) hW s
  have hbX : ∀ U, ‖early C N p W U‖ ≤ b := fun U => hb _
  have hbY : ∀ U, ‖late C N p s W U‖ ≤ b := fun U => hb _
  have hP := S.leftover univ (conj_mul_mem mX mY) (b := b ^ 2) fun U => by
    rw [norm_mul, RCLike.norm_conj, sq]
    exact mul_le_mul (hbX U) (hbY U) (norm_nonneg _) (zero_le_one.trans hb1)
  have hXa := S.leftover univ mX hbX
  have hXb := S.leftover univ mY hbY
  have xx : (wholeSector C N p).weight.mean (late C N p s W) = (wholeSector C N p).weight.mean (early C N p W) := by
    rw [mean_whole, mean_whole, integral_early C N p hW.1, integral_late C N p s]
  rw [xx] at hXb
  have hbζ' : b * ζ ≤ e := (mul_le_mul_of_nonneg_right hbb hζ0).trans hbζ
  let κA : ∀ j, Obs (S.sector j).weight := fun j =>
    ((S.sector j).splits 0 ha).map (S.sector j).weight ⟨early C N p W, mX⟩
  let κB : ∀ j, Obs (S.sector j).weight := fun j =>
    ((S.sector j).splits (timeCell _ s) ha).map (S.sector j).weight ⟨late C N p s W, mY⟩
  have nA : ∀ j, ‖κA j‖ ^ 2 = meanSq C.haar (S.sector j).density
      ((S.sector j).average (ball 0 r) (early C N p W)) := fun j => norm_sq_bath _ _ _
  have nB : ∀ j, ‖κB j‖ ^ 2 = meanSq C.haar (S.sector j).density
      ((S.sector j).average (ball (timeCell _ s) r) (late C N p s W)) := fun j => norm_sq_bath _ _ _
  have eA : ∀ j, (S.sector j).weight.mean (κA j) = (S.sector j).weight.mean (early C N p W) :=
    fun j => mean_bath _ (subset_thick _) _ _
  have eB : ∀ j, (S.sector j).weight.mean (κB j) = (S.sector j).weight.mean (late C N p s W) :=
    fun j => mean_bath _ (subset_thick _) _ _
  have same : ∀ i j, ((S.sector i).splits 0 ha).inner = ((S.sector j).splits 0 ha).inner := fun i j => by
    show (fun U => ((S.sector i).split 0 r ha).inner U * _) = fun U => ((S.sector j).split 0 r ha).inner U * _
    rw [S.alike i j 0 r ha]
  have readA : ∀ j, κA j ∈ reads (linkCell (C.period p) (C.denominator N)) (S.sector j).weight (ball 0 (a + 1)) :=
    fun j U V hUV => by
      have loc := local_bath (linkCell (C.period p) (C.denominator N)) (S.sector j).weight
        (fun _ : Unit => ball 0 r) (fun _ => thick (ball 0 r)) (fun _ => subset_thick _) fun _ => (S.sector j).splits 0 ha
      exact loc.grow () (ball 0 a) ⟨early C N p W, mX⟩ hA U V fun e he => hUV e
        (union_subset (ball_mono (Nat.le_succ a)) ((thick_ball _ _).trans (ball_mono (by omega))) he)
  have mB : ∀ j, ‖(S.sector j).weight.mean (late C N p s W)‖ ^ 2 ≤ ‖κB j‖ ^ 2 := fun j => by
    rw [← eB j]; exact norm_mean_sq_le _ (κB j)
  have hab : ∀ i ∈ (univ : Finset S.J), ∀ j ∈ (univ : Finset S.J),
      ‖(S.sector i).weight.mean (early C N p W) - (S.sector j).weight.mean (early C N p W)‖ *
        ‖(S.sector i).weight.mean (late C N p s W) - (S.sector j).weight.mean (late C N p s W)‖ ≤
      2 * t / 2 * (‖κA i‖ ^ 2 + ‖κA j‖ ^ 2 + (‖κB i‖ ^ 2 + ‖κB j‖ ^ 2)) := fun i _ j _ => by
    have h1 : ‖(S.sector i).weight.mean (early C N p W) - (S.sector j).weight.mean (early C N p W)‖ ^ 2 ≤
        4 * (t ^ 2 / 2) * (‖κA i‖ ^ 2 + ‖κA j‖ ^ 2) := by
      rw [← eA i, ← eA j]
      exact meanSq_agree (by positivity) (agree i j) (κA i) (κA j)
        (fun U => congrFun (((S.sector i).splits 0 ha).bath_congr _ (same i j) _) U) (readA i)
    have h2 := norm_sub_le ((S.sector i).weight.mean (late C N p s W)) ((S.sector j).weight.mean (late C N p s W))
    have h3 := mB i
    have h4 := mB j
    set x := ‖(S.sector i).weight.mean (early C N p W) - (S.sector j).weight.mean (early C N p W)‖
    set y := ‖(S.sector i).weight.mean (late C N p s W) - (S.sector j).weight.mean (late C N p s W)‖
    set u := ‖(S.sector i).weight.mean (late C N p s W)‖
    set v := ‖(S.sector j).weight.mean (late C N p s W)‖
    have y0 : 0 ≤ y := norm_nonneg _
    have h5 : y ^ 2 ≤ 2 * (‖κB i‖ ^ 2 + ‖κB j‖ ^ 2) := by
      have := pow_le_pow_left₀ y0 h2 2
      nlinarith [sq_nonneg (u - v)]
    have h6 : t ^ 2 * y ^ 2 ≤ t ^ 2 * (2 * (‖κB i‖ ^ 2 + ‖κB j‖ ^ 2)) := mul_le_mul_of_nonneg_left h5 (sq_nonneg t)
    have h7 : 2 * t * (x * y) ≤ 2 * t * (t * (‖κA i‖ ^ 2 + ‖κA j‖ ^ 2 + (‖κB i‖ ^ 2 + ‖κB j‖ ^ 2))) := by
      nlinarith [sq_nonneg (x - t * y)]
    calc x * y ≤ t * (‖κA i‖ ^ 2 + ‖κA j‖ ^ 2 + (‖κB i‖ ^ 2 + ‖κB j‖ ^ 2)) :=
          le_of_mul_le_mul_left h7 (by positivity)
      _ = _ := by ring
  have sA : ∑ j, (S.sector j).share * ‖κA j‖ ^ 2 ≤ B := by simp_rw [nA]; exact s1
  have sB : ∑ j, (S.sector j).share * ‖κB j‖ ^ 2 ≤ B := by simp_rw [nB]; exact s2
  have main := mixture_error_pair univ (fun j _ => (S.sector j).share_pos.le)
    (by rw [hζ]; ring : ∑ j, (S.sector j).share = 1 - ζ) hζ0 ((le_mul_of_one_le_left hζ0 hb2).trans hbζ) he1
    (by positivity : 0 ≤ 2 * t) (hP.trans hbζ) (hXa.trans hbζ') (hXb.trans hbζ')
    (fun j _ => by rw [← eA j]; exact norm_mean_sq_le _ (κA j)) (fun j _ => mB j) hab sA sB
  have ec : (wholeSector C N p).connected s W =
      ((wholeSector C N p).weight.mean fun U => conj (early C N p W U) * late C N p s W U) -
        conj ((wholeSector C N p).weight.mean (early C N p W)) * (wholeSector C N p).weight.mean (early C N p W) := by
    have h : (wholeSector C N p).connected s W =
        ((wholeSector C N p).weight.mean fun U => conj (early C N p W U) * late C N p s W U) -
          conj ((wholeSector C N p).weight.mean (early C N p W)) * (wholeSector C N p).weight.mean (late C N p s W) := rfl
    rw [h, xx]
  rw [ec]
  refine main.trans (add_le_add_left (add_le_add_left ?_ _) _)
  set E := (Real.exp δ + (2 * (a + 1 : ℕ) + 1) ^ 4) * Real.exp (-(boxRate R δ * d)) with hE
  have hE0 : 0 ≤ E := by positivity
  have dec : ∀ j ∈ (univ : Finset S.J), (S.sector j).share * ‖((S.sector j).weight.mean fun U =>
      conj (early C N p W U) * late C N p s W U) - conj ((S.sector j).weight.mean (early C N p W)) *
        (S.sector j).weight.mean (late C N p s W)‖ ≤
      ((S.sector j).share * ‖κA j‖ ^ 2 + (S.sector j).share * ‖κB j‖ ^ 2) * E := fun j _ =>
    (mul_le_mul_of_nonneg_left ((S.sector j).relaxed_le hR hδ (rel j) hW hr ha hd hp hA hB)
      (S.sector j).share_pos.le).trans_eq (by ring)
  refine (sum_le_sum dec).trans ?_
  rw [← sum_mul, sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (by linarith) hE0

end Torus

end YangMills.LocalBox

#print axioms YangMills.LocalBox.corePositive_rule
#print axioms YangMills.LocalBox.LocalSector.exists_calm
#print axioms YangMills.LocalBox.LocalSectors.graded_agree
#print axioms YangMills.LocalBox.LocalSectors.graded_estimate
