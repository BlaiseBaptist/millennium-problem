import MassGap.FluxSeedTwist
import MassGap.GradedDefect

/-! # `SO(3)`: the strong goal from one box in the flux class zero

**The mass gap is not proved.** Two inputs are named and not proved here.

* `ClassSeed` is **open**. It is the box test for the flux class zero, at one fixed physical size;
* `ClassBridge` is **not proved in Lean**. `FluxSeed.md` has a proof on paper, as a sketch. It says that each flux class has a positive operator in each
  direction, up to the weight of long monopole lines.

Proved:

* `pairDecay_of_traces`: `PairDecay` from thermal bounds for any disjoint blocks of slices. No criterion on large tori appears;
* `pairDecay_of_seed`, `massGapStrongFor_of_seed`, `SO3_massGapStrong_of_seed`: the reduction. The descent, the passage to all `64` classes, and the
  thermal bound for each block are theorems.

`ClassSeed` compares no two configurations. It passes the regluing test of `AveragedSector.lean` for that reason. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxSeed
open MeasureTheory Filter Finset BoxBridge
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox YangMills.Ultra YangMills.Defect Clustering
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {N p : ℕ}

attribute [local irreducible] block

/-! ## Decay from the thermal bounds -/

/-- **The pair moments settle** if the slices split into blocks that each have one light state. -/
theorem pairDecay_of_traces (real : Upstream.Realizes C) {G : ∀ N p, Set (Configuration g (side C N p))}
    (hG : ∀ N p, MeasurableSet (G N p)) (rare : CoreRare C G) {M : Type} [Fintype M] {r : ℝ} (r0 : 0 < r)
    (box : ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ (A : M → Set (SConfigG (toUGroup g) (Sl (side C N p)))) (hA : ∀ m, MeasurableSet (A m)),
      (Pairwise fun m m' => Disjoint (A m) (A m')) ∧ 1 - ∑ m, mass C.haar (C.beta N p) (A m) ≤ offCore C N p (G N p) ∧
        haveI := C.probability
        ∀ (hβ : 0 ≤ C.beta N p) (m : M), Zl g (side C N p) C.haar (C.beta N p) * mass C.haar (C.beta N p) (A m) ≤
          (1 + Real.exp (-(r * (C.period p : ℕ)))) * ‖block (G := toUGroup g) hβ (hA m)‖ ^ (side C N p).val) : C.PairDecay r := by
  intro star' tok n v f hf
  have reg := real.construction.1
  have even : ∀ p, 2 ∣ (C.period p : ℕ) := by
    obtain ⟨_, tr, _⟩ := real
    exact fun p => dvd_trans (by norm_num) (tr.periodFour p)
  obtain ⟨B₁, b₁⟩ := exists_uniform_smear_bound real (pairTokens star' v) (pairTest f hf 1)
  refine ⟨2 * Real.exp r * (|B₁| + 1), fun s s' hs hss η hη => ?_⟩
  obtain ⟨R₁, hR₁⟩ := exists_time_bound f
  obtain ⟨R₂, hR₂⟩ := exists_time_bound (pairTest f hf s)
  obtain ⟨R₂', hR₂'⟩ := exists_time_bound (pairTest f hf s')
  obtain ⟨ε, hε, hε'⟩ := exists_time_pos hf
  have hg : PosTime (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ)) := posTime_late hf s hR₁ (Nat.le_succ _)
  have hg' : PosTime (lateTest (pairTest f hf s') ((R₁ + 1 : ℕ) : ℝ)) := posTime_late hf s' hR₁ (Nat.le_succ _)
  obtain ⟨R₃, hR₃⟩ := exists_time_bound (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ))
  obtain ⟨R₃', hR₃'⟩ := exists_time_bound (lateTest (pairTest f hf s') ((R₁ + 1 : ℕ) : ℝ))
  obtain ⟨k₀, hk₀⟩ := exists_stencil reg v
  have ins : ∀ {n : ℕ} {t : WilsonFamily.SeparatedTest n} {R : ℕ},
      (∀ z ∈ tsupport t, ∀ i, |time (z i)| < R) → Inside t R := fun h z hz => h z (subset_tsupport _ hz)
  obtain ⟨B₂, b₂⟩ := exists_uniform_smear_bound real (pairTokens star' (pairTokens star' v))
    (pairTest (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ)) hg 1)
  obtain ⟨B₃, b₃⟩ := exists_uniform_smear_bound real (pairTokens star' (pairTokens star' v))
    (pairTest (lateTest (pairTest f hf s') ((R₁ + 1 : ℕ) : ℝ)) hg' 1)
  have hper : Tendsto (fun p => (C.period p : ℕ)) atTop atTop := C.periodStrict.tendsto_atTop
  have hperR : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hper
  let θ : ℕ → ℝ := fun p => Real.exp (-(r * (C.period p : ℕ)))
  have hθ : Tendsto (fun p => √(θ p)) atTop (𝓝 0) := by
    have h0 : Tendsto θ atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop r0 hperR)
    have h := (Real.continuous_sqrt.tendsto 0).comp h0
    rwa [Real.sqrt_zero] at h
  set Y := 8 * (|B₁| + 1) + Fintype.card M * (√(|B₂| + 1) + √(|B₃| + 1)) with hY
  have herr : Tendsto (fun p => √(θ p) * Y) atTop (𝓝 0) := by simpa using hθ.mul_const Y
  have hlaws : ∀ w : C.Token, ∀ᶠ N in atTop, ∀ p, LawsAt C star' N p w := fun w => by
    filter_upwards [tok.translate w, tok.reflection w] with N h1 h2 p
    exact ⟨h1 p, h2 p⟩
  have hden : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  filter_upwards [box, rare n v f hf 4, b₁, b₂, b₃,
    herr.eventually_le_const (half_pos hη),
    hper.eventually_ge_atTop (2 * (R₁ + s') + 2 * (R₂ + (R₁ + 1)) + 2 * (R₃ + 1) + 2 * (R₂' + (R₁ + 1)) + 2 * (R₃' + 1) +
      (2 * (R₁ + 1) + 2 * s' + 2 * R₁ + 5))] with p box rare c1 c2 c3 hη' hP
  have x0 : 0 < θ p := Real.exp_pos _
  have x1 : θ p ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 ≤ r * (C.period p : ℕ) := by positivity
                                                 linarith)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = min (θ p / 48) (η / 2 / (2 * Fintype.card M + 2)) := ⟨_, rfl⟩
  have ζ0 : 0 < ζ := by rw [hζ]; exact lt_min (by positivity) (by positivity)
  have ζ1 : ζ ≤ θ p / 48 := by rw [hζ]; exact min_le_left _ _
  have ζ2 : (2 * Fintype.card M + 2) * ζ ≤ η / 2 := by
    have h := min_le_right (θ p / 48) (η / 2 / (2 * Fintype.card M + 2))
    rw [← hζ, le_div_iff₀ (by positivity)] at h
    linarith
  have ζl : ζ ≤ 1 := by linarith
  refine (box.and_eventually ((rare (ζ ^ 2) (by positivity)).and (c1.and (c2.and (c3.and (reg.eventually_beta_pos.and
    ((eventually_all.2 fun i => hlaws (v i)).and ((eventually_all.2 fun i => hlaws (pairTokens star' v i)).and
      (((hden.const_mul_atTop hε).eventually_ge_atTop (k₀ : ℝ)).and (hden.eventually_ge_atTop (k₀ : ℝ))))))))))).mono ?_
  rintro N ⟨⟨A, hA, dj, u, tr⟩, ⟨b, hb1, hb, hbo⟩, d1, d2, d3, hβ, lv, lq, k1, k2⟩
  have b0 : 0 < b := by linarith
  have b2 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
  set κ := ζ / b ^ 2 with hκ
  have κ0 : 0 < κ := by positivity
  have κζ : κ ≤ ζ := div_le_self ζ0.le b2
  have oκ : offCore C N p (G N p) ≤ κ ^ 2 := by
    rw [hκ, div_pow, le_div_iff₀ (by positivity)]
    calc _ = b ^ 4 * offCore C N p (G N p) := by ring
      _ ≤ _ := hbo
  obtain ⟨t, ht⟩ := even p
  have pr : ((C.period p : ℕ) : ℝ) * C.mesh N * (C.denominator N : ℕ) = (C.period p : ℕ) := by
    have := mesh_mul (C := C) (N := N) 1
    push_cast at this
    linear_combination ((C.period p : ℕ) : ℝ) * this
  have rl : Real.exp (-(r * C.mesh N)) ^ (side C N p).val = θ p := by
    rw [← Real.exp_nat_mul, show ((side C N p).val : ℝ) = (C.period p : ℕ) * (C.denominator N : ℕ) by
      rw [← Nat.cast_mul]; exact congrArg _ (PNat.mul_coe _ _)]
    show _ = Real.exp _
    congr 1
    linear_combination (-r) * pr
  have o0 : 0 ≤ offCore C N p (G N p) := by
    haveI := C.probability
    haveI := YangMills.Sanity.wilsonLaw_isProbability (side C N p) (C.beta N p) C.haar
    rw [offCore_eq C N p (hG N p)]; exact measureReal_nonneg
  have ζq : ζ ^ 2 ≤ ζ := by rw [pow_two]; exact mul_le_of_le_one_left ζ0.le ζl
  have b24 : b ^ 2 ≤ b ^ 4 := pow_le_pow_right₀ hb1 (by norm_num)
  have main := smear_settle (N := N) (p := p) reg (hβ p).le hA dj κ0 r0 (fun m _ => by rw [rl]; exact tr (hβ p).le m)
    (fun i => lv i p) (fun i => lq i p) hf (s := s) (s' := s') (c := R₁ + 1) hs hss hg hg' (ins hR₁) (ins hR₂) (ins hR₃) (ins hR₂') (ins hR₃')
    le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun i => hk₀ i N p)
    (fun z hz => hε' z (subset_tsupport _ hz)) k1 (by exact_mod_cast k2) hb (ζ := ζ)
    ((mul_le_mul_of_nonneg_left u (by positivity)).trans (hbo.trans ζq))
    ((mul_le_mul_of_nonneg_left u (by positivity)).trans ((mul_le_mul_of_nonneg_right b24 o0).trans (hbo.trans ζq)))
  refine main.trans ?_
  have g1 : ‖C.smear N p (pairTokens star' v) (pairTest f hf 1)‖ + ζ ≤ |B₁| + 1 := add_le_add (d1.trans (le_abs_self _)) ζl
  have g2 := Real.sqrt_le_sqrt (add_le_add (d2.trans (le_abs_self _)) ζl)
  have g3 := Real.sqrt_le_sqrt (add_le_add (d3.trans (le_abs_self _)) ζl)
  have eκ : 2 * b ^ 2 * κ = 2 * ζ := by rw [hκ]; field_simp
  have ex : Real.exp (-(r * ((s : ℝ) - 1))) = Real.exp r * Real.exp (-(r * s)) := by rw [← Real.exp_add]; congr 1; ring
  rw [eκ, ex]
  have st : 0 ≤ √(θ p) := Real.sqrt_nonneg _
  have f1 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ 2 * (Real.exp r * Real.exp (-(r * s))) + 8 * √(θ p) by positivity)
  have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add g2 g3) (Nat.cast_nonneg (α := ℝ) (Fintype.card M))) st
  have f3 : √(θ p) * Y = 8 * √(θ p) * (|B₁| + 1) + √(θ p) * (Fintype.card M * (√(|B₂| + 1) + √(|B₃| + 1))) := by rw [hY]; ring
  have f4 : (2 * (Real.exp r * Real.exp (-(r * s))) + 8 * √(θ p)) * (|B₁| + 1) =
      2 * Real.exp r * (|B₁| + 1) * Real.exp (-(r * s)) + 8 * √(θ p) * (|B₁| + 1) := by ring
  rw [f4] at f1
  have hη'' : √(θ p) * Y ≤ η / 2 := hη'
  refine (add_le_add (add_le_add (add_le_add f1 f2) le_rfl) le_rfl).trans ?_
  linarith


/-! ## The flux classes on a torus with four different sides -/

section Classes
variable {L : Axis → ℕ+}

/-- The plaquette of a lifted configuration. -/
def liftPlaq (u : BoxSite L × Axis → Sanity.SU2.image) (p : BoxSite L × Directions) : Sanity.SU2.image :=
  u (p.1, p.2.val.1) * (u (p.1 + Pi.single p.2.val.1 1, p.2.val.2) * ((u (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ * (u (p.1, p.2.val.2))⁻¹))

/-- The standard sheet of flux `φ`: in the planes of direction `q` it is the plaquette at the corner. -/
def sheet (φ : Directions → ZMod 2) (p : BoxSite L × Directions) : ZMod 2 :=
  if p.1 p.2.val.1 = 0 ∧ p.1 p.2.val.2 = 0 then φ p.2 else 0

/-- The plaquettes where the sign of the lift is not that of the sheet. -/
def wrong (φ : Directions → ZMod 2) (u : BoxSite L × Axis → Sanity.SU2.image) : Set (BoxSite L × Directions) :=
  {p | if sheet φ p = 0 then ((liftPlaq u p).val.val.trace).re ≤ 0 else 0 ≤ ((liftPlaq u p).val.val.trace).re}

/-- Plaquettes at neighbouring sites. -/
def Beside (a b : BoxSite L × Directions) : Prop := ∀ i, (a.1 i - b.1 i).valMinAbs.natAbs ≤ 1

/-- Every connected piece of `B` has diameter at most `r`. -/
def Short (r : ℕ) (B : Set (BoxSite L × Directions)) : Prop :=
  ∀ a b, Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ Beside a b) a b → ∀ i, (a.1 i - b.1 i).valMinAbs.natAbs ≤ r

/-- **The flux class `φ`**, for configurations with short monopole lines: some lift has the signs of the sheet up to short pieces. -/
def classSet (κ : DoubleCover g) (r : ℕ) (φ : Directions → ZMod 2) : Set (BoxConfiguration g L) :=
  {U | ∃ u : BoxSite L × Axis → Sanity.SU2.image, (∀ e, κ.π (u e) = U e) ∧ Short r (wrong φ u)}

/-- The partition function of a flux class. -/
def classZ (κ : DoubleCover g) (haar : Measure g.image) (β : ℝ) (r : ℕ) (φ : Directions → ZMod 2) (L : Axis → ℕ+) : ℝ :=
  ∫ U : BoxConfiguration g L, (classSet κ r φ).indicator (fun U => Real.exp (-β * boxEnergy U)) U ∂(Measure.pi fun _ => haar)

end Classes

/-- The length allowed for monopole lines: the square of the logarithm of the cell, in lattice steps. -/
def lineLength (C : WilsonFamily g) (N : ℕ) : ℕ := Nat.log 2 (C.denominator N) ^ 2

/-- The class partition functions of the family. The torus has the sides `2 s i`: positivity holds for an even number of steps. -/
def famZ (κ : DoubleCover g) (C : WilsonFamily g) (N p : ℕ) (φ : Directions → ZMod 2) (s : Axis → ℕ) : ℝ :=
  classZ κ C.haar (C.beta N p) (lineLength C N) φ fun i => Nat.toPNat' (2 * s i)

/-- Flux in the three planes without the time axis. -/
def spacePart (m : Fin 3 → ZMod 2) : Directions → ZMod 2 := fun q =>
  if q.val.2 = timeAxis then 0 else m (Fin.ofNat 3 (q.val.1.val + q.val.2.val - 1))

/-- Flux in the three planes through the time axis. -/
def timePart (e : Fin 3 → ZMod 2) : Directions → ZMod 2 := fun q => if q.val.2 = timeAxis then e (Fin.ofNat 3 q.val.1.val) else 0

/-! ## The two inputs -/

/-- **OPEN. The box test for the flux class zero**, at one fixed physical size. For large periods and infinitely many spacings there is one torus
`2 L × (4 L)³`, with `2 L` between two and `2 K` units of the family, on which the class zero of `SO(3)` is close to one state:
`log 8 + 2 log Z₀(2L; (4L)³) - log Z₀(4L; (4L)³) ≤ 0.05`. The `log 8` is the number of electric fluxes. -/
def ClassSeed (κ : DoubleCover g) (C : WilsonFamily g) : Prop :=
  ∃ K : ℕ, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ L : ℕ, 256 ≤ L ∧ (C.denominator N : ℕ) ≤ L ∧ L ≤ K * (C.denominator N : ℕ) ∧
    Syl.A4 (zeroClass (famZ κ C N p)) L (2 * L) (2 * L) (2 * L) ≤ 0.05

/-- **Not proved in Lean; sketch on paper in `FluxSeed.md`.** It is about structure, and does not contain a gap. At each large period, with an error that
vanishes faster than the square of the spacing:

* the class partition functions have positive spectral forms with signs in all four directions (`Twisted`);
* there are disjoint blocks of slices `A m`, one for each magnetic flux, that miss only configurations outside a rare set;
* the trace of a power of a block is the sum of the class partition functions over the electric twists. -/
def ClassBridge (κ : DoubleCover g) (C : WilsonFamily g) : Prop :=
  haveI := C.probability
  ∃ G : ∀ N p, Set (Configuration g (side C N p)), (∀ N p, MeasurableSet (G N p)) ∧ PowerRare C G ∧
    ∀ᶠ p : ℕ in atTop, ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∃ ε : ℝ, 0 ≤ ε ∧ ε * ((C.denominator N : ℕ) : ℝ) ^ 2 ≤ η ∧
      Twisted (famZ κ C N p) ε (C.denominator N) ((C.period p : ℕ) / 2 * C.denominator N) ∧
      ∃ (A : (Fin 3 → ZMod 2) → Set (SConfigG (toUGroup g) (Sl (side C N p)))) (hA : ∀ m, MeasurableSet (A m)),
        (Pairwise fun m m' => Disjoint (A m) (A m')) ∧ 1 - ∑ m, mass C.haar (C.beta N p) (A m) ≤ offCore C N p (G N p) ∧
        ∀ (hβ : 0 ≤ C.beta N p) (m : Fin 3 → ZMod 2) (ι : Type) (b : HilbertBasis ι ℂ (Slice g (side C N p))) (μ : ι → ℝ),
          (∀ i, block (G := toUGroup g) hβ (hA m) (b i) = (μ i : ℂ) • b i) → (∀ t, 2 ≤ t → Summable fun i => μ i ^ t) ∧
          ∀ t, (C.denominator N : ℕ) ≤ t → t ≤ (C.period p : ℕ) / 2 * C.denominator N →
            |∑' i, μ i ^ (2 * t) - ∑ e : Fin 3 → ZMod 2, famZ κ C N p (spacePart m + timePart e)
              (Function.update (fun _ => (C.period p : ℕ) / 2 * C.denominator N) timeAxis t)| ≤
              ε * (8 * famZ κ C N p 0 (Function.update (fun _ => (C.period p : ℕ) / 2 * C.denominator N) timeAxis t))

/-! ## The reduction -/

theorem exists_top {ι : Type} {μ : ι → ℝ} (h0 : ∀ i, 0 ≤ μ i) {t : ℕ} (ht : t ≠ 0) (sm : Summable fun i => μ i ^ t) (hp : 0 < ∑' i, μ i ^ t) :
    ∃ j, (∀ i, μ i ≤ μ j) ∧ 0 < μ j := by
  obtain ⟨i₁, hi₁⟩ : ∃ i, 0 < μ i := by
    by_contra hn
    push Not at hn
    have : (fun i => μ i ^ t) = fun _ => 0 := funext fun i => by rw [le_antisymm (hn i) (h0 i), zero_pow ht]
    rw [this, tsum_zero] at hp; exact lt_irrefl _ hp
  have fin : {i | μ i₁ ^ t ≤ μ i ^ t}.Finite := by
    have h2 := sm.tendsto_cofinite_zero.eventually (gt_mem_nhds (pow_pos hi₁ t))
    rw [Filter.eventually_cofinite] at h2
    simpa only [not_lt] using h2
  obtain ⟨j, -, hj2⟩ := Set.exists_max_image _ μ fin ⟨i₁, le_refl (μ i₁ ^ t)⟩
  have h : ∀ i, μ i ≤ μ j := fun i => by
    by_cases hi : μ i₁ ^ t ≤ μ i ^ t
    · exact hj2 i hi
    · exact ((lt_of_pow_lt_pow_left₀ _ (h0 i₁) (not_le.1 hi)).le).trans (hj2 i₁ (le_refl (μ i₁ ^ t)))
  exact ⟨j, h, hi₁.trans_le (h i₁)⟩

/-- **One torus.** The thermal bound for a block, from the defect of the class zero. -/
theorem block_trace_of_defect {Z : (Directions → ZMod 2) → (Axis → ℕ) → ℝ} {ε : ℝ} {lo n : ℕ} (tw : Twisted Z ε lo (2 * n)) (ε0 : 0 ≤ ε) (l2 : 2 ≤ lo)
    (ln : lo ≤ n) {q : ℝ} (q0 : 0 ≤ q) (hq : Syl.A4 (zeroClass Z) n (2 * n) (2 * n) (2 * n) ≤ q) (small : q + 16 * ε ≤ 1 / 20) {ι : Type} {μ : ι → ℝ}
    (h0 : ∀ i, 0 ≤ μ i) (sm : ∀ t, 2 ≤ t → Summable fun i => μ i ^ t) (m : Fin 3 → ZMod 2)
    (cl : ∀ t, lo ≤ t → t ≤ 2 * n → |∑' i, μ i ^ (2 * t) - ∑ e : Fin 3 → ZMod 2, Z (spacePart m + timePart e) (Function.update (fun _ => 2 * n) timeAxis t)| ≤
      ε * (8 * Z 0 (Function.update (fun _ => 2 * n) timeAxis t))) :
    ∃ j, ∑' i, μ i ^ (4 * n) ≤ (1 + (5 * (q + 16 * ε)) ^ 2) * μ j ^ (4 * n) := by
  have card : Fintype.card (Fin 3 → ZMod 2) = 8 := by simp
  have r1 : ∀ i : Axis, lo ≤ Function.update (fun _ : Axis => 2 * n) timeAxis n i ∧ Function.update (fun _ : Axis => 2 * n) timeAxis n i ≤ 2 * n := fun i => by
    by_cases hi : i = timeAxis
    · subst hi; simpa using ⟨ln, by omega⟩
    · rw [Function.update_of_ne hi]; omega
  have r2 : ∀ i : Axis, lo ≤ (fun _ : Axis => 2 * n) i ∧ (fun _ : Axis => 2 * n) i ≤ 2 * n := fun _ => ⟨by dsimp only; omega, le_rfl⟩
  have p1 := tw.pos _ r1
  have p2 := tw.pos _ r2
  have c1 := abs_le.1 (cl n ln (by omega))
  have c2 := abs_le.1 (cl (2 * n) (by omega) le_rfl)
  rw [show Function.update (fun _ : Axis => 2 * n) timeAxis (2 * n) = fun _ => 2 * n from Function.update_eq_self timeAxis _] at c2
  obtain ⟨u, hu⟩ : ∃ u, u = q + 16 * ε := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have up : ∑ e : Fin 3 → ZMod 2, Z (spacePart m + timePart e) (Function.update (fun _ => 2 * n) timeAxis n) ≤
      8 * ((1 + 6 * ε) * Z 0 (Function.update (fun _ => 2 * n) timeAxis n)) := by
    refine (sum_le_sum fun e _ => tw.le_zero _ l2 r1).trans (le_of_eq ?_)
    rw [sum_const, card_univ, card]; norm_num
  have dn : 8 * ((1 - 2 * u) * Z 0 fun _ => 2 * n) ≤ ∑ e : Fin 3 → ZMod 2, Z (spacePart m + timePart e) fun _ => 2 * n := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun e _ => tw.all_close ε0 (spacePart m + timePart e) l2 ln le_rfl q0 hq small)
    rw [sum_const, card_univ, card, ← hu]; norm_num
  have e4 : ∀ i, (μ i ^ 2) ^ (2 * n) = μ i ^ (4 * n) := fun i => by rw [← pow_mul]; congr 1; ring
  have e2 : ∀ (t : ℕ) i, (μ i ^ 2) ^ t = μ i ^ (2 * t) := fun t i => by rw [← pow_mul]
  have hs : ∑' i, μ i ^ (2 * (2 * n)) = ∑' i, μ i ^ (4 * n) := by rw [show 2 * (2 * n) = 4 * n by ring]
  rw [hs] at c2
  have pos : 0 < ∑' i, μ i ^ (4 * n) := by nlinarith
  obtain ⟨j, top, jp⟩ := exists_top h0 (by omega) (sm (4 * n) (by omega)) pos
  have hq' : 2 * Real.log (8 * Z 0 (Function.update (fun _ => 2 * n) timeAxis n)) - Real.log (8 * Z 0 fun _ => 2 * n) ≤ q := by
    have a := tw.update_eq (fun _ => 2 * n) timeAxis n
    have b := tw.update_eq (fun _ => 2 * n) timeAxis (2 * n)
    rw [show Function.update (fun _ : Axis => 2 * n) timeAxis (2 * n) = fun _ => 2 * n from Function.update_eq_self timeAxis _] at b
    rw [a, b]; exact hq
  have T := tail_sq (μ := fun i => μ i ^ 2) (j0 := j) (fun i => pow_nonneg (h0 i) 2) (fun i => pow_le_pow_left₀ (h0 i) (top i) 2) (pow_pos jp 2)
    (fun t ht => by simp_rw [e2]; exact sm _ (by omega)) (by omega : 2 ≤ n) (α := 7 * ε) (β := 2 * u + ε) (mul_pos (by norm_num) p1) (mul_pos (by norm_num) p2)
    (by linarith) (by linarith) (by linarith) (by simp_rw [e2]; linarith) (by simp_rw [e4]; linarith) hq' (by linarith)
  simp_rw [e4] at T
  refine ⟨j, T.trans (le_of_eq ?_)⟩
  rw [hu]; ring

set_option maxHeartbeats 1000000 in
/-- **`PairDecay` from one box in the flux class zero.** The first input is **open**, the second is a sketch on paper. -/
theorem pairDecay_of_seed (real : Upstream.Realizes C) (ins : PowerInsertions C) (κ : DoubleCover g) (seed : ClassSeed κ C)
    (bridge : ClassBridge κ C) :
    ∃ r : ℝ, 0 < r ∧ C.PairDecay r := by
  haveI := C.probability; haveI := C.invariantHaar
  obtain ⟨K, seed⟩ := seed
  obtain ⟨G, hG, rare, bridge⟩ := bridge
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (K : ℝ) + 1 := ⟨_, rfl⟩
  have k1 : 1 ≤ k := by rw [hk]; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (400 * k) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; linarith
  refine ⟨r, r0, pairDecay_of_traces (M := Fin 3 → ZMod 2) real hG (coreRare_of_power ins rare) r0 ?_⟩
  have four : ∀ p, 4 ∣ (C.period p : ℕ) := by
    obtain ⟨_, tr, _⟩ := real
    exact tr.periodFour
  have hper : Tendsto (fun p => (C.period p : ℕ)) atTop atTop := C.periodStrict.tendsto_atTop
  have hperR : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hper
  have hθ : Tendsto (fun p => Real.exp (-(r * (C.period p : ℕ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop r0 hperR)
  have hden : Tendsto (fun N => (C.denominator N : ℕ)) atTop atTop := C.denominatorStrict.tendsto_atTop
  filter_upwards [seed, bridge, hper.eventually_ge_atTop (4 * K + 4), hθ.eventually_le_const (show (0 : ℝ) < 1 / 225 by norm_num)] with p seed bridge hP θs
  obtain ⟨P', hP'⟩ := four p
  obtain ⟨θ, hθ'⟩ : ∃ θ, θ = Real.exp (-(r * (C.period p : ℕ))) := ⟨_, rfl⟩
  rw [← hθ'] at θs ⊢
  have θ0 : 0 < θ := hθ' ▸ Real.exp_pos _
  have P0 : (0 : ℝ) < (C.period p : ℕ) := by exact_mod_cast (C.period p).pos
  have P1 : (1 : ℝ) ≤ (C.period p : ℕ) := by exact_mod_cast (C.period p).pos
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.exp (-((C.period p : ℕ) + 8 : ℝ)) / (120 * (C.period p : ℕ) ^ 2) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  refine (seed.and_eventually ((bridge η η0).and (hden.eventually_ge_atTop 2))).mono ?_
  rintro N ⟨⟨L, L256, DL, LK, sd⟩, ⟨ε, ε0, εη, tw, A, hA, dj, unc, tr⟩, D2⟩
  refine ⟨A, hA, dj, unc, fun hβ m => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (C.denominator N : ℕ) := ⟨_, rfl⟩
  rw [← hD] at DL LK εη tw tr D2
  obtain ⟨n, hn⟩ : ∃ n, n = P' * D := ⟨_, rfl⟩
  have hh : (C.period p : ℕ) / 2 * D = 2 * n := by rw [hP', hn, show 4 * P' / 2 = 2 * P' by omega]; ring
  have hl : (side C N p).val = 4 * n := by
    show ((side C N p : ℕ+) : ℕ) = _
    rw [PNat.mul_coe, hP', ← hD, hn]; ring
  have KP : K + 1 ≤ P' := by omega
  have Ln : L ≤ n := LK.trans (by rw [hn]; exact Nat.mul_le_mul_right _ (by omega))
  have Dn : D ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left _ (by omega)
  rw [hh] at tw tr
  have D2' : (2 : ℝ) ≤ D := by exact_mod_cast D2
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have DL' : (D : ℝ) ≤ L := by exact_mod_cast DL
  have nP : (n : ℝ) = (C.period p : ℕ) * D / 4 := by rw [hn, hP']; push_cast; ring
  -- the error is small
  have ηe : η * (120 * (C.period p : ℕ) ^ 2) = Real.exp (-((C.period p : ℕ) + 8 : ℝ)) := by rw [hη]; field_simp
  have εs : ε ≤ η := by
    have : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    nlinarith
  have e8 : Real.exp (-8 : ℝ) ≤ 1 / 9 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by have := Real.add_one_le_exp (8 : ℝ); linarith)
  have eθ : Real.exp (-((C.period p : ℕ) + 8 : ℝ)) ≤ θ := by
    rw [hθ']; refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right r1 P0.le
    linarith
  have ε16 : 16 * ε ≤ θ := by
    have : (1 : ℝ) ≤ (C.period p : ℕ) ^ 2 := one_le_pow₀ P1
    nlinarith
  have ε1 : ε ≤ 1 / 2 := by linarith
  have sm : Small (2 * ε) L (2 * n) := by
    unfold Small
    have a1 : 60 * (2 * ε) * ((2 * n : ℕ) : ℝ) ^ 2 ≤ Real.exp (-((C.period p : ℕ) + 8 : ℝ)) := by
      push_cast; rw [nP, ← ηe]
      have : 60 * (2 * ε) * (2 * (((C.period p : ℕ) : ℝ) * D / 4)) ^ 2 = 30 * (C.period p : ℕ) ^ 2 * (ε * (D : ℝ) ^ 2) := by ring
      rw [this]
      have : 0 ≤ ((C.period p : ℕ) : ℝ) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left εη this]
    refine a1.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    have : 0.01 / (L : ℝ) * ((2 * n : ℕ) : ℝ) ≤ (C.period p : ℕ) := by
      push_cast; rw [nP, div_mul_eq_mul_div, div_le_iff₀ L0]
      nlinarith [mul_le_mul_of_nonneg_left DL' P0.le]
    linarith
  -- the descent
  have df := defect_le (tw.near ε0 ε1) (by linarith) L256 DL sm sd (S := n) (b := 2 * n) (c := 2 * n) (d := 2 * n) Ln le_rfl (by omega) le_rfl (by omega)
    le_rfl (by omega) le_rfl
  have qθ : 2 * Real.exp (-((n : ℝ) / (100 * L))) ≤ 2 * θ := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [hθ']; refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have Lk : (L : ℝ) ≤ k * D := by
      have : (L : ℝ) ≤ K * D := by exact_mod_cast LK
      rw [hk]; nlinarith
    rw [hr, nP, le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left Lk P0.le]
  -- the block
  obtain ⟨ι, b, μ, h0, hle, hb⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis
    (block (G := toUGroup g) hβ (hA m)) (block_isCompact hβ (hA m)) (block_isPositive hβ (hA m))
  obtain ⟨sum, cl⟩ := tr hβ m ι b μ hb
  obtain ⟨j, T⟩ := block_trace_of_defect tw ε0 D2 Dn (by positivity) (df.trans qθ) (by linarith) h0 sum m cl
  have hs := (hasSum_block_pow C.haar hβ (hA m) (by omega) b hb).tsum_eq
  rw [hl] at hs ⊢
  rw [← hs]
  refine T.trans (mul_le_mul ?_ (pow_le_pow_left₀ (h0 j) (hle j) _) (pow_nonneg (h0 j) _) (by positivity))
  have : 5 * (2 * θ + 16 * ε) ≤ 15 * θ := by linarith
  have := pow_le_pow_left₀ (by positivity) this 2
  nlinarith

/-- **The strong goal for a group with a double cover by `SU(2)`**, from one box in the flux class zero. `published` is the published theorem together with
its property `PowerInsertions`, a hypothesis here and proved for the published family elsewhere (`FluxSectors.md`).
`seed` is **open**. `bridge` is a sketch on paper. -/
theorem massGapStrongFor_of_seed (κ : DoubleCover g)
    (published : ∃ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C ∧ PowerInsertions C)
    (seed : ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C → ClassSeed κ C)
    (bridge : ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C → ClassBridge κ C) : YangMillsMassGapStrongFor g := by
  obtain ⟨B, C, hC, ins⟩ := published
  exact ⟨B, C, hC.withMassGap_of_pairDecay (pairDecay_of_seed hC.upstream ins κ (seed B C hC) (bridge B C hC))⟩

/-- The case of `SO(3)`. -/
theorem SO3_massGapStrong_of_seed
    (published : ∃ (B : Strong.Maxwell.Reference SO3.group) (C : WilsonFamily SO3.group), Strong.Realizes B C ∧ PowerInsertions C)
    (seed : ∀ (B : Strong.Maxwell.Reference SO3.group) (C : WilsonFamily SO3.group), Strong.Realizes B C → ClassSeed SO3.cover C)
    (bridge : ∀ (B : Strong.Maxwell.Reference SO3.group) (C : WilsonFamily SO3.group), Strong.Realizes B C → ClassBridge SO3.cover C) :
    YangMillsMassGapStrongFor SO3.group := massGapStrongFor_of_seed SO3.cover published seed bridge

end YangMills.FluxSeed

#print axioms YangMills.FluxSeed.pairDecay_of_traces
#print axioms YangMills.FluxSeed.block_trace_of_defect
#print axioms YangMills.FluxSeed.pairDecay_of_seed
#print axioms YangMills.FluxSeed.SO3_massGapStrong_of_seed
