import MassGap.CoverSeedTwist
import MassGap.FluxSeedGap
import MassGap.FluxCoverSUQuot
import MassGap.FluxCoverSUSimple

/-! # Any finite central cover: the strong goal from one box in the flux class zero

**The mass gap is not proved.** This is `FluxSeedGap.lean` for any `FiniteCover`, that is, for fluxes in any finite abelian group. The covering group need not be simply connected. Two inputs are named here.

* `ClassSeed` is **open**. It is the box test for the flux class zero, at one fixed physical size;
* `ClassBridge` is a hypothesis here. `BridgeOp.classBridge` (`BridgeOperatorProof.lean`) proves it for every cover. It is about structure and contains no gap.

Proved:

* `block_trace_of_defect`: one torus, one magnetic block;
* `pairDecay_of_box`: `PairDecay` for **any** functions `Z` of a flux and four sides with a good box (`Seed`) and the structure of a transfer operator (`Bridge`). The numbers `256`, `0.05` and the rate do not
  depend on the group of fluxes;
* `pairDecay_of_seed`, `massGapStrongFor_of_seed`: the case of a cover.

The kernel need not be cyclic. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.CoverSeed
open MeasureTheory Filter Finset BoxBridge
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox YangMills.Ultra YangMills.Defect Clustering
open FluxSeed (tail_sq defect_le exists_top pairDecay_of_traces Short lineLength)
open scoped Topology

attribute [local irreducible] block

variable {g : GaugeGroup} {C : WilsonFamily g} {A : Type} [AddCommGroup A] [Fintype A]

/-! ## Magnetic and electric flux -/

/-- Flux in the three planes without the time axis. -/
def spacePart (m : Fin 3 → A) : Directions → A := fun q => if q.val.2 = timeAxis then 0 else m (Fin.ofNat 3 (q.val.1.val + q.val.2.val - 1))

/-- Flux in the three planes through the time axis, oriented from space to time. -/
def timePart (e : Fin 3 → A) : Directions → A := fun q => if q.val.2 = timeAxis then e (Fin.ofNat 3 q.val.1.val) else 0

/-! ## The two inputs, for any functions of a flux and four sides -/

/-- **One good box.** For large periods and infinitely many spacings there is one torus `2 L × (4 L)³`, with `2 L` between two and `2 K` units of the family, on which the class zero is close to one state:
`3 log |A| + 2 log Z₀(2L; (4L)³) - log Z₀(4L; (4L)³) ≤ 0.05`. The sides in `Z` are half the sides of the torus. -/
def Seed (C : WilsonFamily g) (Z : ℕ → ℕ → (Directions → A) → (Axis → ℕ) → ℝ) : Prop :=
  ∃ K : ℕ, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ L : ℕ, 256 ≤ L ∧ (C.denominator N : ℕ) ≤ L ∧ L ≤ K * (C.denominator N : ℕ) ∧
    Syl.A4 (zeroClass (Z N p)) L (2 * L) (2 * L) (2 * L) ≤ 0.05

/-- **The structure.** At each large period, with an error that vanishes faster than the square of the spacing:

* `Z` has positive spectral forms with characters in all four directions (`Twisted`);
* there are disjoint blocks of slices `B m`, one for each magnetic flux, that miss only configurations outside a rare set;
* the trace of an even power of a block is the sum of `Z` over the electric fluxes. -/
def Bridge (C : WilsonFamily g) (Z : ℕ → ℕ → (Directions → A) → (Axis → ℕ) → ℝ) : Prop :=
  haveI := C.probability
  ∃ G : ∀ N p, Set (Configuration g (side C N p)), (∀ N p, MeasurableSet (G N p)) ∧ PowerRare C G ∧
    ∀ᶠ p : ℕ in atTop, ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∃ ε : ℝ, 0 ≤ ε ∧ ε * ((C.denominator N : ℕ) : ℝ) ^ 2 ≤ η ∧
      Twisted (Z N p) ε (C.denominator N) ((C.period p : ℕ) / 2 * C.denominator N) ∧
      ∃ (B : (Fin 3 → A) → Set (SConfigG (toUGroup g) (Sl (side C N p)))) (hB : ∀ m, MeasurableSet (B m)),
        (Pairwise fun m m' => Disjoint (B m) (B m')) ∧ 1 - ∑ m, mass C.haar (C.beta N p) (B m) ≤ offCore C N p (G N p) ∧
        ∀ (hβ : 0 ≤ C.beta N p) (m : Fin 3 → A) (ι : Type) (b : HilbertBasis ι ℂ (Slice g (side C N p))) (μ : ι → ℝ),
          (∀ i, block (G := toUGroup g) hβ (hB m) (b i) = (μ i : ℂ) • b i) → (∀ t, 2 ≤ t → Summable fun i => μ i ^ t) ∧
          ∀ t, (C.denominator N : ℕ) ≤ t → t ≤ (C.period p : ℕ) / 2 * C.denominator N →
            |∑' i, μ i ^ (2 * t) - ∑ e : Fin 3 → A, Z N p (spacePart m + timePart e)
              (Function.update (fun _ => (C.period p : ℕ) / 2 * C.denominator N) timeAxis t)| ≤
              ε * (wgt A * Z N p 0 (Function.update (fun _ => (C.period p : ℕ) / 2 * C.denominator N) timeAxis t))

/-! ## The reduction -/

/-- **One torus.** The thermal bound for a block, from the defect of the class zero. -/
theorem block_trace_of_defect {Z : (Directions → A) → (Axis → ℕ) → ℝ} {ε : ℝ} {lo n : ℕ} (tw : Twisted Z ε lo (2 * n)) (ε0 : 0 ≤ ε) (l2 : 2 ≤ lo)
    (ln : lo ≤ n) {q : ℝ} (q0 : 0 ≤ q) (hq : Syl.A4 (zeroClass Z) n (2 * n) (2 * n) (2 * n) ≤ q) (small : q + 16 * ε ≤ 1 / 20) {ι : Type} {μ : ι → ℝ}
    (h0 : ∀ i, 0 ≤ μ i) (sm : ∀ t, 2 ≤ t → Summable fun i => μ i ^ t) (m : Fin 3 → A)
    (cl : ∀ t, lo ≤ t → t ≤ 2 * n → |∑' i, μ i ^ (2 * t) - ∑ e : Fin 3 → A, Z (spacePart m + timePart e) (Function.update (fun _ => 2 * n) timeAxis t)| ≤
      ε * (wgt A * Z 0 (Function.update (fun _ => 2 * n) timeAxis t))) :
    ∃ j, ∑' i, μ i ^ (4 * n) ≤ (1 + (5 * (q + 16 * ε)) ^ 2) * μ j ^ (4 * n) := by
  have w0 := wgt_pos (A := A)
  have card : ((Fintype.card (Fin 3 → A) : ℕ) : ℝ) = wgt A := by simp [wgt]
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
  have up : ∑ e : Fin 3 → A, Z (spacePart m + timePart e) (Function.update (fun _ => 2 * n) timeAxis n) ≤
      wgt A * ((1 + 6 * ε) * Z 0 (Function.update (fun _ => 2 * n) timeAxis n)) := by
    refine (sum_le_sum fun e _ => tw.le_zero _ l2 r1).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, card]
  have dn : wgt A * ((1 - 2 * u) * Z 0 fun _ => 2 * n) ≤ ∑ e : Fin 3 → A, Z (spacePart m + timePart e) fun _ => 2 * n := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun e _ => tw.all_close ε0 (spacePart m + timePart e) l2 ln le_rfl q0 hq small)
    rw [sum_const, card_univ, nsmul_eq_mul, card, ← hu]
  have e4 : ∀ i, (μ i ^ 2) ^ (2 * n) = μ i ^ (4 * n) := fun i => by rw [← pow_mul]; congr 1; ring
  have e2 : ∀ (t : ℕ) i, (μ i ^ 2) ^ t = μ i ^ (2 * t) := fun t i => by rw [← pow_mul]
  have hs : ∑' i, μ i ^ (2 * (2 * n)) = ∑' i, μ i ^ (4 * n) := by rw [show 2 * (2 * n) = 4 * n by ring]
  rw [hs] at c2
  obtain ⟨X, hX⟩ : ∃ X, X = wgt A * Z 0 fun _ => 2 * n := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = wgt A * Z 0 (Function.update (fun _ => 2 * n) timeAxis n) := ⟨_, rfl⟩
  have x0 : 0 < X := by rw [hX]; exact mul_pos w0 p2
  have y0 : 0 < Y := by rw [hY]; exact mul_pos w0 p1
  rw [show wgt A * ((1 + 6 * ε) * Z 0 (Function.update (fun _ => 2 * n) timeAxis n)) = (1 + 6 * ε) * Y by rw [hY]; ring] at up
  rw [show wgt A * ((1 - 2 * u) * Z 0 fun _ => 2 * n) = (1 - 2 * u) * X by rw [hX]; ring] at dn
  rw [← hY] at c1
  rw [← hX] at c2
  have pos : 0 < ∑' i, μ i ^ (4 * n) := by nlinarith
  obtain ⟨j, top, jp⟩ := exists_top h0 (by omega) (sm (4 * n) (by omega)) pos
  have hq' : 2 * Real.log (wgt A * Z 0 (Function.update (fun _ => 2 * n) timeAxis n)) - Real.log (wgt A * Z 0 fun _ => 2 * n) ≤ q := by
    have a := tw.update_eq (fun _ => 2 * n) timeAxis n
    have b := tw.update_eq (fun _ => 2 * n) timeAxis (2 * n)
    rw [show Function.update (fun _ : Axis => 2 * n) timeAxis (2 * n) = fun _ => 2 * n from Function.update_eq_self timeAxis _] at b
    rw [a, b]; exact hq
  rw [← hX, ← hY] at hq'
  have T := tail_sq (μ := fun i => μ i ^ 2) (j0 := j) (fun i => pow_nonneg (h0 i) 2) (fun i => pow_le_pow_left₀ (h0 i) (top i) 2) (pow_pos jp 2)
    (fun t ht => by simp_rw [e2]; exact sm _ (by omega)) (by omega : 2 ≤ n) (α := 7 * ε) (β := 2 * u + ε) y0 x0
    (by linarith) (by linarith) (by linarith) (by simp_rw [e2]; linarith) (by simp_rw [e4]; linarith) hq' (by linarith)
  simp_rw [e4] at T
  refine ⟨j, T.trans (le_of_eq ?_)⟩
  rw [hu]; ring

set_option maxHeartbeats 1000000 in
/-- **`PairDecay` from one good box of the class zero**, for any functions `Z` with the structure `Bridge`. The rate is `1 / (400 (K + 1))` for a seed of size `K` units. It does not
depend on `A`. -/
theorem pairDecay_of_box (real : Upstream.Realizes C) (ins : PowerInsertions C) {Z : ℕ → ℕ → (Directions → A) → (Axis → ℕ) → ℝ} (seed : Seed C Z)
    (bridge : Bridge C Z) :
    ∃ r : ℝ, 0 < r ∧ C.PairDecay r := by
  haveI := C.probability; haveI := C.invariantHaar
  obtain ⟨K, seed⟩ := seed
  obtain ⟨G, hG, rare, bridge⟩ := bridge
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (K : ℝ) + 1 := ⟨_, rfl⟩
  have k1 : 1 ≤ k := by rw [hk]; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (400 * k) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; linarith
  refine ⟨r, r0, pairDecay_of_traces (M := Fin 3 → A) real hG (coreRare_of_power ins rare) r0 ?_⟩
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
  rintro N ⟨⟨L, L256, DL, LK, sd⟩, ⟨ε, ε0, εη, tw, B, hB, dj, unc, tr⟩, D2⟩
  refine ⟨B, hB, dj, unc, fun hβ m => ?_⟩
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
  have sm : FluxSeed.Small (2 * ε) L (2 * n) := by
    unfold FluxSeed.Small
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
    (block (G := toUGroup g) hβ (hB m)) (block_isCompact hβ (hB m)) (block_isPositive hβ (hB m))
  obtain ⟨sum, cl⟩ := tr hβ m ι b μ hb
  obtain ⟨j, T⟩ := block_trace_of_defect tw ε0 D2 Dn (by positivity) (df.trans qθ) (by linarith) h0 sum m cl
  have hs := (hasSum_block_pow C.haar hβ (hB m) (by omega) b hb).tsum_eq
  rw [hl] at hs ⊢
  rw [← hs]
  refine T.trans (mul_le_mul ?_ (pow_le_pow_left₀ (h0 j) (hle j) _) (pow_nonneg (h0 j) _) (by positivity))
  have : 5 * (2 * θ + 16 * ε) ≤ 15 * θ := by linarith
  have := pow_le_pow_left₀ (by positivity) this 2
  nlinarith

/-! ## The flux classes of a cover, on a torus with four different sides -/

section Classes
attribute [local instance] FluxCover.imageMetric
variable {L : Axis → ℕ+} (κ : FiniteCover g)

/-- The plaquette of a lifted configuration, first along the smaller axis. -/
def liftPlaq (u : BoxSite L × Axis → κ.H.image) (p : BoxSite L × Directions) : κ.H.image :=
  u (p.1, p.2.val.1) * (u (p.1 + Pi.single p.2.val.1 1, p.2.val.2) * ((u (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ * (u (p.1, p.2.val.2))⁻¹))

/-- The standard sheet of flux `φ`: in the planes of direction `q` it is the plaquette at the corner. -/
def sheet (φ : Directions → A) (p : BoxSite L × Directions) : A := open Classical in if p.1 p.2.val.1 = 0 ∧ p.1 p.2.val.2 = 0 then φ p.2 else 0

/-- The plaquettes that are not near the central element of the sheet. The radius is a sixth of the separation of the kernel, so that six such plaquettes around a cube determine a sum in the kernel. -/
def wrong (φ : Directions → κ.Z) (u : BoxSite L × Axis → κ.H.image) : Set (BoxSite L × Directions) :=
  {p | FiniteCover.sep κ / 6 ≤ dist (liftPlaq κ u p) (κ.ι (sheet φ p))}

/-- **The flux class `φ`**, for configurations with short monopole lines: some lift is near the sheet up to short pieces. -/
def classSet (r : ℕ) (φ : Directions → κ.Z) : Set (BoxConfiguration g L) :=
  {U | ∃ u : BoxSite L × Axis → κ.H.image, (∀ e, κ.π (u e) = U e) ∧ Short r (wrong κ φ u)}

/-- The partition function of a flux class. -/
def classZ (haar : Measure g.image) (β : ℝ) (r : ℕ) (φ : Directions → κ.Z) (L : Axis → ℕ+) : ℝ :=
  ∫ U : BoxConfiguration g L, (classSet κ r φ).indicator (fun U => Real.exp (-β * boxEnergy U)) U ∂(Measure.pi fun _ => haar)

theorem classZ_nonneg (haar : Measure g.image) (β : ℝ) (r : ℕ) (φ : Directions → κ.Z) (L : Axis → ℕ+) : 0 ≤ classZ κ haar β r φ L :=
  integral_nonneg fun U => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) U

end Classes

/-- The class partition functions of the family. The torus has the sides `2 s i`. -/
def famZ (κ : FiniteCover g) (C : WilsonFamily g) (N p : ℕ) (φ : Directions → κ.Z) (s : Axis → ℕ) : ℝ :=
  classZ κ C.haar (C.beta N p) (lineLength C N) φ fun i => Nat.toPNat' (2 * s i)

/-- **OPEN. The box test for the flux class zero** of a cover, at one fixed physical size. -/
def ClassSeed (κ : FiniteCover g) (C : WilsonFamily g) : Prop := Seed C (famZ κ C)

/-- **Proved in `BridgeOperatorProof.lean`** (`BridgeOp.classBridge`). The class partition functions have the structure of a transfer operator. -/
def ClassBridge (κ : FiniteCover g) (C : WilsonFamily g) : Prop := Bridge C (famZ κ C)

/-- **`PairDecay` for a group with a finite central cover.** `seed` is **open**, `bridge` is `BridgeOp.classBridge`. -/
theorem pairDecay_of_seed (real : Upstream.Realizes C) (ins : PowerInsertions C) (κ : FiniteCover g) (seed : ClassSeed κ C) (bridge : ClassBridge κ C) :
    ∃ r : ℝ, 0 < r ∧ C.PairDecay r := pairDecay_of_box real ins seed bridge

/-- **The strong goal for a group with a finite central cover**, from one box in the flux class zero. `published` is the published theorem together with its property `PowerInsertions`. `seed` is **open**.
`bridge` is `BridgeOp.classBridge`. -/
theorem massGapStrongFor_of_seed (κ : FiniteCover g)
    (published : ∃ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C ∧ PowerInsertions C)
    (seed : ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C → PowerInsertions C → ClassSeed κ C)
    (bridge : ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C → PowerInsertions C → ClassBridge κ C) : YangMillsMassGapStrongFor g := by
  obtain ⟨B, C, hC, ins⟩ := published
  exact ⟨B, C, hC.withMassGap_of_pairDecay (pairDecay_of_seed hC.upstream ins κ (seed B C hC ins) (bridge B C hC ins))⟩

/-! ## The cover of a group by itself -/

/-- The partition function of the configurations whose large plaquettes form short pieces only. Large means at distance at least `δ` from `1`. -/
def shortZ (haar : Measure g.image) (β δ : ℝ) (r : ℕ) (L : Axis → ℕ+) : ℝ :=
  open FluxCover in ∫ U : BoxConfiguration g L, {U : BoxConfiguration g L | Short r {p | letI := imageMetric g; δ ≤ dist (boxPlaquette U p.1 p.2.val.1 p.2.val.2) 1}}.indicator
    (fun U => Real.exp (-β * boxEnergy U)) U ∂(Measure.pi fun _ => haar)

theorem classZ_refl (haar : Measure g.image) (β : ℝ) (r : ℕ) (L : Axis → ℕ+) :
    classZ (FiniteCover.refl g) haar β r 0 L = shortZ haar β (FiniteCover.sep (FiniteCover.refl g) / 6) r L := by
  have h : classSet (L := L) (FiniteCover.refl g) r 0 =
      {U | Short r {p | letI := FluxCover.imageMetric g; FiniteCover.sep (FiniteCover.refl g) / 6 ≤ dist (boxPlaquette U p.1 p.2.val.1 p.2.val.2) 1}} := by
    ext U
    exact ⟨fun ⟨u, hu, hs⟩ => by obtain rfl : u = U := funext hu; exact hs, fun hs => ⟨U, fun _ => rfl, hs⟩⟩
  unfold classZ shortZ
  rw [h]

/-- **What `ClassSeed` says for the cover of `g` by itself**: `2 log Z(2L; (4L)³) - log Z(4L; (4L)³) ≤ 0.05`, where `Z` counts only the configurations with short defects (`shortZ`).
There is one flux class and its weight is `1`.

This is the box test of `SeedAlongCouplings` with side `2 L`, with `0.05` in place of `0.058`, with a lower bound on `L` in physical units, and without the configurations with long defects.
The two statements are equivalent: `Uniform.classSeed_iff_seedAlongCouplings` in `UniformReferee.lean`. The radius `sep / 6` of a large plaquette is some fixed positive number.
For the trivial kernel nothing more is known about it, and its value makes no difference. -/
theorem classSeed_refl_iff (C : WilsonFamily g) : ClassSeed (FiniteCover.refl g) C ↔
    ∃ K : ℕ, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ L : ℕ, 256 ≤ L ∧ (C.denominator N : ℕ) ≤ L ∧ L ≤ K * (C.denominator N : ℕ) ∧
      2 * Real.log (shortZ C.haar (C.beta N p) (FiniteCover.sep (FiniteCover.refl g) / 6) (lineLength C N) ![Nat.toPNat' (2 * L), Nat.toPNat' (4 * L), Nat.toPNat' (4 * L), Nat.toPNat' (4 * L)]) -
        Real.log (shortZ C.haar (C.beta N p) (FiniteCover.sep (FiniteCover.refl g) / 6) (lineLength C N) ![Nat.toPNat' (4 * L), Nat.toPNat' (4 * L), Nat.toPNat' (4 * L), Nat.toPNat' (4 * L)]) ≤ 0.05 := by
  have w : wgt (FiniteCover.refl g).Z = 1 := by
    have : Fintype.card (FiniteCover.refl g).Z = 1 := Fintype.card_eq_one_iff.2 ⟨(), fun _ => rfl⟩
    rw [wgt, this]; norm_num
  have e : ∀ N p t L : ℕ, zeroClass (famZ (FiniteCover.refl g) C N p) t (2 * L) (2 * L) (2 * L) =
      shortZ C.haar (C.beta N p) (FiniteCover.sep (FiniteCover.refl g) / 6) (lineLength C N) ![Nat.toPNat' (2 * t), Nat.toPNat' (4 * L), Nat.toPNat' (4 * L), Nat.toPNat' (4 * L)] := fun N p t L => by
    rw [zeroClass, w, one_mul, famZ, classZ_refl]
    congr 1
    funext i
    have h : 2 * (2 * L) = 4 * L := by ring
    fin_cases i
    · rfl
    all_goals exact congrArg Nat.toPNat' h
  unfold ClassSeed Seed Syl.A4 Syl.Af
  simp only [e, show ∀ L : ℕ, 2 * (2 * L) = 4 * L from fun L => by ring]

/-- The case of `SU(N) / Z_N`, `N = n + 2`. The cover is proved. -/
theorem PSU_massGapStrong_of_seed (n : ℕ)
    (published : ∃ (B : Strong.Maxwell.Reference (FluxCover.SUn.PSU n)) (C : WilsonFamily (FluxCover.SUn.PSU n)), Strong.Realizes B C ∧ PowerInsertions C)
    (seed : ∀ (B : Strong.Maxwell.Reference (FluxCover.SUn.PSU n)) (C : WilsonFamily (FluxCover.SUn.PSU n)), Strong.Realizes B C → PowerInsertions C →
      ClassSeed (FluxCover.SUn.PSU.fluxCover n) C)
    (bridge : ∀ (B : Strong.Maxwell.Reference (FluxCover.SUn.PSU n)) (C : WilsonFamily (FluxCover.SUn.PSU n)), Strong.Realizes B C → PowerInsertions C →
      ClassBridge (FluxCover.SUn.PSU.fluxCover n) C) : YangMillsMassGapStrongFor (FluxCover.SUn.PSU n) :=
  massGapStrongFor_of_seed _ published seed bridge

end YangMills.CoverSeed

#print axioms YangMills.CoverSeed.block_trace_of_defect
#print axioms YangMills.CoverSeed.pairDecay_of_box
#print axioms YangMills.CoverSeed.massGapStrongFor_of_seed
#print axioms YangMills.CoverSeed.classSeed_refl_iff
#print axioms YangMills.CoverSeed.PSU_massGapStrong_of_seed
