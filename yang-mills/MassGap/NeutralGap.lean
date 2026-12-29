import MassGap.NeutralCoarse

/-! # `PairDecay` from one box, for some subgroup of the fluxes

**The mass gap is not proved.** `NeutralSeed` is **open**.

`NeutralSeed` asks for one torus of fixed physical size and **some** subgroup `B` of the fluxes, such that the sum of `Z` over all fluxes in `B` is close to one state:
`3 log |A ⧸ B| + 2 log Z_B(2L; (4L)³) - log Z_B(4L; (4L)³) ≤ 0.05`. The subgroup may change with the period and the spacing.

* `B = 0` is the clause `Seed` of `CoverSeedGap.lean` (`neutralSeed_of_seed`). It asks for a gap and for confinement;
* `B = A` asks for a gap, one vacuum and heavy magnetic fluxes. The electric fluxes may all have the same energy.

`pairDecay_of_neutral`: this is enough for `PairDecay`. The block clause of `Bridge` is used in another way than in `pairDecay_of_box`: the slices with magnetic fluxes that agree modulo `B` form **one** block.
A single magnetic block can have many light states, or none that matters, and only the union is controlled. The configurations that pass from one part of the union to another are rare by the clause on the masses. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.CoverSeed.Neutral
open MeasureTheory Filter Finset BoxBridge
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox YangMills.Ultra YangMills.Defect Clustering
open FluxSeed (defect_le pairDecay_of_traces)
open scoped Topology

variable {A : Type} [AddCommGroup A] [Fintype A]

/-! ## Magnetic and electric parts of a sum -/

section Parts

theorem time_idx : ∀ i : Fin 3, Fin.ofNat 3 (i.castSucc : Axis).val = i := by decide
def timeDir (i : Fin 3) : Directions := ⟨(i.castSucc, timeAxis), Fin.castSucc_lt_last i⟩
def spaceDir : Fin 3 → Directions := ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩]
theorem timeDir_of : ∀ q : Directions, q.val.2 = timeAxis → timeDir (Fin.ofNat 3 q.val.1.val) = q := by decide
theorem spaceDir_ne : ∀ i, (spaceDir i).val.2 ≠ timeAxis := by decide
theorem spaceDir_idx : ∀ i, Fin.ofNat 3 ((spaceDir i).val.1.val + (spaceDir i).val.2.val - 1) = i := by decide
theorem spaceDir_of : ∀ q : Directions, q.val.2 ≠ timeAxis → spaceDir (Fin.ofNat 3 (q.val.1.val + q.val.2.val - 1)) = q := by decide

/-- A flux is a magnetic and an electric part. -/
def parts (G : Type) [AddCommGroup G] : (Fin 3 → G) × (Fin 3 → G) ≃ (Directions → G) where
  toFun x := spacePart x.1 + timePart x.2
  invFun φ := (fun i => φ (spaceDir i), fun i => φ (timeDir i))
  left_inv x := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [Pi.add_apply, spacePart, timePart, if_neg (spaceDir_ne i), spaceDir_idx, add_zero]
    · simp only [Pi.add_apply, spacePart, timePart, timeDir, if_true, time_idx, zero_add]
  right_inv φ := funext fun q => by
    by_cases hq : q.val.2 = timeAxis
    · simp only [Pi.add_apply, spacePart, timePart, if_pos hq, zero_add, timeDir_of q hq]
    · simp only [Pi.add_apply, spacePart, timePart, if_neg hq, add_zero, spaceDir_of q hq]

variable (B : AddSubgroup A)

/-- Three fluxes modulo `B`. -/
def red3 (m : Fin 3 → A) : Fin 3 → A ⧸ B := fun i => (m i : A ⧸ B)

theorem red_parts (m e : Fin 3 → A) : red B (spacePart m + timePart e) = spacePart (red3 B m) + timePart (red3 B e) := by
  funext q
  by_cases hq : q.val.2 = timeAxis
  · simp only [red, red3, Pi.add_apply, spacePart, timePart, if_pos hq, zero_add]
  · simp only [red, red3, Pi.add_apply, spacePart, timePart, if_neg hq, add_zero]

theorem sum_parts {G : Type} [AddCommGroup G] [Fintype G] (f : (Directions → G) → ℝ) : ∑ φ, f φ = ∑ m : Fin 3 → G, ∑ e : Fin 3 → G, f (spacePart m + timePart e) := by
  rw [← (parts G).sum_comp, Fintype.sum_prod_type]; rfl

/-- The electric sum for a magnetic flux modulo `B` is the sum over all magnetic fluxes above it. -/
theorem coarse_parts (Z : (Directions → A) → (Axis → ℕ) → ℝ) (M : Fin 3 → A ⧸ B) (s : Axis → ℕ) : open Classical in
    ∑ E : Fin 3 → A ⧸ B, coarse B Z (spacePart M + timePart E) s = ∑ m ∈ univ.filter (fun m => red3 B m = M), ∑ e : Fin 3 → A, Z (spacePart m + timePart e) s := by
  classical
  have inj : ∀ (m e : Fin 3 → A) (E : Fin 3 → A ⧸ B), red B (spacePart m + timePart e) = spacePart M + timePart E ↔ red3 B m = M ∧ red3 B e = E := fun m e E => by
    rw [red_parts]
    exact ((parts (A ⧸ B)).injective.eq_iff (a := (red3 B m, red3 B e)) (b := (M, E))).trans Prod.ext_iff
  unfold coarse
  simp_rw [sum_parts, inj]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  by_cases h : red3 B m = M
  · simp [h]
  · simp [h]

theorem coarse_sum (Z : (Directions → A) → (Axis → ℕ) → ℝ) (s : Axis → ℕ) : ∑ ψ, coarse B Z ψ s = ∑ φ, Z φ s := by
  classical
  unfold coarse
  rw [sum_comm]; simp

end Parts

/-! ## One torus -/

theorem card_flux : (Fintype.card (Directions → A) : ℝ) = wgt A * wgt A := by
  rw [← Fintype.card_congr (parts A), Fintype.card_prod]; simp [wgt]

theorem one_le_wgt : 1 ≤ wgt A := one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := A))

theorem wgt_quot_le (B : AddSubgroup A) : wgt (A ⧸ B) ≤ wgt A := by
  rw [wgt_quot B 0]
  exact le_mul_of_one_le_left wgt_pos.le (by exact_mod_cast Fintype.card_pos (α := thr B 0))

theorem card_red3 (B : AddSubgroup A) (M : Fin 3 → A ⧸ B) : open Classical in ((univ.filter fun m : Fin 3 → A => red3 B m = M).card : ℝ) ≤ wgt A := by
  classical
  have : (univ.filter fun m : Fin 3 → A => red3 B m = M).card ≤ Fintype.card (Fin 3 → A) := card_le_univ _
  calc _ ≤ ((Fintype.card (Fin 3 → A) : ℕ) : ℝ) := by exact_mod_cast this
    _ = wgt A := by simp [wgt]

set_option maxHeartbeats 1000000 in
/-- **One torus.** The magnetic blocks above one flux modulo `B` have one light state together, and together they carry a fixed part of the whole trace. -/
theorem union_trace_of_defect {Z : (Directions → A) → (Axis → ℕ) → ℝ} {ε ε' : ℝ} {lo n : ℕ} (B : AddSubgroup A) (tw : Twisted Z ε lo (2 * n)) (ε0 : 0 ≤ ε)
    (tw' : Twisted (coarse B Z) ε' lo (2 * n)) (hε : Fintype.card (Directions → A) * ε ≤ ε') (l2 : 2 ≤ lo) (ln : lo ≤ n) {q : ℝ} (q0 : 0 ≤ q)
    (hq : Syl.A4 (zeroClass (coarse B Z)) n (2 * n) (2 * n) (2 * n) ≤ q) (small : q + 16 * ε' ≤ 1 / 20) {ι : (Fin 3 → A) → Type} {μ : ∀ m, ι m → ℝ}
    (h0 : ∀ m i, 0 ≤ μ m i) (sm : ∀ m t, 2 ≤ t → Summable fun i => μ m i ^ t)
    (cl : ∀ m t, lo ≤ t → t ≤ 2 * n → |∑' i, μ m i ^ (2 * t) - ∑ e : Fin 3 → A, Z (spacePart m + timePart e) (Function.update (fun _ => 2 * n) timeAxis t)| ≤
      ε * (wgt A * Z 0 (Function.update (fun _ => 2 * n) timeAxis t))) (M : Fin 3 → A ⧸ B) : open Classical in
    (∃ m, red3 B m = M ∧ ∃ j, ∑ m ∈ univ.filter (fun m => red3 B m = M), ∑' i, μ m i ^ (4 * n) ≤ (1 + (5 * (q + 16 * ε')) ^ 2) * μ m j ^ (4 * n)) ∧
      ∑ m, ∑' i, μ m i ^ (4 * n) ≤ 4 * wgt A * ∑ m ∈ univ.filter (fun m => red3 B m = M), ∑' i, μ m i ^ (4 * n) := by
  classical
  have w0 := wgt_pos (A := A)
  have w1 := one_le_wgt (A := A)
  have v0 := wgt_pos (A := A ⧸ B)
  have v1 := one_le_wgt (A := A ⧸ B)
  have vw := wgt_quot_le B
  have ε'0 : 0 ≤ ε' := (by positivity : (0 : ℝ) ≤ Fintype.card (Directions → A) * ε).trans hε
  rw [card_flux] at hε
  have cq : ((Fintype.card (Fin 3 → A ⧸ B) : ℕ) : ℝ) = wgt (A ⧸ B) := by simp [wgt]
  have ca : ((Fintype.card (Fin 3 → A) : ℕ) : ℝ) = wgt A := by simp [wgt]
  -- the sums over an upper part
  let S : Type := {m : Fin 3 → A // red3 B m = M}
  have sub : ∀ f : (Fin 3 → A) → ℝ, ∑ m ∈ univ.filter (fun m => red3 B m = M), f m = ∑ m : S, f m.1 := fun f => Finset.sum_subtype _ (fun m => by simp) f
  have tr : ∀ t, 2 ≤ t → HasSum (fun x : Σ m : S, ι m.1 => μ x.1.1 x.2 ^ t) (∑ m : S, ∑' i, μ m.1 i ^ t) := fun t ht => hasSum_sigma_fin fun m => (sm m.1 t ht).hasSum
  have cl' : ∀ t, lo ≤ t → t ≤ 2 * n → |∑' x : Σ m : S, ι m.1, μ x.1.1 x.2 ^ (2 * t) - ∑ E : Fin 3 → A ⧸ B, coarse B Z (spacePart M + timePart E) (Function.update (fun _ => 2 * n) timeAxis t)| ≤
      ε' * (wgt (A ⧸ B) * coarse B Z 0 (Function.update (fun _ => 2 * n) timeAxis t)) := fun t t1 t2 => by
    have z1 := le_coarse (B := B) tw.nonneg 0 (Function.update (fun _ => 2 * n) timeAxis t)
    have z0 := tw.nonneg 0 (Function.update (fun _ => 2 * n) timeAxis t)
    have cS : ((Fintype.card S : ℕ) : ℝ) ≤ wgt A := by
      have := card_red3 B M
      rwa [← Fintype.card_subtype] at this
    rw [(tr (2 * t) (by omega)).tsum_eq, coarse_parts, sub, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m _ => cl m.1 t t1 t2).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    calc (Fintype.card S : ℝ) * (ε * (wgt A * Z 0 (Function.update (fun _ => 2 * n) timeAxis t)))
        ≤ wgt A * (ε * (wgt A * Z 0 (Function.update (fun _ => 2 * n) timeAxis t))) := mul_le_mul_of_nonneg_right cS (by positivity)
      _ = wgt A * wgt A * ε * Z 0 (Function.update (fun _ => 2 * n) timeAxis t) := by ring
      _ ≤ ε' * (coarse B Z 0 (Function.update (fun _ => 2 * n) timeAxis t)) := mul_le_mul hε z1 z0 ε'0
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (z0.trans z1) v1) ε'0
  constructor
  · obtain ⟨⟨m, j⟩, hj⟩ := block_trace_of_defect tw' ε'0 l2 ln q0 hq small (μ := fun x : Σ m : S, ι m.1 => μ x.1.1 x.2) (fun x => h0 _ _) (fun t ht => (tr t ht).summable) M cl'
    refine ⟨m.1, m.2, j, ?_⟩
    rw [sub, ← (tr (4 * n) (by omega)).tsum_eq]; exact hj
  · have up : Function.update (fun _ : Axis => 2 * n) timeAxis (2 * n) = fun _ => 2 * n := Function.update_eq_self timeAxis _
    have c1 := abs_le.1 (cl' (2 * n) (by omega) le_rfl)
    have c2 := fun m => (abs_le.1 (cl m (2 * n) (by omega) le_rfl)).2
    rw [up, show 2 * (2 * n) = 4 * n by ring, (tr (4 * n) (by omega)).tsum_eq, ← sub fun m => ∑' i, μ m i ^ (4 * n)] at c1
    simp only [up, show 2 * (2 * n) = 4 * n by ring] at c2
    have r2 : ∀ i : Axis, lo ≤ (fun _ : Axis => 2 * n) i ∧ (fun _ : Axis => 2 * n) i ≤ 2 * n := fun _ => ⟨by dsimp only; omega, le_rfl⟩
    have z0 := tw.nonneg 0 fun _ => 2 * n
    have z1 := le_coarse (B := B) tw.nonneg 0 fun _ => 2 * n
    have z2 := tw'.pos _ r2
    obtain ⟨X, hX⟩ : ∃ X, X = coarse B Z 0 fun _ => 2 * n := ⟨_, rfl⟩
    rw [show red B (0 : Directions → A) = 0 from rfl] at z1
    rw [← hX] at c1 z1 z2
    have low : wgt (A ⧸ B) * ((1 - 2 * (q + 16 * ε')) * X) ≤ ∑ E : Fin 3 → A ⧸ B, coarse B Z (spacePart M + timePart E) fun _ => 2 * n := by
      refine le_trans (le_of_eq ?_) (sum_le_sum fun E _ => tw'.all_close ε'0 (spacePart M + timePart E) l2 ln le_rfl q0 hq small)
      rw [sum_const, card_univ, nsmul_eq_mul, cq, hX]
    have T : 1 / 2 * (wgt (A ⧸ B) * X) ≤ ∑ m ∈ univ.filter (fun m => red3 B m = M), ∑' i, μ m i ^ (4 * n) := by
      have : 0 < wgt (A ⧸ B) * X := mul_pos v0 z2
      nlinarith [c1.1]
    have tot : ∑ m, ∑' i, μ m i ^ (4 * n) ≤ wgt (A ⧸ B) * wgt (A ⧸ B) * ((1 + 6 * ε') * X) + ε' * X := by
      have a1 : ∑ m, ∑' i, μ m i ^ (4 * n) ≤ ∑ m : Fin 3 → A, (∑ e : Fin 3 → A, Z (spacePart m + timePart e) (fun _ => 2 * n) + ε * (wgt A * Z 0 fun _ => 2 * n)) :=
        sum_le_sum fun m _ => by linarith [c2 m]
      rw [sum_add_distrib, ← sum_parts fun φ => Z φ fun _ => 2 * n, ← coarse_sum B, sum_const, card_univ, nsmul_eq_mul, ca] at a1
      have a2 : ∑ ψ, coarse B Z ψ (fun _ => 2 * n) ≤ wgt (A ⧸ B) * wgt (A ⧸ B) * ((1 + 6 * ε') * X) := by
        refine (sum_le_sum fun ψ _ => tw'.le_zero ψ l2 r2).trans (le_of_eq ?_)
        rw [sum_const, card_univ, nsmul_eq_mul, card_flux, hX]
      have a3 : wgt A * (ε * (wgt A * Z 0 fun _ => 2 * n)) ≤ ε' * X := by
        calc _ = wgt A * wgt A * ε * Z 0 (fun _ => 2 * n) := by ring
          _ ≤ _ := mul_le_mul hε z1 z0 ε'0
      linarith
    refine tot.trans (le_trans ?_ (mul_le_mul_of_nonneg_left T (by positivity)))
    have e1 : ε' ≤ 1 / 320 := by linarith
    have b1 : wgt (A ⧸ B) * wgt (A ⧸ B) ≤ wgt A * wgt (A ⧸ B) := mul_le_mul_of_nonneg_right vw v0.le
    have b2 : 1 ≤ wgt A * wgt (A ⧸ B) := one_le_mul_of_one_le_of_one_le w1 v1
    have b3 := mul_le_mul_of_nonneg_right b1 (show 0 ≤ (1 + 6 * ε') * X by positivity)
    have b4 := mul_le_mul_of_nonneg_right b2 (show 0 ≤ ε' * X by positivity)
    have b5 : 0 < wgt A * wgt (A ⧸ B) * X := by positivity
    nlinarith

/-! ## Unions of blocks -/

section Blocks
variable {g : GaugeGroup} {l : ℕ+}

theorem norm_proj_le {E : Set (SConfigG (toUGroup g) (Sl l))} (hE : MeasurableSet E) (f : Slice g l) : ‖proj hE f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [proj_coe hE f] with x hx
  rw [hx]; exact norm_indicator_le_norm_self _ _

/-- A larger set of slices gives a larger block. -/
theorem norm_block_mono {β : ℝ} (hβ : 0 ≤ β) {E F : Set (SConfigG (toUGroup g) (Sl l))} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    ‖block (G := toUGroup g) hβ hE‖ ≤ ‖block (G := toUGroup g) hβ hF‖ := by
  have p1 : ∀ f : Slice g l, proj hF (proj hE f) = proj hE f := fun f => Lp.ext (by
    filter_upwards [proj_coe hF (proj hE f), proj_coe hE f] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ F
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, h2, Set.indicator_of_notMem fun h' => hx (h h')])
  have p2 : ∀ f : Slice g l, proj hE (proj hF f) = proj hE f := fun f => Lp.ext (by
    filter_upwards [proj_coe hE (proj hF f), proj_coe hF f, proj_coe hE f] with x h1 h2 h3
    rw [h1, h3]
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2, Set.indicator_of_mem (h hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx])
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  have e : block (G := toUGroup g) hβ hE f = proj hE (block (G := toUGroup g) hβ hF (proj hE f)) := by
    rw [block_eq, block_eq]
    simp only [ContinuousLinearMap.comp_apply, p1, p2]
  rw [e]
  exact (norm_proj_le hE _).trans ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (norm_proj_le hE f) (norm_nonneg _)))

variable (haar : Measure g.image) [IsProbabilityMeasure haar] {M : Type} [Fintype M] {E : M → Set (SConfigG (toUGroup g) (Sl l))}

theorem sum_mass (β : ℝ) (hE : ∀ m, MeasurableSet (E m)) (dj : Pairwise fun m m' => Disjoint (E m) (E m')) (S : Finset M) :
    ∑ m ∈ S, mass haar β (E m) = (wilsonLaw g l β haar).real (⋃ m ∈ S, allIn (g := g) (l := l) (E m)) := by
  haveI := YangMills.Sanity.wilsonLaw_isProbability l β haar
  exact (measureReal_biUnion_finset (fun m _ m' _ h => allIn_disjoint dj h) fun m _ => measurableSet_allIn (hE m)).symm

/-- The parts have at most the mass of the union. -/
theorem sum_mass_le (β : ℝ) (hE : ∀ m, MeasurableSet (E m)) (dj : Pairwise fun m m' => Disjoint (E m) (E m')) (S : Finset M) :
    ∑ m ∈ S, mass haar β (E m) ≤ mass haar β (⋃ m ∈ S, E m) := by
  haveI := YangMills.Sanity.wilsonLaw_isProbability l β haar
  rw [sum_mass haar β hE dj]
  refine measureReal_mono (Set.iUnion₂_subset fun m hm V hV t => Set.mem_biUnion hm (hV t)) (measure_ne_top _ _)

/-- The union has at most the mass of its parts and the mass outside all blocks. -/
theorem mass_union_le (β : ℝ) (hE : ∀ m, MeasurableSet (E m)) (dj : Pairwise fun m m' => Disjoint (E m) (E m')) (S : Finset M) :
    mass haar β (⋃ m ∈ S, E m) ≤ ∑ m ∈ S, mass haar β (E m) + (1 - ∑ m, mass haar β (E m)) := by
  classical
  haveI := YangMills.Sanity.wilsonLaw_isProbability l β haar
  have hU : MeasurableSet (⋃ m ∈ S, E m) := Finset.measurableSet_biUnion _ fun m _ => hE m
  have d : Disjoint (allIn (g := g) (l := l) (⋃ m ∈ S, E m)) (⋃ m ∈ Sᶜ, allIn (g := g) (l := l) (E m)) := by
    refine Set.disjoint_left.2 fun V h1 h2 => ?_
    obtain ⟨m', hm', h2⟩ := Set.mem_iUnion₂.1 h2
    obtain ⟨m, hm, h1⟩ := Set.mem_iUnion₂.1 (h1 0)
    have ne : m ≠ m' := fun e => (Finset.mem_compl.1 hm') (e ▸ hm)
    exact Set.disjoint_left.1 (dj ne) h1 (h2 0)
  have a := measureReal_union (μ := wilsonLaw g l β haar) d (Finset.measurableSet_biUnion _ fun m _ => measurableSet_allIn (hE m)) (measure_ne_top _ _) (measure_ne_top _ _)
  rw [← sum_mass haar β hE dj] at a
  have b : (wilsonLaw g l β haar).real (allIn (g := g) (l := l) (⋃ m ∈ S, E m) ∪ ⋃ m ∈ Sᶜ, allIn (g := g) (l := l) (E m)) ≤ 1 := measureReal_le_one
  have c := sum_add_sum_compl S fun m => mass haar β (E m)
  have e : mass haar β (⋃ m ∈ S, E m) = (wilsonLaw g l β haar).real (allIn (g := g) (l := l) (⋃ m ∈ S, E m)) := rfl
  linarith

end Blocks

/-! ## The clause and the theorem -/

variable {g : GaugeGroup} {C : WilsonFamily g}

/-- **OPEN. One good box, for some subgroup of the fluxes.** For large periods and infinitely many spacings there are one torus `2 L × (4 L)³`, with `2 L` between two and `2 K` units of the family, and a subgroup `B`,
such that the sum of `Z` over the fluxes in `B` is close to one state. With `B = 0` this is `Seed`. -/
def NeutralSeed (C : WilsonFamily g) (Z : ℕ → ℕ → (Directions → A) → (Axis → ℕ) → ℝ) : Prop :=
  ∃ K : ℕ, ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ (B : AddSubgroup A) (L : ℕ), 256 ≤ L ∧ (C.denominator N : ℕ) ≤ L ∧ L ≤ K * (C.denominator N : ℕ) ∧
    Syl.A4 (zeroClass (coarse B (Z N p))) L (2 * L) (2 * L) (2 * L) ≤ 0.05

/-- **The new clause follows from the old one**, with `B = 0`. -/
theorem neutralSeed_of_seed {Z : ℕ → ℕ → (Directions → A) → (Axis → ℕ) → ℝ} (h : Seed C Z) : NeutralSeed C Z := by
  obtain ⟨K, h⟩ := h
  exact ⟨K, h.mono fun p hp => hp.mono fun N ⟨L, h1, h2, h3, h4⟩ => ⟨⊥, L, h1, h2, h3, by rw [zeroClass_bot]; exact h4⟩⟩

attribute [local irreducible] block

set_option maxHeartbeats 2000000 in
/-- **`PairDecay` from one good box for some subgroup of the fluxes**, for any functions `Z` with the structure `Bridge` whose classes are permuted by permutations of the axes. The rate is `1 / (400 (K + 1))`,
as for `Seed`. -/
theorem pairDecay_of_neutral (real : Upstream.Realizes C) (ins : PowerInsertions C) {Z : ℕ → ℕ → (Directions → A) → (Axis → ℕ) → ℝ} (seed : NeutralSeed C Z)
    (bridge : Bridge C Z) (cov : ∀ N p, Covariant (Z N p)) :
    ∃ r : ℝ, 0 < r ∧ C.PairDecay r := by
  classical
  haveI := C.probability; haveI := C.invariantHaar
  obtain ⟨K, seed⟩ := seed
  obtain ⟨G, hG, rare, bridge⟩ := bridge
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (K : ℝ) + 1 := ⟨_, rfl⟩
  have k1 : 1 ≤ k := by rw [hk]; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (400 * k) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; linarith
  have w0 := wgt_pos (A := A)
  have w1 := one_le_wgt (A := A)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Fintype.card (Directions → A) := ⟨_, rfl⟩
  have c1 : 1 ≤ c := by rw [hc, card_flux]; exact one_le_mul_of_one_le_of_one_le w1 w1
  refine ⟨r, r0, pairDecay_of_traces (M := Fin 3 → A) real hG (coreRare_of_power ins rare) r0 ?_⟩
  have four : ∀ p, 4 ∣ (C.period p : ℕ) := by
    obtain ⟨_, tr, _⟩ := real
    exact tr.periodFour
  have hper : Tendsto (fun p => (C.period p : ℕ)) atTop atTop := C.periodStrict.tendsto_atTop
  have hperR : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hper
  have hθ : Tendsto (fun p => Real.exp (-(r * (C.period p : ℕ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop r0 hperR)
  have hden : Tendsto (fun N => (C.denominator N : ℕ)) atTop atTop := C.denominatorStrict.tendsto_atTop
  filter_upwards [seed, bridge, rare, hper.eventually_ge_atTop (4 * K + 4), hθ.eventually_le_const (show (0 : ℝ) < 1 / 900 by norm_num)] with p seed bridge rare hP θs
  obtain ⟨P', hP'⟩ := four p
  obtain ⟨θ, hθ'⟩ : ∃ θ, θ = Real.exp (-(r * (C.period p : ℕ))) := ⟨_, rfl⟩
  rw [← hθ'] at θs ⊢
  have θ0 : 0 < θ := hθ' ▸ Real.exp_pos _
  have P0 : (0 : ℝ) < (C.period p : ℕ) := by exact_mod_cast (C.period p).pos
  have P1 : (1 : ℝ) ≤ (C.period p : ℕ) := by exact_mod_cast (C.period p).pos
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.exp (-((C.period p : ℕ) + 8 : ℝ)) / (120 * (C.period p : ℕ) ^ 2) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have rare0 := rare 0
  simp only [pow_zero, one_mul] at rare0
  refine (seed.and_eventually ((bridge (η / (2 * c)) (by positivity)).and ((hden.eventually_ge_atTop 2).and
    (rare0.eventually_le_const (show (0 : ℝ) < θ / (32 * wgt A) by positivity))))).mono ?_
  rintro N ⟨⟨B, L, L256, DL, LK, sd⟩, ⟨ε₀, ε₀0, ε₀η, tw₀, E, hE, dj, unc, tr⟩, D2, offs⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (C.denominator N : ℕ) := ⟨_, rfl⟩
  rw [← hD] at DL LK ε₀η tw₀ tr D2
  obtain ⟨n, hn⟩ : ∃ n, n = P' * D := ⟨_, rfl⟩
  have hh : (C.period p : ℕ) / 2 * D = 2 * n := by rw [hP', hn, show 4 * P' / 2 = 2 * P' by omega]; ring
  have hl : (side C N p).val = 4 * n := by
    show ((side C N p : ℕ+) : ℕ) = _
    rw [PNat.mul_coe, hP', ← hD, hn]; ring
  have KP : K + 1 ≤ P' := by omega
  have Ln : L ≤ n := LK.trans (by rw [hn]; exact Nat.mul_le_mul_right _ (by omega))
  have Dn : D ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left _ (by omega)
  rw [hh] at tw₀ tr
  have D2' : (2 : ℝ) ≤ D := by exact_mod_cast D2
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have DL' : (D : ℝ) ≤ L := by exact_mod_cast DL
  have nP : (n : ℝ) = (C.period p : ℕ) * D / 4 := by rw [hn, hP']; push_cast; ring
  -- the structure for the sums over `B`
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = c * ε₀ + η / (2 * (D : ℝ) ^ 2) := ⟨_, rfl⟩
  have εc : Fintype.card (Directions → A) * ε₀ < ε := by
    have : 0 < η / (2 * (D : ℝ) ^ 2) := by positivity
    rw [← hc, hε]; linarith
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have εη : ε * (D : ℝ) ^ 2 ≤ η := by
    have a : c * (ε₀ * (D : ℝ) ^ 2) ≤ η / 2 := by
      have := mul_le_mul_of_nonneg_left ε₀η (by linarith : 0 ≤ c)
      rwa [show c * (η / (2 * c)) = η / 2 by field_simp] at this
    have b : η / (2 * (D : ℝ) ^ 2) * (D : ℝ) ^ 2 = η / 2 := by field_simp
    rw [hε, add_mul, b]; linarith
  have tw : Twisted (coarse B (Z N p)) ε D (2 * n) := Twisted.coarse tw₀ ε₀0 D2 B εc ((cov N p).symm B)
  -- the error is small
  have ηe : η * (120 * (C.period p : ℕ) ^ 2) = Real.exp (-((C.period p : ℕ) + 8 : ℝ)) := by rw [hη]; field_simp
  have εs : ε ≤ η := by
    have : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    nlinarith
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
  -- the unions of blocks: one for each flux modulo `B`, at a chosen representative
  let S : (Fin 3 → A) → Finset (Fin 3 → A) := fun m => if (fun i => (red3 B m i).out) = m then univ.filter fun m' => red3 B m' = red3 B m else ∅
  have hU : ∀ m, MeasurableSet (⋃ m' ∈ S m, E m') := fun m => Finset.measurableSet_biUnion _ fun m' _ => hE m'
  have Sd : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (S m₁) (S m₂) := fun m₁ m₂ ne => by
    refine Finset.disjoint_left.2 fun m h1 h2 => ne ?_
    by_cases e1 : (fun i => (red3 B m₁ i).out) = m₁
    · by_cases e2 : (fun i => (red3 B m₂ i).out) = m₂
      · simp only [S, if_pos e1, if_pos e2, mem_filter, mem_univ, true_and] at h1 h2
        rw [← e1, ← e2, ← h1, ← h2]
      · simp only [S, if_neg e2, notMem_empty] at h2
    · simp only [S, if_neg e1, notMem_empty] at h1
  have Sc : ∀ m, ∃ m₀, m ∈ S m₀ := fun m => by
    have e : red3 B (fun i => (red3 B m i).out) = red3 B m := funext fun i => QuotientAddGroup.out_eq' _
    refine ⟨fun i => (red3 B m i).out, ?_⟩
    simp only [S, e, if_true, mem_filter, mem_univ, true_and]
  refine ⟨fun m => ⋃ m' ∈ S m, E m', hU, fun m₁ m₂ ne => ?_, le_trans ?_ unc, fun hβ m => ?_⟩
  · refine Set.disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨a, ha, h1⟩ := Set.mem_iUnion₂.1 h1
    obtain ⟨b, hb, h2⟩ := Set.mem_iUnion₂.1 h2
    have : a ≠ b := fun e => Finset.disjoint_left.1 (Sd _ _ ne) ha (e ▸ hb)
    exact Set.disjoint_left.1 (dj this) h1 h2
  · have a1 : ∑ m, mass C.haar (C.beta N p) (E m) ≤ ∑ m, ∑ m' ∈ S m, mass C.haar (C.beta N p) (E m') := by
      rw [← Finset.sum_biUnion fun m₁ _ m₂ _ ne => Sd m₁ m₂ ne]
      refine (Finset.sum_congr (Finset.eq_univ_iff_forall.2 fun m => ?_).symm fun _ _ => rfl).le
      obtain ⟨m₀, h⟩ := Sc m
      exact Finset.mem_biUnion.2 ⟨m₀, mem_univ _, h⟩
    have a2 := sum_le_sum fun (m : Fin 3 → A) (_ : m ∈ univ) => sum_mass_le C.haar (C.beta N p) hE dj (S m)
    linarith
  -- one union
  by_cases em : (fun i => (red3 B m i).out) = m
  swap
  · have e : S m = ∅ := if_neg em
    have m0 : mass C.haar (C.beta N p) (⋃ m' ∈ S m, E m') = 0 := by
      rw [e]
      have : allIn (g := g) (l := side C N p) (⋃ m' ∈ (∅ : Finset (Fin 3 → A)), E m') = ∅ := Set.eq_empty_of_forall_notMem fun V hV => by simpa using hV 0
      unfold Defect.mass; rw [this, measureReal_empty]
    rw [m0, mul_zero]; positivity
  have eS : S m = univ.filter fun m' => red3 B m' = red3 B m := if_pos em
  choose ι b μ h0 hle hb using fun m' => YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis
    (block (G := toUGroup g) hβ (hE m')) (block_isCompact hβ (hE m')) (block_isPositive hβ (hE m'))
  have hs : ∀ m', ∑' i, μ m' i ^ (4 * n) = Zl g (side C N p) C.haar (C.beta N p) * mass C.haar (C.beta N p) (E m') := fun m' => by
    have := (hasSum_block_pow C.haar hβ (hE m') (by omega) (b m') (hb m')).tsum_eq
    rwa [hl] at this
  obtain ⟨⟨m₁, hm₁, j, T⟩, tot⟩ := union_trace_of_defect B tw₀ ε₀0 tw εc.le D2 Dn (by positivity) (df.trans qθ) (by linarith) h0
    (fun m' => (tr hβ m' _ (b m') _ (hb m')).1) (fun m' => (tr hβ m' _ (b m') _ (hb m')).2) (red3 B m)
  simp only [hs, ← mul_sum] at T tot
  rw [← eS] at T tot
  have Zp : 0 < Zl g (side C N p) C.haar (C.beta N p) := partitionFunction_pos C.haar hβ _
  have up := mass_union_le C.haar (C.beta N p) hE dj (S m)
  have o1 : 1 - ∑ m, mass C.haar (C.beta N p) (E m) ≤ θ / (32 * wgt A) := unc.trans offs
  obtain ⟨z, hz⟩ : ∃ z, z = Zl g (side C N p) C.haar (C.beta N p) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ m' ∈ S m, mass C.haar (C.beta N p) (E m') := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ∑ m, mass C.haar (C.beta N p) (E m) := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = θ / (32 * wgt A) := ⟨_, rfl⟩
  rw [← hz] at T tot Zp ⊢
  rw [← hx] at T tot up
  rw [← hy] at tot up o1
  rw [← ho] at o1
  have oθ : 32 * (wgt A * o) = θ := by rw [ho]; field_simp
  have o0 : 0 ≤ o := by rw [ho]; positivity
  have o2 : o ≤ 1 / 2 := by nlinarith
  have zx : z ≤ 8 * wgt A * (z * x) := by
    have : z * (1 / 2) ≤ z * y := mul_le_mul_of_nonneg_left (by linarith) Zp.le
    linarith
  have x0 : 0 ≤ z * x := by
    have : 0 < 8 * wgt A := by positivity
    by_contra hn
    nlinarith [mul_neg_of_pos_of_neg this (not_le.1 hn)]
  have main : z * mass C.haar (C.beta N p) (⋃ m' ∈ S m, E m') ≤ (1 + θ / 4) * (z * x) := by
    have a1 := mul_le_mul_of_nonneg_left (show mass C.haar (C.beta N p) (⋃ m' ∈ S m, E m') ≤ x + o by linarith) Zp.le
    have a2 := mul_le_mul_of_nonneg_right zx o0
    have a3 : 8 * wgt A * (z * x) * o = θ / 4 * (z * x) := by rw [← oθ]; ring
    linarith
  have top : μ m₁ j ^ (4 * n) ≤ ‖block (G := toUGroup g) hβ (hU m)‖ ^ (4 * n) := by
    refine pow_le_pow_left₀ (h0 m₁ j) ((hle m₁ j).trans (norm_block_mono hβ (hE m₁) (hU m) fun V hV => Set.mem_biUnion ?_ hV)) _
    rw [eS]; simpa using hm₁
  rw [hl]
  have t0 : 0 ≤ μ m₁ j ^ (4 * n) := pow_nonneg (h0 m₁ j) _
  have sq : (5 * (2 * θ + 16 * ε)) ^ 2 ≤ θ / 4 := by
    have a : 5 * (2 * θ + 16 * ε) ≤ 15 * θ := by linarith
    have := pow_le_pow_left₀ (by positivity) a 2
    nlinarith
  calc _ ≤ (1 + θ / 4) * (z * x) := main
    _ ≤ (1 + θ / 4) * ((1 + θ / 4) * μ m₁ j ^ (4 * n)) := mul_le_mul_of_nonneg_left (T.trans (mul_le_mul_of_nonneg_right (by linarith) t0)) (by positivity)
    _ = (1 + θ / 4) ^ 2 * μ m₁ j ^ (4 * n) := by ring
    _ ≤ (1 + θ) * ‖block (G := toUGroup g) hβ (hU m)‖ ^ (4 * n) := mul_le_mul (by nlinarith) top t0 (by positivity)

end YangMills.CoverSeed.Neutral

#print axioms YangMills.CoverSeed.Neutral.union_trace_of_defect
#print axioms YangMills.CoverSeed.Neutral.neutralSeed_of_seed
#print axioms YangMills.CoverSeed.Neutral.pairDecay_of_neutral
