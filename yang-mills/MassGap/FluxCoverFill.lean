import MassGap.FluxCoverLocal
import MassGap.FluxReachSphere

/-! # Filling with uniform constants

`fill`: let `G` be a compact group with a two-sided invariant distance in which Lipschitz maps near `1` extend (`LocalExt`, proved
for every matrix group) and Lipschitz maps of the boundary of a cube of dimension at most 3 extend to the cube (`CubeExt`; this is
`π₀ = π₁ = π₂ = 0`). Then a map on the boundary of a lattice box with slope `L / M` extends to the box with slope `L' / M`, where
`L'` depends only on `G` and `L`.

`CubeExt` has no uniform constant. The constant comes from compactness: a sequence of maps without a common constant has a limit
along an ultrafilter, the limit extends, and the maps far out in the sequence are the limit times a map near `1`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FluxCover
open Function Filter Set
open YangMills.FluxReach (Box Bdry)
open scoped Topology NNReal

/-- The boundary of the unit cube of dimension `k`: a sphere of dimension `k - 1`. -/
def cubeBdry (k : ℕ) : Set (Fin k → ℝ) := {x | (∀ a, 0 ≤ x a ∧ x a ≤ 1) ∧ ∃ a, x a = 0 ∨ x a = 1}

/-- Lipschitz maps from the boundary of a cube of dimension at most 3 extend to Lipschitz maps. -/
def CubeExt (G : Type) [PseudoMetricSpace G] : Prop := ∀ k ≤ 3, ∀ f : (Fin k → ℝ) → G, (∃ K, LipschitzOnWith K f (cubeBdry k)) →
  ∃ F : (Fin k → ℝ) → G, (∃ K, LipschitzWith K F) ∧ ∀ x ∈ cubeBdry k, F x = f x

/-- The boundary of the unit cube along the axes in `I`. -/
def bd (I : Finset Axis) : Set (Axis → ℝ) := {x | (∀ a, 0 ≤ x a ∧ x a ≤ 1 ∧ (a ∉ I → x a = 0)) ∧ ∃ a ∈ I, x a = 0 ∨ x a = 1}

theorem CubeExt.axes {G : Type} [PseudoMetricSpace G] (h : CubeExt G) {I : Finset Axis} (hI : I.card ≤ 3) {f : (Axis → ℝ) → G} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (bd I)) : ∃ F : (Axis → ℝ) → G, (∃ K, LipschitzWith K F) ∧ ∀ x ∈ bd I, F x = f x := by
  classical
  let e := I.equivFin
  let u : (Fin I.card → ℝ) → (Axis → ℝ) := fun y a => if h : a ∈ I then y (e ⟨a, h⟩) else 0
  let v : (Axis → ℝ) → (Fin I.card → ℝ) := fun x i => x (e.symm i)
  have hu : LipschitzWith 1 u := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun a => ?_
    simp only [u]; split_ifs
    · exact dist_le_pi_dist y y' _
    · rw [dist_self]; exact dist_nonneg
  have hv : LipschitzWith 1 v := LipschitzWith.of_dist_le_mul fun x x' => by
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist x x' _
  have hub : ∀ y ∈ cubeBdry I.card, u y ∈ bd I := by
    rintro y ⟨h1, i, hi⟩
    refine ⟨fun a => ?_, e.symm i, (e.symm i).2, ?_⟩
    · simp only [u]; split_ifs with ha
      · exact ⟨(h1 _).1, (h1 _).2, fun h => absurd ha h⟩
      · exact ⟨le_rfl, zero_le_one, fun _ => rfl⟩
    · simp only [u, dif_pos (e.symm i).2]; simpa using hi
  obtain ⟨F, ⟨K', hF⟩, hF'⟩ := h _ hI (f ∘ u) ⟨_, hf.comp (hu.lipschitzOnWith) hub⟩
  refine ⟨F ∘ v, ⟨_, hF.comp hv⟩, ?_⟩
  rintro x ⟨h1, a, ha, hx⟩
  have hvb : v x ∈ cubeBdry I.card := ⟨fun i => ⟨(h1 _).1, (h1 _).2.1⟩, e ⟨a, ha⟩, by simpa [v] using hx⟩
  have huv : u (v x) = x := by
    funext b; simp only [u, v]; split_ifs with hb
    · simp
    · exact ((h1 b).2.2 hb).symm
  show F (v x) = f x
  rw [hF' _ hvb, comp_apply, huv]

variable {G : Type} [Group G] [MetricSpace G]

theorem dist_mul_le' [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] (a b a' b' : G) : dist (a * b) (a' * b') ≤ dist a a' + dist b b' := by
  refine (dist_triangle _ (a' * b) _).trans ?_
  rw [dist_mul_right, dist_mul_left]

theorem dist_mul_inv' [IsIsometricSMul Gᵐᵒᵖ G] (a b : G) : dist (a * b⁻¹) 1 = dist a b := by
  rw [← dist_mul_right (a * b⁻¹) 1 b, inv_mul_cancel_right, one_mul]

/-- A lattice point of a box in the unit cube. -/
def pos (s i : Axis → ℕ) : Axis → ℝ := fun a => (i a : ℝ) / s a
/-- The lattice point below a point of the unit cube. -/
def node (s : Axis → ℕ) (x : Axis → ℝ) : Axis → ℕ := fun a => ⌊x a * s a⌋₊

theorem node_pos {s i : Axis → ℕ} {I : Finset Axis} (hs : ∀ a ∈ I, 0 < s a) (hi : i ∈ Box I s) : node s (pos s i) = i := by
  funext a
  by_cases ha : a ∈ I
  · have : (s a : ℝ) ≠ 0 := by exact_mod_cast (hs a ha).ne'
    simp only [node, pos]; rw [div_mul_cancel₀ _ this, Nat.floor_natCast]
  · simp [node, pos, (hi a).2 ha]

theorem pos_mem {s i : Axis → ℕ} {I : Finset Axis} (hs : ∀ a ∈ I, 0 < s a) (hi : i ∈ Bdry I s) : pos s i ∈ bd I := by
  obtain ⟨hi, a, ha, h⟩ := hi
  refine ⟨fun b => ⟨by unfold pos; positivity, div_le_one_of_le₀ (by exact_mod_cast (hi b).1) (Nat.cast_nonneg _), fun hb => ?_⟩, a, ha, ?_⟩
  · simp [pos, (hi b).2 hb]
  · have : (s a : ℝ) ≠ 0 := by exact_mod_cast (hs a ha).ne'
    rcases h with h | h <;> simp [pos, h, this]

theorem node_mem {s : Axis → ℕ} {I : Finset Axis} {x : Axis → ℝ} (hx : x ∈ bd I) : node s x ∈ Bdry I s := by
  obtain ⟨hx, a, ha, h⟩ := hx
  refine ⟨fun b => ⟨?_, fun hb => by simp [node, (hx b).2.2 hb]⟩, a, ha, ?_⟩
  · exact Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) (hx b).2.1)
  · rcases h with h | h <;> simp [node, h]

theorem dist_node {s : Axis → ℕ} {M : ℕ} (hs : ∀ a, s a ≤ 2 * M) {I : Finset Axis} {x y : Axis → ℝ} (hx : x ∈ bd I) (hy : y ∈ bd I) :
    dist (node s x) (node s y) ≤ 2 * M * dist x y + 1 := by
  refine (dist_pi_le_iff (by positivity)).2 fun a => ?_
  have h0 : ∀ {z : Axis → ℝ}, z ∈ bd I → 0 ≤ z a * s a := fun hz => mul_nonneg (hz.1 a).1 (Nat.cast_nonneg _)
  have x1 := Nat.floor_le (h0 hx); have x2 := Nat.lt_floor_add_one (x a * s a)
  have y1 := Nat.floor_le (h0 hy); have y2 := Nat.lt_floor_add_one (y a * s a)
  have h1 : |x a * s a - y a * s a| ≤ 2 * M * dist x y := by
    rw [← sub_mul, abs_mul, Nat.abs_cast, mul_comm]
    have h2 : ((s a : ℕ) : ℝ) ≤ 2 * M := by exact_mod_cast hs a
    exact mul_le_mul h2 (dist_le_pi_dist x y a) (abs_nonneg _) (by positivity)
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  rw [Nat.dist_eq, abs_le]
  simp only [node]
  constructor <;> linarith

theorem dist_pos {s i i' : Axis → ℕ} {I : Finset Axis} {M : ℕ} (hM : 0 < M) (hs : ∀ a ∈ I, M ≤ s a) (hi : i ∈ Box I s) (hi' : i' ∈ Box I s) :
    dist (pos s i) (pos s i') ≤ 1 / M * dist i i' := by
  refine (dist_pi_le_iff (by positivity)).2 fun a => ?_
  by_cases ha : a ∈ I
  · have h1 : (M : ℝ) ≤ s a := by exact_mod_cast hs a ha
    have h2 : (0 : ℝ) < M := by exact_mod_cast hM
    rw [Real.dist_eq, pos, pos, ← sub_div, abs_div, Nat.abs_cast, div_eq_inv_mul, one_div]
    exact mul_le_mul (inv_anti₀ h2 h1) (by rw [← Nat.dist_eq]; exact dist_le_pi_dist i i' a) (abs_nonneg _) (by positivity)
  · simp only [pos, (hi a).2 ha, (hi' a).2 ha, dist_self]; positivity

theorem one_le_dist' {i j : Axis → ℕ} (h : i ≠ j) : 1 ≤ dist i j := by
  obtain ⟨a, ha⟩ := ne_iff.1 h
  refine le_trans ?_ (dist_le_pi_dist i j a)
  rw [Nat.dist_eq]
  have : (1 : ℤ) ≤ |((i a : ℕ) : ℤ) - (j a : ℕ)| := Int.one_le_abs (by omega)
  exact_mod_cast this

/-- **Filling a box**, with a slope that depends only on the old one. -/
theorem fill [CompactSpace G] [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] (hloc : LocalExt G) (hext : CubeExt G) (L : ℕ) :
    ∃ L' : ℕ, ∀ M : ℕ, 0 < M → ∀ I : Finset Axis, I.card ≤ 3 → ∀ s : Axis → ℕ, (∀ a ∈ I, M ≤ s a) → (∀ a, s a ≤ 2 * M) →
      ∀ f : (Axis → ℕ) → G, (∀ i ∈ Bdry I s, ∀ j ∈ Bdry I s, dist (f i) (f j) ≤ L / M * dist i j) →
        ∃ F : (Axis → ℕ) → G, (∀ i ∈ Bdry I s, F i = f i) ∧ ∀ i ∈ Box I s, ∀ j ∈ Box I s, dist (F i) (F j) ≤ L' / M * dist i j := by
  classical
  by_contra hcon
  push Not at hcon
  choose M hM I hI s hs hs' f hf hno using hcon
  -- the sides go to infinity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Metric.diam (univ : Set G) := ⟨_, rfl⟩
  have hDd : ∀ x y : G, dist x y ≤ D := fun x y => hD ▸ Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
  have hD0 : 0 ≤ D := hD ▸ Metric.diam_nonneg
  have hMj : ∀ j : ℕ, (j : ℝ) ≤ M j * (D + 1) := fun j => by
    by_contra hlt
    push Not at hlt
    have hM' : (0 : ℝ) < M j := by exact_mod_cast hM j
    obtain ⟨i, -, i', -, h3⟩ := hno j (f j) fun _ _ => rfl
    have hne : i ≠ i' := fun h => by rw [h, dist_self, dist_self, mul_zero] at h3; exact lt_irrefl _ h3
    have h4 : D ≤ (j : ℝ) / M j := by rw [le_div_iff₀ hM']; nlinarith
    have h5 : (j : ℝ) / M j ≤ j / M j * dist i i' := le_mul_of_one_le_right (by positivity) (one_le_dist' hne)
    linarith [hDd (f j i) (f j i')]
  have hMtop : Tendsto (fun j => (M j : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity : 0 < D + 1))
    rw [div_le_iff₀ (by positivity)]; exact hMj j
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hsmall : ∀ {ρ : ℝ}, 0 < ρ → ∀ᶠ j in 𝒰, (L : ℝ) / M j ≤ ρ := fun hρ =>
    ((hMtop.const_div_atTop (L : ℝ)).mono_left h𝒰).eventually (ge_mem_nhds hρ)
  -- one set of axes
  obtain ⟨I₀, hI₀⟩ : ∃ I₀, ∀ᶠ j in 𝒰, I j = I₀ := by
    letI : TopologicalSpace (Finset Axis) := ⊥
    haveI : DiscreteTopology (Finset Axis) := ⟨rfl⟩
    have h1 := isCompact_univ.ultrafilter_le_nhds (𝒰.map I) (by simp)
    obtain ⟨I₀, -, h2⟩ := h1
    refine ⟨I₀, ?_⟩
    rw [nhds_discrete] at h2
    have h3 : {J | J = I₀} ∈ (𝒰.map I : Filter (Finset Axis)) := h2 (mem_pure.2 rfl)
    exact h3
  have hc₀ : I₀.card ≤ 3 := by obtain ⟨j, hj⟩ := hI₀.exists; exact hj ▸ hI j
  -- the limit
  have hlim : ∀ x, ∃ y, Tendsto (fun j => f j (node (s j) x)) 𝒰 (𝓝 y) := fun x => by
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map fun j => f j (node (s j) x)) (by simp)
    exact ⟨y, hy⟩
  choose h hh using hlim
  have hstep : ∀ j, I j = I₀ → ∀ x ∈ bd I₀, ∀ y ∈ bd I₀,
      dist (f j (node (s j) x)) (f j (node (s j) y)) ≤ 2 * L * dist x y + L / M j := fun j hj x hx y hy => by
    have hM' : (0 : ℝ) < M j := by exact_mod_cast hM j
    refine (hf j _ (hj ▸ node_mem hx) _ (hj ▸ node_mem hy)).trans
      ((mul_le_mul_of_nonneg_left (dist_node (hs' j) hx hy) (by positivity)).trans (le_of_eq ?_))
    field_simp
  have hLip : LipschitzOnWith (2 * L) h (bd I₀) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    refine le_of_forall_pos_le_add fun ρ hρ => ?_
    refine le_of_tendsto ((hh x).dist (hh y)) ?_
    filter_upwards [hI₀, hsmall hρ] with j hj hj'
    have := hstep j hj x hx y hy
    push_cast; linarith
  obtain ⟨H, ⟨K, hH⟩, hHh⟩ := hext.axes hc₀ hLip
  -- far out the maps are close to the limit
  obtain ⟨r, C, hr, hloc⟩ := hloc
  have hclose : ∀ᶠ j in 𝒰, ∀ i ∈ Bdry I₀ (s j), dist (f j i) (h (pos (s j) i)) ≤ r := by
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * L * δ ≤ r / 8 := by
      refine ⟨r / (16 * (L + 1)), by positivity, ?_⟩
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
    have htb : TotallyBounded (bd I₀) := by
      refine TotallyBounded.subset (fun x hx => ?_) (isCompact_Icc (a := (0 : Axis → ℝ)) (b := 1)).totallyBounded
      exact ⟨fun a => (hx.1 a).1, fun a => (hx.1 a).2.1⟩
    obtain ⟨T, hTs, hTf, hT⟩ := Metric.finite_approx_of_totallyBounded htb δ hδ
    have hev : ∀ᶠ j in 𝒰, ∀ t ∈ T, dist (f j (node (s j) t)) (h t) ≤ r / 4 :=
      (eventually_all_finite hTf).2 fun t _ => (hh t).eventually (Metric.closedBall_mem_nhds _ (by positivity))
    filter_upwards [hev, hI₀, hsmall (show 0 < r / 8 by positivity)] with j h1 h2 h3 i hi
    have hpos : ∀ a ∈ I₀, 0 < s j a := fun a ha => (hM j).trans_le (hs j a (h2 ▸ ha))
    have hx := pos_mem hpos hi
    obtain ⟨t, ht, htx⟩ := mem_iUnion₂.1 (hT hx)
    have htx : dist (pos (s j) i) t < δ := htx
    have a1 := hstep j h2 _ hx t (hTs ht)
    rw [node_pos hpos hi.1] at a1
    have a2 := h1 t ht
    have a3 := hLip.dist_le_mul t (hTs ht) _ hx
    push_cast at a3
    rw [dist_comm t] at a3
    have a4 : 2 * L * dist (pos (s j) i) t ≤ r / 8 := (mul_le_mul_of_nonneg_left htx.le (by positivity)).trans hδ'
    linarith [dist_triangle4 (f j i) (f j (node (s j) t)) (h t) (h (pos (s j) i))]
  -- one map far out
  obtain ⟨j, hj, hjI, hjN⟩ := (hclose.and (hI₀.and (h𝒰 (eventually_ge_atTop ⌈(C : ℝ) * (L + K) + K⌉₊)))).exists
  have hM' : (0 : ℝ) < M j := by exact_mod_cast hM j
  have hpos : ∀ a ∈ I₀, 0 < s j a := fun a ha => (hM j).trans_le (hs j a (hjI ▸ ha))
  have hHd : ∀ i ∈ Box I₀ (s j), ∀ i' ∈ Box I₀ (s j), dist (H (pos (s j) i)) (H (pos (s j) i')) ≤ K / M j * dist i i' := fun i hi i' hi' => by
    refine (hH.dist_le_mul _ _).trans ((mul_le_mul_of_nonneg_left (dist_pos (hM j) (fun a ha => hs j a (hjI ▸ ha)) hi hi') K.2).trans
      (le_of_eq ?_))
    change (K : ℝ) * _ = _
    ring
  obtain ⟨F, F1, F2⟩ := hloc (Axis → ℕ) (Bdry I₀ (s j)) (fun i => f j i * (H (pos (s j) i))⁻¹) ((L + K) / M j)
    (LipschitzOnWith.of_dist_le_mul fun i hi i' hi' => by
      have b1 := hf j i (hjI ▸ hi) i' (hjI ▸ hi')
      have b2 := hHd i hi.1 i' hi'.1
      refine (dist_mul_le' _ _ _ _).trans ?_
      rw [dist_inv_inv]
      push_cast
      rw [add_div, add_mul]; exact add_le_add b1 b2)
    fun i hi => by rw [dist_mul_inv', hHh _ (pos_mem hpos hi)]; exact hj i hi
  obtain ⟨i, hi, i', hi', h3⟩ := hno j (fun i => F i * H (pos (s j) i)) fun i hi => by
    show F i * H (pos (s j) i) = f j i
    rw [F2 i (hjI ▸ hi), inv_mul_cancel_right]
  rw [hjI] at hi hi'
  refine absurd h3 (not_lt.2 ((dist_mul_le' _ _ _ _).trans ((add_le_add (F1.dist_le_mul i i') (hHd i hi i' hi')).trans ?_)))
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
  push_cast
  rw [mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right (Nat.ceil_le.1 hjN) hM'.le

end YangMills.FluxCover

#print axioms YangMills.FluxCover.fill
