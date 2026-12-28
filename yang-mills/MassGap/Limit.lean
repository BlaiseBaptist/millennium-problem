import ChallengeSpec

/-! Exponential decay passes from the lattice to the continuum.

`WilsonFamily.Converges` takes the full mesh limit `N → ∞` at a fixed period and then a limit
along the volume order. If smeared connected lattice correlations decay like
`A * (exp (-Δ t) + exp (-Δ (period p - t)))`, for all large `p` and frequently in `N`, with `A`
free of `N`, `p` and `t`, then the limiting correlations decay like `exp (-Δ t)`.

Everything here is proved, except that the lattice decay itself is a hypothesis. There are three
forms, each implying the next:

* `SiteLatticeDecay`: a bound at lattice sites, uniform on compact sets of positions;
* `UniformLatticeDecayL1`: a smeared bound through `L¹` norms of the tests. It gives pointwise
  decay at all real times (`Hierarchy.Properties.pointwise_decay`);
* `UniformLatticeDecay`: a smeared bound with any constant depending on the tests. It gives
  smeared decay at integer times (`Hierarchy.Properties.smeared_decay`). It is not enough here
  for pointwise decay, because nothing controls its constant as the tests shrink to points.

Is a constant independent of `N` realistic? `WilsonFamily.insertion` has no bound uniform in `N`:
composite fields need renormalisation factors that diverge as the mesh goes to zero. So
`A = (sup ‖F‖) * (sup ‖H‖)` diverges and must not be used. The realistic route is reflection
positivity with Cauchy-Schwarz, where `A` is a product of norms of the two smeared states. The
square of such a norm is itself a smeared correlation, of `f` with its time reflection, whose
points stay apart when `f` is strictly on one side of the reflection plane. Such correlations
converge, so they are bounded for all fine meshes and along the volume order; this is
`Converges.eventually_bounded`. In the limit that correlation is an integral against a function
bounded on compact sets, which is why an `L¹` form of `A` is plausible.

What that route still needs, and is not proved here:
* a token for the reflected adjoint of each insertion. `WilsonRegularity` does not supply one,
  nor does it make insertions covariant under lattice translations;
* the rate `Δ` in physical units, uniform in `N`. This is the open problem;
* control of the finite-period error. The spatial volume grows with the period, so the number of
  low-lying states does too, and the thermal constant may grow with `p`.
  `Converges.norm_connectedLimit_le_of_error` therefore accepts any error tending to zero.

The conclusion is about the unselected correlation `T.correlation none`, which is an average over
`T.Character`. `T.theory` is built from `T.selected`. Passing from one to the other is a further
step that is not taken here. -/

noncomputable section
namespace YangMills
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology BigOperators Distributions ContDiff

/-! ## Splitting and shifting configurations -/

/-- The first `n` and the last `m` points of a configuration, as an isometry. -/
def splitPoints (n m : ℕ) : Points (n + m) ≃ₗᵢ[ℝ] WithLp 2 (Points n × Points m) where
  toFun z := WithLp.toLp 2 (WithLp.toLp 2 fun i => z (Fin.castAdd m i),
    WithLp.toLp 2 fun j => z (Fin.natAdd n j))
  invFun w := WithLp.toLp 2 (Fin.append w.fst.ofLp w.snd.ofLp)
  left_inv z := by
    ext i : 1
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  right_inv w := by
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_ <;> (ext i : 1; simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
    rfl

def firstPoints {n m : ℕ} (z : Points (n + m)) : Points n :=
  WithLp.toLp 2 fun i => z (Fin.castAdd m i)
def lastPoints {n m : ℕ} (z : Points (n + m)) : Points m :=
  WithLp.toLp 2 fun j => z (Fin.natAdd n j)
/-- Two groups of points, one after the other. -/
def joinPoints {n m : ℕ} (x : Points n) (y : Points m) : Points (n + m) :=
  WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)

@[simp] theorem firstPoints_join {n m : ℕ} (x : Points n) (y : Points m) :
    firstPoints (joinPoints x y) = x := by ext i : 1; simp [firstPoints, joinPoints]
@[simp] theorem lastPoints_join {n m : ℕ} (x : Points n) (y : Points m) :
    lastPoints (joinPoints x y) = y := by ext i : 1; simp [lastPoints, joinPoints]

theorem contDiff_firstPoints {n m : ℕ} : ContDiff ℝ ∞ (firstPoints : Points (n + m) → Points n) :=
  (contDiff_piLp 2).2 fun i => contDiff_piLp_apply (p := 2) (i := Fin.castAdd m i)
theorem contDiff_lastPoints {n m : ℕ} : ContDiff ℝ ∞ (lastPoints : Points (n + m) → Points m) :=
  (contDiff_piLp 2).2 fun i => contDiff_piLp_apply (p := 2) (i := Fin.natAdd n i)

/-- Splitting a configuration preserves Lebesgue measure, with constant exactly one. -/
theorem measurePreserving_split (n m : ℕ) :
    MeasurePreserving (fun z : Points (n + m) => (firstPoints z, lastPoints z)) :=
  (WithLp.volume_preserving_ofLp (U := Points n) (V := Points m)).comp
    (splitPoints n m).measurePreserving

/-- Fubini for a product of functions of the two groups. -/
theorem integral_split_mul {n m : ℕ} (F : Points n → ℂ) (G : Points m → ℂ) :
    ∫ z : Points (n + m), F (firstPoints z) * G (lastPoints z) = (∫ x, F x) * ∫ y, G y := by
  have e : MeasurableEmbedding (fun z : Points (n + m) => (firstPoints z, lastPoints z)) :=
    ((splitPoints n m).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.toLp 2 (Points n × Points m)).symm).measurableEmbedding
  rw [← integral_prod_mul, ← Measure.volume_eq_prod]
  exact (measurePreserving_split n m).integral_comp e (fun q => F q.1 * G q.2)

theorem integrable_split_mul {n m : ℕ} {F : Points n → ℂ} {G : Points m → ℂ}
    (hF : Integrable F) (hG : Integrable G) :
    Integrable fun z : Points (n + m) => F (firstPoints z) * G (lastPoints z) :=
  ((measurePreserving_split n m).integrable_comp_of_integrable (hF.mul_prod hG))

/-- The vector of Euclidean time `t`. -/
def axisVec (t : ℝ) : Spacetime := EuclideanSpace.single timeAxis t

@[simp] theorem time_axisVec (t : ℝ) : time (axisVec t) = t := by simp [time, axisVec]
theorem axisVec_add (s t : ℝ) : axisVec (s + t) = axisVec s + axisVec t := by
  ext i
  by_cases h : i = timeAxis <;> simp [axisVec, h]
theorem continuous_axisVec : Continuous axisVec := by
  unfold axisVec
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    by_cases h : i = timeAxis
    · subst h; simpa using continuous_id'
    · simpa [Pi.single_apply, h] using continuous_const)
theorem time_add (x y : Spacetime) : time (x + y) = time x + time y := rfl
theorem time_sub (x y : Spacetime) : time (x - y) = time x - time y := rfl

/-- The same displacement for every point. -/
def allAt (n : ℕ) (a : Spacetime) : Points n := WithLp.toLp 2 fun _ => a
@[simp] theorem allAt_apply {n : ℕ} (a : Spacetime) (i : Fin n) : allAt n a i = a := rfl
theorem allAt_add {n : ℕ} (a b : Spacetime) : allAt n (a + b) = allAt n a + allAt n b := rfl
theorem continuous_allAt (n : ℕ) : Continuous (allAt n) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)

/-- Every time in `K` is before every time in `L`. -/
def Before {n m : ℕ} (K : Set (Points n)) (L : Set (Points m)) : Prop :=
  ∀ x ∈ K, ∀ y ∈ L, ∀ i j, time (x i) < time (y j)

namespace WilsonFamily

theorem mem_separated {n : ℕ} {x : Points n} :
    x ∈ separated n ↔ Function.Injective x.ofLp := Iff.rfl

theorem separated_add {n : ℕ} {x : Points n} (a : Spacetime) (hx : x ∈ separated n) :
    x + allAt n a ∈ separated n := fun _ _ h => hx (add_right_cancel (b := a) h)

theorem separated_join {n m : ℕ} {z : Points (n + m)} (h1 : firstPoints z ∈ separated n)
    (h2 : lastPoints z ∈ separated m)
    (h : ∀ i j, time (firstPoints z i) < time (lastPoints z j)) : z ∈ separated (n + m) := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> intro j <;>
    refine Fin.addCases (fun j hij => ?_) (fun j hij => ?_) j
  · exact congrArg _ (h1 (show firstPoints z i = firstPoints z j from hij))
  · exact absurd (congrArg time hij) (h i j).ne
  · exact absurd (congrArg time hij) (h j i).ne'
  · exact congrArg _ (h2 (show lastPoints z i = lastPoints z j from hij))

/-! ## Shifted tests and tensor products of separated tests -/

/-- The test displaced by `a`: `(shiftTest a f) x = f (x - a)`. -/
def shiftTest {n : ℕ} (a : Spacetime) (f : SeparatedTest n) : SeparatedTest n where
  toFun x := f (x - allAt n a)
  contDiff' := f.contDiff.comp (contDiff_id.sub contDiff_const)
  hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (allAt n a))
  tsupport_subset' := by
    intro x hx
    have h : x - allAt n a ∈ tsupport f :=
      tsupport_comp_subset_preimage f (f := fun x => x - allAt n a) (by fun_prop) hx
    simpa using separated_add a (f.tsupport_subset h)

@[simp] theorem shiftTest_apply {n : ℕ} (a : Spacetime) (f : SeparatedTest n) (x : Points n) :
    shiftTest a f x = f (x - allAt n a) := rfl

theorem tsupport_shiftTest {n : ℕ} (a : Spacetime) (f : SeparatedTest n) {x : Points n}
    (hx : x ∈ tsupport (shiftTest a f)) : x - allAt n a ∈ tsupport f :=
  tsupport_comp_subset_preimage f (f := fun x => x - allAt n a) (by fun_prop) hx

theorem shiftTest_add {n : ℕ} (a b : Spacetime) (f : SeparatedTest n) :
    shiftTest a (shiftTest b f) = shiftTest (a + b) f := by
  ext x; simp [allAt_add, sub_sub]

/-- The product test. Time ordering of the supports makes it a separated test. -/
def tensor {n m : ℕ} (f : SeparatedTest n) (g : SeparatedTest m)
    (h : Before (tsupport f) (tsupport g)) : SeparatedTest (n + m) :=
  have sub : tsupport (fun z : Points (n + m) => f (firstPoints z) * g (lastPoints z)) ⊆
      {z | firstPoints z ∈ tsupport f ∧ lastPoints z ∈ tsupport g} := by
    refine closure_minimal (fun z hz => ?_)
      (((isClosed_tsupport f).preimage contDiff_firstPoints.continuous).inter
        ((isClosed_tsupport g).preimage contDiff_lastPoints.continuous))
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz), subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  { toFun := fun z => f (firstPoints z) * g (lastPoints z)
    contDiff' := (f.contDiff.comp contDiff_firstPoints).mul (g.contDiff.comp contDiff_lastPoints)
    hasCompactSupport' := by
      refine IsCompact.of_isClosed_subset ?_ (isClosed_tsupport _) sub
      have c := (f.hasCompactSupport.isCompact.prod g.hasCompactSupport.isCompact).image
        (((splitPoints n m).symm.continuous).comp
          (WithLp.prod_continuous_toLp 2 (Points n) (Points m)))
      convert c using 1
      ext z
      constructor
      · intro hz
        exact ⟨(firstPoints z, lastPoints z), ⟨hz.1, hz.2⟩, (splitPoints n m).symm_apply_apply z⟩
      · rintro ⟨q, hq, rfl⟩
        have e : ∀ q : Points n × Points m, (splitPoints n m).symm (WithLp.toLp 2 q) =
          joinPoints q.1 q.2 := fun _ => rfl
        simpa [e] using hq
    tsupport_subset' := fun z hz => separated_join (f.tsupport_subset (sub hz).1)
      (g.tsupport_subset (sub hz).2) (h _ (sub hz).1 _ (sub hz).2) }

@[simp] theorem tensor_apply {n m : ℕ} (f : SeparatedTest n) (g : SeparatedTest m)
    (h : Before (tsupport f) (tsupport g)) (z : Points (n + m)) :
    tensor f g h z = f (firstPoints z) * g (lastPoints z) := rfl

/-- Shifting the later group forward keeps the order. -/
theorem _root_.YangMills.Before.shift {n m : ℕ} {f : SeparatedTest n} {g : SeparatedTest m}
    (h : Before (tsupport f) (tsupport g)) {t : ℝ} (ht : 0 ≤ t) :
    Before (tsupport f) (tsupport (shiftTest (axisVec t) g)) := fun x hx y hy i j => by
  have := h x hx _ (tsupport_shiftTest _ g hy) i j
  rw [PiLp.sub_apply, allAt_apply, time_sub, time_axisVec] at this
  linarith

variable {g : GaugeGroup} (C : WilsonFamily g)

/-! ## `suitable` -/

theorem tendsto_period : Tendsto (fun p => ((C.period p).val : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop

/-- Every test, shifted or not, fits in all large periods. -/
theorem eventually_suitable {n : ℕ} (f : SeparatedTest n) : ∀ᶠ p in atTop, C.suitable p f := by
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.exists_norm_le
  filter_upwards [C.tendsto_period.eventually_gt_atTop (2 * R)] with p hp x hx i a
  have h : |x i a| ≤ R := by
    have h1 := PiLp.norm_apply_le (x i) a
    exact ((Real.norm_eq_abs _).symm.le.trans h1).trans ((PiLp.norm_apply_le x i).trans (hR x hx))
  have := abs_le.1 h
  constructor <;> linarith

/-- A quantitative form: a time shift is harmless while the shifted times fit. -/
theorem suitable_shift {n p : ℕ} {f : SeparatedTest n} {t : ℝ} (hf : C.suitable p f)
    (ht : ∀ x ∈ tsupport f, ∀ i, -((C.period p).val / (2:ℝ)) < time (x i) + t ∧
      time (x i) + t < (C.period p).val / (2:ℝ)) :
    C.suitable p (shiftTest (axisVec t) f) := by
  intro x hx i a
  have hx' := tsupport_shiftTest _ f hx
  by_cases ha : a = timeAxis
  · subst ha
    simpa [time_sub] using ht _ hx' i
      |>.imp (fun h => by simpa [time, axisVec] using h) (fun h => by simpa [time, axisVec] using h)
  · simpa [axisVec, ha] using hf hx' i a

/-! ## The limit -/

/-- Smeared connected correlation of two groups of insertions on one lattice. `F` is the
joint test, in practice `tensor f h _`. -/
def connected (N p : ℕ) {n m : ℕ} (v : Fin n → C.Token) (w : Fin m → C.Token)
    (F : SeparatedTest (n + m)) (f : SeparatedTest n) (h : SeparatedTest m) : ℂ :=
  C.smear N p (Fin.append v w) F - C.smear N p v f * C.smear N p w h

/-- The smeared connected correlation of a limiting hierarchy. -/
def connectedLimit (W : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) {n m : ℕ}
    (v : Fin n → C.Token) (w : Fin m → C.Token)
    (F : SeparatedTest (n + m)) (f : SeparatedTest n) (h : SeparatedTest m) : ℂ :=
  (∫ z, F z * W (Fin.append v w) z) - (∫ x, f x * W v x) * ∫ y, h y * W w y

/-- `exp (-Δ t)` plus the thermal error from going round the time circle the other way. -/
def thermal (Δ : ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-Δ * t) + Real.exp (-Δ * ((C.period p).val - t))

theorem tendsto_thermal {Δ : ℝ} (hΔ : 0 < Δ) (t : ℝ) :
    Tendsto (fun p => C.thermal Δ p t) atTop (𝓝 (Real.exp (-Δ * t))) := by
  have h : Tendsto (fun p => Real.exp (-Δ * ((C.period p).val - t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_atTop_add_const_right _ (-t) C.tendsto_period).const_mul_atTop_of_neg
        (neg_lt_zero.2 hΔ))
  simpa [thermal] using h.const_add (Real.exp (-Δ * t))

variable {C} {W : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ} {order : ℕ → ℕ}

/-- The central limit step, at one time. The mesh limit exists, so a bound at infinitely many
`N` passes to it. The disconnected part is a product of two limits. The finite-period error
`e` only has to vanish as the period grows; no rate is used. -/
theorem Converges.norm_connectedLimit_le_of_error (hc : C.Converges order W)
    (ho : Tendsto order atTop atTop) {n m : ℕ} (v : Fin n → C.Token)
    (w : Fin m → C.Token) (F : SeparatedTest (n + m)) (f : SeparatedTest n)
    (h : SeparatedTest m) (M : ℝ) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (bound : ∀ᶠ p in atTop, ∃ᶠ N in atTop, ‖C.connected N p v w F f h‖ ≤ M + e p) :
    ‖C.connectedLimit W v w F f h‖ ≤ M := by
  obtain ⟨s1, r1, m1, l1⟩ := hc _ (Fin.append v w) F
  obtain ⟨s2, r2, m2, l2⟩ := hc _ v f
  obtain ⟨s3, r3, m3, l3⟩ := hc _ w h
  have lim : Tendsto (fun k => M + e (order k)) atTop (𝓝 M) := by
    simpa using (he.comp ho).const_add M
  refine le_of_tendsto_of_tendsto (l1.sub (l2.mul l3)).norm lim ?_
  filter_upwards [s1, s2, s3, ho.eventually bound] with k k1 k2 k3 hk
  exact le_of_tendsto_of_frequently ((m1 _ k1).sub ((m2 _ k2).mul (m3 _ k3))).norm hk

/-- The limit step with the thermal error `exp (-Δ (period p - t))`. -/
theorem Converges.norm_connectedLimit_le (hc : C.Converges order W)
    (ho : Tendsto order atTop atTop) {Δ : ℝ} (hΔ : 0 < Δ) {n m : ℕ} (v : Fin n → C.Token)
    (w : Fin m → C.Token) (F : SeparatedTest (n + m)) (f : SeparatedTest n)
    (h : SeparatedTest m) (A t : ℝ)
    (bound : ∀ᶠ p in atTop, ∃ᶠ N in atTop, ‖C.connected N p v w F f h‖ ≤ A * C.thermal Δ p t) :
    ‖C.connectedLimit W v w F f h‖ ≤ A * Real.exp (-Δ * t) := by
  refine hc.norm_connectedLimit_le_of_error ho v w F f h _
    (fun p => A * C.thermal Δ p t - A * Real.exp (-Δ * t)) ?_ (by simpa using bound)
  simpa using ((C.tendsto_thermal hΔ t).const_mul A).sub_const (A * Real.exp (-Δ * t))

/-- Convergence alone bounds each smeared correlation, uniformly in the mesh and along the
volume order. -/
theorem Converges.eventually_bounded (hc : C.Converges order W) {n : ℕ} (v : Fin n → C.Token)
    (f : SeparatedTest n) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ᶠ N in atTop, ‖C.smear N (order k) v f‖ ≤ B := by
  obtain ⟨s, r, m, l⟩ := hc _ v f
  refine ⟨‖∫ x, f x * W v x‖ + 1, ?_⟩
  filter_upwards [s, l.norm.eventually_lt_const (lt_add_one _)] with k k1 k2
  exact (m _ k1).norm.eventually_le_const k2

/-! ## Lattice hypotheses -/

theorem _root_.YangMills.Before.mono {n m : ℕ} {K K' : Set (Points n)} {L L' : Set (Points m)}
    (h : Before K L) (hK : K' ⊆ K) (hL : L' ⊆ L) : Before K' L' :=
  fun x hx y hy => h x (hK hx) y (hL hy)

variable (C) in
/-- HYPOTHESIS. Smeared connected lattice correlations of two time-ordered groups decay in the
Euclidean time `t` between them, up to the thermal error. `A` may depend on the insertions and
tests but not on `t`, `p` or `N`. How large `p` must be may depend on `t`, and infinitely many
`N` are enough. Times are integers because `t` is then exactly `t * denominator N` steps on every
lattice: see `connected_shift_eq` for the bounded quantity with fixed tests and moved sites. -/
def UniformLatticeDecay (Δ : ℝ) : Prop :=
  ∀ (n m : ℕ) (v : Fin n → C.Token) (w : Fin m → C.Token) (f : SeparatedTest n)
    (h : SeparatedTest m) (hb : Before (tsupport f) (tsupport h)), ∃ A : ℝ, ∀ t : ℕ,
    ∀ᶠ p in atTop, ∃ᶠ N in atTop,
      ‖C.connected N p v w (tensor f (shiftTest (axisVec t) h) (hb.shift t.cast_nonneg)) f
        (shiftTest (axisVec t) h)‖ ≤ A * C.thermal Δ p t

variable (C) in
/-- HYPOTHESIS. `UniformLatticeDecay` with a constant `B * ‖f‖₁ * ‖h‖₁`, where `B` depends only
on compact sets of separated positions containing the supports. -/
def UniformLatticeDecayL1 (Δ : ℝ) : Prop :=
  ∀ (n m : ℕ) (v : Fin n → C.Token) (w : Fin m → C.Token) (K : Set (Points n))
    (L : Set (Points m)), IsCompact K → IsCompact L → K ⊆ separated n → L ⊆ separated m →
    ∀ hb : Before K L, ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : SeparatedTest n) (h : SeparatedTest m)
      (hf : tsupport f ⊆ K) (hh : tsupport h ⊆ L) (t : ℕ), ∀ᶠ p in atTop, ∃ᶠ N in atTop,
      ‖C.connected N p v w
        (tensor f (shiftTest (axisVec t) h) ((hb.mono hf hh).shift t.cast_nonneg)) f
        (shiftTest (axisVec t) h)‖ ≤ B * (∫ x, ‖f x‖) * (∫ y, ‖h y‖) * C.thermal Δ p t

/-- The `L¹` form implies the general smeared form. -/
theorem UniformLatticeDecayL1.uniformLatticeDecay {Δ : ℝ} (d : C.UniformLatticeDecayL1 Δ) :
    C.UniformLatticeDecay Δ := by
  intro n m v w f h hb
  obtain ⟨B, -, hB⟩ := d n m v w _ _ f.hasCompactSupport.isCompact h.hasCompactSupport.isCompact
    f.tsupport_subset h.tsupport_subset hb
  exact ⟨_, fun t => hB f h subset_rfl subset_rfl t⟩

/-- Smeared clustering in the limit, at integer times, with the lattice constant. -/
theorem Converges.smeared_decay (hc : C.Converges order W) (ho : Tendsto order atTop atTop)
    {Δ : ℝ} (hΔ : 0 < Δ) (d : C.UniformLatticeDecay Δ) {n m : ℕ} (v : Fin n → C.Token)
    (w : Fin m → C.Token) (f : SeparatedTest n) (h : SeparatedTest m)
    (hb : Before (tsupport f) (tsupport h)) : ∃ A : ℝ, ∀ t : ℕ,
      ‖C.connectedLimit W v w (tensor f (shiftTest (axisVec t) h) (hb.shift t.cast_nonneg)) f
        (shiftTest (axisVec t) h)‖ ≤ A * Real.exp (-Δ * t) := by
  obtain ⟨A, hA⟩ := d n m v w f h hb
  exact ⟨A, fun t => hc.norm_connectedLimit_le ho hΔ v w _ _ _ A t (hA t)⟩

/-- Smeared clustering at every real time. The integer part of `t` is a lattice time on every
mesh; the fractional part is absorbed in the compact set of the later group. -/
theorem Converges.smeared_decay_real (hc : C.Converges order W) (ho : Tendsto order atTop atTop)
    {Δ : ℝ} (hΔ : 0 < Δ) (d : C.UniformLatticeDecayL1 Δ) {n m : ℕ} (v : Fin n → C.Token)
    (w : Fin m → C.Token) {K : Set (Points n)} {L : Set (Points m)} (hK : IsCompact K)
    (hL : IsCompact L) (sK : K ⊆ separated n) (sL : L ⊆ separated m) (hb : Before K L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : SeparatedTest n) (h : SeparatedTest m) (hf : tsupport f ⊆ K)
      (hh : tsupport h ⊆ L) (t : ℝ) (ht : 0 ≤ t),
      ‖C.connectedLimit W v w (tensor f (shiftTest (axisVec t) h) ((hb.mono hf hh).shift ht)) f
        (shiftTest (axisVec t) h)‖ ≤
        B * (∫ x, ‖f x‖) * (∫ y, ‖h y‖) * Real.exp (-Δ * t) := by
  set L' : Set (Points m) := (fun q : ℝ × Points m => q.2 + allAt m (axisVec q.1)) ''
    (Icc 0 1 ×ˢ L) with hL'
  have cL : IsCompact L' := (isCompact_Icc.prod hL).image
    (continuous_snd.add ((continuous_allAt m).comp (continuous_axisVec.comp continuous_fst)))
  have sL' : L' ⊆ separated m := by
    rintro _ ⟨q, hq, rfl⟩
    exact separated_add _ (sL hq.2)
  have hb' : Before K L' := by
    rintro x hx _ ⟨q, hq, rfl⟩ i j
    have h1 := hb x hx _ hq.2 i j
    have h2 : (0:ℝ) ≤ q.1 := hq.1.1
    rw [PiLp.add_apply, allAt_apply, time_add, time_axisVec]
    linarith
  obtain ⟨B, hB0, hB⟩ := d n m v w K L' hK cL sK sL' hb'
  refine ⟨B * Real.exp Δ, by positivity, fun f h hf hh t ht => ?_⟩
  set k := ⌊t⌋₊
  set r := t - k with hr
  have r0 : 0 ≤ r := sub_nonneg.2 (Nat.floor_le ht)
  have r1 : r ≤ 1 := by have := Nat.lt_floor_add_one t; simp only [hr]; linarith
  have hh' : tsupport (shiftTest (axisVec r) h) ⊆ L' := fun y hy =>
    ⟨(r, y - allAt m (axisVec r)), ⟨⟨r0, r1⟩, hh (tsupport_shiftTest _ h hy)⟩, by simp⟩
  have key := hc.norm_connectedLimit_le ho hΔ v w _ _ _ _ _ (hB f _ hf hh' k)
  have e : shiftTest (axisVec k) (shiftTest (axisVec r) h) = shiftTest (axisVec t) h := by
    rw [shiftTest_add, ← axisVec_add, hr]; congr 2; ring
  have eI : ∫ y, ‖shiftTest (axisVec r) h y‖ = ∫ y, ‖h y‖ :=
    integral_sub_right_eq_self (fun y => ‖h y‖) (allAt m (axisVec r))
  have eT : tensor f (shiftTest (axisVec k) (shiftTest (axisVec r) h))
      ((hb'.mono hf hh').shift k.cast_nonneg) =
      tensor f (shiftTest (axisVec t) h) ((hb.mono hf hh).shift ht) := by
    ext z; simp only [tensor_apply, e]
  rw [eT, e, eI] at key
  refine key.trans ?_
  have : Real.exp (-Δ * k) ≤ Real.exp Δ * Real.exp (-Δ * t) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : t = k + r := by rw [hr]; ring
    nlinarith
  calc _ ≤ B * (∫ x, ‖f x‖) * (∫ y, ‖h y‖) * (Real.exp Δ * Real.exp (-Δ * t)) := by
        gcongr
    _ = _ := by ring

/-! ## From smeared to pointwise bounds -/

theorem integrable_test_mul {n : ℕ} (f : SeparatedTest n) {G : Points n → ℂ}
    (hG : ContinuousOn G (separated n)) : Integrable fun x => f x * G x := by
  have h : IntegrableOn (fun x => f x * G x) (tsupport f) :=
    (f.continuous.continuousOn.mul (hG.mono f.tsupport_subset)).integrableOn_compact
      f.hasCompactSupport.isCompact
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h
  exact subset_tsupport _ (left_ne_zero_of_mul (Function.mem_support.1 hx))

/-- The pointwise connected correlation. -/
def pointConnected (W : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) {n m : ℕ}
    (v : Fin n → C.Token) (w : Fin m → C.Token) (x : Points n) (y : Points m) : ℂ :=
  W (Fin.append v w) (joinPoints x y) - W v x * W w y

theorem join_first_last {n m : ℕ} (z : Points (n + m)) :
    joinPoints (firstPoints z) (lastPoints z) = z := (splitPoints n m).symm_apply_apply z

theorem connectedLimit_eq (hW : ∀ {n : ℕ} (v : Fin n → C.Token), ContinuousOn (W v) (separated n))
    {n m : ℕ} (v : Fin n → C.Token) (w : Fin m → C.Token) (f : SeparatedTest n)
    (h : SeparatedTest m) (hb : Before (tsupport f) (tsupport h)) :
    C.connectedLimit W v w (tensor f h hb) f h =
      ∫ z : Points (n + m), f (firstPoints z) * h (lastPoints z) *
        pointConnected W v w (firstPoints z) (lastPoints z) := by
  have i1 := integrable_test_mul (tensor f h hb) (hW (Fin.append v w))
  have i2 := integrable_split_mul (integrable_test_mul f (hW v)) (integrable_test_mul h (hW w))
  rw [connectedLimit, ← integral_split_mul, ← integral_sub i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [pointConnected, join_first_last, tensor_apply]
  ring

/-- A nonnegative separated test in a small ball. -/
theorem exists_bump {n : ℕ} {x : Points n} {ρ : ℝ} (hρ : 0 < ρ)
    (hs : Metric.closedBall x ρ ⊆ separated n) : ∃ f : SeparatedTest n,
      tsupport f ⊆ Metric.closedBall x ρ ∧ (∀ y, f y = (‖f y‖ : ℂ)) ∧ 0 < ∫ y, ‖f y‖ := by
  let b : ContDiffBump x := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have ts : tsupport (fun y => ((b y : ℝ) : ℂ)) ⊆ Metric.closedBall x ρ := by
    rw [← b.tsupport_eq]
    exact closure_mono fun y hy => by simpa using hy
  have n1 : ∀ y, ‖((b y : ℝ) : ℂ)‖ = b y := fun y => by
    rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]
  refine ⟨⟨fun y => ((b y : ℝ) : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff,
    (isCompact_closedBall x ρ).of_isClosed_subset (isClosed_tsupport _) ts, ts.trans hs⟩, ts,
    fun y => ?_, ?_⟩
  · change ((b y : ℝ) : ℂ) = (‖((b y : ℝ) : ℂ)‖ : ℂ)
    rw [n1]
  · change 0 < ∫ y, ‖((b y : ℝ) : ℂ)‖
    simp_rw [n1]
    exact b.integral_pos

/-- Bounds by `L¹` norms on small tests give the pointwise bound. -/
theorem pointConnected_le (hW : ∀ {n : ℕ} (v : Fin n → C.Token), ContinuousOn (W v) (separated n))
    {n m : ℕ} (v : Fin n → C.Token) (w : Fin m → C.Token) {x : Points n} {y : Points m}
    {K : Set (Points n)} {L : Set (Points m)} (hK : K ∈ 𝓝 x) (hL : L ∈ 𝓝 y)
    (sK : K ⊆ separated n) (sL : L ⊆ separated m) (hb : Before K L) {t : ℝ} (ht : 0 ≤ t) {M : ℝ}
    (bound : ∀ (f : SeparatedTest n) (h : SeparatedTest m) (hf : tsupport f ⊆ K)
      (hh : tsupport h ⊆ L),
      ‖C.connectedLimit W v w (tensor f (shiftTest (axisVec t) h) ((hb.mono hf hh).shift ht)) f
        (shiftTest (axisVec t) h)‖ ≤ (∫ x, ‖f x‖) * (∫ y, ‖h y‖) * M) :
    ‖pointConnected W v w x (y + allAt m (axisVec t))‖ ≤ M := by
  set a := allAt m (axisVec t) with ha
  set H : Points n × Points m → ℂ := fun q => pointConnected W v w q.1 (q.2 + a) with hH
  have sx : x ∈ separated n := sK (mem_of_mem_nhds hK)
  have sy : y + a ∈ separated m := separated_add _ (sL (mem_of_mem_nhds hL))
  have sj : joinPoints x (y + a) ∈ separated (n + m) := by
    refine separated_join (by simpa using sx) (by simpa using sy) fun i j => ?_
    have := hb x (mem_of_mem_nhds hK) y (mem_of_mem_nhds hL) i j
    simp only [firstPoints_join, lastPoints_join, ha, PiLp.add_apply, allAt_apply, time_add,
      time_axisVec]
    linarith
  have cj : Continuous fun q : Points n × Points m => joinPoints q.1 (q.2 + a) :=
    ((splitPoints n m).symm.continuous.comp (WithLp.prod_continuous_toLp 2 _ _)).comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))
  have cH : ContinuousAt H (x, y) := by
    refine ContinuousAt.sub ?_ (ContinuousAt.mul ?_ ?_)
    · exact ContinuousAt.comp (f := fun q : Points n × Points m => joinPoints q.1 (q.2 + a))
        (g := W (Fin.append v w)) ((hW _).continuousAt ((separated _).isOpen.mem_nhds sj))
        cj.continuousAt
    · exact ContinuousAt.comp (f := fun q : Points n × Points m => q.1) (g := W v)
        ((hW _).continuousAt ((separated _).isOpen.mem_nhds sx)) continuousAt_fst
    · exact ContinuousAt.comp (f := fun q : Points n × Points m => q.2 + a) (g := W w)
        ((hW _).continuousAt ((separated _).isOpen.mem_nhds sy))
        (continuousAt_snd.add continuousAt_const)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have near : ∀ᶠ q in 𝓝 x ×ˢ 𝓝 y, ‖H q - H (x, y)‖ ≤ ε := by
    rw [← nhds_prod_eq]
    filter_upwards [cH.eventually (Metric.closedBall_mem_nhds _ hε)] with q hq
    simpa [dist_eq_norm] using hq
  obtain ⟨U, hU, V, hV, hUV⟩ := eventually_prod_iff.1 near |>.imp fun P h => h |>.imp_right
    fun h => h
  obtain ⟨ρ, hρ, bρ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hU hK)
  obtain ⟨σ, hσ, bσ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hV hL)
  obtain ⟨f, tf, ef, If⟩ := exists_bump hρ (fun z hz => sK (bρ hz).2)
  obtain ⟨h, th, eh, Ih⟩ := exists_bump hσ (fun z hz => sL (bσ hz).2)
  have fK : tsupport f ⊆ K := fun z hz => (bρ (tf hz)).2
  have hL' : tsupport h ⊆ L := fun z hz => (bσ (th hz)).2
  have b := bound f h fK hL'
  rw [connectedLimit_eq hW] at b
  set h' := shiftTest (axisVec t) h with hh'
  have Ih' : ∫ y, ‖h' y‖ = ∫ y, ‖h y‖ := integral_sub_right_eq_self (fun y => ‖h y‖) a
  set I := (∫ x, ‖f x‖) * ∫ y, ‖h y‖ with hI
  have I0 : 0 < I := mul_pos If Ih
  have eh' : ∀ y, h' y = (‖h' y‖ : ℂ) := fun y => eh _
  have intf : Integrable f := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have inth : Integrable h' := h'.continuous.integrable_of_hasCompactSupport h'.hasCompactSupport
  have ifh : Integrable fun z : Points (n + m) => f (firstPoints z) * h' (lastPoints z) :=
    integrable_split_mul intf inth
  have total : ∫ z : Points (n + m), f (firstPoints z) * h' (lastPoints z) = (I : ℂ) := by
    rw [integral_split_mul, integral_congr_ae (Eventually.of_forall ef),
      integral_congr_ae (Eventually.of_forall eh'), integral_complex_ofReal,
      integral_complex_ofReal, Ih', hI, Complex.ofReal_mul]
  have totalN : ∫ z : Points (n + m), ‖f (firstPoints z) * h' (lastPoints z)‖ = I := by
    have : (((∫ z : Points (n + m), ‖f (firstPoints z) * h' (lastPoints z)‖) : ℝ) : ℂ) = I := by
      rw [← total, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [norm_mul, Complex.ofReal_mul]
      rw [← ef, ← eh']
    exact_mod_cast this
  have iconst : (I : ℂ) * H (x, y) = ∫ z : Points (n + m),
      f (firstPoints z) * h' (lastPoints z) * H (x, y) := by rw [integral_mul_const, total]
  have hbb : Before (tsupport f) (tsupport h') := (hb.mono fK hL').shift ht
  have iG : Integrable fun z : Points (n + m) => f (firstPoints z) * h' (lastPoints z) *
      pointConnected W v w (firstPoints z) (lastPoints z) := by
    refine ((integrable_test_mul (tensor f h' hbb) (hW (Fin.append v w))).sub
      (integrable_split_mul (integrable_test_mul f (hW v))
        (integrable_test_mul h' (hW w)))).congr (Eventually.of_forall fun z => ?_)
    simp only [pointConnected, join_first_last, tensor_apply, Pi.sub_apply]
    ring
  have diff : ‖(∫ z : Points (n + m), f (firstPoints z) * h' (lastPoints z) *
      pointConnected W v w (firstPoints z) (lastPoints z)) - (I : ℂ) * H (x, y)‖ ≤ I * ε := by
    rw [iconst, ← integral_sub iG (ifh.mul_const _), ← totalN, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (ifh.norm.mul_const ε) (Eventually.of_forall fun z => ?_)
    rw [← mul_sub, norm_mul]
    by_cases h0 : f (firstPoints z) * h' (lastPoints z) = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have z1 := bρ (tf (subset_tsupport _ (left_ne_zero_of_mul h0)))
    have z2 := bσ (th (tsupport_shiftTest _ h (subset_tsupport _ (right_ne_zero_of_mul h0))))
    have := hUV z1.1 z2.1
    simpa [hH, ha] using this
  have hn : ‖(I : ℂ) * H (x, y)‖ = I * ‖H (x, y)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg I0.le]
  have : I * ‖H (x, y)‖ ≤ I * (M + ε) := by
    rw [← hn]
    have := norm_sub_norm_le ((I : ℂ) * H (x, y)) (∫ z : Points (n + m), f (firstPoints z) *
      h' (lastPoints z) * pointConnected W v w (firstPoints z) (lastPoints z))
    rw [norm_sub_rev] at this
    linarith
  exact le_of_mul_le_mul_left this I0

/-- Pointwise exponential clustering, at all real times, locally uniformly in the positions. -/
theorem Converges.pointwise_decay (hc : C.Converges order W) (ho : Tendsto order atTop atTop)
    (hW : ∀ {n : ℕ} (v : Fin n → C.Token), ContinuousOn (W v) (separated n))
    {Δ : ℝ} (hΔ : 0 < Δ) (d : C.UniformLatticeDecayL1 Δ) {n m : ℕ} (v : Fin n → C.Token)
    (w : Fin m → C.Token) {x : Points n} {y : Points m} (hx : x ∈ separated n)
    (hy : y ∈ separated m) (hxy : ∀ i j, time (x i) < time (y j)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ q in 𝓝 (x, y), ∀ t : ℝ, 0 ≤ t →
      ‖pointConnected W v w q.1 (q.2 + allAt m (axisVec t))‖ ≤ B * Real.exp (-Δ * t) := by
  have open1 : ∀ᶠ q : Points n × Points m in 𝓝 x ×ˢ 𝓝 y, ∀ i j, time (q.1 i) < time (q.2 j) := by
    rw [← nhds_prod_eq]
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have c1 : Continuous fun q : Points n × Points m => time (q.1 i) := by unfold time; fun_prop
    have c2 : Continuous fun q : Points n × Points m => time (q.2 j) := by unfold time; fun_prop
    exact c1.continuousAt.eventually_lt c2.continuousAt (hxy i j)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 open1
  obtain ⟨ρ, hρ, bρ⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hP ((separated n).isOpen.mem_nhds hx))
  obtain ⟨σ, hσ, bσ⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hQ ((separated m).isOpen.mem_nhds hy))
  have sK : Metric.closedBall x ρ ⊆ separated n := fun z hz => (bρ hz).2
  have sL : Metric.closedBall y σ ⊆ separated m := fun z hz => (bσ hz).2
  have hb : Before (Metric.closedBall x ρ) (Metric.closedBall y σ) :=
    fun a ha b hb => hPQ (bρ ha).1 (bσ hb).1
  obtain ⟨B, hB0, hB⟩ := hc.smeared_decay_real ho hΔ d v w (isCompact_closedBall x ρ)
    (isCompact_closedBall y σ) sK sL hb
  refine ⟨B, hB0, ?_⟩
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds x hρ) (Metric.ball_mem_nhds y hσ)]
    with q hq t ht
  refine pointConnected_le hW v w
    (mem_of_superset (Metric.isOpen_ball.mem_nhds hq.1) Metric.ball_subset_closedBall)
    (mem_of_superset (Metric.isOpen_ball.mem_nhds hq.2) Metric.ball_subset_closedBall)
    sK sL hb ht fun f h hf hh => (hB f h hf hh t ht).trans_eq ?_
  ring

/-! ## Exact lattice shifts -/

variable (C) in
/-- `j` lattice steps in the time direction. -/
def timeStep (N p : ℕ) (j : ℤ) : Site (C.period p * C.denominator N) :=
  Pi.single timeAxis (j : ZMod (C.period p * C.denominator N).val)

theorem valMinAbs_add_intCast {l : ℕ} [NeZero l] (a : ZMod l) (j : ℤ)
    (h : (a.valMinAbs + j) * 2 ∈ Ioc (-(l : ℤ)) l) :
    (a + (j : ZMod l)).valMinAbs = a.valMinAbs + j :=
  (ZMod.valMinAbs_spec _ _).2 ⟨by simp, h⟩

theorem mesh_pos (N : ℕ) : 0 < C.mesh N := inv_pos.2 (Nat.cast_pos.2 (C.denominator N).pos)

/-- `k` units of physical time are exactly `k * denominator N` steps on lattice `N`. -/
theorem mesh_mul_steps (N k : ℕ) :
    C.mesh N * (((k * (C.denominator N).val : ℕ) : ℤ) : ℝ) = k := by
  have : ((C.denominator N).val : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (C.denominator N).pos.ne'
  rw [mesh]; push_cast; field_simp

/-- A lattice time shift is the physical shift, as long as it does not wrap round. -/
theorem place_add_timeStep (N p : ℕ) (y : Site (C.period p * C.denominator N)) (j : ℤ)
    (h1 : -((C.period p).val / (2:ℝ)) < time (C.place N p y) + C.mesh N * j)
    (h2 : time (C.place N p y) + C.mesh N * j < (C.period p).val / (2:ℝ)) :
    C.place N p (y + C.timeStep N p j) = C.place N p y + axisVec (C.mesh N * j) := by
  have hm := mesh_pos (C := C) N
  have hD : C.mesh N * ((C.denominator N).val : ℝ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (C.denominator N).pos.ne')
  have hl : (((C.period p * C.denominator N).val : ℤ) : ℝ) =
      (C.period p).val * (C.denominator N).val := by
    rw [Int.cast_natCast, ← Nat.cast_mul]; rfl
  haveI : NeZero (C.period p * C.denominator N).val := ⟨(C.period p * C.denominator N).pos.ne'⟩
  have tp : time (C.place N p y) = C.mesh N * ((y timeAxis).valMinAbs : ℝ) := rfl
  rw [tp] at h1 h2
  have key : (y timeAxis + (j : ZMod (C.period p * C.denominator N).val)).valMinAbs =
      (y timeAxis).valMinAbs + j := by
    apply valMinAbs_add_intCast
    constructor
    · have : (-(((C.period p * C.denominator N).val : ℤ)) : ℝ) <
          ((((y timeAxis).valMinAbs + j) * 2 : ℤ) : ℝ) := by
        rw [hl]; push_cast [-PNat.mul_coe]
        refine lt_of_mul_lt_mul_left ?_ hm.le
        have : C.mesh N * -(((C.period p).val : ℝ) * (C.denominator N).val) =
            -((C.period p).val : ℝ) := by linear_combination -((C.period p).val : ℝ) * hD
        rw [this]
        have e : C.mesh N * ((((y timeAxis).valMinAbs : ℝ) + j) * 2) =
          2 * (C.mesh N * ((y timeAxis).valMinAbs : ℝ) + C.mesh N * j) := by ring
        rw [e]; linarith only [h1]
      exact_mod_cast this
    · have : ((((y timeAxis).valMinAbs + j) * 2 : ℤ) : ℝ) ≤
          (((C.period p * C.denominator N).val : ℤ) : ℝ) := by
        rw [hl]; push_cast [-PNat.mul_coe]
        refine le_of_mul_le_mul_left ?_ hm
        have : C.mesh N * (((C.period p).val : ℝ) * (C.denominator N).val) =
            ((C.period p).val : ℝ) := by linear_combination ((C.period p).val : ℝ) * hD
        rw [this]
        have e : C.mesh N * ((((y timeAxis).valMinAbs : ℝ) + j) * 2) =
          2 * (C.mesh N * ((y timeAxis).valMinAbs : ℝ) + C.mesh N * j) := by ring
        rw [e]; linarith only [h2]
      exact_mod_cast this
  ext i
  by_cases hi : i = timeAxis
  · subst hi
    have : C.place N p (y + C.timeStep N p j) timeAxis = C.mesh N *
      ((y timeAxis + (j : ZMod (C.period p * C.denominator N).val)).valMinAbs : ℝ) := by
      simp [place, timeStep]
    rw [this, key]
    simp [place, axisVec, mul_add]
  · simp [place, timeStep, axisVec, hi]
    exact Or.inl (add_zero _)

/-- Physical positions of a tuple of sites. -/
def places (N p : ℕ) {n : ℕ} (x : Fin n → Site (C.period p * C.denominator N)) : Points n :=
  WithLp.toLp 2 fun i => C.place N p (x i)

/-- The shifted test at shifted sites is the test at the original sites. -/
theorem shiftTest_places {N p n : ℕ} {f : SeparatedTest n} {j : ℤ} (hf : C.suitable p f)
    (hs : C.suitable p (shiftTest (axisVec (C.mesh N * j)) f))
    (y : Fin n → Site (C.period p * C.denominator N)) :
    shiftTest (axisVec (C.mesh N * j)) f (places N p fun i => y i + C.timeStep N p j) =
      f (places N p y) := by
  by_cases h0 : f (places N p y) = 0
  · rw [h0]
    by_contra h1
    apply h1
    have m1 := subset_tsupport _ (Function.mem_support.2 h1)
    have m2 := tsupport_shiftTest _ f m1
    have e : ∀ i, C.place N p (y i) = C.place N p (y i + C.timeStep N p j) +
        axisVec (C.mesh N * (-j : ℤ)) := fun i => by
      have b := hf m2 i timeAxis
      have b' : time ((places N p fun i => y i + C.timeStep N p j) i) - C.mesh N * j =
          (places N p (fun i => y i + C.timeStep N p j) -
            allAt n (axisVec (C.mesh N * j))) i timeAxis := by
        simp [time, axisVec]
      rw [← b'] at b
      have := place_add_timeStep (C := C) N p (y i + C.timeStep N p j) (-j)
        (by push_cast; have := b.1; change _ < time (C.place N p _) - _ at this; linarith)
        (by push_cast; have := b.2; change time (C.place N p _) - _ < _ at this; linarith)
      rw [← this]
      congr 1
      rw [add_assoc, timeStep, timeStep, ← Pi.single_add, ← Int.cast_add, add_neg_cancel,
        Int.cast_zero, Pi.single_zero, add_zero]
    rw [shiftTest_apply, ← h0]
    congr 1
    ext i : 1
    change C.place N p (y i + C.timeStep N p j) - axisVec (C.mesh N * j) = C.place N p (y i)
    rw [e i, sub_eq_add_neg]
    congr 1
    ext a
    by_cases ha : a = timeAxis <;> simp [axisVec, ha]
  · have m : places N p y + allAt n (axisVec (C.mesh N * j)) ∈
        tsupport (shiftTest (axisVec (C.mesh N * j)) f) :=
      subset_tsupport _ (Function.mem_support.2 (by simpa using h0))
    rw [shiftTest_apply]
    congr 1
    ext i : 1
    have b := hs m i timeAxis
    have b' : (places N p y + allAt n (axisVec (C.mesh N * j))) i timeAxis =
        time (C.place N p (y i)) + C.mesh N * j := by simp [time, axisVec, places]
    rw [b'] at b
    change C.place N p (y i + C.timeStep N p j) - axisVec (C.mesh N * j) = C.place N p (y i)
    rw [place_add_timeStep N p (y i) j b.1 b.2, add_sub_cancel_right]

theorem smear_eq (N p : ℕ) {n : ℕ} (v : Fin n → C.Token) (f : SeparatedTest n) :
    C.smear N p v f = (C.mesh N : ℂ) ^ (4 * n) * ∑ x, f (places N p x) * C.finiteMoment N p v x :=
  rfl

/-- Smearing with a test shifted by `j` mesh steps is smearing translated insertions. -/
theorem smear_shiftTest {N p n : ℕ} (w : Fin n → C.Token) {f : SeparatedTest n} {j : ℤ}
    (hf : C.suitable p f) (hs : C.suitable p (shiftTest (axisVec (C.mesh N * j)) f)) :
    C.smear N p w (shiftTest (axisVec (C.mesh N * j)) f) = (C.mesh N : ℂ) ^ (4 * n) *
      ∑ y, f (places N p y) * C.finiteMoment N p w fun i => y i + C.timeStep N p j := by
  rw [smear_eq, ← Equiv.sum_comp (Equiv.addRight fun _ : Fin n => C.timeStep N p j)]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← shiftTest_places hf hs y]
  rfl

theorem smear_tensor (N p : ℕ) {n m : ℕ} (v : Fin n → C.Token) (w : Fin m → C.Token)
    (f : SeparatedTest n) (h : SeparatedTest m) (hb : Before (tsupport f) (tsupport h)) :
    C.smear N p (Fin.append v w) (tensor f h hb) = (C.mesh N : ℂ) ^ (4 * (n + m)) *
      ∑ x, ∑ y, f (places N p x) * h (places N p y) *
        C.finiteMoment N p (Fin.append v w) (Fin.append x y) := by
  rw [smear_eq, ← Equiv.sum_comp (Fin.appendEquiv n m), Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have h1 : firstPoints (places N p (Fin.append x y)) = places N p x := by
    ext i : 1; simp [firstPoints, places]
  have h2 : lastPoints (places N p (Fin.append x y)) = places N p y := by
    ext i : 1; simp [lastPoints, places]
  change tensor f h hb (places N p (Fin.append x y)) * _ = _
  rw [tensor_apply, h1, h2]
  rfl

variable (C) in
/-- Connected moment at sites. -/
def siteConnected (N p : ℕ) {n m : ℕ} (v : Fin n → C.Token) (w : Fin m → C.Token)
    (x : Fin n → Site (C.period p * C.denominator N))
    (y : Fin m → Site (C.period p * C.denominator N)) : ℂ :=
  C.finiteMoment N p (Fin.append v w) (Fin.append x y) -
    C.finiteMoment N p v x * C.finiteMoment N p w y

theorem connected_eq (N p : ℕ) {n m : ℕ} (v : Fin n → C.Token) (w : Fin m → C.Token)
    (f : SeparatedTest n) (h : SeparatedTest m) (hb : Before (tsupport f) (tsupport h)) :
    C.connected N p v w (tensor f h hb) f h = (C.mesh N : ℂ) ^ (4 * (n + m)) *
      ∑ x, ∑ y, f (places N p x) * h (places N p y) * C.siteConnected N p v w x y := by
  have : C.smear N p v f * C.smear N p w h = (C.mesh N : ℂ) ^ (4 * (n + m)) *
      ∑ x, ∑ y, f (places N p x) * h (places N p y) *
        (C.finiteMoment N p v x * C.finiteMoment N p w y) := by
    rw [smear_eq, smear_eq, mul_add, pow_add, mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [connected, smear_tensor, this, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, siteConnected, mul_sub]

/-- The object bounded in `UniformLatticeDecay`, written with fixed tests and the second group
of insertions moved by exactly `t * denominator N` lattice steps. This is the form a transfer
matrix acts on. -/
theorem connected_shift_eq {N p n m : ℕ} (v : Fin n → C.Token) (w : Fin m → C.Token)
    (f : SeparatedTest n) (h : SeparatedTest m) (hb : Before (tsupport f) (tsupport h)) (t : ℕ)
    (hh : C.suitable p h) (hs : C.suitable p (shiftTest (axisVec t) h)) :
    C.connected N p v w (tensor f (shiftTest (axisVec t) h) (hb.shift t.cast_nonneg)) f
        (shiftTest (axisVec t) h) = (C.mesh N : ℂ) ^ (4 * (n + m)) *
      ∑ x, ∑ y, f (places N p x) * h (places N p y) * C.siteConnected N p v w x
        fun i => y i + C.timeStep N p (t * (C.denominator N).val : ℕ) := by
  have et := mesh_mul_steps (C := C) N t
  rw [connected_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight fun _ : Fin m =>
    C.timeStep N p (t * (C.denominator N).val : ℕ))]
  refine Finset.sum_congr rfl fun y _ => ?_
  have := shiftTest_places (C := C) (N := N) (j := ((t * (C.denominator N).val : ℕ) : ℤ)) hh
    (by rw [et]; exact hs) y
  rw [et] at this
  rw [← this]
  rfl

/-! ## A bound at lattice sites implies the smeared hypothesis -/

/-- Coordinates of a configuration as one long vector. -/
def flatPoints (n : ℕ) : EuclideanSpace ℝ (Fin n × Axis) ≃ₗᵢ[ℝ] Points n where
  toFun q := WithLp.toLp 2 fun i => WithLp.toLp 2 fun a => q (i, a)
  invFun x := WithLp.toLp 2 fun q => x q.1 q.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' q := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => PiLp.norm_sq_eq_of_L2 _ _

open scoped Pointwise in
/-- Lattice sums of `‖f‖` are at most twice its integral on fine meshes, for every period. -/
theorem eventually_riemann_le (C : WilsonFamily g) {n : ℕ} (f : SeparatedTest n) :
    ∀ᶠ N in atTop, ∀ p, C.mesh N ^ (4 * n) *
      ∑ x : Fin n → Site (C.period p * C.denominator N), ‖f (places N p x)‖ ≤
        2 * ∫ x, ‖f x‖ := by
  by_cases h0 : ∀ x, f x = 0
  · simp [h0]
  push Not at h0
  obtain ⟨x0, hx0⟩ := h0
  have pos : 0 < ∫ x, ‖f x‖ := f.continuous.norm.integral_pos_of_hasCompactSupport_nonneg_nonzero
    f.hasCompactSupport.norm (fun _ => norm_nonneg _) (norm_ne_zero_iff.2 hx0)
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x0 (subset_tsupport _ hx0))
  let u : (Fin n × Axis → ℝ) → Points n := fun q => flatPoints n (WithLp.toLp 2 q)
  let F : (Fin n × Axis → ℝ) → ℝ := fun q => ‖f (u q)‖
  have cu : Continuous u := (flatPoints n).continuous.comp (PiLp.continuous_toLp 2 _)
  have cF : Continuous F := (f.continuous.comp cu).norm
  let s : Set (Fin n × Axis → ℝ) := Metric.closedBall 0 R
  have sF : ∀ q, F q ≠ 0 → q ∈ s := fun q hq => by
    have m := hR _ (subset_tsupport _ (norm_ne_zero_iff.1 hq))
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0]
    exact fun i => (PiLp.norm_apply_le (u q i.1) i.2).trans ((PiLp.norm_apply_le _ i.1).trans m)
  have iF : ∫ q in s, F q = ∫ x, ‖f x‖ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      fun q hq => by_contra fun h => hq (sF q h)]
    exact ((flatPoints n).measurePreserving.comp (PiLp.volume_preserving_toLp _)).integral_comp
      ((flatPoints n).toHomeomorph.measurableEmbedding.comp
        (MeasurableEquiv.toLp 2 (Fin n × Axis → ℝ)).measurableEmbedding) (fun x => ‖f x‖)
  have fr : volume (frontier s) = 0 := (convex_closedBall _ _).addHaar_frontier volume
  have lim := (tendsto_tsum_div_pow_atTop_integral s F cF Metric.isBounded_closedBall
    measurableSet_closedBall fr).comp
      C.denominatorStrict.tendsto_atTop
  rw [iF] at lim
  filter_upwards [lim.eventually_le_const (show ∫ x, ‖f x‖ < 2 * ∫ x, ‖f x‖ by linarith)]
    with N hN p
  refine le_trans ?_ hN
  have hD : ((C.denominator N).val : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (C.denominator N).pos.ne'
  set Λ : Set (Fin n × Axis → ℝ) :=
    ↑(Submodule.span ℤ (range (Pi.basisFun ℝ (Fin n × Axis)))) with hΛ
  set S : Set (Fin n × Axis → ℝ) := s ∩ ((C.denominator N).val : ℝ)⁻¹ • Λ with hS
  have fin : S.Finite := by
    have k := (ZSpan.setFinite_inter (Pi.basisFun ℝ (Fin n × Axis))
      (Metric.isBounded_closedBall (x := (0 : Fin n × Axis → ℝ))
        (r := (C.denominator N).val * R))).image fun q => ((C.denominator N).val : ℝ)⁻¹ • q
    refine k.subset ?_
    rintro _ ⟨hq, q, hqΛ, rfl⟩
    refine ⟨q, ⟨?_, hqΛ⟩, rfl⟩
    have hq' : ‖((C.denominator N).val : ℝ)⁻¹ • q‖ ≤ R := mem_closedBall_zero_iff.1 hq
    rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ (by positivity)] at hq'
    exact mem_closedBall_zero_iff.2 hq'
  have ts : ∑' q : S, F q = ∑ q ∈ fin.toFinset, F q := by
    rw [← Finset.tsum_subtype' fin.toFinset F, fin.coe_toFinset]
  have ec : C.mesh N ^ (4 * n) = (((C.denominator N).val : ℝ) ^ Fintype.card (Fin n × Axis))⁻¹ := by
    rw [mesh, inv_pow]; congr 2; simp [mul_comm]
  change _ ≤ (∑' q : S, F q) / _
  rw [ts, ec, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  classical
  let e : (Fin n → Site (C.period p * C.denominator N)) → (Fin n × Axis → ℝ) :=
    fun x q => C.mesh N * ((x q.1 q.2).valMinAbs : ℝ)
  have ei : Function.Injective e := fun x y h => by
    funext i a
    have := congrFun h (i, a)
    exact ZMod.injective_valMinAbs (Int.cast_injective
      (mul_left_cancel₀ (mesh_pos (C := C) N).ne' this))
  have eF : ∀ x, ‖f (places N p x)‖ = F (e x) := fun _ => rfl
  simp_rw [eF]
  rw [← Finset.sum_filter_ne_zero, ← Finset.sum_image (f := F) (g := e) (ei.injOn)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
  intro q hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
  rw [Set.Finite.mem_toFinset]
  refine ⟨sF _ (Finset.mem_filter.1 hx).2, fun q => ((x q.1 q.2).valMinAbs : ℝ), ?_, rfl⟩
  rw [hΛ, SetLike.mem_coe, (Pi.basisFun ℝ (Fin n × Axis)).mem_span_iff_repr_mem ℤ]
  exact fun q => ⟨(x q.1 q.2).valMinAbs, by simp⟩

variable (C) in
/-- HYPOTHESIS. Decay of connected moments at sites whose physical positions lie in compact
time-ordered sets. The second group is moved by exactly `t` units of physical time. This is
stronger than what `Converges` controls, which is only smeared moments. -/
def SiteLatticeDecay (Δ : ℝ) : Prop :=
  ∀ (n m : ℕ) (v : Fin n → C.Token) (w : Fin m → C.Token) (K : Set (Points n))
    (L : Set (Points m)), IsCompact K → IsCompact L → K ⊆ separated n → L ⊆ separated m →
    Before K L → ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℕ, ∀ᶠ p in atTop, ∃ᶠ N in atTop,
      ∀ x y, places N p x ∈ K → places N p y ∈ L →
        ‖C.siteConnected N p v w x
          fun i => y i + C.timeStep N p (t * (C.denominator N).val : ℕ)‖ ≤ B * C.thermal Δ p t

/-- The site bound implies the `L¹` bound, with constant `4 B`. -/
theorem SiteLatticeDecay.uniformLatticeDecayL1 {Δ : ℝ} (d : C.SiteLatticeDecay Δ) :
    C.UniformLatticeDecayL1 Δ := by
  intro n m v w K L cK cL sK sL hb
  obtain ⟨B, hB0, hB⟩ := d n m v w K L cK cL sK sL hb
  refine ⟨4 * B, by positivity, fun f h hf hh t => ?_⟩
  filter_upwards [hB t, C.eventually_suitable h, C.eventually_suitable (shiftTest (axisVec t) h)]
    with p hp s1 s2
  refine (hp.and_eventually ((C.eventually_riemann_le f).and (C.eventually_riemann_le h))).mono ?_
  rintro N ⟨b, rf, rh⟩
  have th : 0 ≤ C.thermal Δ p t := by unfold thermal; positivity
  have hm := mesh_pos (C := C) N
  rw [connected_shift_eq v w f h (hb.mono hf hh) t s1 s2, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hm.le]
  calc _ ≤ C.mesh N ^ (4 * (n + m)) * ∑ x, ∑ y,
        ‖f (places N p x)‖ * ‖h (places N p y)‖ * (B * C.thermal Δ p t) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_mul, norm_mul]
        by_cases hx : f (places N p x) = 0
        · simp [hx]
        by_cases hy : h (places N p y) = 0
        · simp [hy]
        exact mul_le_mul_of_nonneg_left
          (b x y (hf (subset_tsupport _ hx)) (hh (subset_tsupport _ hy))) (by positivity)
    _ = (C.mesh N ^ (4 * n) * ∑ x, ‖f (places N p x)‖) *
        (C.mesh N ^ (4 * m) * ∑ y, ‖h (places N p y)‖) * (B * C.thermal Δ p t) := by
        rw [mul_mul_mul_comm (C.mesh N ^ (4 * n)), Finset.sum_mul_sum, ← pow_add, ← mul_add,
          mul_assoc, Finset.sum_mul]
        simp_rw [Finset.sum_mul]
    _ ≤ (2 * ∫ x, ‖f x‖) * (2 * ∫ y, ‖h y‖) * (B * C.thermal Δ p t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (rf p) (rh p) (by positivity) (by positivity))
          (by positivity)
    _ = _ := by ring

end WilsonFamily

/-! ## Conclusion for a limiting hierarchy -/

namespace Hierarchy.Properties
open WilsonFamily
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C} {order : ℕ → ℕ}

/-- Smeared clustering of the unselected correlations of the hierarchy, at integer times. -/
theorem smeared_decay (P : T.Properties order) (ho : StrictMono order) {Δ : ℝ} (hΔ : 0 < Δ)
    (d : C.UniformLatticeDecay Δ) {n m : ℕ} (v : Fin n → C.Token) (w : Fin m → C.Token)
    (f : SeparatedTest n) (h : SeparatedTest m) (hb : Before (tsupport f) (tsupport h)) :
    ∃ A : ℝ, ∀ t : ℕ,
      ‖(∫ z, tensor f (shiftTest (axisVec t) h) (hb.shift t.cast_nonneg) z *
          T.correlation none (T.project ∘ Fin.append v w) z) -
        (∫ x, f x * T.correlation none (T.project ∘ v) x) *
          ∫ y, shiftTest (axisVec t) h y * T.correlation none (T.project ∘ w) y‖ ≤
        A * Real.exp (-Δ * t) :=
  P.wilson.smeared_decay ho.tendsto_atTop hΔ d v w f h hb

/-- Pointwise clustering of the unselected correlations at every real time `t ≥ 0`, with one
constant for all positions near `(x, y)`. -/
theorem pointwise_decay (P : T.Properties order) (ho : StrictMono order) {Δ : ℝ} (hΔ : 0 < Δ)
    (d : C.UniformLatticeDecayL1 Δ) {n m : ℕ} (v : Fin n → C.Token) (w : Fin m → C.Token)
    {x : Points n} {y : Points m} (hx : x ∈ separated n) (hy : y ∈ separated m)
    (hxy : ∀ i j, time (x i) < time (y j)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ q in 𝓝 (x, y), ∀ t : ℝ, 0 ≤ t →
      ‖T.correlation none (T.project ∘ Fin.append v w)
          (joinPoints q.1 (q.2 + allAt m (axisVec t))) -
        T.correlation none (T.project ∘ v) q.1 *
          T.correlation none (T.project ∘ w) (q.2 + allAt m (axisVec t))‖ ≤
        B * Real.exp (-Δ * t) :=
  P.wilson.pointwise_decay ho.tendsto_atTop
    (fun v => (P.reconstruction.smooth none (T.project ∘ v)).continuousOn) hΔ d v w hx hy hxy

/-- The same for arbitrary field labels, since every label is the projection of a token. -/
theorem pointwise_decay_tags (P : T.Properties order) (ho : StrictMono order) {Δ : ℝ}
    (hΔ : 0 < Δ) (d : C.UniformLatticeDecayL1 Δ) {n m : ℕ} (a : Fin n → T.Tag)
    (b : Fin m → T.Tag) {x : Points n} {y : Points m} (hx : x ∈ separated n)
    (hy : y ∈ separated m) (hxy : ∀ i j, time (x i) < time (y j)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ q in 𝓝 (x, y), ∀ t : ℝ, 0 ≤ t →
      ‖T.correlation none (Fin.append a b) (joinPoints q.1 (q.2 + allAt m (axisVec t))) -
        T.correlation none a q.1 * T.correlation none b (q.2 + allAt m (axisVec t))‖ ≤
        B * Real.exp (-Δ * t) := by
  choose r hr using P.reconstruction.represents
  have ea : T.project ∘ (r ∘ a) = a := funext fun i => hr (a i)
  have eb : T.project ∘ (r ∘ b) = b := funext fun i => hr (b i)
  have eab : T.project ∘ Fin.append (r ∘ a) (r ∘ b) = Fin.append a b := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hr]
  have := P.pointwise_decay ho hΔ d (r ∘ a) (r ∘ b) hx hy hxy
  rwa [ea, eb, eab] at this

end Hierarchy.Properties
end YangMills

#print axioms YangMills.Hierarchy.Properties.smeared_decay
#print axioms YangMills.Hierarchy.Properties.pointwise_decay
#print axioms YangMills.Hierarchy.Properties.pointwise_decay_tags
#print axioms YangMills.WilsonFamily.Converges.norm_connectedLimit_le_of_error
#print axioms YangMills.WilsonFamily.Converges.eventually_bounded
#print axioms YangMills.WilsonFamily.SiteLatticeDecay.uniformLatticeDecayL1
#print axioms YangMills.WilsonFamily.connected_shift_eq
