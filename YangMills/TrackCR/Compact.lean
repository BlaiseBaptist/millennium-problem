import YangMills.TrackSF.Flow

/-!
# Track CR, part 1: the box value is continuous in the weight, and a width bound gives compactness

Weights are written as `exp ∘ h` with `h : C(SU(2), ℝ)`, in the sup norm of `h`.

* `abs_defectW_sub_le`: the box value `defectW · L` is Lipschitz in `sup |log f - log g|`, with the plaquette
  count as constant. Every group, every positive continuous weight.
* `log_lipschitz`: `Curv torusSU2 f κ` (second differences of `log f` at least `-κ s²`) bounds the first
  differences: `|log f (u γ(s) u⁻¹ x) - log f x| ≤ κ (π² + 1) |s|`. So the logarithms are equicontinuous.
* `isCompact_wts`: the class weights of width at most `κ`, with nonnegative character coefficients and
  `|log f| ≤ κ π²`, form a compact set.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
open YangMillsMassGap.R5

noncomputable section

namespace YangMills.TrackCR

open YangMills.TrackF YangMills.TrackBE

/-! ## Continuity of the box value -/

theorem ZW_pos {d : ℕ} {G : UGroup d} {f : G.carrier → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (z : G.carrier) (N : Fin 4 → ℕ) : 0 < ZW G f z N := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hf.log fun x => (hf0 x).ne').continuousOn
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 trivial)
  exact (Real.exp_pos _).trans_le (ZW_bounds hf hf0 h0 (fun x => hC x trivial) z N).1

theorem ZW_le_mul {d : ℕ} {G : UGroup d} {f g : G.carrier → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 < f x) (hg : Continuous g) (hg0 : ∀ x, 0 < g x) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, Real.log (f x) - Real.log (g x) ≤ ε) (z : G.carrier) (N : Fin 4 → ℕ) :
    ZW G f z N ≤ Real.exp (nP N * ε) * ZW G g z N := by
  unfold ZW
  split_ifs with hN
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(hN μ).ne'⟩
    have hcard : (Fintype.card (Plaquette (QTorus N)) : ℝ) = nP N := by
      rw [card_plaquette, nP]; push_cast; simp [ZMod.card]
    have hc : ∀ k : G.carrier → ℝ, Continuous k → Continuous fun U : GaugeConfig G (QTorus N) =>
        ∏ p : Plaquette (QTorus N), k (twist z p * plaquetteHolonomy U p) := fun k hk =>
      continuous_finsetProd _ fun p _ => hk.comp (continuous_const.mul (continuous_holonomy p))
    have hi : ∀ x, f x ≤ Real.exp ε * g x := fun x => by
      rw [← Real.log_le_log_iff (hf0 x) (mul_pos (Real.exp_pos _) (hg0 x)),
        Real.log_mul (Real.exp_pos _).ne' (hg0 x).ne', Real.log_exp]
      linarith [h x]
    have e2 : Real.exp (nP N * ε) = ∏ _p : Plaquette (QTorus N), Real.exp ε := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, hcard]
    rw [← integral_const_mul]
    refine integral_mono (integrable_of_cont _ (hc f hf))
      (integrable_of_cont _ (continuous_const.mul (hc g hg))) fun U => ?_
    simp only [e2, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _ => (hf0 _).le) fun _ _ => hi _
  · rw [mul_one]; exact Real.one_le_exp (mul_nonneg (nP_nonneg N) hε)

theorem log_ZW_sub_le {d : ℕ} {G : UGroup d} {f g : G.carrier → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 < f x) (hg : Continuous g) (hg0 : ∀ x, 0 < g x) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, |Real.log (f x) - Real.log (g x)| ≤ ε) (z : G.carrier) (N : Fin 4 → ℕ) :
    |Real.log (ZW G f z N) - Real.log (ZW G g z N)| ≤ nP N * ε := by
  have key : ∀ f g : G.carrier → ℝ, Continuous f → (∀ x, 0 < f x) → Continuous g →
      (∀ x, 0 < g x) → (∀ x, Real.log (f x) - Real.log (g x) ≤ ε) →
      Real.log (ZW G f z N) - Real.log (ZW G g z N) ≤ nP N * ε := by
    intro f g hf hf0 hg hg0 h
    have h1 := Real.log_le_log (ZW_pos hf hf0 z N) (ZW_le_mul hf hf0 hg hg0 hε h z N)
    rw [Real.log_mul (Real.exp_pos _).ne' (ZW_pos hg hg0 z N).ne', Real.log_exp] at h1
    linarith
  refine abs_le.2 ⟨?_, key f g hf hf0 hg hg0 fun x => (abs_le.1 (h x)).2⟩
  linarith [key g f hg hg0 hf hf0 fun x => by linarith [(abs_le.1 (h x)).1]]

/-- **The box value is Lipschitz in the logarithm of the weight.** -/
theorem abs_defectW_sub_le {d : ℕ} {G : UGroup d} {f g : G.carrier → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 < f x) (hg : Continuous g) (hg0 : ∀ x, 0 < g x) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, |Real.log (f x) - Real.log (g x)| ≤ ε) (M : ℕ) :
    |defectW G f M - defectW G g M| ≤
      (2 * nP ![M, 2 * M, 2 * M, 2 * M] + nP ![2 * M, 2 * M, 2 * M, 2 * M]) * ε := by
  have h1 := abs_le.1 (log_ZW_sub_le hf hf0 hg hg0 hε h 1 ![M, 2 * M, 2 * M, 2 * M])
  have h2 := abs_le.1 (log_ZW_sub_le hf hf0 hg hg0 hε h 1 ![2 * M, 2 * M, 2 * M, 2 * M])
  unfold defectW E8.seed0
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## A lower bound on second differences and a bound on the oscillation give a Lipschitz bound -/

theorem first_diff_le {a : ℕ → ℝ} {c B : ℝ} (h : ∀ k, -c ≤ a (k + 2) + a k - 2 * a (k + 1))
    (hB : ∀ k, a k - a 0 ≤ B) (n : ℕ) :
    n * (a 1 - a 0) ≤ B + c * (n * (n - 1) / 2) := by
  have h1 : ∀ k : ℕ, (a 1 - a 0) - k * c ≤ a (k + 1) - a k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => have := h k; push_cast; linarith
  have h2 : ∀ n : ℕ, n * (a 1 - a 0) - c * (n * (n - 1) / 2) ≤ a n - a 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h1 n
      push_cast
      have e : ((n : ℝ) + 1) * (a 1 - a 0) - c * ((n + 1) * (n + 1 - 1) / 2) =
          (n * (a 1 - a 0) - c * (n * (n - 1) / 2)) + ((a 1 - a 0) - n * c) := by ring
      rw [e]; linarith
  linarith [h2 n, hB n]

theorem log_shift_le {f : S2 → ℝ} {κ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (hκ : 0 ≤ κ)
    (C : Curv torusSU2 f κ) (u x : S2) (s : ℝ) :
    Real.log (f (u * γsu2 s * u⁻¹ * x)) - Real.log (f x) ≤ κ * (Real.pi ^ 2 + 1) * |s| := by
  have hosc := C.osc hκ hf hf0
  have hp : 0 ≤ κ * Real.pi ^ 2 := by positivity
  have g0 : γsu2 0 = 1 := by
    have := γ_add 0 0
    rw [add_zero] at this
    exact (mul_eq_left (a := γsu2 0)).1 this.symm
  rcases eq_or_ne s 0 with rfl | hs
  · rw [g0]; simp
  have hs0 : 0 < |s| := abs_pos.2 hs
  rcases le_or_gt |s| 1 with h1 | h1
  swap
  · refine (hosc _ _).trans ?_
    nlinarith [mul_nonneg hκ (abs_nonneg s)]
  set a : ℕ → ℝ := fun k => Real.log (f (u * γsu2 (k * s) * u⁻¹ * x)) with ha
  have a0 : a 0 = Real.log (f x) := by simp [ha, g0]
  have a1 : a 1 = Real.log (f (u * γsu2 s * u⁻¹ * x)) := by simp [ha]
  have hsec : ∀ k, -(κ * s ^ 2) ≤ a (k + 2) + a k - 2 * a (k + 1) := by
    intro k
    have h := C u s (u * γsu2 (((k + 1 : ℕ) : ℝ) * s) * u⁻¹ * x)
    have e : ∀ r t : ℝ, u * γsu2 r * u⁻¹ * (u * γsu2 t * u⁻¹ * x) = u * γsu2 (r + t) * u⁻¹ * x :=
      fun r t => by rw [γ_add]; group
    change _ ≤ Real.log (f (u * γsu2 s * u⁻¹ * _)) + Real.log (f (u * γsu2 (-s) * u⁻¹ * _)) - _ at h
    rw [e, e, show s + ((k + 1 : ℕ) : ℝ) * s = ((k + 2 : ℕ) : ℝ) * s by push_cast; ring,
      show -s + ((k + 1 : ℕ) : ℝ) * s = (k : ℝ) * s by push_cast; ring] at h
    exact h
  have h2 := first_diff_le hsec (fun k => by rw [a0]; exact hosc _ _) ⌈1 / |s|⌉₊
  rw [← a0, ← a1]
  set n := ⌈1 / |s|⌉₊
  have hn1 : 1 / |s| ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < 1 / |s| + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have k1 : 1 ≤ n * |s| := by rwa [div_le_iff₀ hs0] at hn1
  have k2 : (n - 1) * |s| ≤ 1 := by
    have := (sub_lt_iff_lt_add.2 hn2).le
    rwa [le_div_iff₀ hs0] at this
  rw [← sq_abs s] at h2
  refine le_of_mul_le_mul_left (h2.trans ?_) hn0
  have e1 : κ * |s| ^ 2 * (n * (n - 1) / 2) = κ * (n * |s|) * ((n - 1) * |s|) / 2 := by ring
  have k3 : 0 ≤ κ * (n * |s|) := by positivity
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left k2 k3, mul_le_mul_of_nonneg_left k1 hp]

/-- **A width bound makes `log f` Lipschitz along the torus directions.** -/
theorem log_lipschitz {f : S2 → ℝ} {κ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (hκ : 0 ≤ κ)
    (C : Curv torusSU2 f κ) (u x : S2) (s : ℝ) :
    |Real.log (f (u * γsu2 s * u⁻¹ * x)) - Real.log (f x)| ≤ κ * (Real.pi ^ 2 + 1) * |s| := by
  refine abs_le.2 ⟨?_, log_shift_le hf hf0 hκ C u x s⟩
  have h := log_shift_le hf hf0 hκ C u (u * γsu2 s * u⁻¹ * x) (-s)
  have e : u * γsu2 (-s) * u⁻¹ * (u * γsu2 s * u⁻¹ * x) = x := by
    rw [← γ_inv]; group
  rw [e, abs_neg] at h
  linarith

/-- The angle between two points, as a continuous function that vanishes on the diagonal. -/
theorem exists_small_angle (x y : S2) : ∃ (u : S2) (s : ℝ), y = u * γsu2 s * u⁻¹ * x ∧
    |s| ≤ Real.sqrt (Real.pi ^ 2 / 2 * (1 - ht (y * x⁻¹))) := by
  obtain ⟨u, s, hs, hk⟩ := su2_cover (y * x⁻¹)
  refine ⟨u, s, by rw [← hk]; group, Real.le_sqrt_of_sq_le ?_⟩
  have h1 : ht (y * x⁻¹) = Real.cos s := by rw [hk, ht_conj, ht_torus]
  have h2 := Real.cos_le_one_sub_mul_cos_sq hs
  have hp := Real.pi_pos
  rw [h1, sq_abs]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.pi ^ 2 / 2 by positivity)
  have e : Real.pi ^ 2 / 2 * (1 - 2 / Real.pi ^ 2 * s ^ 2) = Real.pi ^ 2 / 2 - s ^ 2 := by
    field_simp
  rw [e] at h3
  linarith

/-! ## The compact set of weights -/

/-- The weight with logarithm `h`. -/
def wt (h : C(S2, ℝ)) : S2 → ℝ := fun x => Real.exp (h x)

theorem wt_pos (h : C(S2, ℝ)) (x : S2) : 0 < wt h x := Real.exp_pos _

theorem continuous_wt (h : C(S2, ℝ)) : Continuous (wt h) := Real.continuous_exp.comp h.continuous

/-- Logarithms of class weights with width at most `κ`, nonnegative character coefficients and
`|log f| ≤ κ π²`. The last condition is what the normalization `∫ f = 1` gives. -/
def Wts (κ : ℝ) : Set C(S2, ℝ) :=
  {h | (∀ x, |h x| ≤ κ * Real.pi ^ 2) ∧ IsClass (wt h) ∧ Curv torusSU2 (wt h) κ ∧ Nn (wt h)}

theorem isClosed_nn : IsClosed {h : C(S2, ℝ) | Nn (wt h)} := by
  let E : C(S2, ℝ) → C(S2, ℝ) := fun h => (⟨Real.exp, Real.continuous_exp⟩ : C(ℝ, ℝ)).comp h
  have hE : Continuous E := ContinuousMap.continuous_postcomp _
  have hc : IsClosed {F : C(S2, ℝ) | Nn F} := by
    refine isClosed_of_closure_subset fun F hF => ?_
    refine Nn.limit F.continuous fun ε hε => ?_
    obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.1 hF ε hε
    exact ⟨g, hg, fun x => (ContinuousMap.dist_apply_le_dist x).trans hd.le⟩
  exact hc.preimage hE

theorem isClosed_wts (κ : ℝ) : IsClosed (Wts κ) := by
  have ev : ∀ x : S2, Continuous fun h : C(S2, ℝ) => h x := fun x => continuous_eval_const x
  have c1 : IsClosed {h : C(S2, ℝ) | ∀ x, |h x| ≤ κ * Real.pi ^ 2} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_le (ev x).abs continuous_const
  have c2 : IsClosed {h : C(S2, ℝ) | IsClass (wt h)} := by
    simp only [IsClass, wt, Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun x =>
      isClosed_eq (Real.continuous_exp.comp (ev _)) (Real.continuous_exp.comp (ev _))
  have c3 : IsClosed {h : C(S2, ℝ) | Curv torusSU2 (wt h) κ} := by
    simp only [Curv, wt, Real.log_exp, Set.setOf_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun s => isClosed_iInter fun x =>
      isClosed_le continuous_const (((ev _).add (ev _)).sub (continuous_const.mul (ev _)))
  exact c1.inter (c2.inter (c3.inter isClosed_nn))

theorem equicontinuous_wts {κ : ℝ} (hκ : 0 ≤ κ) :
    Equicontinuous fun (h : Wts κ) (x : S2) => (h : C(S2, ℝ)) x := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  set F : S2 → ℝ := fun y => κ * (Real.pi ^ 2 + 1) *
    Real.sqrt (Real.pi ^ 2 / 2 * (1 - ht (y * x⁻¹))) with hF
  have cF : Continuous F := by
    have := cont_ht
    fun_prop
  have F0 : F x = 0 := by
    have h1 : ht (1 : S2) = 1 := by
      have := ht_torus 0
      have g0 : γsu2 0 = 1 := by
        have := γ_add 0 0
        rw [add_zero] at this
        exact (mul_eq_left (a := γsu2 0)).1 this.symm
      rwa [g0, Real.cos_zero] at this
    simp [hF, h1]
  filter_upwards [(cF.tendsto x).eventually (gt_mem_nhds (show F x < ε by rwa [F0]))] with y hy h
  obtain ⟨u, s, e, hs⟩ := exists_small_angle x y
  have h1 := log_lipschitz (continuous_wt h.1) (wt_pos h.1) hκ h.2.2.2.1 u x s
  simp only [wt, Real.log_exp] at h1
  rw [← e] at h1
  rw [dist_comm, Real.dist_eq]
  exact h1.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (by positivity)) hy)

/-- **The weights of width at most `κ` form a compact set**, in the sup norm of the logarithm. -/
theorem isCompact_wts {κ : ℝ} (hκ : 0 ≤ κ) : IsCompact (Wts κ) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact S2 ℝ
  have hc : IsCompact (e.toHomeomorph '' Wts κ) := by
    refine BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-(κ * Real.pi ^ 2)) (κ * Real.pi ^ 2))
      isCompact_Icc _ (e.toHomeomorph.isClosedMap _ (isClosed_wts κ)) ?_ ?_
    · rintro _ x ⟨h, hh, rfl⟩
      exact abs_le.1 (hh.1 x)
    · intro x
      have h1 := equicontinuous_wts hκ x
      rw [Metric.equicontinuousAt_iff_right] at h1 ⊢
      intro ε hε
      filter_upwards [h1 ε hε] with y hy
      rintro ⟨_, h, hh, rfl⟩
      exact hy ⟨h, hh⟩
  exact (e.toHomeomorph.isCompact_image).1 hc

/-- The box value is continuous in the logarithm of the weight. -/
theorem continuous_box (L : ℕ) : Continuous fun h : C(S2, ℝ) => defectW UGroup.su2 (wt h) L := by
  set V := 2 * nP ![L, 2 * L, 2 * L, 2 * L] + nP ![2 * L, 2 * L, 2 * L, 2 * L] with hV
  have hV0 : 0 ≤ V := by
    have := nP_nonneg ![L, 2 * L, 2 * L, 2 * L]
    have := nP_nonneg ![2 * L, 2 * L, 2 * L, 2 * L]
    positivity
  have key : LipschitzWith ⟨V, hV0⟩ fun h : C(S2, ℝ) => defectW UGroup.su2 (wt h) L := by
    refine LipschitzWith.of_dist_le_mul fun h k => ?_
    rw [Real.dist_eq]
    refine abs_defectW_sub_le (continuous_wt h) (wt_pos h) (continuous_wt k) (wt_pos k) dist_nonneg
      (fun x => ?_) L
    simp only [wt, Real.log_exp]
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist (f := h) (g := k) x
  exact key.continuous

end YangMills.TrackCR

#print axioms YangMills.TrackCR.abs_defectW_sub_le
#print axioms YangMills.TrackCR.log_lipschitz
#print axioms YangMills.TrackCR.isCompact_wts
#print axioms YangMills.TrackCR.continuous_box
