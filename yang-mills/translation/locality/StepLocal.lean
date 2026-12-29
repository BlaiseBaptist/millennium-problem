import StepMove

/-! # The published norms of a moved function

For `n ≤ N` and a support near `o`, the function `F ∘ look o x` on the large torus satisfies the published
conditions (`BudgetPoint.Regular`, `supBounds`) if and only if `F` does on the small one, with the same constant.
All derivatives and all weights are covered. The converse needs that every field on the small torus is
`look o x` of a field on the large one, and that directions can be extended without changing their
weighted size (`look_look`). -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Step
open YM YM.Lattice YM.RG YM.Wilson YM.AnalyticBridge.VerifiedReset
open scoped Classical Matrix.Norms.Frobenius ContDiff

variable {n N : Side} {G : Gauge} {p : BudgetPoint} {o : Site n} {x : Site N} {r : ℕ} {X : Support n}
variable {f : Config G n → ℝ}

/-- `look` on directions, as a linear map. -/
def lookL (G : Gauge) (o : Site n) (x : Site N) : Directions G N →L[ℝ] Directions G n :=
  ContinuousLinearMap.pi fun e => ContinuousLinearMap.proj (mv o x e.1, e.2)

theorem lookL_apply (A : Directions G N) : lookL G o x A = look o x A := rfl

theorem look_increment (U : Config G N) (A : Directions G N) :
    look o x (increment U A) = increment (look o x U) (look o x A) := rfl

/-- Derivatives of every order of a moved function. -/
theorem derivs_look (l : List (Directions G N)) (U : Config G N) :
    leftDerivs (fun U : Config G N => f (look o x U)) l U = leftDerivs f (l.map (look o x)) (look o x U) := by
  induction l generalizing U with
  | nil => rfl
  | cons A l ih =>
    simp only [leftDerivs, List.map_cons]
    congr 1
    funext t
    rw [ih]; rfl

theorem dirBound_look (h : n.val ≤ N.val) {A : Directions G N} (hA : p.dirBound x A) :
    p.dirBound o (look o x A) := fun e => by
  have := hA (mv o x e.1, e.2)
  dsimp only at this
  rwa [sep_mv x (fits_of_le h o e.1)] at this

/-- Moving to the smaller torus does not raise distances to the center. -/
theorem sep_mv_le (z : Site N) : separation (mv x o z) o ≤ separation z x := by
  unfold separation mv
  rw [add_sub_cancel_left]
  exact Finset.sup_le fun i _ => (Corona.lap _ i).trans (component_le (z - x) i)

theorem dirBound_back {A : Directions G n} (hA : p.dirBound o A) : p.dirBound x (look x o A) := fun e => by
  refine (hA (mv x o e.1, e.2)).trans (mul_le_mul_of_nonneg_left ?_ p.threshold_pos.le)
  have : (separation (mv x o e.1) o : ℝ) ≤ separation e.1 x := by
    exact_mod_cast sep_mv_le (o := o) (x := x) e.1
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

variable (hX : ∀ y ∈ X, separation y o ≤ r) (hn : 2 * (r + 9) < n.val) (hN : 2 * (r + 9) < N.val)
include hX hn hN

/-- **A moved function has the same smoothness, locality and symmetry.** -/
theorem regular_look (h : p.Regular X f) :
    p.Regular (X.image (mv o x)) fun U : Config G N => f (look o x U) where
  sites U V hU := h.sites _ _ (agrees_look hX hn hU)
  borel := h.borel.comp (measurable_look o x)
  symmetry := gauge_look (t := p.threshold) hX hn hN (fun U V hU _ => h.sites U V hU) h.symmetry
  smooth U hU := by
    have h1 := h.smooth _ ((healthy_iff hX hn hN (same_look o x _ U)).2 hU)
    have h2 : ContDiffAt ℝ (p.order : ℕ∞) (fun v : Directions G N => lookL G o x v) 0 :=
      (lookL G o x).contDiff.contDiffAt
    rw [← map_zero (lookL G o x)] at h1
    exact h1.comp (0 : Directions G N) h2
  hasDerivs U hU A l hl := by
    have h1 := h.hasDerivs _ ((healthy_iff hX hn hN (same_look o x _ U)).2 hU) (look o x A)
      (l.map (look o x)) (by rwa [List.length_map])
    rw [derivs_look, List.map_cons]
    convert h1 using 1
    funext t
    rw [derivs_look]; rfl

/-- **A moved function has the same weighted sup norm with derivatives.** -/
theorem sup_look (h : n.val ≤ N.val) (c : ℝ) :
    p.supBounds x (X.image (mv o x)) (fun U : Config G N => f (look o x U)) c ↔ p.supBounds o X f c := by
  refine and_congr_right fun _ => ⟨fun H U hU l hl hA => ?_, fun H U hU l hl hA => ?_⟩
  · have e (B : Directions G n) : look o x (look x o B) = B := look_look h o x B
    have h1 := H (look x o U) ((healthy_iff hX hn hN (same_look o x _ _)).1 (by rwa [look_look h]))
      (l.map (look x o)) (by rwa [List.length_map]) fun A hl' => by
        obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hl'
        exact dirBound_back (hA B hB)
    rw [derivs_look, look_look h, List.map_map] at h1
    rwa [show (look o x : Directions G N → Directions G n) ∘ look x o = id from funext e, List.map_id] at h1
  · rw [derivs_look]
    refine H _ ((healthy_iff hX hn hN (same_look o x _ U)).2 hU) _ (by rwa [List.length_map]) fun A hl' => ?_
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hl'
    exact dirBound_look h (hA B hB)

omit hX hn hN in
/-- The second derivative at the flat field. -/
theorem hessian_look (h : p.Regular X f) (a b : Directions G N) :
    logHessian (fun U : Config G N => f (look o x U)) a b = logHessian f (look o x a) (look o x b) := by
  let F := germ f
  let L := lookL G o x
  have h0 : L 0 = 0 := map_zero L
  have hF : ContDiffAt ℝ 2 F 0 := germ_diff h
  have e1 : fderiv ℝ (F ∘ L) =ᶠ[nhds 0] fun v => (fderiv ℝ F (L v)).comp L := by
    have h1 := (L.continuous.tendsto' 0 0 h0).eventually (hF.eventually (by simp))
    exact h1.mono fun v hv =>
      ((hv.differentiableAt (by norm_num)).hasFDerivAt.comp v L.hasFDerivAt).fderiv
  have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) 0) (L 0) := by
    rw [h0]
    exact ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h3 := ((ContinuousLinearMap.compL ℝ (Directions G N) (Directions G n) ℝ).flip L).hasFDerivAt.comp
    (0 : Directions G N) (h2.comp (0 : Directions G N) L.hasFDerivAt)
  rw [hessian_eq, hessian_eq]
  change fderiv ℝ (fderiv ℝ (F ∘ L)) 0 a b = _
  rw [e1.fderiv_eq]
  exact congrArg (fun T => T a b) h3.fderiv

omit hX hn hN in
theorem affine_look (h : n.val ≤ N.val) {a : Directions G N} (ha : IsAffineDirection x a) :
    IsAffineDirection o (look o x a) := by
  obtain ⟨c, d, hc⟩ := ha
  exact ⟨c, d, fun e => by
    unfold look; rw [hc]; dsimp only; rw [lift_mv x (fits_of_le h o e.1)]⟩

end YangMills.Locality.Step
