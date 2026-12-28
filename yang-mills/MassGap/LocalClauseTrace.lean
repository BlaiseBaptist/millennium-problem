import MassGap.FluxBridgeTrace
import MassGap.LocalClauseBasis

/-! # The trace of a power of a kernel operator times a shift

**The mass gap is not proved.** `c` is a measure preserving map of the slices with the inverse `c'`.

* `shiftOp`: composition with `c` on `L²`; it commutes with a kernel that does not change under `c`;
* `hasSum_shift`: the trace of `T ^ n` times the shift is the integral over a closed chain in which the slice after the first step is moved by `c'`;
* `integral_steps`: the integral over the torus of a product over the steps, with a different factor for each step. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalClause
open MeasureTheory Finset YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 YangMills.Transfer.Slab YangMills.FluxBridge
open scoped InnerProductSpace ComplexConjugate

variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

local notation "SC" => YangMillsMassGap.R5.SConfigG G S
local notation "TC" => YangMillsMassGap.R5.TConfigG G S
local notation "sH" => YangMillsMassGap.R5.sHaarG G (S := S)
local notation "tH" => YangMillsMassGap.R5.tHaarG G (S := S)

/-! ## Shifts -/

/-- Composition with `c`. -/
def shiftOp {c : SC → SC} (hc : MeasurePreserving c sH sH) : SliceHilbertG G S →L[ℂ] SliceHilbertG G S :=
  (Lp.compMeasurePreservingₗᵢ ℂ c hc).toContinuousLinearMap

theorem coeFn_shiftOp {c : SC → SC} (hc : MeasurePreserving c sH sH) (f : SliceHilbertG G S) : ⇑(shiftOp hc f) =ᵐ[sH] f ∘ c :=
  Lp.coeFn_compMeasurePreserving f hc

theorem norm_shiftOp {c : SC → SC} (hc : MeasurePreserving c sH sH) (f : SliceHilbertG G S) : ‖shiftOp hc f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ c hc).norm_map f

theorem integral_mp {c : SC → SC} (hc : MeasurePreserving c sH sH) {F : SC → ℂ} (hF : Integrable F sH) : ∫ y, F (c y) ∂sH = ∫ y, F y ∂sH := by
  have h := integral_map (μ := sH) hc.measurable.aemeasurable (f := F) (by rw [hc.map_eq]; exact hF.aestronglyMeasurable)
  rw [hc.map_eq] at h; exact h.symm

/-- **A shift commutes with an invariant kernel.** -/
theorem shiftOp_comm {c : SC → SC} (hc : MeasurePreserving c sH sH) {K : SC × SC → ℝ} (hK : Measurable K) {B : ℝ} (h1 : ∀ p, |K p| ≤ B)
    (inv : ∀ x y, K (c x, c y) = K (x, y)) : Commute (shiftOp hc) (kOp hK h1) := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  show ⇑(shiftOp hc (kOp hK h1 f)) =ᵐ[sH] ⇑(kOp hK h1 (shiftOp hc f))
  filter_upwards [coeFn_shiftOp hc (kOp hK h1 f), hc.quasiMeasurePreserving.ae_eq_comp (coeFn_kOp hK h1 f), coeFn_kOp hK h1 (shiftOp hc f)] with x a b e
  rw [a, b, e]
  show ∫ y, (K (c x, y) : ℂ) * f y ∂sH = ∫ y, (K (x, y) : ℂ) * (shiftOp hc f) y ∂sH
  rw [← integral_mp hc (integrable_applyK hK h1 (c x) f)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_shiftOp hc f] with y hy
  rw [hy, inv]; rfl

/-- An operator after a shift: the kernel is moved by the inverse. -/
theorem kOp_shift {c c' : SC → SC} (hc : MeasurePreserving c sH sH) (inv : ∀ y, c' (c y) = y) {K : SC × SC → ℝ} (hK : Measurable K) (h1 : ∀ p, |K p| ≤ 1)
    (m' : Measurable fun p : SC × SC => K (p.1, c' p.2)) (b' : ∀ p : SC × SC, |K (p.1, c' p.2)| ≤ 1) : kOp hK h1 ∘L shiftOp hc = kOp m' b' := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  show ⇑(kOp hK h1 (shiftOp hc f)) =ᵐ[sH] _
  filter_upwards [coeFn_kOp hK h1 (shiftOp hc f), coeFn_kOp m' b' f] with x a b
  rw [a, b]
  show ∫ y, (K (x, y) : ℂ) * (shiftOp hc f) y ∂sH = ∫ y, (K (x, c' y) : ℂ) * f y ∂sH
  rw [← integral_mp hc (integrable_applyK m' b' x f)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_shiftOp hc f] with y hy
  rw [hy]; show _ = (K (x, c' (c y)) : ℂ) * f (c y)
  rw [inv]; rfl

/-! ## Closed chains with another first step -/

/-- The integral over a closed chain with the kernel `H` for the first step and `K` for the others. -/
theorem integral_first {H K : SC × SC → ℝ} (hH : Measurable H) (h0 : ∀ p, |H p| ≤ 1) (hK : Measurable K) (h1 : ∀ p, |K p| ≤ 1) (n : ℕ) :
    ∫ V, ∏ t : Fin (n + 2), (if t = 0 then H else K) (V t, V (t + 1)) ∂(Measure.pi fun _ : Fin (n + 2) => sH) = ∫ a, ∫ c, H (a, c) * kp K n (c, a) ∂sH ∂sH := by
  rw [integral_cons_split]
  have e : ∀ (a c : SC) (z : Fin n → SC), ∏ t : Fin (n + 2), (if t = 0 then H else K) ((Fin.cons a (Fin.cons c z : Fin (n + 1) → SC) : Fin (n + 2) → SC) t,
      (Fin.cons a (Fin.cons c z : Fin (n + 1) → SC) : Fin (n + 2) → SC) (t + 1)) = H (a, c) * pp K c z a := fun a c z => by
    have e0 : ∀ t : Fin (n + 2), ((Fin.cons a (Fin.cons c z : Fin (n + 1) → SC) : Fin (n + 2) → SC) t, (Fin.cons a (Fin.cons c z : Fin (n + 1) → SC) : Fin (n + 2) → SC) (t + 1)) =
        (path a (Fin.cons c z) a t.castSucc, path a (Fin.cons c z) a t.succ) := fun t => by
      refine Prod.ext ?_ ?_
      · show _ = (Fin.cons a (Fin.snoc (Fin.cons c z : Fin (n + 1) → SC) a : Fin (n + 2) → SC) : Fin (n + 3) → SC) t.castSucc
        rw [Fin.cons_snoc_eq_snoc_cons, Fin.snoc_castSucc]
      · show _ = (Fin.snoc (Fin.cons c z : Fin (n + 1) → SC) a : Fin (n + 2) → SC) t
        induction t using Fin.lastCases with
        | last => rw [Fin.snoc_last, Fin.last_add_one]; rfl
        | cast j => rw [Fin.snoc_castSucc, Fin.coeSucc_eq_succ]; rfl
    simp_rw [e0]
    rw [Fin.prod_univ_succ, if_pos rfl]
    congr 1
    unfold pp
    refine prod_congr rfl fun t _ => ?_
    rw [if_neg (Fin.succ_ne_zero t), path_cons, ← Fin.succ_castSucc, path_cons]
  have mg : Measurable fun V : Fin (n + 2) → SC => ∏ t : Fin (n + 2), (if t = 0 then H else K) (V t, V (t + 1)) :=
    Finset.measurable_prod _ fun t _ => by
      have m2 : Measurable fun V : Fin (n + 2) → SC => (V t, V (t + 1)) := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      split_ifs <;> [exact hH.comp m2; exact hK.comp m2]
  have bg : ∀ V : Fin (n + 2) → SC, ‖∏ t : Fin (n + 2), (if t = 0 then H else K) (V t, V (t + 1))‖ ≤ 1 := fun V => by
    rw [Real.norm_eq_abs, abs_prod]; exact prod_le_one (fun _ _ => abs_nonneg _) fun t _ => by split_ifs <;> [exact h0 _; exact h1 _]
  have mc : Measurable fun p : SC × (Fin (n + 1) → SC) => (Fin.cons p.1 p.2 : Fin (n + 2) → SC) := measurable_cons_pair (X := SC) (k := n + 1)
  have i0 : Integrable (fun p : SC × (Fin (n + 1) → SC) => ∏ t : Fin (n + 2), (if t = 0 then H else K) ((Fin.cons p.1 p.2 : Fin (n + 2) → SC) t, (Fin.cons p.1 p.2 : Fin (n + 2) → SC) (t + 1)))
      ((sH).prod (Measure.pi fun _ : Fin (n + 1) => sH)) := Integrable.of_bound (mg.comp mc).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => bg _)
  rw [integral_prod _ i0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [integral_cons_split]
  simp_rw [e]
  have hm : Measurable fun p : SC × (Fin n → SC) => H (a, p.1) * pp K p.1 p.2 a :=
    (hH.comp (measurable_const.prodMk measurable_fst)).mul ((measurable_pp hK n).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  rw [integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one₀ (h0 _) (abs_nonneg _) (abs_pp h1 _ _ _)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  show ∫ z, H (a, c) * pp K c z a ∂_ = H (a, c) * kp K n (c, a)
  rw [integral_const_mul, integral_pp hK h1 n c a]

/-- **The trace of a power times a shift.** `b` consists of eigenvectors of the power `m` and of the shift. -/
theorem hasSum_shift {K : SC × SC → ℝ} (hK : Measurable K) (h1 : ∀ p, |K p| ≤ 1) (hs : ∀ a b, K (a, b) = K (b, a)) {c c' : SC → SC} (hc : MeasurePreserving c sH sH)
    (hc' : Measurable c') (i1 : ∀ y, c' (c y) = y) (inv : ∀ x y, K (c x, c y) = K (x, y)) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbertG G S)) {μ : ι → ℝ} {χ : ι → ℂ} {m : ℕ} (hb : ∀ i, (kOp hK h1 ^ m) (b i) = (μ i : ℂ) • b i) (hχ : ∀ i, shiftOp hc (b i) = χ i • b i)
    (i2 : ∀ y, c (c' y) = y) {j n : ℕ} (hj : m * j = n + 2) :
    HasSum (fun i => χ i * ((μ i ^ j : ℝ) : ℂ))
      ((∫ V, ∏ t : Fin (n + 2), (if t = 0 then fun p => K (p.1, c' p.2) else K) (V t, V (t + 1)) ∂(Measure.pi fun _ : Fin (n + 2) => sH) : ℝ) : ℂ) := by
  have mk := measurable_kp hK n
  have mH : Measurable fun p : SC × SC => K (p.1, c' p.2) := hK.comp (measurable_fst.prodMk (hc'.comp measurable_snd))
  have mk' : Measurable fun p : SC × SC => kp K n (p.1, c' p.2) := mk.comp (measurable_fst.prodMk (hc'.comp measurable_snd))
  have h := hasSum_inner_kOp b hK mk' h1 fun p => abs_kp h1 n _
  have e2 : (fun i => inner ℂ (kOp hK h1 (b i)) (kOp mk' (fun p => abs_kp h1 n _) (b i))) = fun i => χ i * ((μ i ^ j : ℝ) : ℂ) := funext fun i => by
    rw [← kOp_shift hc i1 mk (abs_kp h1 n) mk' fun p => abs_kp h1 n _, ← kOp_pow hK h1 n]
    show inner ℂ (kOp hK h1 (b i)) ((kOp hK h1 ^ (n + 1)) (shiftOp hc (b i))) = _
    have e1 : inner ℂ (kOp hK h1 (b i)) ((kOp hK h1 ^ (n + 1)) (b i)) = inner ℂ (b i) (((kOp hK h1 ^ m) ^ j) (b i)) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, kOp_adjoint hK h1 hs, ← pow_mul, hj, pow_succ' _ (n + 1)]; rfl
    rw [hχ, map_smul, inner_smul_right, e1, YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  rw [e2] at h
  convert h using 2
  rw [integral_first mH (fun p => h1 _) hK h1 n]
  have bd : ∀ {F F' : SC × SC → ℝ}, Measurable F → Measurable F' → (∀ p, |F p| ≤ 1) → (∀ p, |F' p| ≤ 1) → Integrable (Function.uncurry fun a c => F (a, c) * F' (a, c)) ((sH).prod (sH)) :=
    fun {F F'} m1 m2 b1 b2 => Integrable.of_bound (m1.mul m2).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
      show ‖F p * F' p‖ ≤ 1
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one₀ (b1 _) (abs_nonneg _) (b2 _))
  have hi := bd mH (mk.comp measurable_swap) (fun p => h1 _) fun p => abs_kp h1 n _
  refine (integral_integral_swap hi).trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  -- move the integration variable by the shift
  have mx : Measurable fun y : SC => K (x, y) * kp K n (x, c' y) := (hK.comp (measurable_const.prodMk measurable_id)).mul (mk.comp (measurable_const.prodMk hc'))
  have t := integral_map (μ := sH) hc.measurable.aemeasurable (f := fun y => K (x, y) * kp K n (x, c' y)) (by rw [hc.map_eq]; exact mx.aestronglyMeasurable)
  rw [hc.map_eq] at t
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) t.symm
  show K (y, c' x) * kp K n (x, y) = K (x, c y) * kp K n (x, c' (c y))
  rw [i1, ← inv y (c' x), i2, hs]

/-! ## Products over the steps of a torus -/

/-- **The torus as a closed chain**, with a factor for each step. -/
theorem integral_steps (n : ℕ) [NeZero n] {F : ZMod n → SC × TC × SC → ℝ} (hF : ∀ t, Measurable (F t)) (F1 : ∀ t x, |F t x| ≤ 1) :
    ∫ U, ∏ t : ZMod n, F t (sliceV U t, sliceW U t, sliceV U (t + 1)) ∂(haarConfigG G (Site := RTorus n S)) =
      ∫ V, ∏ t : ZMod n, (∫ W, F t (V t, W, V (t + 1)) ∂tH) ∂(Measure.pi fun _ : ZMod n => sH) := by
  let g : (ZMod n → SC) × (ZMod n → TC) → ℝ := fun z => ∏ t, F t (z.1 t, z.2 t, z.1 (t + 1))
  have hg : Measurable g := Finset.measurable_prod _ fun t _ =>
    (hF t).comp (((measurable_pi_apply t).comp measurable_fst).prodMk (((measurable_pi_apply t).comp measurable_snd).prodMk ((measurable_pi_apply (t + 1)).comp measurable_fst)))
  have g1 : ∀ z, |g z| ≤ 1 := fun z => by
    show |∏ _, _| ≤ 1
    rw [abs_prod]; exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => F1 _ _
  have h := integral_map (μ := haarConfigG G (Site := RTorus n S)) measurable_slices.aemeasurable hg.aestronglyMeasurable
  rw [haarConfig_map_slices] at h
  refine h.symm.trans ?_
  rw [integral_prod _ (Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall g1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  exact integral_fintype_prod_eq_prod (fun t W => F t (V t, W, V (t + 1)))

end YangMills.LocalClause

#print axioms YangMills.LocalClause.hasSum_shift
#print axioms YangMills.LocalClause.integral_steps
#print axioms YangMills.LocalClause.shiftOp_comm
