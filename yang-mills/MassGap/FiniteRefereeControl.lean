import MassGap.FiniteReferee
import MassGap.Sanity

/-! # Second reading of the finite criterion: it fails where a flux is conserved

**The mass gap is not proved.** `ℤ₂` gauge theory at weak coupling remembers the holonomy around the torus for all times. So blocks cannot
contract between typical boundaries, with the numbers of `FiniteCriterion`, whatever sets `G i` are chosen.

* `not_blocksGood_of_correlated`: two correlated slices exclude the condition, for every group;
* `not_slabIndep_Z2`, `not_blocksGood_Z2`: for `ℤ₂` the condition is false at every large `β`, for every `R`, `δ` and cell side `D`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FiniteReferee
open MeasureTheory Finset YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.LocalBox YangMills.UltraSlab YangMills.Ultra YangMills.Finite

/-- With the numbers of the criterion, dependent slices exclude `BlocksGood`. -/
theorem not_blocksGood_of_correlated {g : GaugeGroup} {D : ℕ+} {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1)
    (no : ¬ BoxIndep g β (cellsP R δ * D) 0.0142) : ¬ BlocksGood g (cellsP R δ) D β R δ (badBlock R δ) := fun good => no fun F mF hF => by
  have es := cellsP_eq R h0
  refine (boxIndep_of_blocksGood hβ h0.le ?_ good (steps R δ) F mF hF).trans ?_
  · rw [es]; have := cells_large R h0; omega
  · rw [es]; exact localError_cells R h0 h1 le_rfl

/-! ## Signs -/

/-- `ℤ₂` as a matrix group. -/
abbrev ZG := toUGroup Sanity.Z2

/-- The sign of an element. -/
def sig (u : ZG.carrier) : ℝ := (Matrix.trace (u : Matrix (Fin (Sanity.Z2.n + 1)) (Fin (Sanity.Z2.n + 1)) ℂ)).re

theorem sig_lift (u : ZG.carrier) : ∃ x : Sanity.Z2.image, (x.1.1 : Matrix _ _ ℂ) = u.1 := by
  obtain ⟨_, v, hv, rfl⟩ := u
  exact ⟨⟨v, hv⟩, rfl⟩

theorem sig_eq {u : ZG.carrier} {x : Sanity.Z2.image} (h : (x.1.1 : Matrix _ _ ℂ) = u.1) : sig u = (Sanity.sgn x).re := by
  unfold sig; rw [← h]
  exact congrArg Complex.re (Fin.sum_univ_one fun i : Fin 1 => x.val.val i i)

theorem sig_cases (u : ZG.carrier) : sig u = 1 ∨ sig u = -1 := by
  obtain ⟨x, hx⟩ := sig_lift u
  rw [sig_eq hx]
  rcases Sanity.sgn_cases x with h | h <;> simp [h]

theorem sig_mul (u v : ZG.carrier) : sig (u * v) = sig u * sig v := by
  obtain ⟨x, hx⟩ := sig_lift u
  obtain ⟨y, hy⟩ := sig_lift v
  have h : ((x * y).1.1 : Matrix _ _ ℂ) = (u * v).1 := by
    show (x.1.1 : Matrix _ _ ℂ) * y.1.1 = u.1 * v.1
    rw [hx, hy]
  rw [sig_eq h, sig_eq hx, sig_eq hy, Sanity.sgn_mul]
  rcases Sanity.sgn_cases x with h | h <;> rcases Sanity.sgn_cases y with h' | h' <;> simp [h, h']

theorem sig_sq (u : ZG.carrier) : sig u * sig u = 1 := by rcases sig_cases u with h | h <;> rw [h] <;> norm_num

theorem sig_one : sig 1 = 1 := by
  have h := sig_mul 1 1
  rw [mul_one] at h
  rcases sig_cases 1 with h' | h'
  · exact h'
  · rw [h'] at h; norm_num at h

theorem sig_inv (u : ZG.carrier) : sig u⁻¹ = sig u := by
  have h := sig_mul u u⁻¹
  rw [mul_inv_cancel, sig_one] at h
  rcases sig_cases u with h1 | h1 <;> rw [h1] at h ⊢ <;> linarith

/-- The element `-1`. -/
def neg1 : ZG.carrier := ⟨Sanity.minus.1.1, ⟨Sanity.minus.1, Sanity.minus.2, rfl⟩⟩

theorem sig_neg1 : sig neg1 = -1 := by
  rw [sig_eq (x := Sanity.minus) rfl]
  show ((-1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re = -1
  simp

theorem measurable_sig : Measurable sig := by
  have : Continuous sig := Complex.continuous_re.comp continuous_subtype_val.matrix_trace
  exact this.measurable

instance : Finite ZG.carrier := by
  choose f hf using sig_lift
  haveI : Finite Sanity.Z2.image := Finite.of_fintype _
  exact Finite.of_injective f fun u v h => Subtype.ext ((hf u).symm.trans ((congrArg (fun x : Sanity.Z2.image => (x.1.1 : Matrix _ _ ℂ)) h).trans (hf v)))

/-! ## The holonomy of a slice -/

section Torus
variable {n : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- The point at distance `j` along the first axis. -/
def pt (j : ZMod (S 0)) : SSite S := Pi.single 0 j

theorem sshift_pt (j : ZMod (S 0)) : YangMillsMassGap.R5.sshift (pt (S := S) j) 0 = pt (j + 1) := by
  funext k
  unfold YangMillsMassGap.R5.sshift pt
  by_cases h : k = 0
  · subst h; simp
  · simp [h]

/-- The holonomy of a slice around the first axis. -/
def hol (x : SConfigG ZG S) : ℝ := ∏ j : ZMod (S 0), sig (x (pt j, 0))

theorem hol_sq (x : SConfigG ZG S) : hol x * hol x = 1 := by
  unfold hol; rw [← prod_mul_distrib]; exact prod_eq_one fun j _ => sig_sq _

theorem abs_hol (x : SConfigG ZG S) : |hol x| = 1 := by
  rcases mul_self_eq_one_iff.1 (hol_sq x) with h | h <;> simp [h]

theorem measurable_hol : Measurable (hol (S := S)) :=
  Finset.measurable_prod _ fun _ _ => measurable_sig.comp (measurable_pi_apply _)

/-- Every plaquette is trivial. -/
def Calm (U : GaugeConfig ZG (RTorus n S)) : Prop := ∀ p, sig (plaquetteHolonomy U p) = 1

theorem hol_step {U : GaugeConfig ZG (RTorus n S)} (h : Calm U) (t : ZMod n) : hol (sliceV U (t + 1)) = hol (sliceV U t) := by
  let a : ZMod (S 0) → ℝ := fun j => sig (U ⟨site t (pt j), 0⟩)
  have step : ∀ j, a j * sig (sliceV U (t + 1) (pt j, 0)) * a (j + 1) * sig (sliceV U t (pt j, 0)) = 1 := fun j => by
    have := h ⟨site t (pt j), 0, (0 : Fin 3).succ, Fin.succ_pos _⟩
    unfold plaquetteHolonomy at this
    dsimp only at this
    rw [sig_mul, sig_mul, sig_mul, sig_inv, sig_inv] at this
    have e : Lattice4D.shift (site t (pt (S := S) j)) (0 : Fin 3).succ = site t (pt (j + 1)) := by
      show rshift _ _ = _
      rw [torusShift_site_succ, sshift_pt]
    rw [e] at this
    exact this
  have key := prod_congr rfl fun j (_ : j ∈ (univ : Finset (ZMod (S 0)))) => step j
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_const_one] at key
  have sh : ∏ j, a (j + 1) = ∏ j, a j := Equiv.prod_comp (Equiv.addRight (1 : ZMod (S 0))) a
  have sq : (∏ j, a j) * ∏ j, a j = 1 := by rw [← prod_mul_distrib]; exact prod_eq_one fun j _ => sig_sq _
  rw [sh] at key
  change (∏ j, a j) * hol (sliceV U (t + 1)) * (∏ j, a j) * hol (sliceV U t) = 1 at key
  have k2 : hol (sliceV U (t + 1)) * hol (sliceV U t) = 1 := by
    linear_combination key - hol (sliceV U (t + 1)) * hol (sliceV U t) * sq
  have k3 := hol_sq (sliceV U t)
  linear_combination hol (sliceV U t) * k2 - hol (sliceV U (t + 1)) * k3

theorem hol_const {U : GaugeConfig ZG (RTorus n S)} (h : Calm U) (t : ZMod n) (k : ℕ) : hol (sliceV U (t + k)) = hol (sliceV U t) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ← add_assoc, hol_step h, ih]

theorem boltz_not_calm {β : ℝ} (hβ : 0 ≤ β) {U : GaugeConfig ZG (RTorus n S)} (h : ¬ Calm U) : boltz β U ≤ Real.exp (-(2 * β)) := by
  unfold Calm at h
  push Not at h
  obtain ⟨p, hp⟩ := h
  have e : YangMillsMassGap.G5B.plaqTerm U p = 2 := by
    have : sig (plaquetteHolonomy U p) = -1 := (sig_cases _).resolve_left hp
    unfold YangMillsMassGap.G5B.plaqTerm
    show 1 - sig (plaquetteHolonomy U p) / ((Sanity.Z2.n + 1 : ℕ) : ℝ) = 2
    rw [this, show ((Sanity.Z2.n + 1 : ℕ) : ℝ) = 1 by simp [Sanity.Z2, Sanity.ofAlgebra]]; norm_num
  have := single_le_sum (f := fun p => YangMillsMassGap.G5B.plaqTerm U p) (fun p _ => plaqTerm_nonneg U p) (mem_univ p)
  rw [e] at this
  unfold boltz wilsonAction
  exact Real.exp_le_exp.2 (by nlinarith)

/-! ## The flip -/

/-- `-1` on the links that cross a wall across the first axis. -/
def wall (e : Link (RTorus n S)) : ZG.carrier := if e.dir = 1 ∧ e.site.2 0 = 0 then neg1 else 1

/-- Multiply the links that cross the wall by `-1`. -/
def flip (U : GaugeConfig ZG (RTorus n S)) : GaugeConfig ZG (RTorus n S) := fun e => wall e * U e

theorem flip_preserving : MeasurePreserving (flip (n := n) (S := S)) (haarConfigG ZG) (haarConfigG ZG) :=
  measurePreserving_pi _ _ fun e => measurePreserving_mul_left (haarG ZG) (wall e)

theorem sig_wall_shift (x : RTorus n S) {a b : Fin 4} (h : a ≠ b) : sig (wall ⟨rshift x b, a⟩) = sig (wall ⟨x, a⟩) := by
  unfold wall
  dsimp only
  by_cases ha : a = 1
  · have : (rshift x b).2 0 = x.2 0 := by
      induction b using Fin.cases with
      | zero => rfl
      | succ k =>
        have hk : (0 : Fin 3) ≠ k := fun hk => h (by rw [ha, ← hk]; rfl)
        show x.2 0 + (if (0 : Fin 3) = k then 1 else 0) = _
        rw [if_neg hk, add_zero]
    rw [this]
  · simp [ha]

theorem sig_flip (U : GaugeConfig ZG (RTorus n S)) (p : Plaquette (RTorus n S)) :
    sig (plaquetteHolonomy (flip U) p) = sig (plaquetteHolonomy U p) := by
  unfold plaquetteHolonomy flip
  dsimp only
  simp only [sig_mul, sig_inv, shift_rtorus]
  rw [sig_wall_shift p.site p.h_lt.ne, sig_wall_shift p.site p.h_lt.ne']
  linear_combination (sig (U ⟨p.site, p.dir1⟩) * sig (U ⟨rshift p.site p.dir1, p.dir2⟩) * sig (U ⟨rshift p.site p.dir2, p.dir1⟩) *
    sig (U ⟨p.site, p.dir2⟩)) * (sig (wall ⟨p.site, p.dir2⟩) * sig (wall ⟨p.site, p.dir2⟩) * sig_sq (wall ⟨p.site, p.dir1⟩) +
      sig_sq (wall ⟨p.site, p.dir2⟩))

theorem boltz_flip (β : ℝ) (U : GaugeConfig ZG (RTorus n S)) : boltz β (flip U) = boltz β U := by
  have : ∀ p, YangMillsMassGap.G5B.plaqTerm (flip U) p = YangMillsMassGap.G5B.plaqTerm U p := fun p => by
    unfold YangMillsMassGap.G5B.plaqTerm
    show 1 - sig (plaquetteHolonomy (flip U) p) / _ = 1 - sig (plaquetteHolonomy U p) / _
    rw [sig_flip]
  unfold boltz wilsonAction
  simp_rw [this]

theorem hol_flip (U : GaugeConfig ZG (RTorus n S)) (t : ZMod n) : hol (sliceV (flip U) t) = -hol (sliceV U t) := by
  have e : ∀ j : ZMod (S 0), sig (sliceV (flip U) t (pt j, 0)) = (if j = 0 then -1 else 1) * sig (sliceV U t (pt j, 0)) := fun j => by
    show sig (wall ⟨site t (pt j), (0 : Fin 3).succ⟩ * _) = _
    rw [sig_mul]
    congr 1
    have : (site t (pt (S := S) j)).2 0 = j := by show (Pi.single 0 j : SSite S) 0 = j; simp
    unfold wall
    dsimp only
    rw [this]
    by_cases h : j = 0
    · rw [if_pos ⟨rfl, h⟩, if_pos h, sig_neg1]
    · rw [if_neg fun h' => h h'.2, if_neg h, sig_one]
  unfold hol
  simp_rw [e]
  rw [prod_mul_distrib, prod_ite_eq' univ (0 : ZMod (S 0)) fun _ => (-1 : ℝ), if_pos (mem_univ _), neg_one_mul]

end Torus

/-! ## The slices are not independent -/

section Mean
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {m : ℕ}

theorem mean_hol (β : ℝ) (t : ZMod (m + (m + 2))) : slabMean β (fun U : Conf ZG S m => hol (sliceV U t)) = 0 := by
  have mf : Measurable fun U : Conf ZG S m => hol (sliceV U t) * boltz β U :=
    (measurable_hol.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)).mul (continuous_boltz β).measurable
  have h := flip_preserving (n := m + (m + 2)) (S := S)
  have e : ∫ U : Conf ZG S m, hol (sliceV U t) * boltz β U ∂(haarConfigG ZG (Site := RTorus (m + (m + 2)) S)) =
      ∫ U : Conf ZG S m, hol (sliceV (flip U) t) * boltz β (flip U) ∂(haarConfigG ZG (Site := RTorus (m + (m + 2)) S)) := by
    conv_lhs => rw [← h.map_eq]
    exact integral_map h.measurable.aemeasurable mf.aestronglyMeasurable
  simp_rw [hol_flip, boltz_flip, neg_mul] at e
  rw [integral_neg] at e
  unfold slabMean
  rw [show ∫ U : Conf ZG S m, hol (sliceV U t) * boltz β U ∂(haarConfigG ZG (Site := RTorus (m + (m + 2)) S)) = 0 by linarith, zero_div]

/-- **For `ℤ₂` at large `β` two slices are never nearly independent**, at any size. -/
theorem not_slabIndep_Z2 (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (m : ℕ) : ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β ≥ β₀, ¬ SlabIndep ZG S β m 0.0142 := by
  let ν := haarConfigG ZG (Site := RTorus (m + (m + 2)) S)
  haveI : DiscreteTopology ZG.carrier := inferInstance
  haveI : ν.IsOpenPosMeasure := by show (Measure.pi fun _ : Link (RTorus (m + (m + 2)) S) => haarG ZG).IsOpenPosMeasure; infer_instance
  let one : Conf ZG S m := fun _ => 1
  have m1 : MeasurableSet {one} := measurableSet_singleton _
  have c0 : 0 < ν.real {one} := ENNReal.toReal_pos (IsOpen.measure_pos ν (isOpen_discrete ({one} : Set (Conf ZG S m))) ⟨one, rfl⟩).ne' (measure_ne_top _ _)
  set c := ν.real {one} with hc
  refine ⟨max 0 (Real.log (4 / c) / 2), le_max_left _ _, fun β hβ ind => ?_⟩
  have b0 : 0 ≤ β := (le_max_left _ _).trans hβ
  have small : Real.exp (-(2 * β)) ≤ c / 4 := by
    have : Real.log (4 / c) ≤ 2 * β := by linarith [(le_max_right 0 (Real.log (4 / c) / 2)).trans hβ]
    calc _ ≤ Real.exp (-Real.log (4 / c)) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have calm1 : boltz β one = 1 := by
    have : ∀ p, YangMillsMassGap.G5B.plaqTerm one p = 0 := fun p => by
      unfold YangMillsMassGap.G5B.plaqTerm
      show 1 - sig (plaquetteHolonomy one p) / ((Sanity.Z2.n + 1 : ℕ) : ℝ) = 0
      rw [show plaquetteHolonomy one p = 1 by simp [plaquetteHolonomy, one], sig_one,
        show ((Sanity.Z2.n + 1 : ℕ) : ℝ) = 1 by simp [Sanity.Z2, Sanity.ofAlgebra]]; norm_num
    unfold boltz wilsonAction; simp [this]
  have iB : Integrable (fun U : Conf ZG S m => boltz β U) ν := Integrable.of_bound
    (continuous_boltz β).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun U => by
      rw [Real.norm_of_nonneg (show 0 ≤ boltz β U from (Real.exp_pos _).le)]; exact boltz_le_one b0 U)
  have Zc : c ≤ ∫ U, boltz β U ∂ν := by
    have : ∫ U, ({one} : Set (Conf ZG S m)).indicator (fun _ => (1 : ℝ)) U ∂ν = c := by
      rw [integral_indicator_const _ m1, smul_eq_mul, mul_one]
    rw [← this]
    refine integral_mono ((integrable_const 1).indicator m1) iB fun U => ?_
    by_cases h : U = one
    · subst h; simp [calm1]
    · rw [Set.indicator_of_notMem (by simpa using h)]; exact (Real.exp_pos _).le
  set Z := ∫ U, boltz β U ∂ν with hZ
  have Z0 : 0 < Z := c0.trans_le Zc
  let F : SConfigG ZG S × SConfigG ZG S → ℝ := fun q => hol q.1 * hol q.2
  have mF : Measurable F := (measurable_hol.comp measurable_fst).mul (measurable_hol.comp measurable_snd)
  have hF : ∀ q, |F q| ≤ 1 := fun q => by show |hol q.1 * hol q.2| ≤ 1; rw [abs_mul, abs_hol, abs_hol, one_mul]
  have key := ind F mF hF
  have zero : (slabMean β fun U : Conf ZG S m => slabMean β fun V : Conf ZG S m => F (sliceA U, sliceB V)) = 0 := by
    have : ∀ U : Conf ZG S m, (slabMean β fun V : Conf ZG S m => F (sliceA U, sliceB V)) = 0 := fun U => by
      have h := mean_hol (S := S) (m := m) β ((m + (m + 1) : ℕ) : ZMod (m + (m + 2)))
      unfold slabMean at h ⊢
      simp only [F, mul_assoc]
      rw [integral_const_mul, mul_div_assoc]
      exact mul_eq_zero_of_right _ h
    simp_rw [this]
    simp [slabMean]
  rw [zero, sub_zero] at key
  have same : ∀ U : Conf ZG S m, boltz β U - 2 * Real.exp (-(2 * β)) ≤ F (sliceA U, sliceB U) * boltz β U := fun U => by
    have p := Real.exp_pos (-(2 * β))
    by_cases h : Calm U
    · have e : hol (sliceB U) = hol (sliceA U) := by
        have := hol_const h ((m : ℕ) : ZMod (m + (m + 2))) (m + 1)
        rw [← Nat.cast_add] at this; exact this
      have : F (sliceA U, sliceB U) = 1 := by show hol (sliceA U) * hol (sliceB U) = 1; rw [e]; exact hol_sq _
      rw [this]; linarith
    · have a := boltz_not_calm b0 h
      have b := (abs_le.1 (hF (sliceA U, sliceB U))).1
      have c : 0 ≤ boltz β U := (Real.exp_pos _).le
      nlinarith
  have mAB : Measurable fun U : Conf ZG S m => F (sliceA U, sliceB U) :=
    mF.comp ((measurable_pi_lambda _ fun _ => measurable_pi_apply _).prodMk (measurable_pi_lambda _ fun _ => measurable_pi_apply _))
  have iF : Integrable (fun U : Conf ZG S m => F (sliceA U, sliceB U) * boltz β U) ν := iB.bdd_mul mAB.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => hF _)
  have low : ∫ U : Conf ZG S m, (boltz β U - 2 * Real.exp (-(2 * β))) ∂ν ≤ ∫ U : Conf ZG S m, F (sliceA U, sliceB U) * boltz β U ∂ν :=
    integral_mono (iB.sub (integrable_const _)) iF same
  rw [integral_sub iB (integrable_const _), integral_const, probReal_univ, one_smul] at low
  have : 1 / 2 ≤ slabMean β fun U : Conf ZG S m => F (sliceA U, sliceB U) := by
    unfold slabMean
    rw [le_div_iff₀ Z0]
    refine le_trans ?_ low
    linarith
  linarith [le_abs_self (slabMean β fun U : Conf ZG S m => F (sliceA U, sliceB U))]

/-- **Negative control.** For `ℤ₂` at every large `β`, blocks do not contract between typical boundaries with the numbers of the criterion:
no choice of the sets `G i` helps. The bound `β₀` depends on the torus. -/
theorem not_blocksGood_Z2 (D : ℕ+) (R : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ¬ BlocksGood Sanity.Z2 (cellsP R δ) D β R δ (badBlock R δ) := by
  obtain ⟨β₀, b0, h⟩ := not_slabIndep_Z2 (Sl (2 * (2 * (cellsP R δ * D)))) (((cellsP R δ * D : ℕ+) : ℕ) - 1)
  exact ⟨β₀, fun β hβ => not_blocksGood_of_correlated (b0.trans hβ) h0 h1 (h β hβ)⟩

end Mean
end YangMills.FiniteReferee

#print axioms YangMills.FiniteReferee.not_blocksGood_of_correlated
#print axioms YangMills.FiniteReferee.not_slabIndep_Z2
#print axioms YangMills.FiniteReferee.not_blocksGood_Z2
