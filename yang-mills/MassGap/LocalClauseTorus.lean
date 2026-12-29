import MassGap.LocalClauseZ
import MassGap.LocalClauseTwist
import MassGap.GradedDefectLimit

/-! # The torus of the construction in electric sectors

**The mass gap is not proved.** The time axis of the construction is cut as in `Transfer`. The transfer operator is `block` for the set of all slices.

* `block_univ`: it is the operator `trOp` of `LocalClauseSlice.lean` without flux;
* `cutOp_comm`: a slab operator commutes with the shifts if its observable does not change when all slices are shifted;
* `window_turn`, `word_turn`: a smeared word of gauge invariant local insertions is such an observable;
* `light_of_box`: one good box for the sum over all twists gives a light state in each electric sector. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalClause
open MeasureTheory Finset Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab YangMills.Defect YangMills.BridgeOp
open scoped InnerProductSpace ComplexConjugate

section Op
variable {d : ℕ} {G : YangMillsMassGap.G5A.UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {A : Type} [AddCommGroup A] (Z : Centre A G.carrier) {β : ℝ}

local notation "SC" => YangMillsMassGap.R5.SConfigG G S
local notation "sH" => YangMillsMassGap.R5.sHaarG G (S := S)
local notation "tH" => YangMillsMassGap.R5.tHaarG G (S := S)

theorem block_univ (hβ : 0 ≤ β) : block (G := G) (S := S) hβ MeasurableSet.univ = trOp Z hβ 0 := by
  rw [block_eq_kOp]
  refine kOp_congr (funext fun p => ?_) _ _ _ _
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  show endsIn Set.univ (p.1, W, p.2) * rho β p.1 W p.2 = step Z β 0 (p.1, W, p.2)
  rw [step_zero]; simp [endsIn]

/-- All slices of a window are shifted. -/
def shiftObs (k : Fin 3 → A) {m : ℕ} (x : SlabObs G S m) : SlabObs G S m := (fun j => shift Z k (x.1 j), x.2)

theorem path_shift (k : Fin 3 → A) {m : ℕ} (a b : SC) (z : Fin m → SC) : path (shift Z k a) (fun j => shift Z k (z j)) (shift Z k b) = fun j => shift Z k (path a z b j) := by
  funext j
  unfold path
  refine Fin.cases rfl (fun j => ?_) j
  rw [Fin.cons_succ, Fin.cons_succ]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

theorem slabWeight_shift (k : Fin 3 → A) {m : ℕ} (x : Fin (m + 2) → SC) (W : Fin (m + 1) → YangMillsMassGap.R5.TConfigG G S) :
    slabWeightG G β (fun j => shift Z k (x j)) W = slabWeightG G β x W := by
  unfold slabWeightG
  refine prod_congr rfl fun t _ => ?_
  have h := step_shift Z (β := β) 0 k (x t.castSucc) (x t.succ) (W t)
  rw [step_zero, step_zero] at h
  exact h

theorem slabKer_shift (k : Fin 3 → A) {m : ℕ} {F : SlabObs G S m → ℝ} (hF : Measurable F) (inv : ∀ x, F (shiftObs Z k x) = F x) (a b : SC) :
    slabKerG G β F (shift Z k a, shift Z k b) = slabKerG G β F (a, b) := by
  have mz : MeasurePreserving (fun z : Fin m → SC => fun j => shift Z k (z j)) (Measure.pi fun _ => sH) (Measure.pi fun _ => sH) :=
    measurePreserving_pi (fun _ : Fin m => sH) (fun _ => sH) fun _ => mp_shift Z k
  have mp : MeasurePreserving (Prod.map (fun z : Fin m → SC => fun j => shift Z k (z j)) id) (slabMeasureG G (S := S) m) (slabMeasureG G m) := mz.prod (MeasurePreserving.id _)
  let H : SlabVar G S m → ℝ := fun z => F (path (shift Z k a) z.1 (shift Z k b), z.2) * slabWeightG G β (path (shift Z k a) z.1 (shift Z k b)) z.2
  have hm : Measurable H := (measurable_slabIntegrand (G := G) (S := S) β hF).comp (measurable_const.prodMk measurable_id : Measurable fun z : SlabVar G S m => ((shift Z k a, shift Z k b), z))
  have h : ∫ z, H z ∂(slabMeasureG G m) = ∫ z, H (Prod.map (fun z : Fin m → SC => fun j => shift Z k (z j)) id z) ∂(slabMeasureG G m) := by
    have h := integral_map (μ := slabMeasureG G m) mp.measurable.aemeasurable (f := H) (by rw [mp.map_eq]; exact hm.aestronglyMeasurable)
    rwa [mp.map_eq] at h
  have e : ∀ z : SlabVar G S m, H (Prod.map (fun z : Fin m → SC => fun j => shift Z k (z j)) id z) = F (path a z.1 b, z.2) * slabWeightG G β (path a z.1 b) z.2 := fun z => by
    show F (path (shift Z k a) (fun j => shift Z k (z.1 j)) (shift Z k b), z.2) * slabWeightG G β (path (shift Z k a) (fun j => shift Z k (z.1 j)) (shift Z k b)) z.2 = _
    rw [path_shift, slabWeight_shift]
    exact congrArg (· * _) (inv (path a z.1 b, z.2))
  show ∫ z, H z ∂(slabMeasureG G m) = ∫ z, F (path a z.1 b, z.2) * slabWeightG G β (path a z.1 b) z.2 ∂(slabMeasureG G m)
  rw [h]
  exact integral_congr_ae (Filter.Eventually.of_forall e)

/-- **A slab operator commutes with the shifts** if its observable is invariant. -/
theorem cutOp_comm (hβ : 0 ≤ β) (k : Fin 3 → A) {m : ℕ} {F : SlabObs G S m → ℂ} (hF : Measurable F) {K : ℝ} (hK : ∀ x, ‖F x‖ ≤ K) (inv : ∀ k x, F (shiftObs Z k x) = F x) :
    Commute (shiftC Z k) (cutOp hβ MeasurableSet.univ hF hK) := by
  have i' : ∀ x, cut Set.univ F (shiftObs Z (-k) x) = cut Set.univ F x := fun x => by simp only [cut, winR, inv, Set.mem_univ]
  have mc := measurable_cut (G := G) (S := S) MeasurableSet.univ hF
  unfold cutOp slabOpC
  refine Commute.add_right ?_ (Commute.smul_right ?_ _)
  · exact shiftOp_comm _ _ _ fun x y => slabKer_shift Z (-k) (Complex.measurable_re.comp mc) (fun x => congrArg Complex.re (i' x)) x y
  · exact shiftOp_comm _ _ _ fun x y => slabKer_shift Z (-k) (Complex.measurable_im.comp mc) (fun x => congrArg Complex.im (i' x)) x y

end Op

/-! ## Words -/

section Words
variable {g : GaugeGroup} {A : Type} [AddCommGroup A] (Z : Centre A g.image)

/-- The three spatial twists at once. -/
def turn {l : ℕ+} (k : Fin 3 → A) (V : Configuration g l) : Configuration g l :=
  twist 0 0 (Z.z (k 0)) (twist 1 0 (Z.z (k 1)) (twist 2 0 (Z.z (k 2)) V))

theorem fill_shift {l : ℕ+} (m : ℕ) (k : Fin 3 → A) (x : SlabObs (toUGroup g) (Sl l) m) (e : Site l × Axis) (he : (e.1 timeAxis).val < m + 1) :
    fill m (shiftObs (Z.map (imageEquiv g)) k x) e = turn Z k (fill m x) e := by
  obtain ⟨y, j⟩ := e
  have he2 : (y timeAxis).val < m + 2 := Nat.lt_succ_of_lt he
  have sp : ∀ i : Fin 3, fill m (shiftObs (Z.map (imageEquiv g)) k x) (y, i.castSucc) = (if y i.castSucc = 0 then Z.z (k i) else 1) * fill m x (y, i.castSucc) := fun i => by
    have ne : (y, i.castSucc).2 ≠ Fin.last 3 := (Fin.castSucc_lt_last i).ne
    unfold fill
    rw [dif_neg ne, dif_neg ne, dif_pos he2, dif_pos he2]
    show (imageEquiv g).symm (imageEquiv g (Z.z (fac k ((fun i => y i.castSucc : SSite (Sl l)), i))) * x.1 ⟨_, he2⟩ (fun i => y i.castSucc, i)) = _
    rw [map_mul, MulEquiv.symm_apply_apply]
    congr 1
    unfold fac
    by_cases h : y i.castSucc = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, Z.zero]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have a : ∀ i : Axis, i ≠ 3 → ¬((y, Fin.last 3).2 = i ∧ y i = 0) := fun i hi h => hi h.1.symm
    simp only [turn, twist]
    rw [if_neg (a 0 (by decide)), if_neg (a 1 (by decide)), if_neg (a 2 (by decide)), one_mul, one_mul, one_mul]
    unfold fill
    rw [dif_pos rfl, dif_pos rfl]; rfl
  · rw [sp]
    simp only [turn, twist]
    fin_cases i <;> simp

/-- **The window of an invariant observable is invariant.** -/
theorem window_turn {l : ℕ+} (m : ℕ) {W : Configuration g l → ℂ} (hc : Continuous W)
    (hloc : ∀ U V : Configuration g l, (∀ e : Site l × Axis, (e.1 timeAxis).val < m + 1 → U e = V e) → W U = W V) (inv : ∀ k U, W (turn Z k U) = W U) :
    ∃ (F : SlabObs (toUGroup g) (Sl l) m → ℂ) (K : ℝ), Measurable F ∧ (∀ x, ‖F x‖ ≤ K) ∧ (∀ V, W V = F (read m 0 V)) ∧ ∀ k x, F (shiftObs (Z.map (imageEquiv g)) k x) = F x := by
  haveI := compactSpace_configuration (g := g) l
  haveI := secondCountable_image g
  haveI : BorelSpace (Configuration g l) := Pi.borelSpace
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨W ∘ fill m, K, hc.measurable.comp (measurable_fill m), fun x => hK _ (Set.mem_univ _), fun V => hloc _ _ fun e he => (fill_read m V e he).symm,
    fun k x => (hloc _ _ fun e he => fill_shift Z m k x e he).trans (inv k _)⟩

variable {C : WilsonFamily g} {N p : ℕ}

theorem word_turn {n : ℕ} {v : Fin n → C.Token} (h : ∀ i x k U, C.insertion N p (v i) x (turn Z k U) = C.insertion N p (v i) x U) (f : Points n → ℂ) (k : Fin 3 → A) (U : Configuration g (side C N p)) :
    word C N p v f (turn Z k U) = word C N p v f U := by
  unfold word; simp_rw [h]

/-- On a torus longer than the stencils the insertions do not see the twists. -/
theorem exists_turn (reg : WilsonRegularity C) {n : ℕ} (v : Fin n → C.Token) : ∃ R : ℕ, ∀ N p, 2 * R + 2 < (side C N p).val →
    ∀ i x k U, C.insertion N p (v i) x (turn Z k U) = C.insertion N p (v i) x U := by
  choose R hR using fun i => insertion_twist reg (v i)
  refine ⟨univ.sup R, fun N p h i x k U => ?_⟩
  have hi : 2 * R i + 2 < (side C N p).val := lt_of_le_of_lt (by have := Finset.le_sup (f := R) (mem_univ i); omega) h
  unfold turn
  rw [hR i N p hi x 0 0 _ (Z.comm _), hR i N p hi x 1 0 _ (Z.comm _), hR i N p hi x 2 0 _ (Z.comm _)]

end Words

end YangMills.LocalClause

#print axioms YangMills.LocalClause.cutOp_comm
#print axioms YangMills.LocalClause.window_turn
#print axioms YangMills.LocalClause.exists_turn
