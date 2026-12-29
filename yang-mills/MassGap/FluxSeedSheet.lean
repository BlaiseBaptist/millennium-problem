import MassGap.GradedCore

/-! # A sheet of signs does not count as disagreement

**The mass gap is not proved.**

A flux class of `SO(3)`, lifted to `SU(2)`, has the weight `∏ v (η p * u p)` with a fixed closed field of signs `η`, the sheet. Inside a box that does
not wind, `η` is the boundary of a field `z` of signs on links. So near the box the twisted weight is the untwisted weight at `z u`, times
a factor that does not read the box.

* `heat_twist`: the heat bath of the twisted weight is the heat bath of the untwisted weight, seen through `u ↦ z u`;
* `coupling_twist`, `block_twist`: the map is the same for both boundary conditions and acts on each link by a bijection. So couplings are
  carried over, and **every cell differs before the map if and only if it differs after it**. A block contracts with a sheet exactly as it does without one.

The two configurations that are compared always carry the same sheet. The clause says nothing about two different classes. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxSeed
open MeasureTheory Filter Finset YangMills.LocalBox

variable {T Q X : Type*} [Fintype T] [DecidableEq Q] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q}

/-- A bijection on each link. For the sheet: multiplication by a sign. -/
def act (z : T → X ≃ᵐ X) : (T → X) ≃ᵐ (T → X) := MeasurableEquiv.piCongrRight z

theorem act_apply (z : T → X ≃ᵐ X) (U : T → X) (e : T) : act z U e = z e (U e) := rfl

theorem act_glue (z : T → X ≃ᵐ X) (D : Finset Q) (U V : T → X) : act z (glue cell D U V) = glue cell D (act z U) (act z V) := by
  funext e; rw [act_apply]; unfold glue; split_ifs <;> rfl

theorem dis_act (z : T → X ≃ᵐ X) (y : Q) (U V : T → X) : dis cell y (act z U) (act z V) = dis cell y U V := by
  have e : (∃ e, cell e = y ∧ act z U e ≠ act z V e) ↔ ∃ e, cell e = y ∧ U e ≠ V e :=
    exists_congr fun e => and_congr_right fun _ => (z e).injective.ne_iff
  unfold dis
  by_cases h : ∃ e, cell e = y ∧ U e ≠ V e
  · rw [if_pos (e.2 h), if_pos h]
  · rw [if_neg fun h' => h (e.1 h'), if_neg h]

theorem act_preserving {z : T → X ≃ᵐ X} (hz : ∀ e, MeasurePreserving (z e) μ μ) :
    MeasurePreserving (act z) (Measure.pi fun _ : T => μ) (Measure.pi fun _ : T => μ) := measurePreserving_pi _ _ hz

section Twist
variable {z : T → X ≃ᵐ X} (hz : ∀ e, MeasurePreserving (z e) μ μ) {w w' o : (T → X) → ℝ} {D : Finset Q}
  (hw : ∀ V, w' V = w (act z V) * o V) (ho : ∀ V V', (∀ e, cell e ∉ D → V e = V' e) → o V = o V')
include hz hw ho

/-- **The heat bath with a sheet** is the heat bath without one, seen through the change of variables. -/
theorem heat_twist {U : T → X} (hU : o U ≠ 0) (f : (T → X) → ℂ) :
    heat μ cell w' D f U = heat μ cell w D (fun V => f ((act z).symm V)) (act z U) := by
  have og : ∀ V, o (glue cell D U V) = o U := fun V => ho _ _ fun e he => by simp [glue, he]
  have e1 : ∫ V, w' (glue cell D U V) ∂(Measure.pi fun _ : T => μ) = (∫ V, w (glue cell D (act z U) V) ∂(Measure.pi fun _ : T => μ)) * o U := by
    simp_rw [hw, og, act_glue]
    rw [integral_mul_const, (act_preserving hz).integral_comp (act z).measurableEmbedding fun V => w (glue cell D (act z U) V)]
  have e2 : ∫ V, f (glue cell D U V) * (w' (glue cell D U V) : ℂ) ∂(Measure.pi fun _ : T => μ) =
      (∫ V, f ((act z).symm (glue cell D (act z U) V)) * (w (glue cell D (act z U) V) : ℂ) ∂(Measure.pi fun _ : T => μ)) * o U := by
    rw [← (act_preserving hz).integral_comp (act z).measurableEmbedding fun V =>
      f ((act z).symm (glue cell D (act z U) V)) * (w (glue cell D (act z U) V) : ℂ), ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun V => ?_)
    dsimp only
    rw [← act_glue, MeasurableEquiv.symm_apply_apply, hw, og]
    push_cast; ring
  have oC : (o U : ℂ) ≠ 0 := by exact_mod_cast hU
  unfold heat
  rw [e1, e2]
  by_cases h : ∫ V, w (glue cell D (act z U) V) ∂(Measure.pi fun _ : T => μ) = 0
  · rw [if_pos (by rw [h, zero_mul]), if_pos h]; dsimp only; rw [MeasurableEquiv.symm_apply_apply]
  · rw [if_neg (mul_ne_zero h hU), if_neg h, Complex.ofReal_mul, mul_div_mul_right _ _ oC]

/-- **Couplings are carried over**, and the cells that differ are the same. -/
theorem coupling_twist {U V : T → X} (hU : 0 < o U) (hV : 0 < o V) {γ : Measure ((T → X) × (T → X))}
    (h : Coupling μ cell w D (act z U) (act z V) γ) :
    Coupling μ cell w' D U V (γ.map (Prod.map (act z).symm (act z).symm)) ∧
      ∀ y, ∫ q, dis cell y q.1 q.2 ∂(γ.map (Prod.map (act z).symm (act z).symm)) = ∫ q, dis cell y q.1 q.2 ∂γ := by
  haveI := h.prob
  let Φ : (T → X) × (T → X) ≃ᵐ (T → X) × (T → X) := (act z).symm.prodCongr (act z).symm
  have hΦ : (Prod.map (act z).symm (act z).symm : (T → X) × (T → X) → _) = Φ := rfl
  rw [hΦ]
  have int : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (T → X) × (T → X) → E), ∫ q, F q ∂(γ.map Φ) = ∫ q, F (Φ q) ∂γ :=
    fun F => integral_map_equiv Φ F
  have ae : ∀ {P : (T → X) × (T → X) → Prop}, (∀ᵐ q ∂γ, P (Φ q)) → ∀ᵐ q ∂(γ.map Φ), P q := fun {P} hP =>
    (Φ.measurableEmbedding.ae_map_iff).2 hP
  have cont : ∀ {f : (T → X) → ℂ}, f ∈ bounded T X → (fun V => f ((act z).symm V)) ∈ bounded T X := fun {f} ⟨mf, C, hC⟩ =>
    ⟨mf.comp (act z).symm.measurable, C, fun V => hC _⟩
  have out : ∀ {q A : T → X}, (∀ e, cell e ∉ D → q e = act z A e) → ∀ e, cell e ∉ D → (act z).symm q e = A e := fun {q A} h e he => by
    have a := h e he
    have b : act z ((act z).symm q) e = act z A e := by rw [MeasurableEquiv.apply_symm_apply]; exact a
    exact (z e).injective b
  have wpos : ∀ {q A : T → X}, 0 < o A → (∀ e, cell e ∉ D → q e = act z A e) → 0 < w q → 0 < w' ((act z).symm q) := fun {q A} hA h hq => by
    rw [hw, MeasurableEquiv.apply_symm_apply, ho _ A (out h)]; exact mul_pos hq hA
  refine ⟨⟨Measure.isProbabilityMeasure_map Φ.measurable.aemeasurable, fun f hf => ?_, fun f hf => ?_, ae ?_, ae ?_, ae ?_, ae ?_⟩, fun y => ?_⟩
  · rw [int, heat_twist hz hw ho hU.ne']; exact h.left _ (cont hf)
  · rw [int, heat_twist hz hw ho hV.ne']; exact h.right _ (cont hf)
  · filter_upwards [h.left_out] with q hq using out hq
  · filter_upwards [h.right_out] with q hq using out hq
  · filter_upwards [h.left_out, h.left_pos] with q hq hp using wpos hU hq hp
  · filter_upwards [h.right_out, h.right_pos] with q hq hp using wpos hV hq hp
  · rw [int]
    refine integral_congr_ae (.of_forall fun q => ?_)
    have := dis_act (cell := cell) z y ((act z).symm q.1) ((act z).symm q.2)
    rw [MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply] at this
    exact this.symm

/-- **A block contracts with a sheet exactly as it does without one**, with the same influences `k`. The rough terms `r` are carried along. -/
theorem block_twist {k : Q → Q → ℝ} [Fintype Q] {r r' : (T → X) → Q → ℝ} (hr : ∀ U y, r' U y = r (act z U) y)
    (h : ∀ U V, 0 < w U → 0 < w V → ∃ γ, Coupling μ cell w D U V γ ∧
      ∀ y ∈ D, ∫ q, dis cell y q.1 q.2 ∂γ ≤ ∑ x, k x y * dis cell x U V + (r U y + r V y)) {U V : T → X}
    (hU : 0 < o U) (hV : 0 < o V) (wU : 0 < w' U) (wV : 0 < w' V) :
    ∃ γ, Coupling μ cell w' D U V γ ∧
      ∀ y ∈ D, ∫ q, dis cell y q.1 q.2 ∂γ ≤ ∑ x, k x y * dis cell x U V + (r' U y + r' V y) := by
  rw [hw] at wU wV
  obtain ⟨γ, c, b⟩ := h _ _ (pos_of_mul_pos_left wU hU.le) (pos_of_mul_pos_left wV hV.le)
  obtain ⟨c', d⟩ := coupling_twist hz hw ho hU hV c
  refine ⟨_, c', fun y hy => ?_⟩
  rw [d, hr, hr]
  have := b y hy
  simp only [dis_act] at this
  exact this

end Twist
end YangMills.FluxSeed

#print axioms YangMills.FluxSeed.heat_twist
#print axioms YangMills.FluxSeed.block_twist
