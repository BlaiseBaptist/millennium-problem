import DobGibbs

/-!
# Track SC (7): integrating out a set of coordinates

If `μ` is invariant under the one-site Gibbs kernels of a potential `V` at `i` and at the sites of a
finite set `B`, then it is invariant, on functions that do not see `B`, under the kernel at `i`
whose weight is the Gibbs weight with the coordinates in `B` integrated out (`marg_invariant`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Function

namespace YangMills.TrackSC

open Dob

variable {I : Type*} [Fintype I] [DecidableEq I] {S : Type*}
variable [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S]

/-- Average over one coordinate. -/
noncomputable def Avg (σ : Measure S) (j : I) (F : (I → S) → ℝ) (x : I → S) : ℝ :=
  ∫ s, F (update x j s) ∂σ

theorem continuous_Avg (σ : Measure S) [IsProbabilityMeasure σ] (j : I) {F : (I → S) → ℝ}
    (hF : Continuous F) : Continuous (Avg σ j F) := by
  have := continuous_Kop' σ (k := fun _ _ => 1) continuous_const j hF
  refine this.congr fun x => ?_
  simp only [Kop, Avg, mul_one]

/-- Invariance under the kernel at `j` is Haar invariance of `e^V μ` in the coordinate `j`. -/
theorem tilt_avg (σ : Measure S) [IsProbabilityMeasure σ] {V : (I → S) → ℝ} (hV : Continuous V)
    (μ : Measure (I → S)) {j : I}
    (hμ : ∀ g : (I → S) → ℝ, Continuous g → ∫ x, Kop σ (condK σ V j) j g x ∂μ = ∫ x, g x ∂μ)
    {F : (I → S) → ℝ} (hF : Continuous F) :
    ∫ x, F x * Real.exp (V x) ∂μ = ∫ x, Avg σ j F x * Real.exp (V x) ∂μ := by
  have cA := continuous_Avg σ j hF
  rw [← hμ (fun x => F x * Real.exp (V x)) (hF.mul hV.rexp),
    ← hμ (fun x => Avg σ j F x * Real.exp (V x)) (cA.mul hV.rexp)]
  congr 1; funext x
  unfold Kop condK
  have e1 : ∀ s, F (update x j s) * Real.exp (V (update x j s))
      * (Real.exp (-V (update x j s)) / condZ σ V j x) = F (update x j s) * (condZ σ V j x)⁻¹ := by
    intro s
    rw [Real.exp_neg]; field_simp
  have e2 : ∀ s, Avg σ j F (update x j s) * Real.exp (V (update x j s))
      * (Real.exp (-V (update x j s)) / condZ σ V j x) = Avg σ j F x * (condZ σ V j x)⁻¹ := by
    intro s
    have : Avg σ j F (update x j s) = Avg σ j F x := by unfold Avg; simp only [update_idem]
    rw [this, Real.exp_neg]; field_simp
  simp only [e1, e2]
  rw [integral_mul_const]
  simp [Avg]

/-- The weight at `i` normalized. -/
noncomputable def nk (σ : Measure S) (w : (I → S) → ℝ) (i : I) (x : I → S) (s : S) : ℝ :=
  w (update x i s) / ∫ s', w (update x i s') ∂σ

/-- `g` does not depend on the coordinates in `B`. -/
def Blind (B : Finset I) (g : (I → S) → ℝ) : Prop := ∀ b ∈ B, ∀ x t, g (update x b t) = g x

theorem Avg_pos (σ : Measure S) [IsProbabilityMeasure σ] {w : (I → S) → ℝ} (cw : Continuous w)
    (hw : ∀ x, 0 < w x) (i : I) (x : I → S) : 0 < ∫ s, w (update x i s) ∂σ := by
  have hc : Continuous fun s => w (update x i s) := cw.comp (continuous_const.update i continuous_id)
  rw [integral_pos_iff_support_of_nonneg (fun s => (hw _).le) (integrable_cont_S' hc)]
  have : support (fun s => w (update x i s)) = Set.univ := by
    ext s; simp [(hw (update x i s)).ne']
  rw [this, measure_univ]; exact one_pos

theorem continuous_nk (σ : Measure S) [IsProbabilityMeasure σ] {w : (I → S) → ℝ} (cw : Continuous w)
    (hw : ∀ x, 0 < w x) (i : I) : Continuous (nk σ w i).uncurry := by
  have h1 : Continuous fun p : (I → S) × S => w (update p.1 i p.2) :=
    cw.comp (continuous_fst.update i continuous_snd)
  have h2 : Continuous fun p : (I → S) × S => ∫ s', w (update p.1 i s') ∂σ :=
    (continuous_Avg σ i cw).comp continuous_fst
  exact h1.div h2 fun p => (Avg_pos σ cw hw i p.1).ne'

/-- **Invariance under the kernel with `B` integrated out.** -/
theorem marg_invariant (σ : Measure S) [IsProbabilityMeasure σ] {V : (I → S) → ℝ}
    (hV : Continuous V) (μ : Measure (I → S)) {i : I} {B : Finset I}
    (hμ : ∀ j ∈ insert i B, ∀ g : (I → S) → ℝ, Continuous g →
      ∫ x, Kop σ (condK σ V j) j g x ∂μ = ∫ x, g x ∂μ)
    {G : Finset I → (I → S) → ℝ} {E w : (I → S) → ℝ} (cG : ∀ T, Continuous (G T))
    (cE : Continuous E) (cw : Continuous w) (hw : ∀ x, 0 < w x)
    (hG0 : ∀ x, G ∅ x = Real.exp (-V x))
    (hG : ∀ T b, b ∉ T → insert b T ⊆ B → ∀ x, Avg σ b (G T) x = G (insert b T) x)
    (hGB : ∀ x, G B x = E x * w x) (hEi : ∀ x s, E (update x i s) = E x)
    {g : (I → S) → ℝ} (cg : Continuous g) (hg : Blind B g) (hKg : Blind B (Kop σ (nk σ w i) i g)) :
    ∫ x, Kop σ (nk σ w i) i g x ∂μ = ∫ x, g x ∂μ := by
  have cK : Continuous (Kop σ (nk σ w i) i g) := continuous_Kop' σ (continuous_nk σ cw hw i) i cg
  have key : ∀ h : (I → S) → ℝ, Continuous h → Blind B h →
      ∫ x, h x ∂μ = ∫ x, h x * (E x * w x) * Real.exp (V x) ∂μ := by
    intro h ch hh
    have step : ∀ T ⊆ B, ∫ x, h x ∂μ = ∫ x, h x * G T x * Real.exp (V x) ∂μ := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        congr 1; funext x
        rw [hG0, mul_assoc, ← Real.exp_add]; simp
      | insert b T hb ih =>
        intro hT
        rw [ih fun j hj => hT (Finset.mem_insert_of_mem hj)]
        have hbB := hT (Finset.mem_insert_self b T)
        rw [tilt_avg σ hV μ (hμ b (Finset.mem_insert_of_mem hbB)) 
          (F := fun x => h x * G T x) (ch.mul (cG T))]
        congr 1; funext x
        have : Avg σ b (fun x => h x * G T x) x = h x * G (insert b T) x := by
          rw [← hG T b hb hT x]
          unfold Avg
          simp only [hh b hbB]
          rw [integral_const_mul]
        rw [this]
    rw [step B subset_rfl]
    simp only [hGB]
  rw [key _ cK hKg, key g cg hg]
  rw [tilt_avg σ hV μ (hμ i (Finset.mem_insert_self i B)) 
      (F := fun x => Kop σ (nk σ w i) i g x * (E x * w x)) (cK.mul (cE.mul cw)),
    tilt_avg σ hV μ (hμ i (Finset.mem_insert_self i B)) 
      (F := fun x => g x * (E x * w x)) (cg.mul (cE.mul cw))]
  congr 1; funext x
  have hp := Avg_pos σ cw hw i x
  have a1 : Avg σ i (fun x => Kop σ (nk σ w i) i g x * (E x * w x)) x
      = Kop σ (nk σ w i) i g x * (E x * ∫ s, w (update x i s) ∂σ) := by
    unfold Avg
    have : ∀ s, Kop σ (nk σ w i) i g (update x i s) = Kop σ (nk σ w i) i g x := fun s => by
      unfold Kop nk; simp only [update_idem]
    simp only [this, hEi]
    rw [integral_const_mul, integral_const_mul]
  have a2 : Avg σ i (fun x => g x * (E x * w x)) x
      = E x * ∫ s, g (update x i s) * w (update x i s) ∂σ := by
    unfold Avg
    simp only [hEi]
    rw [← integral_const_mul]; congr 1; funext s; ring
  have a3 : Kop σ (nk σ w i) i g x * ∫ s, w (update x i s) ∂σ
      = ∫ s, g (update x i s) * w (update x i s) ∂σ := by
    unfold Kop nk
    simp only [← mul_div_assoc]
    rw [integral_div, div_mul_cancel₀ _ hp.ne']
  rw [a1, a2, ← a3]; ring

end YangMills.TrackSC
