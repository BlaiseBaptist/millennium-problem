import MassGap.AveragedCore
import MassGap.UltraJoint
import MassGap.AveragedSector

/-! # Contraction along paths of allowed one-cell changes

**The mass gap is not proved.** `StepsDown` is **open** for the Wilson family at weak coupling. It is meant for groups with flux classes.

`AveragedSector.lean` shows that contraction for **all** pairs of allowed boundary conditions merges the flux classes. Here only pairs that differ in
**one cell** are compared. After an update of one box the two results are joined by a random path of allowed one-cell changes (`Walk`). The distance is
the charge `c` summed along the path. Between two classes there is no path, so the indicator of a class is untouched (`label_step`).

* `StepsDown`: summed over the boxes, the mean charge after the update is at most `(number of boxes - δ) * c U V`. It is asked for typical `U`, `V` only;
* the configurations on the path need not be typical one by one. Their law is at most `M` times the heat bath law. On an event of probability `τ * c U V` the
  steps may be arbitrary, so the density has to be bounded only outside that event;
* `Joins`: two independent configurations are joined by such a path, up to a change far from a given set of links;
* `path_osc`: the oscillation after `m` updates along one-cell pairs;
* `joint_of_paths`, and `slabs_of_steps` in `OneCellBlock.lean`: two far slabs are nearly independent in total variation. The probability `q` of
  exceptional boundary conditions enters as `q * m * (2 * M) ^ m`, but `τ` only as `τ * m`. So `M` may be chosen after `τ`, and `q` after `M`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.OneCell
open MeasureTheory Filter Finset
open YangMills.LocalBox
open scoped Topology InnerProductSpace

section Defs
variable {ι T Q X : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X]

/-- Two allowed configurations that differ in at most one cell. -/
def Near (cell : T → Q) (w : (T → X) → ℝ) (U V : T → X) : Prop :=
  0 < w U ∧ 0 < w V ∧ ∃ y, ∀ e, cell e ≠ y → U e = V e

/-- What a one-cell change costs: at least `1` if something changes. It may be large at rough configurations. -/
structure Charge (c : (T → X) → (T → X) → ℝ) : Prop where
  meas : Measurable fun q : (T → X) × (T → X) => c q.1 q.2
  nonneg : ∀ U V, 0 ≤ c U V
  one_le : ∀ U V, U ≠ V → 1 ≤ c U V
  bdd : ∃ H : ℝ, ∀ U V, c U V ≤ H

/-- A random path `path · 0, …, path · ℓ` on the probability space `γ`. Outside an event of probability `η` all steps are allowed one-cell changes. The mean
charge is at most `a`. `m` bounds the law of all configurations of the path together. -/
structure Walk {Ω : Type*} [MeasurableSpace Ω] (γ : Measure Ω) (path : Ω → ℕ → T → X) (ℓ : ℕ) (cell : T → Q) (w : (T → X) → ℝ)
    (c : (T → X) → (T → X) → ℝ) (a η : ℝ) (m : ((T → X) → ℝ) → ℝ) (bad : Set Ω) : Prop where
  prob : IsProbabilityMeasure γ
  meas : ∀ j, Measurable fun ω => path ω j
  bad_meas : MeasurableSet bad
  bad_le : γ.real bad ≤ η
  step : ∀ᵐ ω ∂γ, ω ∉ bad → ∀ j < ℓ, Near cell w (path ω j) (path ω (j + 1))
  charge : ∫ ω, ∑ j ∈ range ℓ, c (path ω j) (path ω (j + 1)) ∂γ ≤ a
  typical : ∀ r, Rough r → ∫ ω, ∑ j ∈ range (ℓ + 1), r (path ω j) ∂γ ≤ m r

/-- **OPEN at weak coupling. One update brings one-cell pairs closer**, for boundary conditions in `G`. -/
def StepsDown (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (Λ : ι → Finset Q) (G : Set (T → X)) (c : (T → X) → (T → X) → ℝ)
    (δ M τ : ℝ) : Prop :=
  ∀ U V, U ∈ G → V ∈ G → U ≠ V → Near cell w U V → ∃ a : ι → ℝ, ∑ i, a i ≤ (Fintype.card ι - δ) * c U V ∧
    ∀ i, ∃ (γ : Measure (ℕ → T → X)) (ℓ : ℕ) (bad : Set (ℕ → T → X)),
      Walk γ (fun p => p) ℓ cell w c (a i) (τ * c U V) (fun r => M * (heatR μ cell w (Λ i) r U + heatR μ cell w (Λ i) r V)) bad ∧
        (∀ f ∈ bounded T X, ∫ p, f (p 0) ∂γ = heat μ cell w (Λ i) f U) ∧ ∀ f ∈ bounded T X, ∫ p, f (p ℓ) ∂γ = heat μ cell w (Λ i) f V

/-- **Two independent configurations are joined by a path**, up to a change of the second one outside the links `Z`. -/
def Joins {μ : Measure X} (cell : T → Q) (w : Weight T μ) (Z : Set T) (c : (T → X) → (T → X) → ℝ) (K M τ : ℝ) : Prop :=
  ∃ (γ : Measure ((ℕ → T → X) × (T → X))) (ℓ : ℕ) (bad : Set ((ℕ → T → X) × (T → X))),
    Walk γ (fun p => p.1) ℓ cell w.toFun c K τ (fun r => M * w.meanR r) bad ∧
      (∀ H : (T → X) → (T → X) → ℂ, Joint H → ∫ p, H (p.1 0) p.2 ∂γ = w.mean fun V => w.mean fun U => H U V) ∧
        ∀ᵐ p ∂γ, p ∉ bad → ∀ e ∈ Z, p.1 ℓ e = p.2 e

end Defs

/-! ## One walk -/

section Walk
variable {T Q X Ω : Type*} [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X] [MeasurableSpace Ω]
  {γ : Measure Ω} {path : Ω → ℕ → T → X} {ℓ : ℕ} {cell : T → Q} {w : (T → X) → ℝ} {c : (T → X) → (T → X) → ℝ} {a η : ℝ}
  {m : ((T → X) → ℝ) → ℝ} {bad : Set Ω}

/-- The bound along a path. -/
def pathBound (path : Ω → ℕ → T → X) (ℓ : ℕ) (c : (T → X) → (T → X) → ℝ) (bad : Set Ω) (L : ℝ) (r : (T → X) → ℝ) (ω : Ω) : ℝ :=
  L * ∑ j ∈ range ℓ, c (path ω j) (path ω (j + 1)) + 2 * ∑ j ∈ range (ℓ + 1), r (path ω j) + bad.indicator (fun _ => 2) ω

theorem Walk.bound (W : Walk γ path ℓ cell w c a η m bad) (hc : Charge c) {L : ℝ} (hL : 0 ≤ L) {r : (T → X) → ℝ} (hr : Rough r) :
    Integrable (pathBound path ℓ c bad L r) γ ∧ ∫ ω, pathBound path ℓ c bad L r ω ∂γ ≤ L * a + 2 * m r + 2 * η := by
  haveI := W.prob
  obtain ⟨H, hH⟩ := hc.bdd
  obtain ⟨K, hK⟩ := hr.bdd
  have i1 : Integrable (fun ω => ∑ j ∈ range ℓ, c (path ω j) (path ω (j + 1))) γ := integrable_finsetSum _ fun j _ =>
    Integrable.of_bound (hc.meas.comp ((W.meas j).prodMk (W.meas (j + 1)))).aestronglyMeasurable H (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hc.nonneg _ _)]; exact hH _ _)
  have i2 : Integrable (fun ω => ∑ j ∈ range (ℓ + 1), r (path ω j)) γ := integrable_finsetSum _ fun j _ =>
    Integrable.of_bound (hr.meas.comp (W.meas j)).aestronglyMeasurable K (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hr.nonneg _)]; exact hK _)
  have i3 : Integrable (bad.indicator fun _ => (2 : ℝ)) γ := (integrable_const _).indicator W.bad_meas
  have e3 : ∫ ω, bad.indicator (fun _ => (2 : ℝ)) ω ∂γ = 2 * γ.real bad := by
    rw [integral_indicator W.bad_meas, setIntegral_const, smul_eq_mul, mul_comm]
  have i12 : Integrable (fun ω => L * ∑ j ∈ range ℓ, c (path ω j) (path ω (j + 1)) + 2 * ∑ j ∈ range (ℓ + 1), r (path ω j)) γ :=
    (i1.const_mul L).add (i2.const_mul 2)
  refine ⟨i12.add i3, ?_⟩
  unfold pathBound
  rw [integral_add i12 i3, integral_add (i1.const_mul L) (i2.const_mul 2), integral_const_mul,
    integral_const_mul, e3]
  have := mul_le_mul_of_nonneg_left W.charge hL
  have := W.typical r hr
  have := W.bad_le
  linarith

/-- **Along a good path the oscillations add up.** -/
theorem Walk.ptw (W : Walk γ path ℓ cell w c a η m bad) (hc : Charge c) {L : ℝ} (hL : 0 ≤ L) {r : (T → X) → ℝ} (hr : Rough r) :
    ∀ᵐ ω ∂γ, ∀ f : (T → X) → ℂ, (∀ U, ‖f U‖ ≤ 1) →
      (∀ U V, Near cell w U V → ‖f U - f V‖ ≤ L * c U V + (r U + r V)) →
        ‖f (path ω 0) - f (path ω ℓ)‖ ≤ pathBound path ℓ c bad L r ω := by
  filter_upwards [W.step] with ω h f f1 osc
  have c0 : 0 ≤ ∑ j ∈ range ℓ, c (path ω j) (path ω (j + 1)) := sum_nonneg fun j _ => hc.nonneg _ _
  have r0 : 0 ≤ ∑ j ∈ range (ℓ + 1), r (path ω j) := sum_nonneg fun j _ => hr.nonneg _
  unfold pathBound
  by_cases hb : ω ∈ bad
  · rw [Set.indicator_of_mem hb]
    have := (norm_sub_le (f (path ω 0)) (f (path ω ℓ))).trans (add_le_add (f1 _) (f1 _))
    have := mul_nonneg hL c0
    linarith
  · rw [Set.indicator_of_notMem hb, add_zero]
    have h := h hb
    have key : ∀ k ≤ ℓ, ‖f (path ω 0) - f (path ω k)‖ ≤ L * ∑ j ∈ range k, c (path ω j) (path ω (j + 1)) +
        (∑ j ∈ range k, r (path ω j) + ∑ j ∈ range k, r (path ω (j + 1))) := fun k => by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [sum_range_succ, sum_range_succ (fun j => r (path ω j)), sum_range_succ (fun j => r (path ω (j + 1)))]
        have h1 := norm_sub_le_norm_sub_add_norm_sub (f (path ω 0)) (f (path ω k)) (f (path ω (k + 1)))
        have h2 := ih (by omega)
        have h3 := osc _ _ (h k (by omega))
        rw [mul_add]; linarith
    refine (key ℓ le_rfl).trans ?_
    have e1 := sum_range_succ (fun j => r (path ω j)) ℓ
    have e2 := sum_range_succ' (fun j => r (path ω j)) ℓ
    have := hr.nonneg (path ω 0)
    have := hr.nonneg (path ω ℓ)
    linarith

end Walk

/-! ## Many updates -/

section Iterate
variable {ι T Q X : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [Fintype Q] [DecidableEq Q] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ} {Λ Λ' : ι → Finset Q} {G : Set (T → X)}
  {c : (T → X) → (T → X) → ℝ} {δ M τ η : ℝ}

/-- What the exceptional boundary conditions cost after `m` updates. Every update multiplies by `2 M`. -/
def loss (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (G : Set (T → X)) (M : ℝ) : ℕ → (T → X) → ℝ
  | 0 => fun _ => 0
  | m + 1 => fun U => 2 * M * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, bathR s i (loss s G M m) U) + Gᶜ.indicator (fun _ => 2) U

theorem avg_rough (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) {f : (T → X) → ℝ} (r : Rough f) :
    Rough fun U => (Fintype.card ι : ℝ)⁻¹ * ∑ i, bathR s i f U := by
  choose K hK using fun i => (bathR_rough s i r).bdd
  exact ⟨(Finset.measurable_sum _ fun i _ => (bathR_rough s i r).meas).const_mul _, fun U => mul_nonneg (by positivity)
    (sum_nonneg fun i _ => (bathR_rough s i r).nonneg U), (Fintype.card ι : ℝ)⁻¹ * ∑ i, K i, fun U =>
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hK i U) (by positivity)⟩

theorem bad_rough (hG : MeasurableSet G) {b : ℝ} (hb : 0 ≤ b) : Rough (Gᶜ.indicator fun _ : T → X => b) :=
  ⟨measurable_const.indicator hG.compl, Set.indicator_nonneg fun _ _ => hb, b, Set.indicator_le_self' fun _ _ => hb⟩

theorem loss_rough (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hG : MeasurableSet G) (hM : 0 ≤ M) (m : ℕ) : Rough (loss s G M m) := by
  induction m with
  | zero => exact ⟨measurable_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩
  | succ m ih =>
    have A := avg_rough s ih
    have B := bad_rough (T := T) hG zero_le_two
    obtain ⟨K, hK⟩ := A.bdd
    obtain ⟨K', hK'⟩ := B.bdd
    exact ⟨(A.meas.const_mul _).add B.meas, fun U => add_nonneg (mul_nonneg (by positivity) (A.nonneg U)) (B.nonneg U), 2 * M * K + K', fun U =>
      add_le_add (mul_le_mul_of_nonneg_left (hK U) (by positivity)) (hK' U)⟩

theorem mean_loss [Nonempty ι] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hsub : ∀ i, Λ i ⊆ Λ' i) (hG : MeasurableSet G) (hM : 1 ≤ M)
    {q : ℝ} (hq : w.meanR (Gᶜ.indicator fun _ => 1) ≤ q) (m : ℕ) : w.meanR (loss s G M m) ≤ 2 * q * m * (2 * M) ^ m := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have z : Rough fun _ : T → X => (0 : ℝ) := ⟨measurable_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩
  have z0 : w.meanR (fun _ => 0) = 0 := by simp [Weight.meanR, w.mean_const 0]
  have sm : ∀ (b : ℝ) {f : (T → X) → ℝ}, Rough f → w.meanR (fun U => b * f U) = b * w.meanR f := fun b f r => by
    have := w.meanR_lin r z b; simpa [z0] using this
  have q0 : 0 ≤ q := le_trans (by
    rw [w.meanR_eq]
    exact div_nonneg (integral_nonneg fun U => mul_nonneg ((bad_rough hG zero_le_one).nonneg U) (w.nonneg U)) w.pos.le) hq
  induction m with
  | zero => simp [loss, z0]
  | succ m ih =>
    have R := loss_rough (M := M) s hG (by linarith) m
    have S : Rough fun U => ∑ i, bathR s i (loss s G M m) U := by
      choose K hK using fun i => (bathR_rough s i R).bdd
      exact ⟨Finset.measurable_sum _ fun i _ => (bathR_rough s i R).meas, fun U => sum_nonneg fun i _ => (bathR_rough s i R).nonneg U,
        ∑ i, K i, fun U => sum_le_sum fun i _ => hK i U⟩
    have e1 : w.meanR (fun U => (Fintype.card ι : ℝ)⁻¹ * ∑ i, bathR s i (loss s G M m) U) = w.meanR (loss s G M m) := by
      rw [sm _ S, w.meanR_sum univ fun i => bathR_rough s i R, sum_congr rfl fun i _ =>
        (show w.meanR (bathR s i (loss s G M m)) = w.meanR (loss s G M m) from (meanR_bath s hsub i R).2), sum_const, card_univ, nsmul_eq_mul,
        inv_mul_cancel_left₀ hn]
    have e2 : w.meanR (Gᶜ.indicator fun _ => 2) = 2 * w.meanR (Gᶜ.indicator fun _ => 1) := by
      rw [← sm 2 (bad_rough hG zero_le_one)]
      congr 1; funext U
      by_cases hU : U ∈ Gᶜ <;> simp [hU]
    show w.meanR (fun U => 2 * M * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, bathR s i (loss s G M m) U) + Gᶜ.indicator (fun _ => 2) U) ≤ _
    rw [w.meanR_lin (avg_rough s R) (bad_rough hG zero_le_two), e1, e2]
    have h1 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 2 * M by linarith)
    have h2 : (1 : ℝ) ≤ (2 * M) ^ (m + 1) := one_le_pow₀ (by linarith)
    have h3 : 2 * q ≤ 2 * q * (2 * M) ^ (m + 1) := le_mul_of_one_le_right (by positivity) h2
    have e3 : 2 * M * (2 * q * m * (2 * M) ^ m) + 2 * q * (2 * M) ^ (m + 1) = 2 * q * ((m + 1 : ℕ) : ℝ) * (2 * M) ^ (m + 1) := by
      push_cast; ring
    linarith

/-- The oscillation per unit of charge after `m` updates. -/
def lip (n : ℕ) (δ τ : ℝ) : ℕ → ℝ
  | 0 => 2
  | m + 1 => Real.exp (-(δ / n)) * lip n δ τ m + 2 * τ

theorem lip_nonneg (n : ℕ) (hτ : 0 ≤ τ) (m : ℕ) : 0 ≤ lip n δ τ m := by
  induction m with
  | zero => exact zero_le_two
  | succ m ih => exact add_nonneg (mul_nonneg (Real.exp_pos _).le ih) (by linarith)

theorem lip_le (n : ℕ) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (m : ℕ) : lip n δ τ m ≤ 2 * Real.exp (-(δ / n)) ^ m + 2 * τ * m := by
  have e1 : Real.exp (-(δ / n)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  induction m with
  | zero => simp [lip]
  | succ m ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (Real.exp_pos (-(δ / n))).le
    have h2 : Real.exp (-(δ / n)) * (2 * τ * m) ≤ 2 * τ * m := mul_le_of_le_one_left (by positivity) e1
    show Real.exp (-(δ / n)) * lip n δ τ m + 2 * τ ≤ _
    rw [pow_succ']; push_cast
    linarith

/-- **The oscillation along one-cell pairs after `m` updates.** It holds for all allowed pairs. -/
theorem path_osc [Nonempty ι] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hG : MeasurableSet G) (hc : Charge c) (hM : 0 ≤ M) (hτ : 0 ≤ τ)
    (h : StepsDown μ cell w.toFun Λ G c δ M τ) (m : ℕ) : ∀ f : Obs w, (∀ U, ‖f U‖ ≤ 1) → ∀ U V, Near cell w.toFun U V →
      ‖((avg fun i => (s i).map w) ^ m) f U - ((avg fun i => (s i).map w) ^ m) f V‖ ≤
        lip (Fintype.card ι) δ τ m * c U V + (loss s G M m U + loss s G M m V) := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  induction m with
  | zero =>
    intro f hf U V _
    simp only [pow_zero, Module.End.one_apply, loss, lip, add_zero]
    by_cases hUV : U = V
    · rw [hUV, sub_self, norm_zero]; exact mul_nonneg zero_le_two (hc.nonneg _ _)
    · have := (norm_sub_le (f U) (f V)).trans (add_le_add (hf U) (hf V))
      linarith [hc.one_le U V hUV]
  | succ m ih =>
    intro f hf U V hUV
    set g : Obs w := ((avg fun i => (s i).map w) ^ m) f with hg
    have g1 : ∀ U, ‖g U‖ ≤ 1 := pow_avg_le s m f hf
    have R := loss_rough (M := M) s hG hM m
    have R' := loss_rough (M := M) s hG hM (m + 1)
    have L0 : 0 ≤ lip (Fintype.card ι) δ τ m := lip_nonneg _ hτ m
    have L1 : 0 ≤ lip (Fintype.card ι) δ τ (m + 1) := lip_nonneg _ hτ _
    by_cases eq : U = V
    · rw [eq, sub_self, norm_zero]
      exact add_nonneg (mul_nonneg L1 (hc.nonneg _ _)) (add_nonneg (R'.nonneg V) (R'.nonneg V))
    by_cases hb : U ∈ G ∧ V ∈ G
    · obtain ⟨a, ha, W⟩ := h U V hb.1 hb.2 eq hUV
      have one : ∀ i, ‖heat μ cell w.toFun (Λ i) g.1 U - heat μ cell w.toFun (Λ i) g.1 V‖ ≤
          lip (Fintype.card ι) δ τ m * a i + 2 * (M * (bathR s i (loss s G M m) U + bathR s i (loss s G M m) V)) + 2 * (τ * c U V) := fun i => by
        obtain ⟨γ, ℓ, bad, W, e0, e1⟩ := W i
        haveI := W.prob
        obtain ⟨I, hI⟩ := W.bound hc L0 R
        have eb : ∀ U, 0 < w.toFun U → heatR μ cell w.toFun (Λ i) (loss s G M m) U = bathR s i (loss s G M m) U := fun U hU => by
          unfold heatR bathR; rw [(s i).heat_eq _ hU]
        rw [eb U hUV.1, eb V hUV.2.1] at hI
        rw [← e0 g.1 g.2, ← e1 g.1 g.2]
        have m0 : ∀ j, Integrable (fun p : ℕ → T → X => g.1 (p j)) γ := fun j =>
          Integrable.of_bound (g.2.1.comp (measurable_pi_apply j)).aestronglyMeasurable 1 (Eventually.of_forall fun p => g1 _)
        rw [← integral_sub (m0 0) (m0 ℓ)]
        refine (norm_integral_le_of_norm_le I ?_).trans hI
        filter_upwards [W.ptw hc L0 R] with p hp
        exact hp g.1 g1 (ih f hf)
      rw [pow_succ', Module.End.mul_apply, avg_eq s g hUV.1, avg_eq s g hUV.2.1, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv,
        Complex.norm_natCast]
      have tot := (norm_sum_le univ fun i => heat μ cell w.toFun (Λ i) g.1 U - heat μ cell w.toFun (Λ i) g.1 V).trans (sum_le_sum fun i _ => one i)
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at tot
      refine (mul_le_mul_of_nonneg_left tot (inv_nonneg.2 hn.le)).trans ?_
      have a1 := mul_le_mul_of_nonneg_left ha L0
      have a2 : (1 - δ / Fintype.card ι) ≤ Real.exp (-(δ / Fintype.card ι)) := by linarith [Real.add_one_le_exp (-(δ / Fintype.card ι))]
      have c0 := hc.nonneg U V
      have c1 := hc.one_le U V eq
      have a3 : (Fintype.card ι : ℝ)⁻¹ * (lip (Fintype.card ι) δ τ m * ((Fintype.card ι - δ) * c U V)) ≤
          Real.exp (-(δ / Fintype.card ι)) * lip (Fintype.card ι) δ τ m * c U V := by
        have e : (Fintype.card ι : ℝ)⁻¹ * (lip (Fintype.card ι) δ τ m * ((Fintype.card ι - δ) * c U V)) =
            (1 - δ / Fintype.card ι) * (lip (Fintype.card ι) δ τ m * c U V) := by field_simp
        rw [e, mul_assoc]
        exact mul_le_mul_of_nonneg_right a2 (mul_nonneg L0 c0)
      have a5 := mul_le_mul_of_nonneg_left a1 (inv_nonneg.2 hn.le)
      have i0 : ∀ W, 0 ≤ Gᶜ.indicator (fun _ : T → X => (2 : ℝ)) W := (bad_rough hG zero_le_two).nonneg
      have e2 : (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι * (2 * (τ * c U V))) = 2 * (τ * c U V) := inv_mul_cancel_left₀ hn.ne' _
      have e3 : lip (Fintype.card ι) δ τ (m + 1) * c U V = Real.exp (-(δ / Fintype.card ι)) * lip (Fintype.card ι) δ τ m * c U V + 2 * (τ * c U V) := by
        show (Real.exp (-(δ / Fintype.card ι)) * lip (Fintype.card ι) δ τ m + 2 * τ) * c U V = _; ring
      have e4 : loss s G M (m + 1) U + loss s G M (m + 1) V =
          (Fintype.card ι : ℝ)⁻¹ * (2 * (M * (∑ i, bathR s i (loss s G M m) U + ∑ i, bathR s i (loss s G M m) V))) +
            (Gᶜ.indicator (fun _ => 2) U + Gᶜ.indicator (fun _ => 2) V) := by
        show (2 * M * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, bathR s i (loss s G M m) U) + Gᶜ.indicator (fun _ => 2) U) +
          (2 * M * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, bathR s i (loss s G M m) V) + Gᶜ.indicator (fun _ => 2) V) = _
        ring
      rw [e3, e4, mul_add, mul_add, e2]
      linarith [i0 U, i0 V]
    · have b1 := (norm_sub_le _ _).trans (add_le_add (pow_avg_le s (m + 1) f hf U) (pow_avg_le s (m + 1) f hf V))
      have key : ∀ W, W ∉ G → 2 ≤ loss s G M (m + 1) W := fun W hW => by
        show 2 ≤ 2 * M * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, bathR s i (loss s G M m) W) + Gᶜ.indicator (fun _ => 2) W
        rw [Set.indicator_of_mem (show W ∈ Gᶜ from hW)]
        exact le_add_of_nonneg_left (mul_nonneg (by positivity) ((avg_rough s R).nonneg W))
      have := mul_nonneg L1 (hc.nonneg U V)
      have n1 := R'.nonneg U
      have n2 := R'.nonneg V
      by_cases hU : U ∈ G
      · linarith [key V fun hV => hb ⟨hU, hV⟩]
      · linarith [key U hU]

/-- **A class is untouched.** An observable that no allowed one-cell change can alter has no oscillation along allowed pairs, so the clause says
nothing about it. Compare `fixed_const`, where arbitrary pairs are compared. -/
theorem label_step {f : (T → X) → ℂ} (one : ∀ y U V, 0 < w.toFun U → 0 < w.toFun V → (∀ e, cell e ≠ y → U e = V e) → f U = f V)
    {U V : T → X} (h : Near cell w.toFun U V) : ‖f U - f V‖ = 0 := by
  obtain ⟨hU, hV, y, hy⟩ := h
  rw [one y U V hU hV hy, sub_self, norm_zero]

/-- **Two independent configurations look alike to the updated observable.** `b` is the influence of the links outside `Z`. -/
theorem joint_of_paths [Nonempty ι] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hsub : ∀ i, Λ i ⊆ Λ' i) (hG : MeasurableSet G) (hc : Charge c)
    (hM : 1 ≤ M) (hτ : 0 ≤ τ) (h : StepsDown μ cell w.toFun Λ G c δ M τ) (hq : w.meanR (Gᶜ.indicator fun _ => 1) ≤ η) {Z : Set T} {K : ℝ}
    (J : Joins cell w Z c K M τ) {H : (T → X) → (T → X) → ℂ} (j : Joint H) (m : ℕ) {b : ℝ}
    (cone : ∀ W U V : T → X, (∀ e ∈ Z, U e = V e) →
      ‖((avg fun i => (s i).map w) ^ m) (j.obs w W) U - ((avg fun i => (s i).map w) ^ m) (j.obs w W) V‖ ≤ b) :
    ‖(w.mean fun U => ((avg fun i => (s i).map w) ^ m) (j.obs w U) U) - w.mean fun U => w.mean (H U)‖ ≤
      lip (Fintype.card ι) δ τ m * K + 2 * (M * (2 * η * m * (2 * M) ^ m)) + 4 * τ + b := by
  classical
  have jF := Joint.iter s m j
  set F : (T → X) → (T → X) → ℂ := fun U V => ((avg fun i => (s i).map w) ^ m) (j.obs w U) V with hF
  have R := loss_rough (M := M) s hG (by linarith) m
  have L0 : 0 ≤ lip (Fintype.card ι) δ τ m := lip_nonneg _ hτ m
  obtain ⟨γ, ℓ, bad, W, law, fin⟩ := J
  haveI := W.prob
  have j1 : Joint fun U V => F V U := ⟨jF.meas.comp measurable_swap, fun U V => jF.le V U⟩
  have j2 : Joint fun _ V : T → X => F V V := ⟨jF.meas.comp (measurable_snd.prodMk measurable_snd), fun _ V => jF.le V V⟩
  have e1 := law _ j1
  have e2 := law _ j2
  have e3 : (w.mean fun V => w.mean fun _ : T → X => F V V) = w.mean fun V => F V V := by
    congr 1; funext V; exact w.mean_const _
  have e4 : (w.mean fun V => w.mean fun U => F V U) = w.mean fun U => w.mean (H U) := by
    congr 1; funext V; exact (mean_pow_avg s hsub (j.obs w V) m).2
  rw [e3] at e2
  rw [e4] at e1
  show ‖(w.mean fun V => F V V) - _‖ ≤ _
  obtain ⟨I, hI⟩ := W.bound hc L0 R
  have m0 : Measurable fun p : (ℕ → T → X) × (T → X) => p.1 0 := W.meas 0
  have n1 : Integrable (fun p : (ℕ → T → X) × (T → X) => F p.2 (p.1 0)) γ :=
    Integrable.of_bound (j1.meas.comp (m0.prodMk measurable_snd)).aestronglyMeasurable 1 (Eventually.of_forall fun p => jF.le _ _)
  have n2 : Integrable (fun p : (ℕ → T → X) × (T → X) => F p.2 p.2) γ :=
    Integrable.of_bound (j2.meas.comp (m0.prodMk measurable_snd)).aestronglyMeasurable 1 (Eventually.of_forall fun p => jF.le _ _)
  have i3 : Integrable (bad.indicator fun _ => (2 : ℝ)) γ := (integrable_const _).indicator W.bad_meas
  have b3 : ∫ p, bad.indicator (fun _ => (2 : ℝ)) p ∂γ ≤ 2 * τ := by
    rw [integral_indicator W.bad_meas, setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left W.bad_le zero_le_two
  have ib : Integrable (fun p => bad.indicator (fun _ => (2 : ℝ)) p + b) γ := i3.add (integrable_const b)
  have b0 : 0 ≤ b := by
    haveI : Nonempty X := nonempty_of_isProbabilityMeasure μ
    have := cone (fun _ => Classical.arbitrary X) (fun _ => Classical.arbitrary X) _ fun _ _ => rfl
    exact (norm_nonneg _).trans this
  rw [← e1, ← e2, ← integral_sub n2 n1]
  refine (norm_integral_le_of_norm_le (I.add ib) ?_).trans ?_
  · filter_upwards [W.ptw hc L0 R, fin] with p hp hfin
    have h1 := hp (F p.2) (jF.le p.2) (path_osc s hG hc (by linarith) hτ h m (j.obs w p.2) (j.le p.2))
    have h2 : ‖F p.2 (p.1 ℓ) - F p.2 p.2‖ ≤ bad.indicator (fun _ => (2 : ℝ)) p + b := by
      by_cases hb : p ∈ bad
      · rw [Set.indicator_of_mem hb]
        have := (norm_sub_le (F p.2 (p.1 ℓ)) (F p.2 p.2)).trans (add_le_add (jF.le _ _) (jF.le _ _))
        linarith
      · rw [Set.indicator_of_notMem hb, zero_add]
        exact cone _ _ _ (hfin hb)
    rw [norm_sub_rev]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F p.2 (p.1 ℓ)) _).trans (add_le_add h1 h2)
  · have t1 := integral_add I ib
    have t2 : ∫ p, (bad.indicator (fun _ => (2 : ℝ)) p + b) ∂γ = ∫ p, bad.indicator (fun _ => (2 : ℝ)) p ∂γ + b := by
      rw [integral_add i3 (integrable_const b)]; simp
    have t3 := mul_le_mul_of_nonneg_left (mean_loss s hsub hG hM hq m) (show 0 ≤ M by linarith)
    refine t1.le.trans ?_
    rw [t2]
    linarith

end Iterate
/-! ## The clause does not merge classes -/

/-- The weight on two cells that forces them to be equal: two classes, `true` and `false`. -/
def tied (U : Bool → Bool) : ℝ := if U false = U true then 1 else 0

/-- **The clause holds in a model with two classes**, for all boundary conditions, with any rate and with no exceptional event. So it does not imply
that there is one class. -/
theorem steps_tied {ι : Type*} [Fintype ι] (μ : Measure Bool) (Λ : ι → Finset Bool) (c : (Bool → Bool) → (Bool → Bool) → ℝ) (δ M η : ℝ) :
    StepsDown μ (fun e => e) tied Λ Set.univ c δ M η := by
  rintro U V - - ne ⟨hU, hV, y, hy⟩
  have h1 : U false = U true := by by_contra h; simp [tied, h] at hU
  have h2 : V false = V true := by by_contra h; simp [tied, h] at hV
  refine absurd (funext fun e => ?_) ne
  cases y
  · have := hy true (by simp)
    cases e
    · rw [h1, h2, this]
    · exact this
  · have := hy false (by simp)
    cases e
    · exact this
    · rw [← h1, ← h2, this]

end YangMills.OneCell

#print axioms YangMills.OneCell.path_osc
#print axioms YangMills.OneCell.mean_loss
#print axioms YangMills.OneCell.joint_of_paths
#print axioms YangMills.OneCell.steps_tied
