import YangMills.TrackF.MK
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Track IP, part 1: gluing plaquettes by integrating out links

General facts on a compact group with bi-invariant probability measure.
* `integral_reindex`: a function of the variables at distinct positions `ι a` integrates as if they were alone.
* `glue_pi`: one family of links between two families of plaquettes integrates to convolutions.
* `glue_four`: the four interior links of a `2 × 2` block of plaquettes, for all blocks at once: class weights `g`
  glue to `convPow g 3 = g * g * g * g` of the outer loop.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory YangMills.TrackF

noncomputable section

namespace YangMills.TrackIP

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

/-- Class function. -/
def Cls (g : G → ℝ) : Prop := ∀ k u, g (k * u * k⁻¹) = g u

theorem Cls.comm {g : G → ℝ} (h : Cls g) (a b : G) : g (a * b) = g (b * a) := by
  rw [← h b (a * b)]; congr 1; group

section reindex

variable {A B : Type*} [Fintype A] [Fintype B]

theorem map_reindex {ι : A → B} (hι : Function.Injective ι) :
    (Measure.pi fun _ : B => μ).map (fun U a => U (ι a)) = Measure.pi fun _ : A => μ := by
  have h := (iIndepFun_pi (μ := fun _ : B => μ) (X := fun _ => (id : G → G))
    fun _ => aemeasurable_id).precomp hι
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (fun a =>
    (measurable_pi_apply (ι a)).aemeasurable)).1 h
  refine h2.trans ?_
  congr 1
  funext a
  exact (measurePreserving_eval (fun _ : B => μ) (ι a)).map_eq

theorem integral_reindex {ι : A → B} (hι : Function.Injective ι) {F : (A → G) → ℝ}
    (hF : Continuous F) :
    ∫ U, F (fun a => U (ι a)) ∂(Measure.pi fun _ : B => μ) = ∫ V, F V ∂(Measure.pi fun _ : A => μ) := by
  rw [← map_reindex μ hι, integral_map]
  · exact (measurable_pi_lambda _ fun a => measurable_pi_apply (ι a)).aemeasurable
  · exact hF.aestronglyMeasurable

theorem integral_sum_pi {F : (A ⊕ B → G) → ℝ} (hF : Continuous F) :
    ∫ U, F U ∂(Measure.pi fun _ : A ⊕ B => μ) =
      ∫ a, ∫ b, F (Sum.elim a b) ∂(Measure.pi fun _ : B => μ) ∂(Measure.pi fun _ : A => μ) := by
  have h := (measurePreserving_sumPiEquivProdPi_symm (fun _ : A ⊕ B => μ)).integral_comp' (g := F)
  rw [← h]
  have he : ∀ p : (A → G) × (B → G),
      (MeasurableEquiv.sumPiEquivProdPi fun _ : A ⊕ B => G).symm p = Sum.elim p.1 p.2 := by
    rintro ⟨a, b⟩; funext x; cases x <;> rfl
  simp only [he]
  have hc : Continuous fun p : (A → G) × (B → G) => F (Sum.elim p.1 p.2) := by
    refine hF.comp (continuous_pi fun x => ?_)
    cases x with
    | inl a => exact (continuous_apply a).comp continuous_fst
    | inr b => exact (continuous_apply b).comp continuous_snd
  exact integral_prod _ (integrable_of_cont' hc)
where
  integrable_of_cont' {F : (A → G) × (B → G) → ℝ} (h : Continuous F) :
      Integrable F ((Measure.pi fun _ : A => μ).prod (Measure.pi fun _ : B => μ)) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
    exact Integrable.of_bound h.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => hC x trivial)

end reindex

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant]

theorem glue (φ ψ : G → ℝ) (a b : G) : ∫ v, φ (a * v⁻¹) * ψ (v * b) ∂μ = conv μ φ ψ (a * b) := by
  unfold conv
  rw [← integral_inv_eq_self (μ := μ) fun v => φ (a * v⁻¹) * ψ (v * b)]
  rw [← integral_mul_left_eq_self (μ := μ) (fun x => φ x * ψ (x⁻¹ * (a * b))) a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [inv_inv]
  congr 2
  group

theorem glue' (φ ψ : G → ℝ) (a b : G) : ∫ v, φ (a * v) * ψ (v⁻¹ * b) ∂μ = conv μ φ ψ (a * b) := by
  rw [← glue μ φ ψ a b, ← integral_inv_eq_self (μ := μ) fun v => φ (a * v⁻¹) * ψ (v * b)]
  simp only [inv_inv]

/-- Class functions commute with everything under convolution. -/
theorem conv_comm {g : G → ℝ} (hg : Cls g) (φ : G → ℝ) (z : G) : conv μ g φ z = conv μ φ g z := by
  have h := glue' μ g φ z 1
  rw [mul_one] at h
  rw [← h]
  unfold conv
  rw [← integral_inv_eq_self (μ := μ) fun v => φ v * g (v⁻¹ * z)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [inv_inv, mul_one]
  rw [mul_comm, hg.comm]

theorem Cls.conv {g h : G → ℝ} (hg : Cls g) (hh : Cls h) : Cls (conv μ g h) := fun k z => by
  unfold TrackF.conv
  rw [← integral_conj_eq_self' k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show g (k * x * k⁻¹) * h ((k * x * k⁻¹)⁻¹ * (k * z * k⁻¹)) = g x * h (x⁻¹ * z)
  rw [hg, show (k * x * k⁻¹)⁻¹ * (k * z * k⁻¹) = k * (x⁻¹ * z) * k⁻¹ by group, hh]
where
  integral_conj_eq_self' (k : G) {F : G → ℝ} : ∫ x, F (k * x * k⁻¹) ∂μ = ∫ x, F x ∂μ := by
    rw [integral_mul_left_eq_self (μ := μ) (fun x => F (x * k⁻¹)) k,
      integral_mul_right_eq_self (μ := μ) F k⁻¹]

theorem Cls.convPow {g : G → ℝ} (hg : Cls g) (j : ℕ) : Cls (convPow μ g j) := by
  induction j with
  | zero => exact hg
  | succ j ih => exact Cls.conv μ ih hg

theorem conv_four {g : G → ℝ} (hg : Cls g) :
    TrackF.conv μ g (TrackF.conv μ g (TrackF.conv μ g g)) = TrackF.convPow μ g 3 := by
  have h2 : TrackF.conv μ g (TrackF.conv μ g g) = TrackF.conv μ (TrackF.conv μ g g) g :=
    funext fun z => conv_comm μ hg _ z
  rw [h2]
  exact funext fun z => conv_comm μ hg _ z

section four

variable {P : Type*} [Fintype P]

/-- Four plaquettes around four interior links: `h, h'` along the first direction, `v, v'` along the second. The outer
links are `a a'` (bottom), `b b'` (right), `c c'` (top), `e e'` (left). -/
def cell (g : G → ℝ) (a a' b b' c c' e e' h v h' v' : G) : ℝ :=
  g (a * v * h⁻¹ * e⁻¹) * g (a' * b * h'⁻¹ * v⁻¹) * (g (h * v' * c⁻¹ * e'⁻¹) * g (h' * b' * c'⁻¹ * v'⁻¹))

/-- **The four interior links of every block integrate out exactly.** -/
theorem glue_four {g : G → ℝ} (hg : Cls g) (a a' b b' c c' e e' h : P → G) :
    ∫ v, ∫ h', ∫ v', ∏ p, cell g (a p) (a' p) (b p) (b' p) (c p) (c' p) (e p) (e' p) (h p) (v p) (h' p) (v' p)
      ∂(Measure.pi fun _ : P => μ) ∂(Measure.pi fun _ : P => μ) ∂(Measure.pi fun _ : P => μ) =
    ∏ p, TrackF.convPow μ g 3 (a p * a' p * (b p * b' p) * (c p * c' p)⁻¹ * (e p * e' p)⁻¹) := by
  have s1 : ∀ v h' : P → G, ∫ v', ∏ p, cell g (a p) (a' p) (b p) (b' p) (c p) (c' p) (e p) (e' p) (h p)
      (v p) (h' p) (v' p) ∂(Measure.pi fun _ : P => μ) =
      ∏ p, (g (a p * v p * (h p)⁻¹ * (e p)⁻¹) * (g (a' p * b p * (h' p)⁻¹ * (v p)⁻¹) *
        TrackF.conv μ g g (h' p * (b' p * (c' p)⁻¹ * (c p)⁻¹ * (e' p)⁻¹ * h p)))) := fun v h' => by
    rw [integral_fintype_prod_eq_prod (fun p x => cell g (a p) (a' p) (b p) (b' p) (c p) (c' p) (e p) (e' p)
      (h p) (v p) (h' p) x)]
    refine Finset.prod_congr rfl fun p _ => ?_
    unfold cell
    rw [integral_const_mul, mul_assoc]
    congr 2
    rw [show h' p * (b' p * (c' p)⁻¹ * (c p)⁻¹ * (e' p)⁻¹ * h p) =
      h' p * b' p * (c' p)⁻¹ * ((c p)⁻¹ * (e' p)⁻¹ * h p) by group, ← glue μ g g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [mul_comm, show h p * x * (c p)⁻¹ * (e' p)⁻¹ = h p * (x * (c p)⁻¹ * (e' p)⁻¹) by group,
      hg.comm (h p)]
    congr 2; group
  have s2 : ∀ v : P → G, ∫ h' : P → G, ∏ p, (g (a p * v p * (h p)⁻¹ * (e p)⁻¹) *
      (g (a' p * b p * (h' p)⁻¹ * (v p)⁻¹) *
        TrackF.conv μ g g (h' p * (b' p * (c' p)⁻¹ * (c p)⁻¹ * (e' p)⁻¹ * h p))))
          ∂(Measure.pi fun _ : P => μ) =
      ∏ p, (g (a p * v p * (h p)⁻¹ * (e p)⁻¹) * TrackF.conv μ g (TrackF.conv μ g g)
        ((v p)⁻¹ * (a' p * b p * (b' p * (c' p)⁻¹ * (c p)⁻¹ * (e' p)⁻¹ * h p)))) := fun v => by
    rw [integral_fintype_prod_eq_prod (fun p x => g (a p * v p * (h p)⁻¹ * (e p)⁻¹) *
      (g (a' p * b p * x⁻¹ * (v p)⁻¹) *
        TrackF.conv μ g g (x * (b' p * (c' p)⁻¹ * (c p)⁻¹ * (e' p)⁻¹ * h p))))]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [integral_const_mul]
    congr 1
    rw [show (v p)⁻¹ * (a' p * b p * (b' p * (c' p)⁻¹ * (c p)⁻¹ * (e' p)⁻¹ * h p)) =
      (v p)⁻¹ * (a' p * b p) * (b' p * (c' p)⁻¹ * (c p)⁻¹ * (e' p)⁻¹ * h p) by group, ← glue μ g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    congr 1
    rw [hg.comm]; congr 1; group
  simp only [s1, s2]
  rw [integral_fintype_prod_eq_prod (fun p x => g (a p * x * (h p)⁻¹ * (e p)⁻¹) *
    TrackF.conv μ g (TrackF.conv μ g g) (x⁻¹ * (a' p * b p * (b' p * (c' p)⁻¹ * (c p)⁻¹ * (e' p)⁻¹ * h p))))]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Cls.convPow μ hg 3 ((e p * h p)⁻¹), ← conv_four μ hg,
    show (e p * h p)⁻¹ * (a p * a' p * (b p * b' p) * (c p * c' p)⁻¹ * (e p * e' p)⁻¹) * ((e p * h p)⁻¹)⁻¹ =
      (h p)⁻¹ * (e p)⁻¹ * a p * (a' p * b p * (b' p * (c' p)⁻¹ * (c p)⁻¹ * (e' p)⁻¹ * h p)) by group,
    ← glue' μ g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  congr 1
  rw [mul_assoc (a p * x), hg.comm]; congr 1; group

end four

end YangMills.TrackIP
