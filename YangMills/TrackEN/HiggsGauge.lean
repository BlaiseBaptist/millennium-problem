import YangMills.TrackEN.Concentrate
import YangMills.TrackG.Current

/-!
# Track EN, part 2: SU(2) with a unit adjoint Higgs field is a pure SU(2) gauge theory

A finite graph with vertices `V`, links `E`, ends `s, t : E → V`. Add one self-loop at each vertex, with
holonomy `h x` in the conjugacy class of `σ` (for SU(2): trace zero, so `h x = i φ(x)·σ` with `|φ| = 1`).
Give the plaquette `h x, U e, (h y)⁻¹, (U e)⁻¹` the ordinary Wilson weight with coupling `n`.

* `loop_eq`: integrating out the loops gives one weight per link.
* `partition_tendsto`: divided by one constant per link, the partition function tends, as `n → ∞`, to the
  one of the gauge theory of the centralizer of `σ`.
* `su2_defect_tendsto`: for SU(2) this is U(1), and the defect `2 log Z₁ - log Z₂` of any two graphs with
  `|E₂| = 2 |E₁|` tends to the U(1) defect.
* `cut_cancel`: sums over cut links drop out of a conditional mutual information across a collar.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
open YangMills.TrackG

noncomputable section

namespace YangMills.TrackEN

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V E : Type*} [Fintype V] [Fintype E]

/-- Gauge transformation of the links. -/
def gauge (s t : E → V) (g : V → G) (U : E → G) : E → G := fun e => g (s e) * U e * (g (t e))⁻¹

/-- The Wilson weight of the plaquette `a, u, b⁻¹, u⁻¹` for the class function `χ`. -/
def plaq (χ : G → ℝ) (a u b : G) : ℝ := Real.exp (χ (a * u * b⁻¹ * u⁻¹) - χ 1)

/-- The same weight with both loops equal to `σ`. -/
def link (χ : G → ℝ) (σ u : G) : ℝ := plaq χ σ u σ

/-- Partition function of the pure gauge theory on the graph with self-loops: links `U`, loops
`h x = g x σ (g x)⁻¹` with `g x` Haar distributed, plaquettes at coupling `n`, other weight `B`. -/
def Zloop (μ : Measure G) (s t : E → V) (χ : G → ℝ) (σ : G) (B : (E → G) → ℝ) (n : ℕ) : ℝ :=
  ∫ g : V → G, ∫ U : E → G, B U *
    ∏ e, plaq χ (g (s e) * σ * (g (s e))⁻¹) (U e) (g (t e) * σ * (g (t e))⁻¹) ^ n
    ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ)

omit [CompactSpace G] [Fintype V] in
theorem measurePreserving_gauge (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (s t : E → V) (g : V → G) :
    MeasurePreserving (gauge s t g) (Measure.pi fun _ : E => μ) (Measure.pi fun _ : E => μ) :=
  measurePreserving_pi _ _ fun e =>
    (measurePreserving_mul_right μ (g (t e))⁻¹).comp (measurePreserving_mul_left μ (g (s e)))

omit [CompactSpace G] in
/-- Integrating out the loops. -/
theorem loop_eq (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (s t : E → V) (χ : G → ℝ) (hχ : Continuous χ)
    (hcl : ∀ a b, χ (a * b * a⁻¹) = χ b) (σ : G) (B : (E → G) → ℝ) (hB : Continuous B)
    (hBg : ∀ g U, B (gauge s t g U) = B U) (n : ℕ) :
    Zloop μ s t χ σ B n = ∫ U : E → G, B U * ∏ e, link χ σ (U e) ^ n ∂(Measure.pi fun _ => μ) := by
  have key : ∀ g : V → G, ∫ U : E → G, B U *
      ∏ e, plaq χ (g (s e) * σ * (g (s e))⁻¹) (U e) (g (t e) * σ * (g (t e))⁻¹) ^ n
        ∂(Measure.pi fun _ => μ) =
      ∫ U : E → G, B U * ∏ e, link χ σ (U e) ^ n ∂(Measure.pi fun _ => μ) := fun g => by
    let f : (E → G) → ℝ := fun U => B U *
      ∏ e, plaq χ (g (s e) * σ * (g (s e))⁻¹) (U e) (g (t e) * σ * (g (t e))⁻¹) ^ n
    have hf : Continuous f := by
      refine hB.mul (continuous_finsetProd _ fun e _ => ?_)
      have := continuous_apply (A := fun _ : E => G) e
      unfold plaq
      fun_prop
    have mp := measurePreserving_gauge μ s t g
    have h1 : ∫ U, f U ∂(Measure.pi fun _ : E => μ) =
        ∫ U, f (gauge s t g U) ∂(Measure.pi fun _ : E => μ) := by
      conv_lhs => rw [← mp.map_eq]
      exact integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable
    refine h1.trans (integral_congr_ae (Eventually.of_forall fun U => ?_))
    simp only [f, hBg]
    congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    congr 1
    unfold link plaq gauge
    rw [← hcl (g (s e)) (σ * U e * σ⁻¹ * (U e)⁻¹)]
    congr 3
    group
  unfold Zloop
  simp only [key]
  simp

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]

/-- **Freezing the loops.** `T` is the centralizer of `σ`, `χ` a class function with its only maximum at 1. -/
theorem partition_tendsto (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure] (ν : Measure T) [IsProbabilityMeasure ν]
    [ν.IsMulRightInvariant] (s t : E → V) (χ : G → ℝ) (hχ : Continuous χ)
    (hcl : ∀ a b, χ (a * b * a⁻¹) = χ b) (hmax : ∀ a, χ a ≤ χ 1) (huniq : ∀ a, χ a = χ 1 → a = 1)
    (σ : G) (ι : T →* G) (hι : Continuous ι) (hT : ∀ u, u ∈ Set.range ι ↔ σ * u = u * σ)
    (B : (E → G) → ℝ) (hB : Continuous B) (hBg : ∀ g U, B (gauge s t g U) = B U) :
    Tendsto (fun n : ℕ => Zloop μ s t χ σ B n / (∫ u, link χ σ u ^ n ∂μ) ^ Fintype.card E) atTop
      (𝓝 (∫ θ : E → T, B (fun e => ι (θ e)) ∂(Measure.pi fun _ => ν))) := by
  classical
  have l1 : ∀ u, link χ σ u = 1 ↔ u ∈ Set.range ι := fun u => by
    rw [hT, link, plaq, Real.exp_eq_one_iff, sub_eq_zero]
    constructor
    · intro h
      have := huniq _ h
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
      exact this
    · intro h
      congr 1
      rw [h]; group
  have lle : ∀ u, link χ σ u ≤ 1 := fun u => by
    rw [link, plaq, Real.exp_le_one_iff]; linarith [hmax (σ * u * σ⁻¹ * u⁻¹)]
  have lpos : ∀ u, 0 ≤ link χ σ u := fun u => (Real.exp_pos _).le
  have linv : ∀ a u, link χ σ (ι a * u) = link χ σ u := fun a u => by
    have hc : σ * ι a = ι a * σ := (hT _).1 ⟨a, rfl⟩
    unfold link plaq
    rw [← hcl (ι a) (σ * u * σ⁻¹ * u⁻¹)]
    congr 3
    simp only [mul_inv_rev, ← mul_assoc, hc]
  have lcont : Continuous (link χ σ) := by unfold link plaq; fun_prop
  let I : (E → T) →* (E → G) :=
    { toFun := fun θ e => ι (θ e), map_one' := by ext; simp, map_mul' := fun a b => by ext; simp }
  have hI : Continuous I := continuous_pi fun e => hι.comp (continuous_apply e)
  let w : (E → G) → ℝ := fun U => ∏ e, link χ σ (U e)
  have hw : Continuous w :=
    continuous_finsetProd _ fun e _ => lcont.comp (continuous_apply e)
  have hw1 : ∀ U, w U = 1 ↔ U ∈ Set.range I := fun U => by
    constructor
    · intro h
      have hall : ∀ e, link χ σ (U e) = 1 := fun e => by
        refine le_antisymm (lle _) ?_
        have h2 : w U ≤ link χ σ (U e) := by
          show ∏ e, link χ σ (U e) ≤ _
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
          exact mul_le_of_le_one_right (lpos _)
            (Finset.prod_le_one (fun i _ => lpos _) fun i _ => lle _)
        rw [← h]; exact h2
      choose θ hθ using fun e => (l1 (U e)).1 (hall e)
      exact ⟨θ, funext hθ⟩
    · rintro ⟨θ, rfl⟩
      exact Finset.prod_eq_one fun e _ => (l1 _).2 ⟨θ e, rfl⟩
  have main := tendsto_ratio (Measure.pi fun _ : E => μ) (Measure.pi fun _ : E => ν) I hI w hw
    (fun U => Finset.prod_nonneg fun e _ => lpos _)
    (fun U => Finset.prod_le_one (fun e _ => lpos _) fun e _ => lle _)
    (fun θ U => Finset.prod_congr rfl fun e _ => linv (θ e) (U e)) hw1 B hB
  refine main.congr fun n => ?_
  rw [loop_eq μ s t χ hχ hcl σ B hB hBg n]
  have e1 : ∀ U : E → G, w U ^ n = ∏ e, link χ σ (U e) ^ n := fun U => (Finset.prod_pow _ _ _).symm
  simp only [e1]
  congr 1
  rw [integral_fintype_prod_eq_prod (fun (_ : E) u => link χ σ u ^ n)]
  simp

end General

/-! ## SU(2) -/

local notation "G2" => UGroup.su2.carrier

/-- Half the real part of the trace. -/
def ht (U : G2) : ℝ := (U : Matrix (Fin 2) (Fin 2) ℂ).trace.re / 2

theorem continuous_ht : Continuous ht := by
  unfold ht
  exact (Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)).div_const 2

theorem ht_conj (a b : G2) : ht (a * b * a⁻¹) = ht b := by
  unfold ht
  rw [Submonoid.coe_mul, Matrix.trace_mul_comm, ← Submonoid.coe_mul, ← mul_assoc, inv_mul_cancel,
    one_mul]

theorem ht_one : ht 1 = 1 := by simp [ht]

/-- The rows of a unitary matrix are unit vectors. -/
theorem row_norm (U : G2) (i : Fin 2) :
    Complex.normSq (U.1 i 0) + Complex.normSq (U.1 i 1) = 1 := by
  have h := congrFun (congrFun (UGroup.su2.mul_star_self U) i) i
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h2 := congrArg Complex.re h
  simp only [Complex.add_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at h2
  exact h2

theorem ht_le (U : G2) : ht U ≤ ht 1 := by
  have h0 := row_norm U 0
  have h1 := row_norm U 1
  simp only [Complex.normSq_apply] at h0 h1
  rw [ht_one, ht, Matrix.trace_fin_two, Complex.add_re]
  nlinarith [sq_nonneg ((U.1 0 0).re - 1), sq_nonneg ((U.1 1 1).re - 1), sq_nonneg (U.1 0 0).im,
    sq_nonneg (U.1 0 1).re, sq_nonneg (U.1 0 1).im, sq_nonneg (U.1 1 0).re, sq_nonneg (U.1 1 0).im,
    sq_nonneg (U.1 1 1).im]

theorem ht_eq (U : G2) (h : ht U = ht 1) : U = 1 := by
  have h0 := row_norm U 0
  have h1 := row_norm U 1
  simp only [Complex.normSq_apply] at h0 h1
  rw [ht_one, ht, Matrix.trace_fin_two, Complex.add_re] at h
  have s0 : ((U.1 0 0).re - 1) ^ 2 + ((U.1 1 1).re - 1) ^ 2 + (U.1 0 0).im ^ 2 + (U.1 0 1).re ^ 2 +
      (U.1 0 1).im ^ 2 + (U.1 1 0).re ^ 2 + (U.1 1 0).im ^ 2 + (U.1 1 1).im ^ 2 = 0 := by
    nlinarith
  have z : ∀ x : ℝ, x ^ 2 ≤ 0 → x = 0 := fun x hx => pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hx (sq_nonneg x))
  have a1 := z ((U.1 0 0).re - 1) (by nlinarith [sq_nonneg ((U.1 1 1).re - 1), sq_nonneg (U.1 0 0).im, sq_nonneg (U.1 0 1).re, sq_nonneg (U.1 0 1).im, sq_nonneg (U.1 1 0).re, sq_nonneg (U.1 1 0).im, sq_nonneg (U.1 1 1).im])
  have a2 := z ((U.1 1 1).re - 1) (by nlinarith [sq_nonneg ((U.1 0 0).re - 1), sq_nonneg (U.1 0 0).im, sq_nonneg (U.1 0 1).re, sq_nonneg (U.1 0 1).im, sq_nonneg (U.1 1 0).re, sq_nonneg (U.1 1 0).im, sq_nonneg (U.1 1 1).im])
  have a3 := z (U.1 0 0).im (by nlinarith [sq_nonneg ((U.1 0 0).re - 1), sq_nonneg ((U.1 1 1).re - 1), sq_nonneg (U.1 0 1).re, sq_nonneg (U.1 0 1).im, sq_nonneg (U.1 1 0).re, sq_nonneg (U.1 1 0).im, sq_nonneg (U.1 1 1).im])
  have a4 := z (U.1 0 1).re (by nlinarith [sq_nonneg ((U.1 0 0).re - 1), sq_nonneg ((U.1 1 1).re - 1), sq_nonneg (U.1 0 0).im, sq_nonneg (U.1 0 1).im, sq_nonneg (U.1 1 0).re, sq_nonneg (U.1 1 0).im, sq_nonneg (U.1 1 1).im])
  have a5 := z (U.1 0 1).im (by nlinarith [sq_nonneg ((U.1 0 0).re - 1), sq_nonneg ((U.1 1 1).re - 1), sq_nonneg (U.1 0 0).im, sq_nonneg (U.1 0 1).re, sq_nonneg (U.1 1 0).re, sq_nonneg (U.1 1 0).im, sq_nonneg (U.1 1 1).im])
  have a6 := z (U.1 1 0).re (by nlinarith [sq_nonneg ((U.1 0 0).re - 1), sq_nonneg ((U.1 1 1).re - 1), sq_nonneg (U.1 0 0).im, sq_nonneg (U.1 0 1).re, sq_nonneg (U.1 0 1).im, sq_nonneg (U.1 1 0).im, sq_nonneg (U.1 1 1).im])
  have a7 := z (U.1 1 0).im (by nlinarith [sq_nonneg ((U.1 0 0).re - 1), sq_nonneg ((U.1 1 1).re - 1), sq_nonneg (U.1 0 0).im, sq_nonneg (U.1 0 1).re, sq_nonneg (U.1 0 1).im, sq_nonneg (U.1 1 0).re, sq_nonneg (U.1 1 1).im])
  have a8 := z (U.1 1 1).im (by nlinarith [sq_nonneg ((U.1 0 0).re - 1), sq_nonneg ((U.1 1 1).re - 1), sq_nonneg (U.1 0 0).im, sq_nonneg (U.1 0 1).re, sq_nonneg (U.1 0 1).im, sq_nonneg (U.1 1 0).re, sq_nonneg (U.1 1 0).im])
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> linarith

/-- `diag(z, z⁻¹)`. -/
def diagU (z : Circle) : G2 := ⟨!![(z : ℂ), 0; 0, star (z : ℂ)], by
  show _ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
  have hz : (z : ℂ) * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hz, mul_comm _ (z : ℂ)]
  · simp [Matrix.det_fin_two, hz]⟩

def ι₁ : Circle →* G2 where
  toFun := diagU
  map_one' := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [diagU])
  map_mul' a b := Subtype.ext (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagU, mul_comm])

theorem continuous_ι₁ : Continuous ι₁ := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem ht_ι₁ (z : Circle) : ht (ι₁ z) = (z : ℂ).re := by
  show (Matrix.trace !![(z : ℂ), 0; 0, star (z : ℂ)]).re / 2 = _
  simp [Matrix.trace_fin_two]

/-- The links that leave `diag(i, -i)` fixed are exactly U(1). -/
theorem range_ι₁ (u : G2) : u ∈ Set.range ι₁ ↔ qi * u = u * qi := by
  constructor
  · rintro ⟨z, rfl⟩
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ι₁, diagU, qi, mul_comm]
  · intro h
    have h' := congrArg Subtype.val h
    simp only [Submonoid.coe_mul] at h'
    have h01 := congrFun (congrFun h' 0) 1
    have h10 := congrFun (congrFun h' 1) 0
    simp [qi, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
    have z1 : u.1 0 1 = 0 := by
      have : (2 * Complex.I) * u.1 0 1 = 0 := by linear_combination h01
      simpa using this
    have z2 : u.1 1 0 = 0 := by
      have : (2 * Complex.I) * u.1 1 0 = 0 := by linear_combination -h10
      simpa using this
    have r := row_norm u 0
    rw [z1, map_zero, add_zero] at r
    have hdet : u.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 u.2).2
    rw [Matrix.det_fin_two, z1, zero_mul, sub_zero] at hdet
    have nz : ‖u.1 0 0‖ = 1 := by
      rw [Complex.normSq_eq_norm_sq] at r
      nlinarith [norm_nonneg (u.1 0 0)]
    have hc : u.1 0 0 * (starRingEnd ℂ) (u.1 0 0) = 1 := by
      rw [Complex.mul_conj, r]; simp
    have n0 : u.1 0 0 ≠ 0 := fun h0 => by simp [h0] at nz
    have d : u.1 1 1 = (starRingEnd ℂ) (u.1 0 0) := mul_left_cancel₀ n0 (hdet.trans hc.symm)
    refine ⟨⟨u.1 0 0, by simp [Submonoid.unitSphere, nz]⟩, Subtype.ext ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [ι₁, diagU, z1, z2, d]

/-- Unit vector `v` as the holonomy `i v·σ`. -/
def hol (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * v 2, Complex.I * v 0 + v 1; Complex.I * v 0 - v 1, -(Complex.I * v 2)]

/-- The plaquette weight of two loops is the scalar product: the hopping term of the Higgs field. -/
theorem trace_hol (v w : Fin 3 → ℝ) : (hol v * star (hol w)).trace.re / 2 = ∑ i, v i * w i := by
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    Matrix.star_apply, Matrix.star_apply, Matrix.star_apply, Matrix.star_apply, Fin.sum_univ_three]
  simp [hol]
  ring

instance : MeasurableSpace Circle := borel Circle
instance : BorelSpace Circle := ⟨rfl⟩

/-- Haar probability on U(1). -/
def haarC : Measure Circle := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)

instance : haarC.IsHaarMeasure := by unfold haarC; infer_instance
instance : IsProbabilityMeasure haarC := ⟨by
  have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle))
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩

/-- A finite graph with plaquettes `a b c⁻¹ d⁻¹`. -/
structure Graph where
  (V E P : Type)
  [fV : Fintype V] [fE : Fintype E] [fP : Fintype P]
  (s t : E → V)
  (a b c d : P → E)
  ab : ∀ p, t (a p) = s (b p)
  bc : ∀ p, t (b p) = t (c p)
  cd : ∀ p, s (c p) = t (d p)
  da : ∀ p, s (d p) = s (a p)

attribute [instance] Graph.fV Graph.fE Graph.fP

theorem gauge_plaq {H : Type*} [Group H] (Γ : Graph) (g : Γ.V → H) (U : Γ.E → H) (p : Γ.P) :
    gauge Γ.s Γ.t g U (Γ.a p) * gauge Γ.s Γ.t g U (Γ.b p) * (gauge Γ.s Γ.t g U (Γ.c p))⁻¹ *
      (gauge Γ.s Γ.t g U (Γ.d p))⁻¹ =
    g (Γ.s (Γ.a p)) * (U (Γ.a p) * U (Γ.b p) * (U (Γ.c p))⁻¹ * (U (Γ.d p))⁻¹) *
      (g (Γ.s (Γ.a p)))⁻¹ := by
  simp only [gauge, Γ.ab, Γ.bc, Γ.cd, Γ.da]
  group

/-- Wilson weight of SU(2). -/
def wil (Γ : Graph) (β : ℝ) (U : Γ.E → G2) : ℝ :=
  Real.exp (β * ∑ p, ht (U (Γ.a p) * U (Γ.b p) * (U (Γ.c p))⁻¹ * (U (Γ.d p))⁻¹))

/-- SU(2) with a unit adjoint Higgs field at hopping `n`, as a pure gauge theory with self-loops. -/
def ZHiggs (Γ : Graph) (β : ℝ) (n : ℕ) : ℝ := Zloop (haarG UGroup.su2) Γ.s Γ.t ht qi (wil Γ β) n

/-- U(1) Wilson theory. -/
def ZU1 (Γ : Graph) (β : ℝ) : ℝ := ∫ θ : Γ.E → Circle, Real.exp (β * ∑ p,
  ((θ (Γ.a p) * θ (Γ.b p) * (θ (Γ.c p))⁻¹ * (θ (Γ.d p))⁻¹ : Circle) : ℂ).re) ∂(Measure.pi fun _ => haarC)

/-- The constant of one link. -/
def cn (n : ℕ) : ℝ := ∫ u, link ht qi u ^ n ∂(haarG UGroup.su2)

theorem su2_partition_tendsto (Γ : Graph) (β : ℝ) :
    Tendsto (fun n : ℕ => ZHiggs Γ β n / cn n ^ Fintype.card Γ.E) atTop (𝓝 (ZU1 Γ β)) := by
  have hB : Continuous (wil Γ β) := by
    unfold wil
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_))
    have ca := continuous_apply (A := fun _ : Γ.E => G2) (Γ.a p)
    have cb := continuous_apply (A := fun _ : Γ.E => G2) (Γ.b p)
    have cc := continuous_apply (A := fun _ : Γ.E => G2) (Γ.c p)
    have cd := continuous_apply (A := fun _ : Γ.E => G2) (Γ.d p)
    exact continuous_ht.comp (((ca.mul cb).mul cc.inv).mul cd.inv)
  have hBg : ∀ g U, wil Γ β (gauge Γ.s Γ.t g U) = wil Γ β U := fun g U => by
    unfold wil
    have hp : ∀ p, ht (gauge Γ.s Γ.t g U (Γ.a p) * gauge Γ.s Γ.t g U (Γ.b p) *
        (gauge Γ.s Γ.t g U (Γ.c p))⁻¹ * (gauge Γ.s Γ.t g U (Γ.d p))⁻¹) =
        ht (U (Γ.a p) * U (Γ.b p) * (U (Γ.c p))⁻¹ * (U (Γ.d p))⁻¹) := fun p => by
      rw [gauge_plaq Γ g U p, ht_conj]
    simp only [hp]
  have := partition_tendsto (haarG UGroup.su2) haarC Γ.s Γ.t ht continuous_ht ht_conj ht_le ht_eq qi
    ι₁ continuous_ι₁ range_ι₁ (wil Γ β) hB hBg
  refine this.trans_eq ?_
  congr 1
  unfold ZU1 wil
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [← map_mul, ← map_inv, ht_ι₁]

theorem cn_pos (n : ℕ) : 0 < cn n := by
  refine integral_pow_pos (x₀ := 1) ?_ (fun u => (Real.exp_pos _).le) ?_ n
  · have := continuous_ht
    show Continuous fun u : G2 => Real.exp (ht (qi * u * qi⁻¹ * u⁻¹) - ht 1)
    fun_prop
  · simp

theorem ZU1_pos (Γ : Graph) (β : ℝ) : 0 < ZU1 Γ β := by
  unfold ZU1
  exact integral_exp_pos (integrable_cont (by fun_prop))

/-- **The defect of SU(2) with a frozen Higgs field is the U(1) defect.** `Γ₁` is the torus `2L × (4L)³`,
`Γ₂` the torus `(4L)⁴`. -/
theorem su2_defect_tendsto (Γ₁ Γ₂ : Graph) (h : Fintype.card Γ₂.E = 2 * Fintype.card Γ₁.E) (β : ℝ) :
    Tendsto (fun n : ℕ => 2 * Real.log (ZHiggs Γ₁ β n) - Real.log (ZHiggs Γ₂ β n)) atTop
      (𝓝 (2 * Real.log (ZU1 Γ₁ β) - Real.log (ZU1 Γ₂ β))) := by
  have t1 := su2_partition_tendsto Γ₁ β
  have t2 := su2_partition_tendsto Γ₂ β
  have l1 := (t1.log (ZU1_pos Γ₁ β).ne').const_mul 2
  have l2 := t2.log (ZU1_pos Γ₂ β).ne'
  refine (l1.sub l2).congr' ?_
  filter_upwards [t1.eventually (lt_mem_nhds (ZU1_pos Γ₁ β)), t2.eventually (lt_mem_nhds (ZU1_pos Γ₂ β))]
    with n h1 h2
  have hc := cn_pos n
  have z1 : ZHiggs Γ₁ β n ≠ 0 := fun h0 => by simp [h0] at h1
  have z2 : ZHiggs Γ₂ β n ≠ 0 := fun h0 => by simp [h0] at h2
  rw [Real.log_div z1 (pow_pos hc _).ne', Real.log_div z2 (pow_pos hc _).ne', Real.log_pow,
    Real.log_pow, h]
  push_cast
  ring

/-- A box where U(1) fails the test `defect ≤ θ` is one where SU(2) with a Higgs field fails it. -/
theorem higgs_fails (Γ₁ Γ₂ : Graph) (h : Fintype.card Γ₂.E = 2 * Fintype.card Γ₁.E) (β θ : ℝ)
    (hU : θ < 2 * Real.log (ZU1 Γ₁ β) - Real.log (ZU1 Γ₂ β)) :
    ∀ᶠ n : ℕ in atTop, θ < 2 * Real.log (ZHiggs Γ₁ β n) - Real.log (ZHiggs Γ₂ β n) :=
  (su2_defect_tendsto Γ₁ Γ₂ h β).eventually (lt_mem_nhds hU)

/-! ## Edge terms cancel -/

/-- A sum over the links cut by the boundary of a region, such as the mean of `log dim R`. -/
def cut {V E : Type*} [Fintype E] [DecidableEq V] (s t : E → V) (f : E → ℝ) (X : Finset V) : ℝ :=
  ∑ e, if (s e ∈ X) ↔ (t e ∈ X) then 0 else f e

/-- If no link joins `A` to `C`, boundary terms drop out of `S(AB) + S(BC) - S(B) - S(ABC)`. -/
theorem cut_cancel {V E : Type*} [Fintype E] [DecidableEq V] (s t : E → V) (f : E → ℝ)
    (A B C : Finset V) (hAB : Disjoint A B) (hBC : Disjoint B C) (hAC : Disjoint A C)
    (h1 : ∀ e, s e ∈ A → t e ∉ C) (h2 : ∀ e, s e ∈ C → t e ∉ A) :
    cut s t f (A ∪ B) + cut s t f (B ∪ C) - cut s t f B - cut s t f (A ∪ B ∪ C) = 0 := by
  unfold cut
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun e _ => ?_
  have loc : ∀ x, (x ∈ A ∧ x ∉ B ∧ x ∉ C) ∨ (x ∉ A ∧ x ∈ B ∧ x ∉ C) ∨ (x ∉ A ∧ x ∉ B ∧ x ∈ C) ∨
      (x ∉ A ∧ x ∉ B ∧ x ∉ C) := fun x => by
    have b1 := fun h : x ∈ A => Finset.disjoint_left.1 hAB h
    have b2 := fun h : x ∈ B => Finset.disjoint_left.1 hBC h
    have b3 := fun h : x ∈ A => Finset.disjoint_left.1 hAC h
    tauto
  have a1 := h1 e
  have a2 := h2 e
  simp only [Finset.mem_union]
  rcases loc (s e) with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ <;>
    rcases loc (t e) with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ <;>
    first
      | exact absurd q3 (a1 p1)
      | exact absurd q1 (a2 p3)
      | simp [p1, p2, p3, q1, q2, q3]

end YangMills.TrackEN

#print axioms YangMills.TrackEN.cut_cancel
#print axioms YangMills.TrackEN.su2_defect_tendsto
#print axioms YangMills.TrackEN.higgs_fails
#print axioms YangMills.TrackEN.range_ι₁
#print axioms YangMills.TrackEN.trace_hol
