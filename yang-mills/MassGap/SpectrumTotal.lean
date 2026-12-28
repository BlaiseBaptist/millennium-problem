import MassGap.SpectrumPoint

/-! # Point states at imaginary times are total

A vector orthogonal to all point states at purely imaginary times is orthogonal to those at all
complex times (`perp_upper`, by the identity theorem), hence to the continued words, hence by
letting the heights go to zero to all words of fields (`perp_word`). The vacuum is cyclic, so the
vector is zero (`eq_zero_of_perp`). -/

noncomputable section
namespace YangMills.Spectrum
open MeasureTheory Filter Set Complex
open Euclid Hierarchy WightmanTheory
open scoped Topology InnerProductSpace SchwartzMap ComplexConjugate

section Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {D : Set ℂ} {V : ℂ → E}

/-- Vectors whose matrix elements with `V` are holomorphic. -/
def holoSpace (V : ℂ → E) (D : Set ℂ) : Submodule ℂ E where
  carrier := {χ | DifferentiableOn ℂ (fun z => ⟪χ, V z⟫_ℂ) D}
  add_mem' h1 h2 := by
    simp only [mem_setOf_eq, inner_add_left] at *
    exact h1.add h2
  zero_mem' := by simp only [mem_setOf_eq, inner_zero_left]; exact differentiableOn_const 0
  smul_mem' c χ h := by
    simp only [mem_setOf_eq, inner_smul_left] at *
    exact h.const_mul _

theorem isClosed_holoSpace (hD : IsOpen D) (hV : ContinuousOn V D) :
    IsClosed (holoSpace V D : Set E) := by
  refine IsSeqClosed.isClosed fun u χ hu hlim => ?_
  have h : TendstoLocallyUniformlyOn (fun n z => ⟪u n, V z⟫_ℂ) (fun z => ⟪χ, V z⟫_ℂ) atTop D := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    have hM : (0 : ℝ) < ‖V x‖ + 1 := by positivity
    refine ⟨{y | ‖V y‖ < ‖V x‖ + 1}, (hV x hx).norm.eventually_lt_const (lt_add_one _), ?_⟩
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually_lt_const (div_pos hε hM)
    filter_upwards [h2] with n hn y hy
    rw [dist_comm, dist_eq_norm, ← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans_lt ?_
    calc ‖u n - χ‖ * ‖V y‖ ≤ ‖u n - χ‖ * (‖V x‖ + 1) := by gcongr
      _ < ε / (‖V x‖ + 1) * (‖V x‖ + 1) := by gcongr
      _ = ε := div_mul_cancel₀ _ hM.ne'
  exact h.differentiableOn (Eventually.of_forall hu) hD

/-- A continuous family with holomorphic Gram matrix is weakly holomorphic. -/
theorem weak_holomorphic [CompleteSpace E] (hD : IsOpen D) (hV : ContinuousOn V D)
    (h : ∀ z₀ ∈ D, DifferentiableOn ℂ (fun z => ⟪V z₀, V z⟫_ℂ) D) (χ : E) :
    DifferentiableOn ℂ (fun z => ⟪χ, V z⟫_ℂ) D := by
  have h1 : (holoSpace V D)ᗮ ≤ holoSpace V D := fun x hx => by
    change DifferentiableOn ℂ (fun z => ⟪x, V z⟫_ℂ) D
    refine (differentiableOn_const 0).congr fun z hz => ?_
    exact Submodule.inner_left_of_mem_orthogonal (K := holoSpace V D) (h z hz) hx
  have h2 : (holoSpace V D)ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal (h1 hx) hx)
  have h3 := (Submodule.topologicalClosure_eq_top_iff).mpr h2
  rw [(isClosed_holoSpace hD hV).submodule_topologicalClosure_eq] at h3
  have : χ ∈ holoSpace V D := h3 ▸ Submodule.mem_top
  exact this

end Weak

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-! ## The vacuum -/

theorem integral_poissonWeight (L : ℕ) : ∫ y : ℝ, poissonWeight L 1 y = 1 := by
  have := poisson_exp L (E := 0) one_pos le_rfl
  simpa using this

theorem pointVec_nil (a : Fin 0 → T.Tag) (w : Fin 0 → ℂ) (s : Fin 0 → Space) :
    T.pointVec a w s = T.theory.fields.vacuum.1 := by
  have h1 : ∀ L v f η, T.theory.euclidWordAt L (n := 0) v f η = T.theory.fields.vacuum.1 :=
    fun L v f η => by
      unfold WightmanTheory.euclidWordAt WightmanTheory.wordVec
      simp only [List.ofFn_zero]
      rw [integral_smul_const, integral_poissonWeight, one_smul]; rfl
  have h2 : ∀ v f η, T.theory.euclidWord (n := 0) v f η = T.theory.fields.vacuum.1 :=
    fun v f η => by
      unfold WightmanTheory.euclidWord
      simp only [h1]
      exact tendsto_const_nhds.limUnder_eq
  unfold Hierarchy.pointVec
  simp only [h2]
  exact tendsto_const_nhds.limUnder_eq

theorem continuation_cast {m n : ℕ} (h : m = n) (c : Fin n → T.Tag) (z : Fin n → ℂ)
    (s : Fin n → Space) : T.continuation (c ∘ Fin.cast h) (z ∘ Fin.cast h) (s ∘ Fin.cast h) =
      T.continuation c z s := by subst h; rfl

theorem append_nil_left {α : Type*} {n : ℕ} (u : Fin 0 → α) (v : Fin n → α) :
    Fin.append u v = v ∘ Fin.cast (Nat.zero_add n) := by
  ext1 j
  refine Fin.addCases (fun i => i.elim0) (fun i => ?_) j
  rw [Fin.append_right, Function.comp_apply]
  congr 1; ext; simp

/-- The vacuum overlap of a point state is the continuation itself. -/
theorem inner_vacuum_pointVec (R : T.Sel) {n : ℕ} (a : Fin n → T.Tag) {w : Fin n → ℂ}
    (hw : w ∈ upper n) (s : Fin n → Space) :
    ⟪T.theory.fields.vacuum.1, T.pointVec a w s⟫_ℂ = T.continuation a w s := by
  have h0 : (Fin.elim0 : Fin 0 → ℂ) ∈ upper 0 := ⟨fun i => i.elim0, fun i => i.elim0⟩
  have h := inner_pointVec_zero R (a := Fin.elim0) (a' := Fin.elim0) (fun i => i.elim0) h0
    Fin.elim0 a hw s
  rw [pointVec_nil] at h
  rw [h, ← continuation_cast (Nat.zero_add n) a w s]
  unfold joinTags joinC joinS
  rw [append_nil_left, append_nil_left, append_nil_left]
  simp

/-! ## From imaginary times to all times -/

theorem perp_upper (R : T.Sel) {n : ℕ} (a : Fin n → T.Tag) (s : Fin n → Space) {χ : T.H.carrier}
    (h : ∀ η : Fin n → ℝ, PosTimes η → ⟪χ, T.pointVec a (fun i => (η i : ℂ) * I) s⟫_ℂ = 0)
    {w : Fin n → ℂ} (hw : w ∈ upper n) : ⟪χ, T.pointVec a w s⟫_ℂ = 0 := by
  let l : ℂ → Fin n → ℂ := fun ζ i => ((w i).im : ℂ) * I + ζ * ((w i).re : ℂ)
  have hl : Continuous l := by unfold l; fun_prop
  have him : ∀ ζ i, (l ζ i).im = (w i).im + ζ.im * (w i).re := fun ζ i => by simp [l]
  let D : Set ℂ := l ⁻¹' upper n
  have hD : IsOpen D := (isOpen_upper n).preimage hl
  have h0 : (0 : ℂ) ∈ D := by
    change PosTimes fun i => (l 0 i).im
    simp only [him, zero_im, zero_mul, add_zero]; exact hw
  have h1 : (1 : ℂ) ∈ D := by
    change PosTimes fun i => (l 1 i).im
    simp only [him, one_im, zero_mul, add_zero]; exact hw
  have hconv : Convex ℝ D := by
    intro x hx y hy p q hp hq hpq
    have e : ∀ i, (l (p • x + q • y) i).im = p * (l x i).im + q * (l y i).im := fun i => by
      simp only [him, add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      linear_combination (-(w i).im) * hpq
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simp only [e]
      have h2 := (convex_Ioi (0:ℝ)) (sub_pos.mpr (hx.1 hij)) (sub_pos.mpr (hy.1 hij)) hp hq hpq
      simp only [smul_eq_mul, mem_Ioi] at h2
      linarith
    · simp only [e]
      exact (convex_Ioi (0:ℝ)) (hx.2 i) (hy.2 i) hp hq hpq
  obtain ⟨a', ha⟩ := exists_adjointTags R a
  have hV : ContinuousOn (fun ζ => T.pointVec a (l ζ) s) D :=
    (continuousOn_pointVec R a).comp (f := fun ζ => (l ζ, s))
      (hl.prodMk continuous_const).continuousOn fun ζ hζ => ⟨hζ, mem_univ _⟩
  have hG : ∀ z₀ ∈ D, DifferentiableOn ℂ
      (fun z => ⟪T.pointVec a (l z₀) s, T.pointVec a (l z) s⟫_ℂ) D := fun z₀ hz₀ => by
    have hj : Differentiable ℂ fun z => joinC (l z₀) 0 (l z) := by
      rw [differentiable_pi]
      intro j
      unfold joinC
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Fin.append_left]; exact differentiable_const _
      · simp only [Fin.append_right, l]; fun_prop
    refine ((R.analytic (joinTags a' a) (joinS s s)).comp hj.differentiableOn
      fun z hz => joinC_mem hz₀ le_rfl hz).congr fun z hz => ?_
    exact inner_pointVec_zero R ha hz₀ s a hz s
  have hf := weak_holomorphic hD hV hG χ
  have hz : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ⟪χ, T.pointVec a (l z) s⟫_ℂ = 0 := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => (t : ℂ) * I := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [ht.eventually (nhdsWithin_le_nhds (hD.mem_nhds h0))] with t ht
    have e : l ((t : ℂ) * I) = fun i => (((l ((t : ℂ) * I) i).im : ℝ) : ℂ) * I := by
      ext1 i
      apply Complex.ext <;> simp [l]
    rw [e]
    exact h _ ht
  have := (hf.analyticOnNhd hD).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hconv.isPreconnected h0 hz h1
  have e : l 1 = w := by ext1 i; apply Complex.ext <;> simp [l]
  rw [← e]
  exact this

/-! ## From continued words to words -/

theorem perp_euclidWord (R : T.Sel) {n : ℕ} (a : Fin n → T.Tag) {χ : T.H.carrier}
    (h : ∀ w ∈ upper n, ∀ s, ⟪χ, T.pointVec a w s⟫_ℂ = 0) (f : Fin n → TestFunction)
    {η : Fin n → ℝ} (hη : PosTimes η) : ⟪χ, T.theory.euclidWord (T.lab ∘ a) f η⟫_ℂ = 0 := by
  rw [euclidWord_eq_integral R hη, ← integral_inner (integrable_smear R a hη f)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  simp only [inner_smul_right]
  rw [h _ (height_upper hη _), mul_zero]; rfl

theorem perp_word (R : T.Sel) {n : ℕ} (a : Fin n → T.Tag) {χ : T.H.carrier}
    (h : ∀ w ∈ upper n, ∀ s, ⟪χ, T.pointVec a w s⟫_ℂ = 0) (f : Fin n → TestFunction) :
    ⟪χ, T.theory.wordVec (T.lab ∘ a) f 0⟫_ℂ = 0 := by
  obtain ⟨L₁, h1⟩ := euclidWord_eq R R.polynomialTube (wordShift R) a f
  obtain ⟨L₂, h2⟩ := wordVec_ray R.axioms (T.lab ∘ a) f
  obtain ⟨K, M, hK, h3⟩ := growth_wordVec R.axioms (T.lab ∘ a) f
  let L := max (max L₁ L₂) M
  let η : ℕ → Fin n → ℝ := fun k j => 1 / ((k : ℝ) + 1) * ((j : ℝ) + 1)
  have hη : ∀ k, PosTimes (η k) := fun k => by
    refine ⟨fun i j hij => ?_, fun i => by simp only [η]; positivity⟩
    simp only [η]
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    gcongr
  have hη1 : ∀ k j, |η k j| ≤ n := fun k j => by
    rw [abs_of_pos ((hη k).2 j)]
    simp only [η]
    have h4 : (1:ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have h5 : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    calc _ ≤ 1 * (((j : ℕ) : ℝ) + 1) := by gcongr
      _ ≤ n := by linarith
  let G : ℕ → ℝ → ℂ := fun k y => ⟪χ, T.theory.wordVec (T.lab ∘ a) f fun j => y * η k j⟫_ℂ
  have hw := continuous_wordVec R.axioms (T.lab ∘ a) f
  have hz : ∀ k, ∫ y, poissonWeight L 1 y * G k y = 0 := fun k => by
    have e := perp_euclidWord R a h f (hη k)
    rw [← h1 (hη k) L ((le_max_left _ _).trans (le_max_left _ _))] at e
    unfold WightmanTheory.euclidWordAt at e
    have hi := h2 (η k) L ((le_max_right _ _).trans (le_max_left _ _)) 0
    simp only [zero_add] at hi
    rw [← integral_inner hi] at e
    simpa only [inner_smul_right] using e
  have hlim : Tendsto (fun k => ∫ y, poissonWeight L 1 y * G k y) atTop
      (𝓝 (∫ y, poissonWeight L 1 y * ⟪χ, T.theory.wordVec (T.lab ∘ a) f 0⟫_ℂ)) := by
    refine tendsto_poissonWeight (C := ‖χ‖ * (K * (3 * ((n : ℝ) + 1)) ^ M)) one_pos
      (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k y => ?_) fun y => ?_
    · exact (continuous_const.inner (hw.comp (by fun_prop))).aestronglyMeasurable
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((h3 _).trans ?_) (norm_nonneg _)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK
      have h4 : ‖fun j => y * η k j‖ ≤ |y| * n :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hη1 k j) (abs_nonneg _)
      have h5 : 1 + |y| ≤ 3 * ‖(y : ℂ) + I‖ := by
        have := one_add_norm_le (w := (y : ℂ)) (by simp)
        rwa [norm_real, Real.norm_eq_abs] at this
      have h6 : 1 ≤ ‖(y : ℂ) + I‖ := one_le_norm_add_I (by simp)
      calc (1 + ‖fun j => y * η k j‖) ^ M ≤ (3 * ((n : ℝ) + 1) * ‖(y : ℂ) + I‖) ^ M := by
            gcongr
            nlinarith [abs_nonneg y, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
        _ = (3 * ((n : ℝ) + 1)) ^ M * ‖(y : ℂ) + I‖ ^ M := mul_pow _ _ _
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · refine tendsto_const_nhds.inner ((hw.tendsto 0).comp ?_)
      rw [tendsto_pi_nhds]
      intro j
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (((j : ℕ) : ℝ) + 1)).const_mul y
      simpa [η] using this
  simp only [hz] at hlim
  rw [integral_mul_const, integral_poissonWeight, one_mul] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Totality.** A vector orthogonal to all point states at imaginary times vanishes. -/
theorem eq_zero_of_perp (R : T.Sel) {χ : T.H.carrier}
    (h : ∀ (n : ℕ) (a : Fin n → T.Tag) (s : Fin n → Space) (η : Fin n → ℝ), PosTimes η →
      ⟪χ, T.pointVec a (fun i => (η i : ℂ) * I) s⟫_ℂ = 0) : χ = 0 := by
  have hdom := R.axioms.w1.domain
  have hword : ∀ word, ⟪χ, (T.theory.fields.vector word).1⟫_ℂ = 0 := fun word => by
    choose a ha using fun i : Fin word.length => R.covers (word.get i).1
    have := perp_word R a (fun w hw s => perp_upper R a s (h _ a s) hw) fun i => (word.get i).2
    unfold WightmanTheory.wordVec at this
    have e : (List.ofFn fun i => ((T.lab ∘ a) i, shift (timeVec ((0 : Fin word.length → ℝ) i))
        (word.get i).2)) = word := by
      refine Eq.trans (congrArg List.ofFn (funext fun i => ?_)) (List.ofFn_get word)
      refine Prod.ext (ha i) ?_
      simp only [Pi.zero_apply, timeVec_zero]
      exact shift_zero _
    rw [e] at this
    exact this
  refine Dense.eq_zero_of_inner_left (𝕜 := ℂ) hdom.denseDomain fun v hv => ?_
  rw [hdom.cyclicVacuum] at hv
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨word, rfl⟩ := hx; exact hword word
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

end YangMills.Spectrum

#print axioms YangMills.Spectrum.eq_zero_of_perp
