import MassGap.FluxRareDivide
import MassGap.CoverSeedTwist

/-! # From trace formulas with an absolute error to `CoverSeed.Twisted`

**The mass gap is not proved.** This is `twisted_of_abs` of `FluxRareDivide.lean` for fluxes in any finite abelian group `A`, with characters in place of signs. The constant `128` becomes `2 |A|⁶`, and the
condition on `δ` is `(6 |A|⁶ + 1) δ ≤ 1/2`. For `|A| = 2` the constant is again `128`, and the condition is `δ ≤ 1/770`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxRare
open Finset Function
open YangMills.FluxSeed (Through exists_top)
open YangMills.CoverSeed (Twisted wgt wgt_pos)

variable {A : Type} [AddCommGroup A] [Fintype A]

/-- **`CoverSeed.Twisted` from trace formulas with an absolute error.** `W` is the weight of the configurations with long lines, `T` the full partition function. `e` pays for one more state. -/
theorem twisted_of_abs_char {Z : (Directions → A) → (Axis → ℕ) → ℝ} {W T : (Axis → ℕ) → ℝ} {lo hi : ℕ} {δ : ℝ} (hlo : 2 ≤ lo)
    (nonneg : ∀ φ s, 0 ≤ Z φ s) (T0 : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → 0 < T s)
    (cover : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → T s ≤ ∑ φ, Z φ s + W s) (rare : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → W s ≤ δ * T s) (δ0 : 0 ≤ δ)
    (hδ : (6 * (Fintype.card A : ℝ) ^ 6 + 1) * δ ≤ 1 / 2) (symm : ∀ (τ : Equiv.Perm Axis) s, Z 0 (s ∘ τ) = Z 0 s)
    (spec : ∀ a φ s, (∀ p, Through a p → φ p = 0) → (∀ i, lo ≤ s i ∧ s i ≤ hi) →
      ∃ (ι : Type) (μ : ι → ℝ) (χ : ι → AddChar (Directions → A) ℂ), (∀ i, 0 ≤ μ i) ∧ (∀ t, 2 ≤ t → Summable fun i => μ i ^ t) ∧
        ∀ k, (∀ p, ¬ Through a p → k p = 0) → ∀ t, lo ≤ t → t ≤ hi →
          ‖((wgt A * Z (φ + k) (update s a t) : ℝ) : ℂ) - ∑' i, χ i k * ((μ i ^ t : ℝ) : ℂ)‖ ≤ wgt A * W (update s a t))
    {e : ℝ} (e0 : 0 < e) :
    Twisted Z (2 * (Fintype.card A : ℝ) ^ 6 * δ + e) lo hi ∧ ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → W s ≤ 2 * (Fintype.card A : ℝ) ^ 6 * δ * Z 0 s := by
  classical
  have w0 := wgt_pos (A := A)
  have a0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have key : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → T s ≤ 2 * (Fintype.card A : ℝ) ^ 6 * Z 0 s ∧ W s ≤ 2 * (Fintype.card A : ℝ) ^ 6 * δ * Z 0 s := fun s hs => by
    have tr : ∀ a, Traces (fun φ => Z φ s) (wgt A) (W s) a := fun a φ hφ => by
      obtain ⟨ι, μ, χ, m0, sm, cl⟩ := spec a φ s hφ hs
      refine ⟨ι, fun i => μ i ^ s a, fun k i => χ i k, fun i => pow_nonneg (m0 i) _, sm _ (hlo.trans (hs a).1), fun i => AddChar.map_zero_eq_one _,
        fun k i => (AddChar.norm_apply _ _).le, fun k hk => ?_⟩
      have := cl k hk (s a) (hs a).1 (hs a).2
      rwa [update_eq_self] at this
    exact weight_le w0 tr (cover s hs) δ0 (rare s hs) (T0 s hs).le hδ
  have pos : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → 0 < Z 0 s := fun s hs =>
    pos_of_mul_pos_right ((T0 s hs).trans_le (key s hs).1) (by positivity)
  refine ⟨⟨nonneg, pos, symm, fun a φ s hφ hs => ?_⟩, fun s hs => (key s hs).2⟩
  obtain ⟨ι, μ, χ, m0, sm, cl⟩ := spec a φ s hφ hs
  have rg : ∀ t, lo ≤ t → t ≤ hi → ∀ i, lo ≤ update s a t i ∧ update s a t i ≤ hi := fun t t1 t2 i => by
    by_cases h : i = a
    · subst h; simpa using ⟨t1, t2⟩
    · rw [update_of_ne h]; exact hs i
  -- the tiny state
  obtain ⟨c, c0, c1, cZ⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ t, lo ≤ t → t ≤ hi → c ≤ e * (wgt A * Z 0 (update s a t)) := by
    obtain ⟨t₀, h0, hm⟩ := (Icc lo hi).exists_min_image (fun t => Z 0 (update s a t)) ⟨lo, mem_Icc.2 ⟨le_rfl, (hs a).1.trans (hs a).2⟩⟩
    have z0 := pos _ (rg t₀ (mem_Icc.1 h0).1 (mem_Icc.1 h0).2)
    refine ⟨min 1 (e * (wgt A * Z 0 (update s a t₀))), lt_min one_pos (by positivity), min_le_left _ _, fun t t1 t2 => (min_le_right _ _).trans ?_⟩
    have := hm t (mem_Icc.2 ⟨t1, t2⟩)
    gcongr
  let ν : Option ι → ℝ := fun o => o.elim c μ
  let ψ : Option ι → AddChar (Directions → A) ℂ := fun o => o.elim 1 χ
  have ν0 : ∀ o, 0 ≤ ν o := fun o => by cases o with
    | none => exact c0.le
    | some i => exact m0 i
  have sν : ∀ t, 2 ≤ t → Summable fun o => ν o ^ t := fun t ht => by
    have := (hasSum_extra (sm t ht) (c ^ t)).summable
    refine this.congr fun o => ?_
    cases o <;> rfl
  have p2 : 0 < ∑' o, ν o ^ 2 := (sν 2 le_rfl).tsum_pos (fun o => pow_nonneg (ν0 o) 2) none (pow_pos c0 2)
  obtain ⟨j0, top, j0p⟩ := exists_top ν0 two_ne_zero (sν 2 le_rfl) p2
  refine ⟨Option ι, ν, j0, ψ, ν0, top, j0p, sν, fun k hk t t1 t2 => ?_⟩
  have t2' : 2 ≤ t := hlo.trans t1
  have sχ : Summable fun i => χ i k * ((μ i ^ t : ℝ) : ℂ) := by
    refine Summable.of_norm ((sm t t2').congr fun i => ?_)
    rw [norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (m0 i) t)]
  have e1 : ∑' o : Option ι, ψ o k * ((ν o ^ t : ℝ) : ℂ) = ∑' i, χ i k * ((μ i ^ t : ℝ) : ℂ) + ((c ^ t : ℝ) : ℂ) := by
    have h1 : HasSum (fun o : Option ι => o.elim 0 fun i => χ i k * ((μ i ^ t : ℝ) : ℂ)) (∑' i, χ i k * ((μ i ^ t : ℝ) : ℂ)) := by
      refine ((Option.some_injective ι).hasSum_iff fun o ho => ?_).1 sχ.hasSum
      cases o with
      | none => rfl
      | some i => exact absurd ⟨i, rfl⟩ ho
    refine ((h1.add (hasSum_ite_eq (none : Option ι) ((c ^ t : ℝ) : ℂ))).congr_fun fun o => ?_).tsum_eq
    cases o <;> simp [ψ, ν]
  rw [e1, ← sub_sub]
  have h1 := cl k hk t t1 t2
  have h2 := mul_le_mul_of_nonneg_left (key _ (rg t t1 t2)).2 w0.le
  have h3 : c ^ t ≤ c := pow_le_of_le_one c0.le c1 (by omega)
  have h4 := cZ t t1 t2
  have h5 : ‖((c ^ t : ℝ) : ℂ)‖ = c ^ t := by rw [Complex.norm_real, Real.norm_of_nonneg (pow_pos c0 t).le]
  refine (norm_sub_le _ _).trans ?_
  rw [h5]
  calc _ ≤ wgt A * (2 * (Fintype.card A : ℝ) ^ 6 * δ * Z 0 (update s a t)) + e * (wgt A * Z 0 (update s a t)) := by linarith
    _ = _ := by ring

end YangMills.FluxRare

#print axioms YangMills.FluxRare.twisted_of_abs_char
