import MassGap.FluxSeedGap

/-! # From trace formulas with an absolute error to `Twisted`

**The mass gap is not proved.** The error of the trace formulas in `ClassBridge` is the weight `W` of the configurations with long monopole lines. It is small against the full partition function `T`.
`Twisted` (`FluxSeedTwist.lean`) asks for an error relative to the class zero. The order matters: first compare all classes with the class zero up to `W`, then add, and divide last.

* `class_le`: `Z φ ≤ Z 0 + 6 W`, for fluxes in any finite abelian group. The coefficients in the traces are any complex numbers of norm at most `1`, so characters are included;
* `zero_ge`: `T ≤ |A|⁶ Z 0 + (6 |A|⁶ + 1) W`;
* `twisted_of_abs`: `Twisted` for `ℤ₂`, with the error `128 δ + e`, in the form that `FluxBridge.md` asks for. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxRare
open Finset Function
open YangMills.FluxSeed (Through Twisted exists_top)

section General
variable {A : Type} [AddCommGroup A] [Fintype A]

/-- The part of a flux in the planes through `a`, and the rest. -/
def thr (a : Axis) (φ : Directions → A) : Directions → A := open Classical in fun p => if Through a p then φ p else 0
def off (a : Axis) (φ : Directions → A) : Directions → A := open Classical in fun p => if Through a p then 0 else φ p

theorem off_on (a : Axis) (φ : Directions → A) : off a φ + thr a φ = φ := by
  funext p; by_cases h : Through a p <;> simp [off, thr, h]

/-- Three directions meet every plane. -/
theorem off_three (φ : Directions → A) : off 1 (off 2 (off 3 φ)) = 0 := by
  funext p
  obtain ⟨⟨i, j⟩, hp⟩ := p
  have hp : i < j := hp
  simp only [off, Through, Pi.zero_apply]
  fin_cases j
  · exact absurd hp (Fin.not_lt_zero i)
  · simp
  · simp
  · simp

/-- What one direction gives, on one torus: the classes `φ + k` are traces with the same nonnegative numbers `m i` and with coefficients of norm at most `1`, up to `w * W`. -/
def Traces (Z : (Directions → A) → ℝ) (w W : ℝ) (a : Axis) : Prop :=
  ∀ φ : Directions → A, (∀ p, Through a p → φ p = 0) → ∃ (ι : Type) (m : ι → ℝ) (χ : (Directions → A) → ι → ℂ), (∀ i, 0 ≤ m i) ∧ Summable m ∧ (∀ i, χ 0 i = 1) ∧
    (∀ k i, ‖χ k i‖ ≤ 1) ∧ ∀ k, (∀ p, ¬ Through a p → k p = 0) → ‖((w * Z (φ + k) : ℝ) : ℂ) - ∑' i, χ k i * (m i : ℂ)‖ ≤ w * W

variable {Z : (Directions → A) → ℝ} {w W T : ℝ}

/-- One direction. -/
theorem le_off (hw : 0 < w) {a : Axis} (h : Traces Z w W a) (φ : Directions → A) : Z φ ≤ Z (off a φ) + 2 * W := by
  obtain ⟨ι, m, χ, m0, sm, χ0, χ1, cl⟩ := h (off a φ) fun p hp => by simp [off, hp]
  have h1 := cl (thr a φ) fun p hp => by simp [thr, hp]
  have h2 := cl 0 fun _ _ => rfl
  rw [off_on] at h1
  simp only [χ0, one_mul, add_zero, ← Complex.ofReal_tsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
  have b : ‖∑' i, χ (thr a φ) i * (m i : ℂ)‖ ≤ ∑' i, m i := tsum_of_norm_bounded sm.hasSum fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (m0 i)]; exact mul_le_of_le_one_left (m0 i) (χ1 _ i)
  have h3 := norm_le_norm_add_norm_sub' ((w * Z φ : ℝ) : ℂ) (∑' i, χ (thr a φ) i * (m i : ℂ))
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  have h4 := le_abs_self (w * Z φ)
  have h5 := (abs_le.1 h2).1
  refine le_of_mul_le_mul_left ?_ hw
  linarith

/-- **No class is larger than the class zero**, up to an absolute error. -/
theorem class_le (hw : 0 < w) (h : ∀ a, Traces Z w W a) (φ : Directions → A) : Z φ ≤ Z 0 + 6 * W := by
  have h1 := le_off hw (h 3) φ
  have h2 := le_off hw (h 2) (off 3 φ)
  have h3 := le_off hw (h 1) (off 2 (off 3 φ))
  rw [off_three] at h3
  linarith

/-- **The class zero from below.** `cover`: the classes cover everything but the weight `W`. The number of classes is `|A|⁶`. -/
theorem zero_ge (hw : 0 < w) (h : ∀ a, Traces Z w W a) (cover : T ≤ ∑ φ, Z φ + W) :
    T ≤ (Fintype.card A : ℝ) ^ 6 * Z 0 + (6 * (Fintype.card A : ℝ) ^ 6 + 1) * W := by
  have c : ((Fintype.card (Directions → A) : ℕ) : ℝ) = (Fintype.card A : ℝ) ^ 6 := by
    rw [Fintype.card_fun, show Fintype.card Directions = 6 by decide]; push_cast; rfl
  have s := sum_le_sum fun φ (_ : φ ∈ univ) => class_le hw h φ
  rw [sum_const, card_univ, nsmul_eq_mul, c] at s
  linarith

/-- The same with the division: if `W` is at most `δ T` and `δ` is small, then `W` is small against the class zero. -/
theorem weight_le (hw : 0 < w) (h : ∀ a, Traces Z w W a) (cover : T ≤ ∑ φ, Z φ + W) {δ : ℝ} (δ0 : 0 ≤ δ) (rare : W ≤ δ * T) (T0 : 0 ≤ T)
    (small : (6 * (Fintype.card A : ℝ) ^ 6 + 1) * δ ≤ 1 / 2) : T ≤ 2 * (Fintype.card A : ℝ) ^ 6 * Z 0 ∧ W ≤ 2 * (Fintype.card A : ℝ) ^ 6 * δ * Z 0 := by
  have h1 := zero_ge hw h cover
  have h2 := mul_le_mul_of_nonneg_left rare (show 0 ≤ 6 * (Fintype.card A : ℝ) ^ 6 + 1 by positivity)
  have h3 := mul_le_mul_of_nonneg_right small T0
  have h4 : T ≤ 2 * (Fintype.card A : ℝ) ^ 6 * Z 0 := by linarith
  exact ⟨h4, rare.trans ((mul_le_mul_of_nonneg_left h4 δ0).trans (le_of_eq (by ring)))⟩

end General

/-- One more term in a sum. -/
theorem hasSum_extra {ι : Type} {f : ι → ℝ} (sf : Summable f) (c : ℝ) : HasSum (fun o : Option ι => o.elim c f) (∑' i, f i + c) := by
  classical
  have h1 : HasSum (fun o : Option ι => o.elim 0 f) (∑' i, f i) := by
    refine ((Option.some_injective ι).hasSum_iff fun o ho => ?_).1 sf.hasSum
    cases o with
    | none => rfl
    | some i => exact absurd ⟨i, rfl⟩ ho
  refine (h1.add (hasSum_ite_eq (none : Option ι) c)).congr_fun fun o => ?_
  cases o <;> simp

/-- **`Twisted` from trace formulas with an absolute error.** `W` is the weight of the configurations with long lines, `T` the full partition function. `e` pays for one more state, which is needed because
the traces could all be `0`. -/
theorem twisted_of_abs {Z : (Directions → ZMod 2) → (Axis → ℕ) → ℝ} {W T : (Axis → ℕ) → ℝ} {lo hi : ℕ} {δ : ℝ} (hlo : 2 ≤ lo)
    (nonneg : ∀ φ s, 0 ≤ Z φ s) (T0 : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → 0 < T s)
    (cover : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → T s ≤ ∑ φ, Z φ s + W s) (rare : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → W s ≤ δ * T s) (δ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2000)
    (symm : ∀ (τ : Equiv.Perm Axis) s, Z 0 (s ∘ τ) = Z 0 s)
    (spec : ∀ a φ s, (∀ p, Through a p → φ p = 0) → (∀ i, lo ≤ s i ∧ s i ≤ hi) →
      ∃ (ι : Type) (μ : ι → ℝ) (χ : (Directions → ZMod 2) → ι → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ t, 2 ≤ t → Summable fun i => μ i ^ t) ∧
        (∀ i, χ 0 i = 1) ∧ (∀ k i, χ k i = 1 ∨ χ k i = -1) ∧ ∀ k, (∀ p, ¬ Through a p → k p = 0) → ∀ t, lo ≤ t → t ≤ hi →
          |8 * Z (φ + k) (update s a t) - ∑' i, χ k i * μ i ^ t| ≤ 8 * W (update s a t))
    {e : ℝ} (e0 : 0 < e) :
    Twisted Z (128 * δ + e) lo hi ∧ ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → W s ≤ 128 * δ * Z 0 s := by
  classical
  have abs1 : ∀ {x : ℝ}, x = 1 ∨ x = -1 → |x| ≤ 1 := fun h => by rcases h with h | h <;> simp [h]
  have key : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → T s ≤ 128 * Z 0 s ∧ W s ≤ 128 * δ * Z 0 s := fun s hs => by
    have tr : ∀ a, Traces (fun φ => Z φ s) 8 (W s) a := fun a φ hφ => by
      obtain ⟨ι, μ, χ, m0, sm, χ0, χ1, cl⟩ := spec a φ s hφ hs
      refine ⟨ι, fun i => μ i ^ s a, fun k i => (χ k i : ℂ), fun i => pow_nonneg (m0 i) _, sm _ (hlo.trans (hs a).1), fun i => by simp [χ0], fun k i => ?_, fun k hk => ?_⟩
      · rw [Complex.norm_real]; exact abs1 (χ1 k i)
      · have := cl k hk (s a) (hs a).1 (hs a).2
        rw [update_eq_self] at this
        rw [← Real.norm_eq_abs, ← Complex.norm_real] at this
        push_cast at this ⊢; exact this
    have := weight_le (by norm_num) tr (cover s hs) δ0 (rare s hs) (T0 s hs).le (by rw [ZMod.card]; push_cast; linarith)
    rw [ZMod.card] at this
    norm_num at this
    exact this
  have pos : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → 0 < Z 0 s := fun s hs => by linarith [(key s hs).1, T0 s hs]
  refine ⟨⟨nonneg, pos, symm, fun a φ s hφ hs => ?_⟩, fun s hs => (key s hs).2⟩
  obtain ⟨ι, μ, χ, m0, sm, χ0, χ1, cl⟩ := spec a φ s hφ hs
  have rg : ∀ t, lo ≤ t → t ≤ hi → ∀ i, lo ≤ update s a t i ∧ update s a t i ≤ hi := fun t t1 t2 i => by
    by_cases h : i = a
    · subst h; simpa using ⟨t1, t2⟩
    · rw [update_of_ne h]; exact hs i
  -- the tiny state
  obtain ⟨c, c0, c1, cZ⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ t, lo ≤ t → t ≤ hi → c ≤ e * (8 * Z 0 (update s a t)) := by
    obtain ⟨t₀, h0, hm⟩ := (Icc lo hi).exists_min_image (fun t => Z 0 (update s a t)) ⟨lo, mem_Icc.2 ⟨le_rfl, (hs a).1.trans (hs a).2⟩⟩
    have z0 := pos _ (rg t₀ (mem_Icc.1 h0).1 (mem_Icc.1 h0).2)
    refine ⟨min 1 (e * (8 * Z 0 (update s a t₀))), lt_min one_pos (by positivity), min_le_left _ _, fun t t1 t2 => (min_le_right _ _).trans ?_⟩
    have := hm t (mem_Icc.2 ⟨t1, t2⟩)
    gcongr
  let ν : Option ι → ℝ := fun o => o.elim c μ
  have ν0 : ∀ o, 0 ≤ ν o := fun o => by cases o with
    | none => exact c0.le
    | some i => exact m0 i
  have ext : ∀ (t : ℕ) (θ : ι → ℝ), (fun o : Option ι => (o.elim 1 θ : ℝ) * ν o ^ t) = fun o => o.elim (c ^ t) fun i => θ i * μ i ^ t := fun t θ => by
    funext o; cases o <;> simp [ν]
  have sν : ∀ t, 2 ≤ t → Summable fun o => ν o ^ t := fun t ht => by
    have := (hasSum_extra (sm t ht) (c ^ t)).summable
    refine this.congr fun o => ?_
    cases o <;> rfl
  have p2 : 0 < ∑' o, ν o ^ 2 := (sν 2 le_rfl).tsum_pos (fun o => pow_nonneg (ν0 o) 2) none (pow_pos c0 2)
  obtain ⟨j0, top, j0p⟩ := exists_top ν0 two_ne_zero (sν 2 le_rfl) p2
  refine ⟨Option ι, ν, j0, fun k o => o.elim 1 (χ k), ν0, top, j0p, sν, fun o => ?_, fun k o => ?_, fun k hk t t1 t2 => ?_⟩
  · cases o with
    | none => rfl
    | some i => exact χ0 i
  · cases o with
    | none => exact Or.inl rfl
    | some i => exact χ1 k i
  · have t2' : 2 ≤ t := hlo.trans t1
    have sχ : Summable fun i => χ k i * μ i ^ t := Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (m0 i) t)]; exact mul_le_of_le_one_left (pow_nonneg (m0 i) t) (abs1 (χ1 k i))) (sm t t2'))
    have e1 : ∑' o : Option ι, (o.elim 1 (χ k) : ℝ) * ν o ^ t = ∑' i, χ k i * μ i ^ t + c ^ t := by
      rw [ext]; exact (hasSum_extra sχ (c ^ t)).tsum_eq
    rw [e1]
    have h1 := abs_le.1 (cl k hk t t1 t2)
    have h2 := (key _ (rg t t1 t2)).2
    have h3 : c ^ t ≤ c := pow_le_of_le_one c0.le c1 (by omega)
    have h4 := cZ t t1 t2
    have h5 := pow_pos c0 t
    rw [abs_le]
    constructor <;> nlinarith

end YangMills.FluxRare

#print axioms YangMills.FluxRare.class_le
#print axioms YangMills.FluxRare.zero_ge
#print axioms YangMills.FluxRare.weight_le
#print axioms YangMills.FluxRare.twisted_of_abs
