import YangMills.TrackH.Slices

/-!
# Track H.3: the centre acts on `L²` of a slice, and every flux sector is a positive trace

* `omega h m`: `(Ω_m f)(V) = f(τ_m V)`; `Ω` is a symmetric representation of `(ℤ₂)³` commuting with
  the transfer operator.
* `hasSum_trace_omega`: `Σ_i ⟪b_i, T^{k+2} Ω_m b_i⟫ = ∫ K⁽ᵏ⁺¹⁾(a, τ_m a) da` in every Hilbert basis.
* `sector_eigen`: for each flux `e` there are `μ_i ≥ 0` with
  `2⁻³ Σ_m (-1)^{e·m} ∫ K⁽ᵏ⁺¹⁾(a, τ_m a) da = Σ_i μ_i^{k+2}` for all `k`.

The operators `Ω_m`, the projectors and the commutation with `T` follow `Pure3Center.lean` and
`Pure3Sectors.lean` of JoseClaudioSJr/yang-mills-mass-gap-lean (MIT, José Cláudio da Silva Junior).
The proof here is shorter: the trace formula holds in every basis, so it is applied directly in an
eigenbasis of `T P_e`, with no separate independence-of-basis lemma.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackH

/-! ## Characters of `(ℤ₂)³` -/

/-- `(-1)^{e·m}`. -/
def chi (e m : K3) : ℝ := sgn (∑ i, e i * m i)

theorem chi_add (e m m' : K3) : chi e (m + m') = chi e m * chi e m' := by
  unfold chi
  rw [← sgn_add, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, mul_add]

theorem chi_comm (e m : K3) : chi e m = chi m e := by
  unfold chi; simp only [mul_comm]

@[simp] theorem chi_zero_right (e : K3) : chi e 0 = 1 := by simp [chi]
@[simp] theorem chi_zero_left (m : K3) : chi 0 m = 1 := by simp [chi]

theorem abs_chi (e m : K3) : |chi e m| = 1 := abs_sgn _

theorem chi_le_one (e m : K3) : chi e m ≤ 1 := (abs_le.1 (abs_chi e m).le).2

theorem card_K3 : Fintype.card K3 = 8 := by simp

theorem K3_add_self (m : K3) : m + m = 0 := by
  funext i
  exact (by decide : ∀ x : ZMod 2, x + x = 0) (m i)

/-- `Σ_m (-1)^{e·m} = 8 δ_{e,0}`. -/
theorem sum_chi (e : K3) : ∑ m, chi e m = if e = 0 then 8 else 0 := by
  split_ifs with he
  · subst he
    simp
  · obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact he (funext hc)
    have hi1 : e i = 1 := (zmod2_cases (e i)).resolve_left hi
    have hd : chi e (Pi.single i 1) = -1 := by
      unfold chi
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
        (fun hh => absurd (Finset.mem_univ i) hh)]
      simp [hi1]
    have hs := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : K3)) (fun m => chi e m)
    simp only [Equiv.coe_addRight, chi_add, hd, mul_neg, mul_one, Finset.sum_neg_distrib] at hs
    linarith

/-! ## The unitary action -/

variable {d : ℕ} {G : UGroup d} {h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier}
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

variable (G S) in
/-- Bounded operators on the slice Hilbert space. -/
abbrev Op := SliceHilbertG G S →L[ℂ] SliceHilbertG G S

theorem op_mul (A B : Op G S) (x : SliceHilbertG G S) : (A * B) x = A (B x) := rfl

/-- `(Ω_m f)(V) = f(τ_m V)`. -/
def omega (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (m : K3) :
    SliceHilbertG G S →L[ℂ] SliceHilbertG G S :=
  (Lp.compMeasurePreservingₗᵢ ℂ (twistV h m) (measurePreserving_twistV m)).toContinuousLinearMap

theorem coeFn_omega (m : K3) (f : SliceHilbertG G S) :
    ⇑(omega h m f) =ᵐ[sHaarG G (S := S)] ⇑f ∘ twistV h m :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_twistV m)

theorem omega_zero : omega h 0 = (1 : SliceHilbertG G S →L[ℂ] SliceHilbertG G S) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_omega (h := h) 0 f] with V hV
  rw [hV, Function.comp_apply, twistV_zero]
  rfl

theorem omega_add (m m' : K3) :
    (omega h (m + m') : SliceHilbertG G S →L[ℂ] SliceHilbertG G S) = omega h m * omega h m' := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_omega (h := h) (m + m') f, coeFn_omega (h := h) m (omega h m' f),
    (measurePreserving_twistV (h := h) m).quasiMeasurePreserving.ae_eq
      (coeFn_omega (h := h) m' f)] with V e1 e2 e3
  rw [op_mul, e2, e1]
  simp only [Function.comp_apply] at e3 ⊢
  rw [e3, twistV_twistV, add_comm]

theorem omega_symm (m : K3) (f g : SliceHilbertG G S) :
    inner ℂ (omega h m f) g = inner ℂ f (omega h m g) := by
  have h1 : inner ℂ (omega h m (omega h m f)) (omega h m g) = inner ℂ (omega h m f) g :=
    LinearIsometry.inner_map_map _ _ _
  rw [← h1, ← op_mul, ← omega_add, K3_add_self, omega_zero]
  rfl

/-- The kernel of `Ω_m T`. -/
def oker (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (β : ℝ) (m : K3)
    (p : SConfigG G S × SConfigG G S) : ℝ := kernel β (twistV h m p.1) p.2

theorem measurable_oker (β : ℝ) (m : K3) : Measurable (oker (S := S) h β m) := by
  have hp : Measurable fun p : SConfigG G S × SConfigG G S => (twistV h m p.1, p.2) :=
    ((continuous_twistV m).measurable.comp measurable_fst).prodMk measurable_snd
  have := (measurable_kernel (G := G) (S := S) β).comp hp
  exact this

theorem abs_oker_le {β : ℝ} (hβ : 0 ≤ β) (m : K3) (p : SConfigG G S × SConfigG G S) :
    |oker h β m p| ≤ 1 := abs_kernel_le hβ _ _

theorem omega_mul_transfer {β : ℝ} (hβ : 0 ≤ β) (m : K3) :
    omega h m * transferOpG G (S := S) hβ = kOp (measurable_oker β m) (abs_oker_le (h := h) hβ m) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_omega (h := h) m (transferOpG G hβ f),
    (measurePreserving_twistV (h := h) m).quasiMeasurePreserving.ae_eq (coeFn_transferOp hβ f),
    coeFn_kOp (measurable_oker β m) (abs_oker_le (h := h) hβ m) f] with V e1 e2 e3
  rw [op_mul, e1, e3]
  exact e2

theorem transfer_mul_omega {β : ℝ} (hβ : 0 ≤ β) (m : K3) :
    transferOpG G (S := S) hβ * omega h m = kOp (measurable_oker β m) (abs_oker_le (h := h) hβ m) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_transferOp hβ (omega h m f),
    coeFn_kOp (measurable_oker β m) (abs_oker_le (h := h) hβ m) f] with V e1 e2
  rw [op_mul, e1, e2]
  have hmp := measurePreserving_twistV (h := h) (S := S) m
  have hφ : AEStronglyMeasurable (fun V' => (kernel β (twistV h m V) V' : ℂ) * f V')
      ((sHaarG G (S := S)).map (twistV h m)) := by
    rw [hmp.map_eq]
    exact (integrable_kernel_mul hβ (twistV h m V) f).aestronglyMeasurable
  have hi := integral_map hmp.measurable.aemeasurable hφ
  rw [hmp.map_eq] at hi
  show ∫ V', (kernel β V V' : ℂ) * (omega h m f) V' ∂(sHaarG G (S := S)) =
    ∫ V', (kernel β (twistV h m V) V' : ℂ) * f V' ∂(sHaarG G (S := S))
  rw [hi]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_omega (h := h) m f] with V' hV'
  rw [hV', kernel_twistV, Function.comp_apply]

theorem commute_omega {β : ℝ} (hβ : 0 ≤ β) (m : K3) :
    Commute (transferOpG G (S := S) hβ) (omega h m) :=
  (transfer_mul_omega hβ m).trans (omega_mul_transfer hβ m).symm

/-! ## The twisted trace -/

theorem integral_oker_mul_kpow {β : ℝ} (hβ : 0 ≤ β) (m : K3) (k : ℕ) :
    ∫ x, ∫ y, kpowG G β k (x, y) * oker h β m (x, y) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) =
      ∫ a, kpowG G β (k + 1) (a, twistV h m a) ∂(sHaarG G (S := S)) := by
  have hmp := measurePreserving_twistV (h := h) (S := S) m
  have hin : ∀ x : SConfigG G S, ∫ y, kpowG G β k (x, y) * oker h β m (x, y) ∂(sHaarG G (S := S)) =
      ∫ a, kernel β a x * kpowG G β k (x, twistV h m a) ∂(sHaarG G (S := S)) := by
    intro x
    have hf : Measurable fun y : SConfigG G S => kpowG G β k (x, y) * oker h β m (x, y) :=
      ((measurable_kpow β k).comp measurable_prodMk_left).mul
        ((measurable_oker β m).comp measurable_prodMk_left)
    have hi := integral_map (μ := sHaarG G (S := S)) hmp.measurable.aemeasurable
      hf.aestronglyMeasurable
    rw [hmp.map_eq] at hi
    rw [hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    show kpowG G β k (x, twistV h m a) * kernel β (twistV h m x) (twistV h m a) =
      kernel β a x * kpowG G β k (x, twistV h m a)
    rw [kernel_twistV, kernel_symm β x a, mul_comm]
  have hint : Integrable (Function.uncurry fun a x : SConfigG G S =>
      kernel β a x * kpowG G β k (x, twistV h m a))
      ((sHaarG G (S := S)).prod (sHaarG G (S := S))) := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p => ?_)
    · have hp : Measurable fun p : SConfigG G S × SConfigG G S => (p.2, twistV h m p.1) :=
        measurable_snd.prodMk (hmp.measurable.comp measurable_fst)
      exact ((measurable_kernel β).mul ((measurable_kpow β k).comp hp)).aestronglyMeasurable
    · show ‖kernel β p.1 p.2 * kpowG G β k (p.2, twistV h m p.1)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (abs_kernel_le hβ _ _) (abs_nonneg _) (abs_kpow_le hβ k _)
  calc _ = ∫ x, ∫ a, kernel β a x * kpowG G β k (x, twistV h m a)
        ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) :=
        integral_congr_ae (Filter.Eventually.of_forall hin)
    _ = ∫ a, ∫ x, kernel β a x * kpowG G β k (x, twistV h m a)
        ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) := (integral_integral_swap hint).symm
    _ = _ := rfl

/-- **The twisted trace, in every Hilbert basis.** -/
theorem hasSum_trace_omega {β : ℝ} (hβ : 0 ≤ β) (m : K3) (k : ℕ) {ι : Type*}
    (b : HilbertBasis ι ℂ (SliceHilbertG G S)) :
    HasSum (fun i => inner ℂ (b i) ((transferOpG G (S := S) hβ ^ (k + 2) * omega h m : Op G S) (b i)))
      ((∫ a, kpowG G β (k + 1) (a, twistV h m a) ∂(sHaarG G (S := S)) : ℝ) : ℂ) := by
  have hs := hasSum_inner_kOp b (measurable_kpow β k) (measurable_oker (h := h) β m)
    (abs_kpow_le hβ k) (abs_oker_le (h := h) hβ m)
  rw [integral_oker_mul_kpow hβ m k, ← transferOp_pow hβ k, ← transfer_mul_omega hβ m] at hs
  convert hs using 2 with i
  have hpow : ∀ (n : ℕ) (x y : SliceHilbertG G S),
      inner ℂ ((transferOpG G hβ ^ n) x) y = inner ℂ x ((transferOpG G hβ ^ n) y) := by
    intro n
    induction n with
    | zero => intro x y; rfl
    | succ n ih =>
      intro x y
      have h1 : inner ℂ (transferOpG G hβ ((transferOpG G hβ ^ n) x)) y =
        inner ℂ ((transferOpG G hβ ^ n) x) (transferOpG G hβ y) := transferOp_isSymmetric hβ _ _
      calc _ = inner ℂ (transferOpG G hβ ((transferOpG G hβ ^ n) x)) y := by rw [pow_succ']; rfl
        _ = inner ℂ x ((transferOpG G hβ ^ n) (transferOpG G hβ y)) := by rw [h1, ih]
        _ = _ := by rw [pow_succ]; rfl
  rw [hpow, pow_succ (transferOpG G hβ) (k + 1), mul_assoc]
  rfl

/-! ## Sector projectors -/

/-- `P_e = 2⁻³ Σ_m (-1)^{e·m} Ω_m`. -/
def proj (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (e : K3) :
    SliceHilbertG G S →L[ℂ] SliceHilbertG G S :=
  ((8⁻¹ : ℝ) : ℂ) • ∑ m, ((chi e m : ℝ) : ℂ) • omega h m

theorem omega_mul_proj (m e : K3) :
    omega h m * proj h e = ((chi e m : ℝ) : ℂ) • (proj h e : SliceHilbertG G S →L[ℂ] _) := by
  unfold proj
  rw [mul_smul_comm, Finset.mul_sum, smul_comm _ ((8⁻¹ : ℝ) : ℂ)]
  congr 1
  rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.addLeft m)
    (fun k => ((chi e m : ℝ) : ℂ) • ((chi e k : ℝ) : ℂ) • omega (S := S) h k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : chi e m * chi e m = 1 := by rw [← chi_add, K3_add_self, chi_zero_right]
  rw [mul_smul_comm, Equiv.coe_addLeft, omega_add, chi_add, smul_smul, ← Complex.ofReal_mul,
    ← mul_assoc, h1, one_mul]

theorem proj_idem (e : K3) :
    proj h e * proj h e = (proj h e : SliceHilbertG G S →L[ℂ] SliceHilbertG G S) := by
  have h0 : proj h e * proj h e = ((8⁻¹ : ℝ) : ℂ) •
      ∑ m, (((chi e m : ℝ) : ℂ) • omega h m * proj h e : Op G S) := by
    conv_lhs => enter [1]; unfold proj
    rw [smul_mul_assoc, Finset.sum_mul]
  have h1 : ∀ m, (((chi e m : ℝ) : ℂ) • omega h m * proj h e : Op G S) = proj h e := fun m => by
    rw [smul_mul_assoc, omega_mul_proj, smul_smul, ← Complex.ofReal_mul, ← chi_add, K3_add_self,
      chi_zero_right, Complex.ofReal_one, one_smul]
  rw [h0, Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_const, Finset.card_univ, card_K3,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

theorem proj_symm (e : K3) (f g : SliceHilbertG G S) :
    inner ℂ (proj h e f) g = inner ℂ f (proj h e g) := by
  unfold proj
  simp only [_root_.smul_apply, _root_.sum_apply, inner_smul_left,
    inner_smul_right, sum_inner, inner_sum, omega_symm, Complex.conj_ofReal]

theorem commute_proj {β : ℝ} (hβ : 0 ≤ β) (e : K3) :
    Commute (transferOpG G (S := S) hβ) (proj h e) := by
  unfold proj
  exact (Commute.sum_right _ _ _ fun m _ => (commute_omega hβ m).smul_right _).smul_right _

/-- **Every flux sector is a positive trace.** -/
theorem sector_eigen (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β)
    (e : K3) : ∃ (ι : Type) (μ : ι → ℝ), (∀ i, 0 ≤ μ i) ∧ ∀ k : ℕ,
      HasSum (fun i => μ i ^ (k + 2))
        (8⁻¹ * ∑ m, chi e m * ∫ a, kpowG G β (k + 1) (a, twistV h m a) ∂(sHaarG G (S := S))) := by
  have hc := commute_proj (h := h) (S := S) hβ e
  have hP := proj_idem (h := h) (S := S) e
  have happ : ∀ x, (transferOpG G (S := S) hβ * proj h e : Op G S) x =
      proj h e (transferOpG G (S := S) hβ (proj h e x)) := fun x => by
    have : transferOpG G (S := S) hβ * proj h e =
        proj h e * (transferOpG G (S := S) hβ * proj h e) := by
      rw [← mul_assoc, ← hc.eq, mul_assoc, hP]
    exact congrArg (fun A : Op G S => A x) this
  have hpos : (transferOpG G (S := S) hβ * proj h e).IsPositive := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · show inner ℂ ((transferOpG G (S := S) hβ * proj h e : Op G S) x) y =
        inner ℂ x ((transferOpG G (S := S) hβ * proj h e : Op G S) y)
      have hs : inner ℂ (transferOpG G (S := S) hβ (proj h e x)) (proj h e y) =
        inner ℂ (proj h e x) (transferOpG G (S := S) hβ (proj h e y)) :=
        transferOp_isSymmetric hβ _ _
      rw [happ, happ, proj_symm, hs, proj_symm]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, happ, proj_symm]
      have := (transferOp_isPositive (S := S) (G := G) hβ).2 (proj h e x)
      rwa [ContinuousLinearMap.reApplyInnerSelf_apply] at this
  obtain ⟨ι, b, μ, hμ0, -, hb⟩ := EigenBasis.exists_pos_eigen_hilbertBasis _
    ((transferOp_isCompactOperator (S := S) (G := G) hβ).comp_clm (proj h e)) hpos
  refine ⟨ι, μ, hμ0, fun k => ?_⟩
  have hsum := (hasSum_sum (s := Finset.univ) fun m _ =>
    (hasSum_trace_omega (h := h) hβ m k b).mul_left ((chi e m : ℝ) : ℂ)).mul_left
      ((8⁻¹ : ℝ) : ℂ)
  have hterm : ∀ i, ((8⁻¹ : ℝ) : ℂ) * ∑ m, ((chi e m : ℝ) : ℂ) *
      inner ℂ (b i) ((transferOpG G (S := S) hβ ^ (k + 2) * omega h m : Op G S) (b i)) =
      ((μ i ^ (k + 2) : ℝ) : ℂ) := by
    intro i
    have h1 : transferOpG G (S := S) hβ ^ (k + 2) * proj h e =
        (transferOpG G (S := S) hβ * proj h e) ^ (k + 2) := by
      rw [hc.mul_pow, IsIdempotentElem.pow_succ_eq (k + 1) hP]
    have h2 : inner ℂ (b i) ((transferOpG G (S := S) hβ ^ (k + 2) * proj h e : Op G S) (b i)) =
        ((μ i ^ (k + 2) : ℝ) : ℂ) := by
      rw [h1, EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right, inner_self_eq_norm_sq_to_K,
        b.orthonormal.1 i]
      push_cast
      ring
    rw [← h2]
    unfold proj
    simp only [mul_smul_comm, Finset.mul_sum, _root_.smul_apply,
      _root_.sum_apply, inner_smul_right, inner_sum]
  rw [funext hterm] at hsum
  have := Complex.hasSum_ofReal.1 (by push_cast at hsum ⊢; exact hsum :
    HasSum (fun i => ((μ i ^ (k + 2) : ℝ) : ℂ)) ((8⁻¹ * ∑ m, chi e m *
      ∫ a, kpowG G β (k + 1) (a, twistV h m a) ∂(sHaarG G (S := S)) : ℝ) : ℂ))
  exact this

end YangMills.TrackH
