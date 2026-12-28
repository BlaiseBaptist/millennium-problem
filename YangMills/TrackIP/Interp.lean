import YangMills.TrackIP.Decimate
import YangMills.TrackF.BondMove
import YangMills.TrackTD.Tune

/-!
# Track IP, part 3: the interpolation

`ZI f ζ s N`: partition function on the fine torus with weight `f(U_p)^(a_p)`, `a_p = 1 + s (ζ - 1)` on receiving
plaquettes and `1 - s` on moved ones. `DI f ζ s L` is the defect built from it.
* `DI_zero`, `DI_one`: `D(f, 2L)` at `s = 0`; exactly `D(T f, L)` at `s = 1`, `T f = rstep ζ f` (`ζ = 4`: Migdal-Kadanoff).
* `hasDerivAt_DI`, `hasDerivAt_slope`: `dD/ds = 2⟨V⟩_half - ⟨V⟩_full`, `d²D/ds² = 2 Var_half V - Var_full V`.
* `defect_sub`: `D(T f, L) - D(f, 2L) = ∫₀¹ dD/ds`.
* `slope_zero`: at `ζ = 4` the first-order term vanishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 YangMills.TrackF
open YangMills.TrackTD

noncomputable section

namespace YangMills.TrackIP

/-! ## Exponential families on a compact space -/

section family
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (P : Measure X) [IsProbabilityMeasure P] {A V h : X → ℝ}

theorem hasDerivAt_family (hA : Continuous A) (hV : Continuous V) (hh : Continuous h) (s : ℝ) :
    HasDerivAt (fun s => ∫ x, h x * Real.exp (A x + s * V x) ∂P)
      (∫ x, h x * V x * Real.exp (A x + s * V x) ∂P) s := by
  obtain ⟨a, ha⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨v, hv⟩ := isCompact_univ.exists_bound_of_continuousOn hV.continuousOn
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn (hh.mul hV).continuousOn
  have hi : ∀ {φ : X → ℝ}, Continuous φ → Integrable φ P := fun {φ} hφ => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
    exact Integrable.of_bound hφ.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => hC x trivial)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s one_pos)
    (bound := fun _ => c * Real.exp (a + (|s| + 1) * v))
    (F := fun s x => h x * Real.exp (A x + s * V x))
    (F' := fun s x => h x * V x * Real.exp (A x + s * V x)) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · exact Filter.Eventually.of_forall fun t => (by fun_prop : Continuous _).aestronglyMeasurable
  · exact hi (by fun_prop)
  · exact (by fun_prop : Continuous _).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x t ht => ?_
    have h1 := ha x trivial
    have h2 := hv x trivial
    have h3 := hc x trivial
    rw [Real.norm_eq_abs] at h1 h2
    have h4 : |t| ≤ |s| + 1 := by
      have := abs_sub_abs_le_abs_sub t s
      rw [Metric.mem_ball, Real.dist_eq] at ht
      linarith
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul h3 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le ((norm_nonneg _).trans h3)
    have h5 : |t * V x| ≤ (|s| + 1) * v := by
      rw [abs_mul]; exact mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
    linarith [le_abs_self (A x), le_abs_self (t * V x)]
  · refine Filter.Eventually.of_forall fun x t _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => A x + t * V x) (V x) t := by
      simpa using ((hasDerivAt_id t).mul_const (V x)).const_add (A x)
    exact (h1.exp.const_mul (h x)).congr_deriv (by ring)

/-- Partition function, mean and variance of `V` in the family `exp(A + s V)`. -/
def fZ (A V : X → ℝ) (s : ℝ) : ℝ := ∫ x, Real.exp (A x + s * V x) ∂P
def fE (A V h : X → ℝ) (s : ℝ) : ℝ := (∫ x, h x * Real.exp (A x + s * V x) ∂P) / fZ P A V s
def fVar (A V : X → ℝ) (s : ℝ) : ℝ := fE P A V (fun x => V x * V x) s - fE P A V V s ^ 2

theorem fZ_pos (hA : Continuous A) (hV : Continuous V) (s : ℝ) : 0 < fZ P A V s := by
  unfold fZ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (by fun_prop : Continuous fun x => Real.exp (A x + s * V x)).continuousOn
  exact integral_exp_pos (Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC x trivial))

theorem hasDerivAt_fZ (hA : Continuous A) (hV : Continuous V) (s : ℝ) :
    HasDerivAt (fZ P A V) (∫ x, V x * Real.exp (A x + s * V x) ∂P) s := by
  have h := hasDerivAt_family P hA hV (h := fun _ => 1) continuous_const s
  have e : fZ P A V = fun s => ∫ x, 1 * Real.exp (A x + s * V x) ∂P := by funext s; simp [fZ]
  rw [e]
  exact h.congr_deriv (by simp only [one_mul])

theorem hasDerivAt_log_fZ (hA : Continuous A) (hV : Continuous V) (s : ℝ) :
    HasDerivAt (fun s => Real.log (fZ P A V s)) (fE P A V V s) s :=
  (hasDerivAt_fZ P hA hV s).log (fZ_pos P hA hV s).ne'

theorem hasDerivAt_fE (hA : Continuous A) (hV : Continuous V) (s : ℝ) :
    HasDerivAt (fE P A V V) (fVar P A V s) s := by
  have hz := (fZ_pos P hA hV s).ne'
  refine ((hasDerivAt_family P hA hV hV s).div (hasDerivAt_fZ P hA hV s) hz).congr_deriv ?_
  unfold fVar fE
  generalize (∫ x, V x * V x * Real.exp (A x + s * V x) ∂P) = m2
  generalize (∫ x, V x * Real.exp (A x + s * V x) ∂P) = m
  generalize fZ P A V s = z at *
  field_simp

end family

/-! ## The interpolated theory -/

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

open Classical in
/-- The change of the power: `ζ - 1` on receiving plaquettes, `-1` on moved ones. -/
def vp (ζ : ℝ) (p : Plaquette (QTorus (dN N))) : ℝ := if Recv p then ζ - 1 else -1

/-- `log` of the original weight. -/
def Aw (f : G.carrier → ℝ) (U : GaugeConfig G (QTorus (dN N))) : ℝ := ∑ p, Real.log (f (plaquetteHolonomy U p))

/-- The interaction `V = Σ v_p log f(U_p)`. -/
def Vw (f : G.carrier → ℝ) (ζ : ℝ) (U : GaugeConfig G (QTorus (dN N))) : ℝ :=
  ∑ p, vp ζ p * Real.log (f (plaquetteHolonomy U p))

variable (N) in
/-- The interpolated partition function. -/
def ZI (f : G.carrier → ℝ) (ζ s : ℝ) : ℝ :=
  ∫ U, ∏ p : Plaquette (QTorus (dN N)), f (plaquetteHolonomy U p) ^ (1 + s * vp ζ p)
    ∂(haarConfigG G (Site := QTorus (dN N)))

variable {f : G.carrier → ℝ}

theorem cont_Aw (hf : Continuous f) (hf0 : ∀ x, 0 < f x) : Continuous (Aw (N := N) f) :=
  continuous_finsetSum _ fun p _ => (hf.comp (continuous_holonomy p)).log fun _ => (hf0 _).ne'

theorem cont_Vw (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (ζ : ℝ) : Continuous (Vw (N := N) f ζ) :=
  continuous_finsetSum _ fun p _ => continuous_const.mul
    ((hf.comp (continuous_holonomy p)).log fun _ => (hf0 _).ne')

theorem ZI_eq (hf0 : ∀ x, 0 < f x) (ζ s : ℝ) :
    ZI N f ζ s = fZ (haarConfigG G (Site := QTorus (dN N))) (Aw f) (Vw f ζ) s := by
  unfold ZI fZ
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [Aw, Vw, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Real.rpow_def_of_pos (hf0 _)]
  congr 1; ring

theorem ZW_eq (f : G.carrier → ℝ) : ZW G f 1 N =
    ∫ U, ∏ p : Plaquette (QTorus N), f (plaquetteHolonomy U p) ∂(haarConfigG G (Site := QTorus N)) := by
  unfold ZW
  rw [dif_pos fun μ => Nat.pos_of_ne_zero (NeZero.ne (N μ))]
  simp only [twist, ite_self, one_mul]

theorem ZI_zero (f : G.carrier → ℝ) (ζ : ℝ) : ZI N f ζ 0 = ZW G f 1 (dN N) := by
  rw [ZW_eq]; unfold ZI; simp

theorem card_CP : (Fintype.card (CP N) : ℝ) = nP N := by
  rw [card_plaquette]
  unfold nP
  simp [ZMod.card]

/-- **The endpoint** is the coarse theory with the decimated weight, up to a constant per plaquette. -/
theorem ZI_one (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (cf : Cls f) (ζ : ℝ) :
    Real.log (ZI N f ζ 1) = Real.log (ZW G (rstep (haarG G) ζ f) 1 N) +
      nP N * Real.log ((∫ y, f y ^ ζ ∂(haarG G)) ^ 4) := by
  have hc := norm_pos (haarG G) hf hf0 ζ
  have e : ZI N f ζ 1 = ((∫ y, f y ^ ζ ∂(haarG G)) ^ 4) ^ Fintype.card (CP N) *
      ZW G (rstep (haarG G) ζ f) 1 N := by
    unfold ZI
    rw [endpoint (cont_rpow hf hf0 ζ) (fun k u => by simp only [cf k u])
      (F := fun p x => f x ^ (1 + 1 * vp ζ p)) (fun p hp => by simp [vp, hp]) (fun p hp => by simp [vp, hp]),
      ZW_eq, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [rstep, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    rw [mul_div_cancel₀]
    exact (pow_pos hc _).ne'
  have hz : 0 < ZW G (rstep (haarG G) ζ f) 1 N := by
    have h := rstep_cont_pos (haarG G) hf hf0 ζ
    have h' := ZI_eq (N := N) (G := G) hf0 ζ 1
    have h2 := fZ_pos (haarConfigG G (Site := QTorus (dN N))) (cont_Aw hf hf0) (cont_Vw hf hf0 ζ) 1
    rw [← h', e] at h2
    exact (mul_pos_iff_of_pos_left (pow_pos hc _)).1 h2
  rw [e, Real.log_mul (pow_pos hc _).ne' hz.ne', Real.log_pow, card_CP, add_comm]

/-! ## The defect along the path -/

/-- The half box and the full box, coarse sides. -/
abbrev hb (L : ℕ) : Fin 4 → ℕ := ![L, 2 * L, 2 * L, 2 * L]
abbrev fb (L : ℕ) : Fin 4 → ℕ := ![2 * L, 2 * L, 2 * L, 2 * L]

variable {L : ℕ} [NeZero L]

instance : NeZero (2 * L) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
instance : ∀ μ, NeZero (hb L μ) := fun μ => ⟨by fin_cases μ <;> simp [NeZero.ne L]⟩
instance : ∀ μ, NeZero (fb L μ) := fun μ => ⟨by fin_cases μ <;> simp [NeZero.ne L]⟩

variable (L) in
/-- The defect of the interpolated theory. -/
def DI (f : G.carrier → ℝ) (ζ s : ℝ) : ℝ := 2 * Real.log (ZI (hb L) f ζ s) - Real.log (ZI (fb L) f ζ s)

variable (N) in
/-- Mean and variance of `V` in the interpolated theory. -/
def meanV (f : G.carrier → ℝ) (ζ s : ℝ) : ℝ :=
  fE (haarConfigG G (Site := QTorus (dN N))) (Aw f) (Vw f ζ) (Vw f ζ) s
variable (N) in
def varV (f : G.carrier → ℝ) (ζ s : ℝ) : ℝ := fVar (haarConfigG G (Site := QTorus (dN N))) (Aw f) (Vw f ζ) s

variable (L) in
/-- `dD/ds`: the finite-size effect in the energy of moved against receiving plaquettes. -/
def slope (f : G.carrier → ℝ) (ζ s : ℝ) : ℝ := 2 * meanV (hb L) f ζ s - meanV (fb L) f ζ s

theorem DI_zero (f : G.carrier → ℝ) (ζ : ℝ) : DI L f ζ 0 = defectW G f (2 * L) := by
  unfold DI defectW E8.seed0
  rw [ZI_zero, ZI_zero]
  have h1 : dN (hb L) = ![2 * L, 2 * (2 * L), 2 * (2 * L), 2 * (2 * L)] := by
    funext μ; fin_cases μ <;> rfl
  have h2 : dN (fb L) = ![2 * (2 * L), 2 * (2 * L), 2 * (2 * L), 2 * (2 * L)] := by
    funext μ; fin_cases μ <;> rfl
  rw [h1, h2]

theorem DI_one (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (cf : Cls f) (ζ : ℝ) :
    DI L f ζ 1 = defectW G (rstep (haarG G) ζ f) L := by
  unfold DI defectW E8.seed0
  rw [ZI_one hf hf0 cf, ZI_one hf hf0 cf]
  have : nP (fb L) = 2 * nP (hb L) := by
    simp only [nP, Fin.prod_univ_four, fb, hb]; simp; ring
  rw [this]; ring

theorem hasDerivAt_DI (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (ζ s : ℝ) :
    HasDerivAt (DI L f ζ) (slope L f ζ s) s := by
  have h : DI L f ζ = fun s => 2 * Real.log (fZ (haarConfigG G (Site := QTorus (dN (hb L)))) (Aw f) (Vw f ζ) s) -
      Real.log (fZ (haarConfigG G (Site := QTorus (dN (fb L)))) (Aw f) (Vw f ζ) s) := by
    funext s; unfold DI; rw [ZI_eq hf0, ZI_eq hf0]
  rw [h]
  exact ((hasDerivAt_log_fZ _ (cont_Aw hf hf0) (cont_Vw hf hf0 ζ) s).const_mul 2).sub
    (hasDerivAt_log_fZ _ (cont_Aw hf hf0) (cont_Vw hf hf0 ζ) s)

/-- **Second order**: twice the variance in the half box minus the variance in the full box. -/
theorem hasDerivAt_slope (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (ζ s : ℝ) :
    HasDerivAt (slope L f ζ) (2 * varV (hb L) f ζ s - varV (fb L) f ζ s) s :=
  ((hasDerivAt_fE _ (cont_Aw hf hf0) (cont_Vw hf hf0 ζ) s).const_mul 2).sub
    (hasDerivAt_fE _ (cont_Aw hf hf0) (cont_Vw hf hf0 ζ) s)

theorem continuous_slope (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (ζ : ℝ) : Continuous (slope L f ζ) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_slope hf hf0 ζ s).continuousAt

/-- **The interpolation identity.** -/
theorem defect_sub (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (cf : Cls f) (ζ : ℝ) :
    defectW G (rstep (haarG G) ζ f) L - defectW G f (2 * L) = ∫ s in (0 : ℝ)..1, slope L f ζ s := by
  rw [← DI_one hf hf0 cf, ← DI_zero f ζ]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_DI hf hf0 ζ s)
    ((continuous_slope hf hf0 ζ).intervalIntegrable _ _)).symm

/-! ## First order at `s = 0` -/

theorem sum_vp (p : Plaquette (QTorus (dN N))) : ∑ t : QTorus (dN N), vp (N := N) 4 (ptrans t p) = 0 := by
  obtain ⟨z, μ, ν, hl⟩ := p
  let e : QTorus N × (Fin 4 → Bool) ≃ QTorus (dN N) := Equiv.ofBijective (fun q => fine q.1 q.2)
    ⟨fun a b h => Prod.ext (fine_inj h).1 (fine_inj h).2, fun z => by
      obtain ⟨X, b, h⟩ := exists_fine z; exact ⟨(X, b), h.symm⟩⟩
  have h1 : ∑ t : QTorus (dN N), vp (N := N) 4 (ptrans t ⟨z, μ, ν, hl⟩) =
      ∑ t : QTorus (dN N), vp (N := N) 4 ⟨t, μ, ν, hl⟩ :=
    Equiv.sum_comp (Equiv.addLeft z) fun t => vp (N := N) 4 ⟨t, μ, ν, hl⟩
  rw [h1, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun X _ => ?_
  have h2 : ∀ b : Fin 4 → Bool, vp (N := N) 4 ⟨e (X, b), μ, ν, hl⟩ =
      ((if ∀ ρ, ρ ≠ μ → ρ ≠ ν → b ρ = false then 3 else -1 : ℤ) : ℝ) := fun b => by
    have : Recv (N := N) ⟨e (X, b), μ, ν, hl⟩ ↔ ∀ ρ, ρ ≠ μ → ρ ≠ ν → b ρ = false := by
      unfold Recv
      refine forall_congr' fun ρ => forall_congr' fun _ => forall_congr' fun _ => ?_
      show (dbl (X ρ) + bit (b ρ) : ZMod (2 * N ρ)).val % 2 = 0 ↔ _
      rw [val_fine]
      cases b ρ <;> simp
    unfold vp
    by_cases h : ∀ ρ, ρ ≠ μ → ρ ≠ ν → b ρ = false
    · rw [if_pos (this.2 h), if_pos h]; norm_num
    · rw [if_neg fun h' => h (this.1 h'), if_neg h]; norm_num
  simp only [h2]
  rw [← Int.cast_sum]
  have h3 : ∀ μ ν : Fin 4, μ < ν → ∑ b : Fin 4 → Bool,
      (if ∀ ρ, ρ ≠ μ → ρ ≠ ν → b ρ = false then 3 else -1 : ℤ) = 0 := by decide
  rw [h3 μ ν hl, Int.cast_zero]

theorem meanV_zero (hf : Continuous f) (hf0 : ∀ x, 0 < f x) : meanV N f 4 0 = 0 := by
  set P := haarConfigG G (Site := QTorus (dN N))
  set l : Plaquette (QTorus (dN N)) → GaugeConfig G (QTorus (dN N)) → ℝ :=
    fun p U => Real.log (f (plaquetteHolonomy U p)) with hl
  have cl : ∀ p, Continuous (l p) := fun p =>
    (hf.comp (continuous_holonomy p)).log fun _ => (hf0 _).ne'
  have cA : Continuous (Aw (N := N) f) := cont_Aw hf hf0
  set m : Plaquette (QTorus (dN N)) → ℝ := fun p => ∫ U, l p U * Real.exp (Aw f U) ∂P with hm
  have mt : ∀ v p, m (ptrans v p) = m p := fun v p => by
    simp only [hm]
    refine Eq.trans ?_ (integral_ctrans v fun U => l p U * Real.exp (Aw f U))
    have : ∀ U, Aw (N := N) f (ctrans v U) = Aw f U := fun U => by
      simp only [Aw, holonomy_ctrans]
      exact Equiv.sum_comp (ptrans v) fun p => Real.log (f (plaquetteHolonomy U p))
    simp only [this, hl, holonomy_ctrans]
    rfl
  have hs : ∑ p, vp (N := N) 4 p * m p = 0 := by
    have h1 : ∀ v : QTorus (dN N), ∑ p, vp (N := N) 4 (ptrans v p) * m p = ∑ p, vp (N := N) 4 p * m p := fun v => by
      rw [← Equiv.sum_comp (ptrans v) fun p => vp (N := N) 4 p * m p]; simp only [mt]
    have h2 : ∑ v : QTorus (dN N), ∑ p, vp (N := N) 4 (ptrans v p) * m p = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun p _ => by rw [← Finset.sum_mul, sum_vp, zero_mul]
    have hcard : (Fintype.card (QTorus (dN N)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hcard
  unfold meanV fE
  rw [div_eq_zero_iff]; left
  refine Eq.trans ?_ hs
  simp only [zero_mul, add_zero, Vw, Finset.sum_mul]
  refine (integral_finsetSum _ fun p _ => ?_).trans (Finset.sum_congr rfl fun p _ => ?_)
  · exact integrable_of_cont P ((continuous_const.mul (cl p)).mul (Real.continuous_exp.comp cA))
  · rw [hm, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [hl]; ring)

/-- **At `ζ = 4` the first-order term vanishes** on every box, for every group. -/
theorem slope_zero (hf : Continuous f) (hf0 : ∀ x, 0 < f x) : slope L f 4 0 = 0 := by
  unfold slope; rw [meanV_zero hf hf0, meanV_zero hf hf0]; ring

end YangMills.TrackIP

#print axioms YangMills.TrackIP.defect_sub
#print axioms YangMills.TrackIP.hasDerivAt_slope
#print axioms YangMills.TrackIP.slope_zero
