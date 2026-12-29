import YangMills.TrackF.MK
import YangMillsMassGap.G5B_Wilson

/-!
# Track F: the Wilson weights of SU(2) and U(1) lie in the domain of the flow theorem

* `torusSU2`, `torusU1`: the one-parameter subgroups `diag(e^{is}, e^{-is})` and `e^{is}`; every
  group element is conjugate to one with `|s| ≤ π`.
* `wilsonW G β u = exp(-β (1 - Re tr u / d))`; for SU(2) this is `e^{-β} exp((β/2) Re tr u)`.
* `curv_wilson_su2`, `curv_wilson_u1`: the curvature constant is `β` in both cases.
* `su2_flows_to_strong_coupling`, `u1_flows_to_strong_coupling`: the same theorem for both groups.
-/

set_option autoImplicit false

open MeasureTheory Matrix YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped ComplexConjugate

noncomputable section

namespace YangMills.TrackF

/-- U(1) as a `UGroup 1`. -/
def u1 : UGroup 1 where
  carrier := unitaryGroup (Fin 1) ℂ
  le_unitary := le_rfl
  star_mem' := fun h => Unitary.star_mem h
  isClosed' := by
    have : ((unitaryGroup (Fin 1) ℂ : Submonoid (Matrix (Fin 1) (Fin 1) ℂ)) :
        Set (Matrix (Fin 1) (Fin 1) ℂ)) = {A | star A * A = 1} := by
      ext A; simp [mem_unitaryGroup_iff']
    rw [this]
    exact isClosed_eq (by fun_prop) continuous_const

/-- The phase `e^{is}`. -/
def ph (s : ℝ) : ℂ := Complex.exp (s * Complex.I)

theorem ph_add (s t : ℝ) : ph (s + t) = ph s * ph t := by
  simp only [ph, ← Complex.exp_add]; push_cast; ring_nf

theorem conj_ph (s : ℝ) : conj (ph s) = ph (-s) := by
  simp only [ph, ← Complex.exp_conj]; simp

theorem ph_neg_mul (s : ℝ) : ph (-s) * ph s = 1 := by
  rw [← ph_add]; simp [ph]

theorem ph_mul_neg (s : ℝ) : ph s * ph (-s) = 1 := by rw [mul_comm, ph_neg_mul]

theorem ph_re (s : ℝ) : (ph s).re = Real.cos s := by simp [ph, Complex.exp_ofReal_mul_I_re]

theorem ph_im (s : ℝ) : (ph s).im = Real.sin s := by simp [ph, Complex.exp_ofReal_mul_I_im]

theorem ph_add_ph_neg (s : ℝ) : ph s + ph (-s) = ((2 * Real.cos s : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.add_re, ph_re, ph_re, Real.cos_neg, Complex.ofReal_re]; ring
  · rw [Complex.add_im, ph_im, ph_im, Real.sin_neg, Complex.ofReal_im]; ring

theorem eq_ph_of_mul_conj {z : ℂ} (h : z * conj z = 1) : ∃ s : ℝ, |s| ≤ Real.pi ∧ z = ph s := by
  have h1 : ‖z‖ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    have h2 : ‖z‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg z]
  refine ⟨z.arg, Complex.abs_arg_le_pi z, ?_⟩
  have := Complex.norm_mul_exp_arg_mul_I z
  rw [h1] at this
  simpa [ph] using this.symm

/-! ## U(1) -/

theorem u1_mem {z : ℂ} (h : z * conj z = 1) : !![z] ∈ u1.carrier := by
  show !![z] ∈ unitaryGroup (Fin 1) ℂ
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i; fin_cases j
  simpa [mul_apply, star_apply] using h

def γu1 (s : ℝ) : u1.carrier := ⟨!![ph s], u1_mem (by rw [conj_ph, ph_mul_neg])⟩

def torusU1 : MaxTorus u1.carrier where
  γ := γu1
  map_add s t := by
    apply Subtype.ext
    ext i j
    fin_cases i; fin_cases j
    simp [γu1, ph_add]
  cover k := by
    have hk : (k : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * conj ((k : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = 1 := by
      have := congrFun (congrFun (u1.mul_star_self k) 0) 0
      simpa [mul_apply, star_apply] using this
    obtain ⟨s, hs, h⟩ := eq_ph_of_mul_conj hk
    refine ⟨1, s, hs, ?_⟩
    rw [one_mul, inv_one, mul_one]
    apply Subtype.ext
    ext i j
    fin_cases i; fin_cases j
    simpa [γu1] using h

/-! ## SU(2) -/

theorem su2_mem {a c : ℂ} (h : a * conj a + c * conj c = 1) :
    !![a, -conj c; c, conj a] ∈ UGroup.su2.carrier := by
  refine mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, star_apply, Fin.sum_univ_two] <;>
      first | linear_combination h | ring
  · rw [det_fin_two_of]; linear_combination h

/-- Every element of SU(2) is `[[a, -c̄], [c, ā]]`. -/
theorem su2_entries (k : UGroup.su2.carrier) :
    (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = conj ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
    (k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -conj ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  have hd : (k : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := (mem_specialUnitaryGroup_iff.1 k.2).2
  have h1 : star (k : Matrix (Fin 2) (Fin 2) ℂ) = adjugate (k : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc star (k : Matrix (Fin 2) (Fin 2) ℂ)
        = star (k : Matrix (Fin 2) (Fin 2) ℂ) * (k * adjugate (k : Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [mul_adjugate, hd, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, UGroup.su2.star_mul_self k, one_mul]
  rw [adjugate_fin_two] at h1
  have e1 := congrFun (congrFun h1 0) 0
  have e2 := congrFun (congrFun h1 0) 1
  simp [star_apply] at e1 e2
  exact ⟨e1.symm, by rw [e2, neg_neg]⟩

def γsu2 (s : ℝ) : UGroup.su2.carrier :=
  ⟨!![ph s, -conj 0; 0, conj (ph s)], su2_mem (by rw [conj_ph, ph_mul_neg]; simp)⟩

theorem su2_cover (k : UGroup.su2.carrier) :
    ∃ u : UGroup.su2.carrier, ∃ s : ℝ, |s| ≤ Real.pi ∧ k = u * γsu2 s * u⁻¹ := by
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue (toLin' (k : Matrix (Fin 2) (Fin 2) ℂ))
  obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
  have hv1 : (k : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = l • v := by
    simpa [toLin'_apply] using hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  obtain ⟨e11, e01⟩ := su2_entries k
  set a := (k : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set c := (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  have q0 : a * v 0 - conj c * v 1 = l * v 0 := by
    have := congrFun hv1 0
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, e01] at this
    linear_combination this
  have q1 : c * v 0 + conj a * v 1 = l * v 1 := by
    have := congrFun hv1 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, e11] at this
    linear_combination this
  have q0' : conj a * conj (v 0) - c * conj (v 1) = conj l * conj (v 0) := by
    simpa using congrArg conj q0
  have q1' : conj c * conj (v 0) + a * conj (v 1) = conj l * conj (v 1) := by
    simpa using congrArg conj q1
  set N : ℝ := Complex.normSq (v 0) + Complex.normSq (v 1)
  have hN : 0 < N := by
    have h0 := Complex.normSq_nonneg (v 0)
    have h1 := Complex.normSq_nonneg (v 1)
    rcases (add_nonneg h0 h1).lt_or_eq with h | h
    · exact h
    · exfalso; apply hv0
      have z0 : v 0 = 0 := Complex.normSq_eq_zero.1 (by linarith)
      have z1 : v 1 = 0 := Complex.normSq_eq_zero.1 (by linarith)
      funext i; fin_cases i
      · exact z0
      · exact z1
  set r : ℂ := (((Real.sqrt N)⁻¹ : ℝ) : ℂ) with hr
  have hrc : conj r = r := Complex.conj_ofReal _
  have hrN : r * r * (v 0 * conj (v 0) + v 1 * conj (v 1)) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, hr]
    have : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * N = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hN.le, inv_mul_cancel₀ hN.ne']
    exact_mod_cast this
  have hu : (r * v 0) * conj (r * v 0) + (r * v 1) * conj (r * v 1) = 1 := by
    simp only [map_mul, hrc]; linear_combination hrN
  let u : UGroup.su2.carrier := ⟨_, su2_mem hu⟩
  have hla : l * conj l = 1 := by
    have hac : a * conj a + c * conj c = 1 := by
      have := (mem_specialUnitaryGroup_iff.1 k.2).2
      rw [det_fin_two, e11, e01] at this
      linear_combination this
    have : l * conj l * (v 0 * conj (v 0) + v 1 * conj (v 1)) =
        v 0 * conj (v 0) + v 1 * conj (v 1) := by
      linear_combination (-(conj l * conj (v 0))) * q0 - (conj l * conj (v 1)) * q1
        - (a * v 0 - conj c * v 1) * q0' - (c * v 0 + conj a * v 1) * q1'
        + (v 0 * conj (v 0) + v 1 * conj (v 1)) * hac
    linear_combination (r * r) * this - (l * conj l - 1) * hrN
  obtain ⟨s, hs, hls⟩ := eq_ph_of_mul_conj hla
  refine ⟨u, s, hs, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  show (k : Matrix (Fin 2) (Fin 2) ℂ) * !![r * v 0, -conj (r * v 1); r * v 1, conj (r * v 0)] =
    !![r * v 0, -conj (r * v 1); r * v 1, conj (r * v 0)] * !![ph s, -conj 0; 0, conj (ph s)]
  rw [← hls]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, e11, e01, map_mul, hrc, map_zero, neg_zero, Fin.isValue]
  · linear_combination r * q0
  · linear_combination (-r) * q1'
  · linear_combination r * q1
  · linear_combination r * q0'

def torusSU2 : MaxTorus UGroup.su2.carrier where
  γ := γsu2
  map_add s t := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [γsu2, ph_add]
  cover := su2_cover

/-! ## Wilson weights -/

/-- The Wilson plaquette weight, normalized as in `G5B.wilsonAction`. -/
def wilsonW {d : ℕ} (G : UGroup d) (β : ℝ) (u : G.carrier) : ℝ :=
  Real.exp (-(β * (1 - (trace (u : Matrix (Fin d) (Fin d) ℂ)).re / d)))

/-- For SU(2) this is `exp((β/2) Re tr u)` up to the constant `e^{-β}`. -/
theorem wilsonW_su2 (β : ℝ) (u : UGroup.su2.carrier) : wilsonW UGroup.su2 β u =
    Real.exp (-β) * Real.exp (β / 2 * (trace (u : Matrix (Fin 2) (Fin 2) ℂ)).re) := by
  rw [wilsonW, ← Real.exp_add]; congr 1; push_cast; ring

theorem wilsonW_pos {d : ℕ} (G : UGroup d) (β : ℝ) (u : G.carrier) : 0 < wilsonW G β u :=
  Real.exp_pos _

theorem continuous_wilsonW {d : ℕ} (G : UGroup d) (β : ℝ) : Continuous (wilsonW G β) := by
  have : Continuous fun u : G.carrier => (trace (u : Matrix (Fin d) (Fin d) ℂ)).re :=
    Complex.continuous_re.comp continuous_subtype_val.matrix_trace
  unfold wilsonW
  fun_prop

/-- If `k + k⁻¹ = 2 cos s` along the torus, the Wilson weight has curvature constant `β`. -/
theorem curv_wilson {d : ℕ} (hd : 0 < d) (G : UGroup d) (T : MaxTorus G.carrier)
    (hT : ∀ s, (T.γ s : Matrix (Fin d) (Fin d) ℂ) + (T.γ (-s) : Matrix (Fin d) (Fin d) ℂ) =
      ((2 * Real.cos s : ℝ) : ℂ) • 1) {β : ℝ} (hβ : 0 ≤ β) : Curv T (wilsonW G β) β := by
  intro u s x
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have e : ((u * T.γ s * u⁻¹ * x : G.carrier) : Matrix (Fin d) (Fin d) ℂ) +
      ((u * T.γ (-s) * u⁻¹ * x : G.carrier) : Matrix (Fin d) (Fin d) ℂ) =
      ((2 * Real.cos s : ℝ) : ℂ) • (x : Matrix (Fin d) (Fin d) ℂ) := by
    simp only [Submonoid.coe_mul]
    rw [← add_mul, ← add_mul, ← mul_add, hT, mul_smul_comm, mul_one, smul_mul_assoc,
      smul_mul_assoc]
    congr 1
    rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mul]
  have et := congrArg (fun M => (trace M).re) e
  simp only [trace_add, Complex.add_re, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at et
  have hx := (re_trace_bounds x).2
  set t := (trace (x : Matrix (Fin d) (Fin d) ℂ)).re
  have ht : t / d ≤ 1 := (div_le_one hdR).2 hx
  have hc : 1 - s ^ 2 / 2 ≤ Real.cos s := Real.one_sub_sq_div_two_le_cos
  have hc1 := Real.cos_le_one s
  simp only [wilsonW, Real.log_exp]
  have e2 : (trace ((u * T.γ s * u⁻¹ * x : G.carrier) : Matrix (Fin d) (Fin d) ℂ)).re / d +
      (trace ((u * T.γ (-s) * u⁻¹ * x : G.carrier) : Matrix (Fin d) (Fin d) ℂ)).re / d =
      2 * Real.cos s * (t / d) := by rw [← add_div, et]; ring
  have key : -(s ^ 2) ≤ (2 * Real.cos s - 2) * (t / d) := by nlinarith
  have := mul_le_mul_of_nonneg_left key hβ
  linear_combination this - β * e2

theorem curv_wilson_su2 {β : ℝ} (hβ : 0 ≤ β) : Curv torusSU2 (wilsonW UGroup.su2 β) β := by
  refine curv_wilson two_pos _ _ (fun s => ?_) hβ
  have h := ph_add_ph_neg s
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusSU2, γsu2, conj_ph] at h ⊢
  · exact h
  · rw [add_comm]; exact h

theorem curv_wilson_u1 {β : ℝ} (hβ : 0 ≤ β) : Curv torusU1 (wilsonW u1 β) β := by
  refine curv_wilson one_pos _ _ (fun s => ?_) hβ
  have h := ph_add_ph_neg s
  ext i j
  fin_cases i; fin_cases j
  simpa [torusU1, γu1] using h

/-- **SU(2): every coupling flows to strong coupling**, `d ≤ 4`, with an explicit rate. -/
theorem su2_flows_to_strong_coupling {β : ℝ} (hβ : 0 ≤ β) {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4)
    (n : ℕ) (u : UGroup.su2.carrier) :
    |Real.log (mkFlow (haarG UGroup.su2) b d (wilsonW UGroup.su2 β) (n + 1) u)| ≤
      rate b β ^ (n + 1) * β * Real.pi ^ 2 :=
  mkFlow_log_le _ (continuous_wilsonW _ β) (wilsonW_pos _ β) hβ (curv_wilson_su2 hβ) hb hd n u

/-- **U(1): so does every U(1) coupling**, by the same theorem and with the same rate, although the
true 4D U(1) theory has a Coulomb phase. The recursion alone cannot prove confinement. -/
theorem u1_flows_to_strong_coupling {β : ℝ} (hβ : 0 ≤ β) {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4)
    (n : ℕ) (u : u1.carrier) :
    |Real.log (mkFlow (haarG u1) b d (wilsonW u1 β) (n + 1) u)| ≤
      rate b β ^ (n + 1) * β * Real.pi ^ 2 :=
  mkFlow_log_le _ (continuous_wilsonW _ β) (wilsonW_pos _ β) hβ (curv_wilson_u1 hβ) hb hd n u

end YangMills.TrackF

#print axioms YangMills.TrackF.su2_flows_to_strong_coupling
#print axioms YangMills.TrackF.u1_flows_to_strong_coupling
