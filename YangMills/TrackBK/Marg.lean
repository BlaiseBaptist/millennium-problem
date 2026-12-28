import YangMills.TrackBK.Sup
import YangMills.TrackSD.Cond

/-!
# Track BK (4): influences between D-links with the B- and C-links integrated out

`T : Tri I P` couples the B-links `T.b p` and C-links `T.c p` through the D-link `d p`. `Jp i q` is the
joint density exponent of the link `i` (a D-link) and all B- and C-links, the other D-links being `q`.

`infl`: moving the D-link `k` by `ρ` moves the mean of a function of the D-link `i` with Lipschitz
constant `a` by at most `a ρ β² Σ_{p : d p = i} yy k p`. `yy` is a covariance of two bilinear forms, so
it vanishes to first order in the coupling: only closed loops count.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackBK

open TrackD TrackSD Dob

section general

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem hasDerivAt_Ex {V B F : (I → S2) → ℝ} (hV : Continuous V) (hB : Continuous B)
    (hF : Continuous F) (r : ℝ) :
    HasDerivAt (fun r => Ex (fun x => V x + r * B x) F) (Cv (fun x => V x + r * B x) F B) r := by
  have c1 : Continuous fun p : ℝ × (I → S2) => V p.2 + p.1 * B p.2 :=
    (hV.comp continuous_snd).add (continuous_fst.mul (hB.comp continuous_snd))
  have c0 : ∀ r, Continuous fun x => V x + r * B x := fun r => cadd hV (ccm r hB)
  have d1 : ∀ x r, HasDerivAt (fun r => Real.exp (V x + r * B x)) (B x * Real.exp (V x + r * B x)) r := by
    intro x r
    have := (((hasDerivAt_id r).mul_const (B x)).const_add (V x)).exp
    simpa [mul_comm] using this
  have h2 := hasDerivAt_int (f := fun r x => Real.exp (V x + r * B x))
    (g := fun r x => B x * Real.exp (V x + r * B x)) ((hB.comp continuous_snd).mul c1.rexp)
    (fun r => (c0 r).rexp) d1 r
  have h1 := hasDerivAt_int (f := fun r x => F x * Real.exp (V x + r * B x))
    (g := fun r x => F x * (B x * Real.exp (V x + r * B x)))
    ((hF.comp continuous_snd).mul ((hB.comp continuous_snd).mul c1.rexp))
    (fun r => cmul hF (c0 r).rexp) (fun x r => (d1 x r).const_mul (F x)) r
  have hp := pf_pos (c0 r)
  have := h1.div h2 hp.ne'
  unfold Cv Ex
  refine this.congr_deriv ?_
  have e : ∫ x, F x * B x * Real.exp (V x + r * B x) ∂(piS I)
      = ∫ x, F x * (B x * Real.exp (V x + r * B x)) ∂(piS I) := by simp only [mul_assoc]
  rw [e]
  revert hp
  generalize (∫ x, Real.exp (V x + r * B x) ∂(piS I)) = Z
  generalize (∫ x, F x * (B x * Real.exp (V x + r * B x)) ∂(piS I)) = a
  generalize (∫ x, F x * Real.exp (V x + r * B x) ∂(piS I)) = b
  generalize (∫ x, B x * Real.exp (V x + r * B x) ∂(piS I)) = c
  intro hp
  field_simp

theorem Ex_quad {V F G H : (I → S2) → ℝ} (hV : Continuous V) (hF : Continuous F) (hG : Continuous G)
    (hH : Continuous H) (c a1 a2 a3 : ℝ) :
    Ex V (fun x => c + (a1 * F x + (a2 * G x + a3 * H x)))
      = c + (a1 * Ex V F + (a2 * Ex V G + a3 * Ex V H)) := by
  have h1 := Ex_add hV (F := fun _ => c) (G := fun x => a1 * F x + (a2 * G x + a3 * H x))
    continuous_const (cadd (ccm _ hF) (cadd (ccm _ hG) (ccm _ hH)))
  rw [h1, Ex_const hV, Ex_add hV (ccm _ hF) (cadd (ccm _ hG) (ccm _ hH)), Ex_add hV (ccm _ hG) (ccm _ hH),
    Ex_smul, Ex_smul, Ex_smul]

theorem path {V B F : (I → S2) → ℝ} (hV : Continuous V) (hB : Continuous B) (hF : Continuous F) {M : ℝ}
    (h : ∀ r, 0 ≤ r → r ≤ 1 → |Cv (fun x => V x + r * B x) F B| ≤ M) :
    |Ex (fun x => V x + 1 * B x) F - Ex V F| ≤ M := by
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun r => Ex (fun x => V x + r * B x) F)
    (C := M) (fun r _ => (hasDerivAt_Ex hV hB hF r).hasDerivWithinAt)
    fun r hr => by rw [Real.norm_eq_abs]; exact h r hr.1 hr.2.le
  simpa using this

theorem Cv_comm (V F G : (I → S2) → ℝ) : Cv V F G = Cv V G F := by
  unfold Cv; rw [mul_comm (Ex V F)]; congr 2; funext x; ring

theorem Cv_smul (V F G : (I → S2) → ℝ) (r : ℝ) : Cv V F (fun x => r * G x) = r * Cv V F G := by
  unfold Cv
  rw [Ex_smul, show (fun x => F x * (r * G x)) = fun x => r * (F x * G x) by funext x; ring, Ex_smul]
  ring

theorem dq_sq (s t : S2) : dq s t ^ 2 = 2 - 2 * ⟪qt s, qt t⟫_ℝ := by
  unfold dq
  rw [norm_sub_sq_real, norm_qt, norm_qt]; ring

/-- Covariance of two Lipschitz functions of one link: the variance on `S³` is at most 1. -/
theorem Cv_lip {V : (I → S2) → ℝ} (hV : Continuous V) {i : I} {f g : S2 → ℝ} (hf : Continuous f)
    (hg : Continuous g) {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ s t, |f s - f t| ≤ a * dq s t)
    (hgb : ∀ s t, |g s - g t| ≤ b * dq s t) : |Cv V (fun x => f (x i)) fun x => g (x i)| ≤ a * b := by
  have cq := continuous_qt
  have cf : Continuous fun x : I → S2 => f (x i) := by fun_prop
  have cg : Continuous fun x : I → S2 => g (x i) := by fun_prop
  have ce : ∀ j, Continuous fun x : I → S2 => ⟪eb j, qt (x i)⟫_ℝ := fun j => by fun_prop
  set m : Fin 4 → ℝ := fun j => Ex V fun x => ⟪eb j, qt (x i)⟫_ℝ with hm
  have key : ∀ e : ℝ, (∀ s t, e * ((f s - f t) * (g s - g t)) ≤ a * b * dq s t ^ 2) →
      e * Cv V (fun x => f (x i)) (fun x => g (x i)) ≤ a * b * (1 - ∑ j, m j ^ 2) := by
    intro e he
    have h1 : ∀ s : S2, e * (f s * g s) + ((-e * f s) * Ex V (fun x => g (x i))
        + ((-e * g s) * Ex V (fun x => f (x i)) + e * Ex V fun x => f (x i) * g (x i)))
        ≤ a * b * 2 + (-(2 * (a * b))) * ∑ j, ⟪qt s, eb j⟫_ℝ * m j := by
      intro s
      have l : Ex V (fun x => e * ((f s - f (x i)) * (g s - g (x i))))
          = e * (f s * g s) + ((-e * f s) * Ex V (fun x => g (x i))
            + ((-e * g s) * Ex V (fun x => f (x i)) + e * Ex V fun x => f (x i) * g (x i))) := by
        rw [← Ex_quad hV cg cf (cmul cf cg)]
        congr 1; funext x; ring
      have r : Ex V (fun x => a * b * dq s (x i) ^ 2)
          = a * b * 2 + (-(2 * (a * b))) * ∑ j, ⟪qt s, eb j⟫_ℝ * m j := by
        have e1 : ∀ j, ⟪qt s, eb j⟫_ℝ * m j = Ex V fun x => ⟪qt s, eb j⟫_ℝ * ⟪eb j, qt (x i)⟫_ℝ :=
          fun j => (Ex_smul _ _).symm
        simp only [e1]
        rw [← Ex_sum hV Finset.univ fun j => ccm _ (ce j), ← Ex_smul]
        have := Ex_add hV (F := fun _ => a * b * 2)
          (G := fun x => (-(2 * (a * b))) * ∑ j, ⟪qt s, eb j⟫_ℝ * ⟪eb j, qt (x i)⟫_ℝ) continuous_const
          (ccm _ (continuous_finsetSum _ fun j _ => ccm _ (ce j)))
        rw [Ex_const hV] at this
        rw [← this]
        congr 1; funext x
        rw [sum_eb, dq_sq]; ring
      rw [← l, ← r]
      have cd : Continuous fun x : I → S2 => a * b * dq s (x i) ^ 2 := by unfold dq; fun_prop
      exact Ex_mono hV (by fun_prop) cd fun x => he s (x i)
    have h2 := Ex_mono hV (F := fun x => e * (f (x i) * g (x i)) + ((-e * f (x i)) * Ex V (fun x => g (x i))
        + ((-e * g (x i)) * Ex V (fun x => f (x i)) + e * Ex V fun x => f (x i) * g (x i))))
      (G := fun x => a * b * 2 + (-(2 * (a * b))) * ∑ j, ⟪qt (x i), eb j⟫_ℝ * m j)
      (by fun_prop) (by fun_prop) fun x => h1 (x i)
    have l : Ex V (fun x => e * (f (x i) * g (x i)) + ((-e * f (x i)) * Ex V (fun x => g (x i))
        + ((-e * g (x i)) * Ex V (fun x => f (x i)) + e * Ex V fun x => f (x i) * g (x i))))
        = 2 * (e * Cv V (fun x => f (x i)) (fun x => g (x i))) := by
      have := Ex_quad hV cf cg (cmul cf cg) (e * Ex V fun x => f (x i) * g (x i))
        (-e * Ex V fun x => g (x i)) (-e * Ex V fun x => f (x i)) e
      rw [show (fun x : I → S2 => e * (f (x i) * g (x i)) + ((-e * f (x i)) * Ex V (fun x => g (x i))
        + ((-e * g (x i)) * Ex V (fun x => f (x i)) + e * Ex V fun x => f (x i) * g (x i))))
        = fun x => (e * Ex V fun x => f (x i) * g (x i)) + ((-e * Ex V fun x => g (x i)) * f (x i)
          + ((-e * Ex V fun x => f (x i)) * g (x i) + e * (f (x i) * g (x i)))) by funext x; ring, this]
      unfold Cv; ring
    have r : Ex V (fun x => a * b * 2 + (-(2 * (a * b))) * ∑ j, ⟪qt (x i), eb j⟫_ℝ * m j)
        = 2 * (a * b * (1 - ∑ j, m j ^ 2)) := by
      rw [Ex_add hV continuous_const (by fun_prop), Ex_const hV, Ex_smul,
        Ex_sum hV Finset.univ fun j => by fun_prop]
      have : ∀ j, Ex V (fun x => ⟪qt (x i), eb j⟫_ℝ * m j) = m j ^ 2 := by
        intro j
        rw [show (fun x : I → S2 => ⟪qt (x i), eb j⟫_ℝ * m j) = fun x => m j * ⟪eb j, qt (x i)⟫_ℝ by
          funext x; rw [real_inner_comm]; ring, Ex_smul]
        rw [sq]
      simp only [this]; ring
    rw [l, r] at h2
    linarith
  have hb : ∀ s t, |(f s - f t) * (g s - g t)| ≤ a * b * dq s t ^ 2 := by
    intro s t
    rw [abs_mul]
    calc _ ≤ (a * dq s t) * (b * dq s t) :=
          mul_le_mul (hfa s t) (hgb s t) (abs_nonneg _) (mul_nonneg ha (dq_nonneg _ _))
      _ = _ := by ring
  have hs : 0 ≤ ∑ j, m j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hb0 : 0 ≤ b := by
    by_contra hb'; push Not at hb'
    have h1 := (abs_nonneg _).trans (hgb 1 mI)
    have h2 : dq (1 : S2) mI = 2 := by
      have : dq (1 : S2) mI ^ 2 = 4 := by
        rw [dq_sq]
        have := qt_mI 1
        rw [mul_one] at this
        rw [this, inner_neg_right, real_inner_self_eq_norm_sq, norm_qt]; norm_num
      have h0 := dq_nonneg (1 : S2) mI
      nlinarith
    rw [h2] at h1; linarith
  have hab := mul_nonneg (mul_nonneg ha hb0) hs
  have k1 := key 1 fun s t => by rw [one_mul]; exact (le_abs_self _).trans (hb s t)
  have k2 := key (-1) fun s t => by
    rw [neg_one_mul]; exact (neg_le_abs _).trans (hb s t)
  rw [abs_le]; constructor <;> linarith

end general

/-! ### The couplings as linear maps -/

theorem BiN.add_l {f : ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]} (h : BiN f) (x y q : ℍ[ℝ]) :
    f (x + y) q = f x q + f y q := by
  have := h.sub_l (x + y) y q
  rw [add_sub_cancel_right] at this
  rw [← this]; abel

theorem BiN.add_r {f : ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]} (h : BiN f) (x q r : ℍ[ℝ]) :
    f x (q + r) = f x q + f x r := by
  have := h.sub_r x (q + r) r
  rw [add_sub_cancel_right] at this
  rw [← this]; abel

/-- `x ↦ f x q`. -/
def opR {f : ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]} (h : BiN f) (q : ℍ[ℝ]) : Op :=
  (AddMonoidHom.mk' (fun x => f x q) fun x y => BiN.add_l h x y q).toRealLinearMap
    (h.cont.comp (continuous_id.prodMk continuous_const))

theorem opR_apply {f : ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]} (h : BiN f) (q x : ℍ[ℝ]) : opR h q x = f x q := rfl

theorem norm_opR {f : ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]} (h : BiN f) (q : ℍ[ℝ]) : ‖opR h q‖ ≤ ‖q‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    rw [opR_apply, h.norm, mul_comm]

/-- `q ↦ f x q`. -/
def opL {f : ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]} (h : BiN f) (x : ℍ[ℝ]) : Op :=
  (AddMonoidHom.mk' (fun q => f x q) fun q r => BiN.add_r h x q r).toRealLinearMap
    (h.cont.comp (continuous_const.prodMk continuous_id))

theorem BiN.smul_r {f : ℍ[ℝ] → ℍ[ℝ] → ℍ[ℝ]} (h : BiN f) (x q : ℍ[ℝ]) (r : ℝ) :
    f x (r • q) = r • f x q := (opL h x).map_smul r q

theorem exists_unit (u : ℍ[ℝ]) : ∃ u0 : ℍ[ℝ], ‖u0‖ ≤ 1 ∧ u = ‖u‖ • u0 := by
  rcases eq_or_ne u 0 with rfl | h
  · exact ⟨0, by simp, by simp⟩
  · have : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 h
    exact ⟨‖u‖⁻¹ • u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this],
      by rw [smul_smul, mul_inv_cancel₀ this, one_smul]⟩

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] {T : Tri I P}

/-- The net of `T`. -/
def nt (h : T.Ok) : Net I P := ⟨T.b, T.c, h.bc⟩

/-- The couplings. -/
def cA (h : T.Ok) (β : ℝ) (q : P → ℍ[ℝ]) (p : P) : Op := β • opR (h.bil p) (q p)

theorem norm_cA (h : T.Ok) {β : ℝ} (hβ : 0 ≤ β) {q : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1) (p : P) :
    ‖cA h β q p‖ ≤ β := by
  unfold cA; rw [norm_smul, Real.norm_of_nonneg hβ]
  exact mul_le_of_le_one_right hβ ((norm_opR _ _).trans (hq p))

theorem pot_En (h : T.Ok) (β : ℝ) (q : P → ℍ[ℝ]) : T.pot β q = (nt h).En (cA h β q) := by
  funext x
  unfold Tri.pot Net.En cA
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ContinuousLinearMap.smul_apply, inner_smul_right, opR_apply]; rfl

/-- Set the D-link `k` to `v`. -/
def upq (d : P → I) (k : I) (v : ℍ[ℝ]) (q : P → ℍ[ℝ]) (p : P) : ℍ[ℝ] := if d p = k then v else q p

theorem upq_le {d : P → I} {k : I} {v : ℍ[ℝ]} {q : P → ℍ[ℝ]} (hv : ‖v‖ ≤ 1) (hq : ∀ p, ‖q p‖ ≤ 1)
    (p : P) : ‖upq d k v q p‖ ≤ 1 := by unfold upq; split_ifs; exacts [hv, hq p]

theorem upq_comm {d : P → I} {i k : I} (hik : i ≠ k) (v v' : ℍ[ℝ]) (q : P → ℍ[ℝ]) :
    upq d i v (upq d k v' q) = upq d k v' (upq d i v q) := by
  funext p; unfold upq
  by_cases h1 : d p = i
  · have h2 : d p ≠ k := fun e => hik (h1.symm.trans e)
    rw [if_pos h1, if_neg h2, if_pos h1]
  · rw [if_neg h1, if_neg h1]

/-- The couplings of the D-link `k` in the direction `u`. -/
def Lk (h : T.Ok) (d : P → I) (k : I) (u : ℍ[ℝ]) (p : P) : Op := if d p = k then opR (h.bil p) u else 0

/-- The plaquettes with D-link `k`. -/
def mk (d : P → I) (k : I) (p : P) : ℝ := if d p = k then 1 else 0

theorem mk_nn (d : P → I) (k : I) (p : P) : 0 ≤ mk d k p := by unfold mk; split_ifs <;> norm_num

theorem norm_Lk (h : T.Ok) (d : P → I) (k : I) {u : ℍ[ℝ]} (hu : ‖u‖ ≤ 1) (p : P) :
    ‖Lk h d k u p‖ ≤ mk d k p := by
  unfold Lk mk; split_ifs
  · exact (norm_opR _ _).trans hu
  · simp

theorem pot_upq (h : T.Ok) (d : P → I) (β : ℝ) (k : I) (v u : ℍ[ℝ]) (r : ℝ) (q : P → ℍ[ℝ]) (x : I → S2) :
    T.pot β (upq d k (v + r • u) q) x = T.pot β (upq d k v q) x + r * (β * (nt h).En (Lk h d k u) x) := by
  unfold Tri.pot Net.En Lk upq
  rw [show ∀ a b : ℝ, β * a + r * (β * b) = β * (a + r * b) from fun a b => by ring]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · rw [BiN.add_r (h.bil p), BiN.smul_r (h.bil p), inner_add_right, inner_smul_right, opR_apply]; rfl
  · simp

/-- **Moving one D-link**, for any family of densities that is linear in it. -/
theorem move_d {V : ℍ[ℝ] → (I → S2) → ℝ} {B : ℍ[ℝ] → (I → S2) → ℝ} {β M : ℝ} (hβ : 0 ≤ β)
    (cV : ∀ v, Continuous (V v)) (cB : ∀ u, Continuous (B u))
    (hV : ∀ v u r x, V (v + r • u) x = V v x + r * (β * B u x)) {F : (I → S2) → ℝ} (cF : Continuous F)
    (hM : ∀ v u, ‖v‖ ≤ 1 → ‖u‖ ≤ 1 → |Cv (V v) F (B u)| ≤ M) {v v' : ℍ[ℝ]} (hv : ‖v‖ ≤ 1)
    (hv' : ‖v'‖ ≤ 1) : |Ex (V v') F - Ex (V v) F| ≤ β * M * ‖v' - v‖ := by
  obtain ⟨u, hu, e⟩ := exists_unit (v' - v)
  set ρ := ‖v' - v‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have e1 : ∀ r : ℝ, V (v + r • (v' - v)) = fun x => V v x + r * ((ρ * β) * B u x) := by
    intro r; funext x
    rw [e, smul_smul, hV]; ring
  have key := path (V := V v) (B := fun x => (ρ * β) * B u x) (F := F) (cV v) (ccm _ (cB u)) cF
    (M := (ρ * β) * M) fun r h0 h1 => by
      rw [← e1, Cv_smul, abs_mul, abs_of_nonneg (mul_nonneg hρ0 hβ)]
      refine mul_le_mul_of_nonneg_left (hM _ _ ?_ hu) (mul_nonneg hρ0 hβ)
      have : v + r • (v' - v) = (1 - r) • v + r • v' := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg v, norm_nonneg v']
  rw [← e1, one_smul, add_sub_cancel] at key
  refine key.trans (le_of_eq (by ring))

/-- The loop sum along the plaquette `p0`. -/
def yy (N : Net I P) (β : ℝ) (T0 : I → I → ℝ) (m : P → ℝ) (x : I → I → ℝ) (p0 : P) : ℝ :=
  (∑ e ∈ (N.out (N.b p0)).erase (p0, true),
      (m e.1 * T0 (N.tgt e) (N.c p0) + β * x (N.tgt e) (N.c p0))) / 4
    + β * (∑ e ∈ N.out (N.b p0), T0 (N.tgt e) (N.c p0)) * (KK N β T0 m x (N.b p0) / 24)

/-- The joint exponent of the D-link `i` and the B- and C-links. -/
def Jp (T : Tri I P) (d : P → I) (β : ℝ) (i : I) (q : P → ℍ[ℝ]) (x : I → S2) : ℝ :=
  T.pot β (upq d i (qt (x i)) q) x

theorem continuous_Jp (h : T.Ok) (d : P → I) (β : ℝ) (i : I) (q : P → ℍ[ℝ]) :
    Continuous (Jp T d β i q) := by
  have cq := continuous_qt
  unfold Jp Tri.pot
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  have h1 : Continuous fun x : I → S2 => qt (x (T.b p)) := by fun_prop
  have h2 : Continuous fun x : I → S2 => T.N p (qt (x (T.c p))) (upq d i (qt (x i)) q p) := by
    have h3 : Continuous fun x : I → S2 => (qt (x (T.c p)), upq d i (qt (x i)) q p) := by
      unfold upq; split_ifs <;> fun_prop
    exact (h.bil p).cont.comp h3
  fun_prop

section infl

variable (h : T.Ok) {d : P → I} (hd : ∀ p, d p ∉ T.act) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β * 6 / 4 < 1)
  (hdeg : ∀ i, ((nt h).out i).card ≤ 6) {T0 : I → I → ℝ} (hT : TOK (nt h) β T0)
  {x : I → I → I → ℝ} (hx : ∀ k i j, 0 ≤ x k i j) (hC : ∀ k, CC (nt h) β (mk d k) (x k))
include hd hβ hβ1 hdeg hT hx hC

omit hd hdeg hT hx in
/-- Means of a bilinear form. -/
theorem bf_move {k : I} {q : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1) (i j : I) {O : Op} (hO : ‖O‖ ≤ 1)
    {v v' : ℍ[ℝ]} (hv : ‖v‖ ≤ 1) (hv' : ‖v'‖ ≤ 1) :
    |Ex (T.pot β (upq d k v' q)) (bf i j O) - Ex (T.pot β (upq d k v q)) (bf i j O)|
      ≤ β * x k i j * ‖v' - v‖ :=
  move_d (V := fun v => T.pot β (upq d k v q)) (B := fun u => (nt h).En (Lk h d k u)) hβ
    (fun v => h.continuous_pot β _) (fun u => continuous_En _ _) (fun v u r y => pot_upq h d β k v u r q y)
    (continuous_bf i j O) (fun v u hv hu => by
      rw [pot_En h]
      have := (hC k).any (norm_cA h hβ (upq_le (d := d) (k := k) hv hq)) (norm_Lk h d k hu) i j hO
      rwa [one_mul] at this) hv hv'

theorem yy_nn (k : I) (p0 : P) : 0 ≤ yy (nt h) β T0 (mk d k) (x k) p0 := by
  have hT' := hT.nn
  have hK := KK_nn (N := nt h) hβ hβ1 hdeg hT (mk_nn d k) (hx k) ((nt h).b p0)
  have a1 : 0 ≤ ∑ e ∈ (nt h).out ((nt h).b p0), T0 ((nt h).tgt e) ((nt h).c p0) :=
    Finset.sum_nonneg fun e _ => hT' _ _
  have a2 : 0 ≤ ∑ e ∈ ((nt h).out ((nt h).b p0)).erase (p0, true),
      (mk d k e.1 * T0 ((nt h).tgt e) ((nt h).c p0) + β * x k ((nt h).tgt e) ((nt h).c p0)) :=
    Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (mk_nn _ _ _) (hT' _ _)) (mul_nonneg hβ (hx _ _ _))
  unfold yy; positivity

omit hd in
/-- Covariance of the couplings of two D-links. -/
theorem cov_dd {i k : I} (hik : i ≠ k) {q : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1) {v u u' : ℍ[ℝ]}
    (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) :
    |Cv (T.pot β (upq d i v q)) ((nt h).En (Lk h d k u')) ((nt h).En (Lk h d i u))|
      ≤ ∑ p, mk d i p * yy (nt h) β T0 (mk d k) (x k) p := by
  rw [Cv_comm, pot_En h]
  have e : (nt h).En (Lk h d i u)
      = fun y => ∑ p, bf ((nt h).b p) ((nt h).c p) (Lk h d i u p) y := rfl
  rw [e, Cv_sum _ (continuous_En _ _) (fun p => continuous_bf _ _ _) (continuous_En _ _)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  unfold mk
  split_ifs with hp
  · have hL : Lk h d i u p = opR (h.bil p) u := if_pos hp
    rw [hL, one_mul]
    have := CC_edge (N := nt h) hβ hβ1 hdeg hT (mk_nn d k) (hx k) (hC k)
      (norm_cA h hβ (upq_le (d := d) (k := i) hv hq)) (norm_Lk h d k hu') (p0 := p)
      (if_neg (fun e => hik (hp.symm.trans e))) (O := opR (h.bil p) u) (M := 1)
      (k := β * ⟪u, v⟫_ℝ) ((norm_opR _ _).trans hu) (fun s => by
        unfold cA
        rw [ContinuousLinearMap.smul_apply, inner_smul_right, opR_apply, opR_apply, BiN.inner (h.bil p),
          norm_qt]
        unfold upq; rw [if_pos hp]; ring)
    rw [one_mul] at this
    exact this
  · have hL : Lk h d i u p = 0 := if_neg hp
    rw [hL, zero_mul]
    have : bf ((nt h).b p) ((nt h).c p) (0 : Op) = fun _ : I → S2 => (0 : ℝ) := by
      funext y; simp [bf]
    rw [this]
    unfold Cv
    simp only [zero_mul]
    rw [Ex_const (continuous_En _ _)]; simp

/-- **Influence of the D-link `k` on the D-link `i`.** -/
theorem infl {i k : I} (hi : i ∉ T.act) (hik : i ≠ k) {q : P → ℍ[ℝ]} (hq : ∀ p, ‖q p‖ ≤ 1) {f : S2 → ℝ}
    (cf : Continuous f) {a : ℝ} (ha : 0 ≤ a) (hf : ∀ s t, |f s - f t| ≤ a * dq s t) {v v' : ℍ[ℝ]}
    (hv : ‖v‖ ≤ 1) (hv' : ‖v'‖ ≤ 1) :
    |Ex (Jp T d β i (upq d k v' q)) (fun y => f (y i)) - Ex (Jp T d β i (upq d k v q)) (fun y => f (y i))|
      ≤ a * (β ^ 2 * ∑ p, mk d i p * yy (nt h) β T0 (mk d k) (x k) p) * ‖v' - v‖ := by
  set Y := ∑ p, mk d i p * yy (nt h) β T0 (mk d k) (x k) p with hY
  have cF : Continuous fun y : I → S2 => f (y i) := by fun_prop
  refine (move_d (V := fun v => Jp T d β i (upq d k v q)) (B := fun u => (nt h).En (Lk h d k u)) hβ
    (fun v => continuous_Jp h d β i _) (fun u => continuous_En _ _) (fun v u r y => ?_) cF
    (M := a * (β * Y)) (fun v u hv hu => ?_) hv hv').trans (le_of_eq (by ring))
  · unfold Jp
    rw [upq_comm hik, upq_comm hik, pot_upq h]
  · set V := Jp T d β i (upq d k v q) with hVd
    have cV : Continuous V := continuous_Jp h d β i _
    set B := (nt h).En (Lk h d k u) with hB
    have cB : Continuous B := continuous_En _ _
    set g : S2 → ℝ := fun s => Ex (T.pot β (upq d i (qt s) (upq d k v q))) B with hg
    have hbn : ∀ p, T.b p ∉ T.actᶜ := fun p => by simpa using T.b_act p
    have hcn : ∀ p, T.c p ∉ T.actᶜ := fun p => by simpa using T.c_act p
    have hG : ∀ z, Cx V B T.actᶜ z = g (z i) := by
      intro z
      unfold Cx
      congr 1
      · funext y
        simp only [hVd]
        unfold Jp
        rw [pw_mem (by simpa using hi)]
        unfold Tri.pot
        simp only [pw_notMem (hbn _), pw_notMem (hcn _)]
      · funext y
        simp only [hB]
        unfold Net.En
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [show (nt h).b p = T.b p from rfl, show (nt h).c p = T.c p from rfl, pw_notMem (hbn p),
          pw_notMem (hcn p)]
    have cg : Continuous g := by
      have h1 := continuous_Cx cV cB T.actᶜ
      have h2 : g = fun s => Cx V B T.actᶜ (fun _ => s) := by funext s; rw [hG]
      rw [h2]; exact h1.comp (continuous_pi fun _ => continuous_id)
    have hgl : ∀ s t, |g s - g t| ≤ (β * Y) * dq s t := by
      intro s t
      exact move_d (V := fun w => T.pot β (upq d i w (upq d k v q)))
        (B := fun u => (nt h).En (Lk h d i u)) hβ (fun v => h.continuous_pot β _)
        (fun u => continuous_En _ _) (fun v u r y => pot_upq h d β i v u r _ y) cB
        (fun w u' hw hu' => cov_dd h hβ hβ1 hdeg hT hx hC hik (upq_le hv hq) hw hu' hu)
        (norm_qt t).le (norm_qt s).le
    have e : Cv V (fun y => f (y i)) B = Cv V (fun y => f (y i)) fun y => g (y i) := by
      unfold Cv
      rw [Ex_tower_mul cV cB cF T.actᶜ (fun z y => by rw [pw_mem (by simpa using hi)]),
        Ex_tower cV cB T.actᶜ, show Cx V B T.actᶜ = fun y => g (y i) from funext hG]
    change |Cv V (fun y => f (y i)) B| ≤ _
    rw [e]
    exact Cv_lip cV cf cg ha hf hgl

end infl

end YangMills.TrackBK
