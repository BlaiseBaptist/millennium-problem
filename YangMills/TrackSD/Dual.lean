import YangMills.TrackSD.Gibbs

/-!
# Track SD (4): comparison of two Gibbs means by duality

`Sys V φ C`: under `e^V` the link `i` has the law `∝ e^{⟨φ i x, ·⟩}`, and `C i j` bounds the influence
of the link `j` on the link `i`. For two such systems whose fields differ by at most `4 ε i`, and `F`
with Lipschitz constants `δ`:
* `Sys.dual`: `|E F - E' F| ≤ Σ ε u` for every `u ≥ 0` with `u ≥ δ + Cᵀ u`;
* `Sys.primal`: `|E F - E' F| ≤ Σ δ v` for every `v` with `v ≥ ε + C v`, if the row sums of `C` are
  below 1.
The first form keeps track of where the change enters, which is what the block estimate needs.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSD

open TrackD Dob

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A Gibbs system whose one-link laws are exponential, with influence matrix `C`. -/
structure Sys (V : (I → S2) → ℝ) (φ : I → (I → S2) → ℍ[ℝ]) (C : I → I → ℝ) : Prop where
  cV : Continuous V
  cφ : ∀ i, Continuous (φ i)
  indep : ∀ i x s, φ i (update x i s) = φ i x
  split : ∀ i, ∃ k : (I → S2) → ℝ, ∀ x s, V (update x i s) = k x + ⟪φ i x, qt s⟫_ℝ
  infl : ∀ i x j t, 1 / 4 * ‖φ i (update x j t) - φ i x‖ ≤ C i j * dq t (x j)
  nn : ∀ i j, 0 ≤ C i j

theorem Sys.site {V : (I → S2) → ℝ} {φ : I → (I → S2) → ℍ[ℝ]} {C : I → I → ℝ} (h : Sys V φ C)
    {F : (I → S2) → ℝ} (cF : Continuous F) (i : I) : Ex V F = Ex V (Rs (φ i) i F) := by
  obtain ⟨k, hk⟩ := h.split i
  exact Ex_site h.cV cF (h.cφ i) (h.indep i) hk

theorem lip_site {F : (I → S2) → ℝ} {δ : I → ℝ} (hF : LipBound dq F δ) (x : I → S2) (i : I)
    (s s' : S2) : |F (update x i s) - F (update x i s')| ≤ δ i * dq s s' := by
  have := hF (update x i s') i s
  rwa [update_idem, update_self] at this

theorem Sys.lip_Rs {V : (I → S2) → ℝ} {φ : I → (I → S2) → ℍ[ℝ]} {C : I → I → ℝ} (h : Sys V φ C)
    {F : (I → S2) → ℝ} (cF : Continuous F) {δ : I → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hF : LipBound dq F δ)
    (i : I) : LipBound dq (Rs (φ i) i F) fun j => if j = i then 0 else δ j + δ i * C i j := by
  intro x j t
  by_cases hj : j = i
  · subst hj
    have : Rs (φ j) j F (update x j t) = Rs (φ j) j F x := by
      unfold Rs; simp only [h.indep, update_idem]
    rw [this]; simp
  · beta_reduce
    rw [if_neg hj]
    unfold Rs
    have c1 : ∀ y, Continuous fun s => F (update y i s) := fun y =>
      cF.comp (continuous_const.update i continuous_id)
    have a1 := sm_sens (hδ i) (lip_site hF (update x j t) i) (φ i x) (φ i (update x j t))
    have a2 := h.infl i x j t
    have a3 : |sm (φ i x) (fun s => F (update (update x j t) i s))
        - sm (φ i x) (fun s => F (update x i s))| ≤ δ j * dq t (x j) := by
      have cd : Continuous fun s => F (update (update x j t) i s) - F (update x i s) :=
        (c1 _).sub (c1 _)
      have e : sm (φ i x) (fun s => F (update (update x j t) i s))
          = sm (φ i x) (fun s => F (update (update x j t) i s) - F (update x i s))
            + sm (φ i x) (fun s => F (update x i s)) := by
        rw [← sm_add cd (c1 _)]; simp
      rw [e, add_sub_cancel_right]
      refine sm_abs_le cd fun s => ?_
      have := hF (update x i s) j t
      rwa [update_comm (Ne.symm hj), update_of_ne hj] at this
    have := abs_sub_le (sm (φ i (update x j t)) (fun s => F (update (update x j t) i s)))
      (sm (φ i x) (fun s => F (update (update x j t) i s))) (sm (φ i x) (fun s => F (update x i s)))
    have := mul_le_mul_of_nonneg_left a2 (hδ i)
    nlinarith

/-- **Comparison, dual form.** -/
theorem Sys.dual {V V' : (I → S2) → ℝ} {φ φ' : I → (I → S2) → ℍ[ℝ]} {C C' : I → I → ℝ}
    (h : Sys V φ C) (h' : Sys V' φ' C') {ε : I → ℝ}
    (hε : ∀ i x, 1 / 4 * ‖φ i x - φ' i x‖ ≤ ε i) {F : (I → S2) → ℝ} (cF : Continuous F)
    {δ u : I → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hF : LipBound dq F δ) (hu : ∀ i, 0 ≤ u i)
    (hu1 : ∀ j, δ j + ∑ i, u i * C i j ≤ u j) :
    |Ex V F - Ex V' F| ≤ ∑ i, ε i * u i := by
  apply le_of_forall_pos_le_add
  intro η' hη'
  obtain ⟨η, hη, hη1⟩ : ∃ η : ℝ, 0 < η ∧ 2 * (Fintype.card I * (η * 2)) ≤ η' := by
    refine ⟨η' / (4 * (Fintype.card I + 1)), by positivity, ?_⟩
    have hc : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
    rw [show 2 * ((Fintype.card I : ℝ) * (η' / (4 * (Fintype.card I + 1)) * 2))
      = η' * (Fintype.card I / (Fintype.card I + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right hη'.le (div_le_one_of_le₀ (by linarith) (by linarith))
  have hε0 : ∀ i, 0 ≤ ε i := fun i =>
    (mul_nonneg (by norm_num) (norm_nonneg _)).trans (hε i fun _ => 1)
  have small : ∀ (F : (I → S2) → ℝ) (δ u : I → ℝ), Continuous F → LipBound dq F δ →
      (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ δ i) → (∀ i, δ i ≤ η) → |Ex V F - Ex V' F| ≤ ∑ i, ε i * u i + η' := by
    intro F δ u cF hF hu hδ hs
    let x0 : I → S2 := fun _ => 1
    have b : ∀ x, |F x - F x0| ≤ Fintype.card I * (η * 2) := by
      intro x
      refine (lip_tele hF x x0).trans ?_
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        mul_le_mul (hs i) (dq_le_two _ _) (dq_nonneg _ _) hη.le
    have cd : Continuous fun x => F x - F x0 := cF.sub continuous_const
    have b1 := Ex_abs_le h.cV cd b
    have b2 := Ex_abs_le h'.cV cd b
    rw [Ex_sub h.cV cF continuous_const, Ex_const h.cV] at b1
    rw [Ex_sub h'.cV cF continuous_const, Ex_const h'.cV] at b2
    have hn : 0 ≤ ∑ i, ε i * u i := Finset.sum_nonneg fun i _ => mul_nonneg (hε0 i) (hu i)
    rw [abs_le] at b1 b2 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have key : ∀ n : ℕ, ∀ (F : (I → S2) → ℝ) (δ u : I → ℝ), Continuous F → (∀ i, 0 ≤ δ i) →
      LipBound dq F δ → (∀ i, 0 ≤ u i) → (∀ j, δ j + ∑ i, u i * C i j ≤ u j) →
      ∑ i, u i ≤ n * η → |Ex V F - Ex V' F| ≤ ∑ i, ε i * u i + η' := by
    intro n
    induction n with
    | zero =>
      intro F δ u cF hδ hF hu hu1 hs
      refine small F δ u cF hF hu hδ fun i => ?_
      have h1 := Finset.single_le_sum (fun i _ => hu i) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ k, u k * C k i := Finset.sum_nonneg fun k _ => mul_nonneg (hu k) (h.nn k i)
      have h3 := hu1 i
      simp only [Nat.cast_zero, zero_mul] at hs
      linarith
    | succ n ih =>
      intro F δ u cF hδ hF hu hu1 hs
      by_cases hsm : ∀ i, δ i ≤ η
      · exact small F δ u cF hF hu hδ hsm
      push Not at hsm
      obtain ⟨i, hi⟩ := hsm
      have hsub : ∀ j, ∑ k, (u k - if k = i then δ i else 0) * C k j
          = ∑ k, u k * C k j - δ i * C i j := by
        intro j
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      have hui : δ i ≤ u i := by
        have : 0 ≤ ∑ k, u k * C k i := Finset.sum_nonneg fun k _ => mul_nonneg (hu k) (h.nn k i)
        linarith [hu1 i]
      have h1 := ih (Rs (φ i) i F) (fun j => if j = i then 0 else δ j + δ i * C i j)
        (fun j => u j - if j = i then δ i else 0) (continuous_Rs (h.cφ i) i cF)
        (fun j => by
          split_ifs
          · exact le_rfl
          · exact add_nonneg (hδ j) (mul_nonneg (hδ i) (h.nn i j)))
        (h.lip_Rs cF hδ hF i)
        (fun j => by
          split_ifs with hj
          · subst hj; linarith
          · linarith [hu j])
        (fun j => by
          rw [hsub j]
          have h3 := hu1 j
          have h4 := mul_nonneg (hδ i) (h.nn i j)
          split_ifs with hj
          · subst hj; linarith
          · linarith)
        (by
          simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          push_cast at hs; linarith)
      have h2 : |Ex V' (Rs (φ i) i F) - Ex V' (Rs (φ' i) i F)| ≤ ε i * δ i := by
        rw [← Ex_sub h'.cV (continuous_Rs (h.cφ i) i cF) (continuous_Rs (h'.cφ i) i cF)]
        refine Ex_abs_le h'.cV ((continuous_Rs (h.cφ i) i cF).sub (continuous_Rs (h'.cφ i) i cF))
          fun x => ?_
        have := sm_sens (hδ i) (lip_site hF x i) (φ' i x) (φ i x)
        have h3 := mul_le_mul_of_nonneg_left (hε i x) (hδ i)
        unfold Rs; linarith
      have e : ∑ k, ε k * (u k - if k = i then δ i else 0) = ∑ k, ε k * u k - ε i * δ i := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      rw [e] at h1
      rw [h.site cF i, h'.site cF i]
      have := abs_sub_le (Ex V (Rs (φ i) i F)) (Ex V' (Rs (φ i) i F)) (Ex V' (Rs (φ' i) i F))
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((∑ i, u i) / η)
  exact key n F δ u cF hδ hF hu hu1 ((div_le_iff₀ hη).1 hn)

/-- Solution of `u = δ + Cᵀ u` when the row sums of `C` are below 1. -/
theorem exists_dual {C : I → I → ℝ} (hC : ∀ i j, 0 ≤ C i j) {θ : ℝ} (hθ : θ < 1)
    (hr : ∀ i, ∑ j, C i j ≤ θ) {δ : I → ℝ} (hδ : ∀ i, 0 ≤ δ i) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧ ∀ j, u j = δ j + ∑ i, u i * C i j := by
  -- a nonnegative vector with `n ≤ Cᵀ n` vanishes
  have van : ∀ n : I → ℝ, (∀ i, 0 ≤ n i) → (∀ j, n j ≤ ∑ i, n i * C i j) → ∀ i, n i = 0 := by
    intro n hn h
    have h1 : ∑ j, n j ≤ θ * ∑ i, n i := by
      calc ∑ j, n j ≤ ∑ j, ∑ i, n i * C i j := Finset.sum_le_sum fun j _ => h j
        _ = ∑ i, n i * ∑ j, C i j := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
        _ ≤ ∑ i, n i * θ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (hn i)
        _ = _ := by rw [← Finset.sum_mul, mul_comm]
    have h2 : 0 ≤ ∑ i, n i := Finset.sum_nonneg fun i _ => hn i
    have h3 : ∑ i, n i = 0 := by nlinarith
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hn i).1 h3 i (Finset.mem_univ i)
  let T : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun u j => u j - ∑ i, u i * C i j
      map_add' := fun u v => by
        funext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun r u => by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum, mul_assoc] }
  have hinj : Injective T := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hu' : ∀ j, u j = ∑ i, u i * C i j := fun j => sub_eq_zero.1 (congrFun hu j)
    have := van (fun i => |u i|) (fun i => abs_nonneg _) fun j => by
      conv_lhs => rw [hu' j]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hC i j)]
    funext i; exact abs_eq_zero.1 (this i)
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.1 hinj) δ
  have hu' : ∀ j, u j = δ j + ∑ i, u i * C i j := fun j => by
    have : u j - ∑ i, u i * C i j = δ j := congrFun hu j
    linarith
  refine ⟨u, fun i => ?_, hu'⟩
  have := van (fun i => max (-u i) 0) (fun i => le_max_right _ _) fun j => by
    have h1 : ∑ i, -(max (-u i) 0 * C i j) ≤ ∑ i, u i * C i j := Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_right (le_max_left (-u i) 0) (hC i j); linarith
    rw [Finset.sum_neg_distrib] at h1
    refine max_le ?_ (Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (hC i j))
    have := hu' j; have := hδ j; linarith
  have h1 := le_max_left (-u i) 0
  rw [this i] at h1; linarith

/-- **Comparison, primal form.** -/
theorem Sys.primal {V V' : (I → S2) → ℝ} {φ φ' : I → (I → S2) → ℍ[ℝ]} {C C' : I → I → ℝ}
    (h : Sys V φ C) (h' : Sys V' φ' C') {ε : I → ℝ}
    (hε : ∀ i x, 1 / 4 * ‖φ i x - φ' i x‖ ≤ ε i) {θ : ℝ} (hθ : θ < 1) (hr : ∀ i, ∑ j, C i j ≤ θ)
    {F : (I → S2) → ℝ} (cF : Continuous F)
    {δ v : I → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hF : LipBound dq F δ)
    (hv : ∀ i, ε i + ∑ j, C i j * v j ≤ v i) :
    |Ex V F - Ex V' F| ≤ ∑ i, δ i * v i := by
  obtain ⟨u, hu, hu1⟩ := exists_dual h.nn hθ hr hδ
  refine (h.dual h' hε cF hδ hF hu fun j => (hu1 j).ge).trans ?_
  have e1 : ∑ j, δ j * v j = ∑ i, (v i - ∑ j, C i j * v j) * u i := by
    have : ∀ j, δ j * v j = v j * u j - ∑ i, u i * C i j * v j := fun j => by
      rw [← Finset.sum_mul, show v j * u j = (δ j + ∑ i, u i * C i j) * v j by rw [← hu1 j]; ring]; ring
    simp only [this, Finset.sum_sub_distrib, sub_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [hv i]) (hu i)

end YangMills.TrackSD
