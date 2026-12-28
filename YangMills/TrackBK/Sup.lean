import YangMills.TrackBK.Model

/-!
# Track BK (3): from a supersolution to bounds for all couplings

`mean_bound`: if `T i i = 1` and `β/4 Σ_{e : i → k} T k j ≤ T i j` for `i ≠ j`, then
`|E ⟨x_i, O x_j⟩| ≤ ‖O‖ T i j` for all couplings of norm at most `β`.

`CC β m x`: covariances with `Σ_p ⟨x, M_p x⟩`, `‖M_p‖ ≤ m p`, are at most `x i j`, and shrink with the
coupling at `i`. `CC_step`: `x` may be replaced by `nx β T m x`, which is affine in `(m, x)`.
`CC_family`: for a family of `m k` the weighted sum of the bounds is controlled by a supersolution.
`CC_edge`: the sharper bound for a bilinear form along a plaquette `p0` that is not in `M`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackBK

open TrackD TrackSD Dob

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] {N : Net I P}

theorem flip_bf (t j : I) (L O : Op) :
    (fun x : I → S2 => ⟪O (qt (x j)), L (qt (x t))⟫_ℝ) = bf t j (L.adjoint.comp O) := by
  funext x
  simp only [bf, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

theorem norm_flip {L O : Op} {a M : ℝ} (hL : ‖L‖ ≤ a) (hO : ‖O‖ ≤ M) : ‖L.adjoint.comp O‖ ≤ a * M := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint L]
  exact mul_le_mul hL hO (norm_nonneg _) ((norm_nonneg _).trans hL)

/-- Bound for the couplings, with a factor `s` at the link `i`. -/
def Bd (N : Net I P) (m : P → ℝ) (i : I) (s : ℝ) (A : P → Op) : Prop :=
  (∀ p, ‖A p‖ ≤ m p) ∧ ∀ p, N.at p i → ‖A p‖ ≤ s * m p

theorem Bd.sc {m : P → ℝ} {i : I} {s : ℝ} {A : P → Op} (h : Bd N m i s A) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1) : Bd N m i (r * s) (N.sc i r A) := by
  have key : ∀ p, N.at p i → ‖N.sc i r A p‖ = r * ‖A p‖ := fun p hp => by
    unfold Net.sc; rw [if_pos hp, norm_smul, Real.norm_of_nonneg h0]
  refine ⟨fun p => ?_, fun p hp => ?_⟩
  · by_cases hp : N.at p i
    · rw [key p hp]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (h.1 p)
    · unfold Net.sc; rw [if_neg hp]; exact h.1 p
  · rw [key p hp, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.2 p hp) h0

theorem Bd.one {m : P → ℝ} {i : I} {A : P → Op} (h : ∀ p, ‖A p‖ ≤ m p) : Bd N m i 1 A :=
  ⟨h, fun p _ => by rw [one_mul]; exact h p⟩

theorem Bd.dr {m : P → ℝ} {i : I} {s : ℝ} {A : P → Op} (h : Bd N m i s A) {e : P × Bool}
    (he : e ∈ N.out i) : ‖dr A e‖ ≤ s * m e.1 := by
  rw [norm_dr]; exact h.2 _ (N.at_out he)

/-- The supersolution for means. -/
structure TOK (N : Net I P) (β : ℝ) (T : I → I → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ T i j
  diag : ∀ i, T i i = 1
  step : ∀ i j, i ≠ j → β / 4 * ∑ e ∈ N.out i, T (N.tgt e) j ≤ T i j

section mean

variable {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β * 6 / 4 < 1) (hdeg : ∀ i, (N.out i).card ≤ 6)
  {T : I → I → ℝ} (hT : TOK N β T)
include hβ hβ1 hdeg hT

theorem mean_bound {A : P → Op} (hA : ∀ p, ‖A p‖ ≤ β) (i j : I) {O : Op} {M : ℝ} (hO : ‖O‖ ≤ M) :
    |Ex (N.En A) (bf i j O)| ≤ M * T i j := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hO
  have key : ∀ n : ℕ, ∀ A : P → Op, (∀ p, ‖A p‖ ≤ β) → ∀ (i j : I) (O : Op) (M : ℝ), ‖O‖ ≤ M →
      |Ex (N.En A) (bf i j O)| ≤ M * (T i j + (β * 6 / 4) ^ n) := by
    intro n
    induction n with
    | zero =>
      intro A _ i j O M hO
      refine (Ex_abs_le (continuous_En N A) (continuous_bf i j O) (abs_bf_le i j O)).trans ?_
      have h0 : 0 ≤ M := (norm_nonneg _).trans hO
      have := mul_nonneg h0 (hT.nn i j)
      rw [pow_zero, mul_add]; linarith
    | succ n ih =>
      intro A hA i j O M hO
      have h0 : 0 ≤ M := (norm_nonneg _).trans hO
      have hp : 0 ≤ (β * 6 / 4) ^ (n + 1) := by positivity
      by_cases hij : i = j
      · subst hij
        refine (Ex_abs_le (continuous_En N A) (continuous_bf i i O) (abs_bf_le i i O)).trans ?_
        rw [hT.diag]; nlinarith
      have h1 := mean_step (N := N) (A := A) hij (O := O)
        (B := fun e => β * M * (T (N.tgt e) j + (β * 6 / 4) ^ n)) (fun r r0 r1 e he => by
          rw [flip_bf]
          refine ih _ ((Bd.one (i := i) hA).sc r0 r1).1 _ _ _ _ (norm_flip ?_ hO)
          rw [norm_dr]; exact hA _)
      refine h1.trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have h2 := hT.step i j hij
      have h3 : ((N.out i).card : ℝ) ≤ 6 := by exact_mod_cast hdeg i
      have h4 : ((N.out i).card : ℝ) * (β * 6 / 4) ^ n ≤ 6 * (β * 6 / 4) ^ n :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      calc _ = M * (β / 4 * ∑ e ∈ N.out i, T (N.tgt e) j
            + β / 4 * ((N.out i).card * (β * 6 / 4) ^ n)) := by ring
        _ ≤ M * (T i j + β / 4 * (6 * (β * 6 / 4) ^ n)) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  have lim : Filter.Tendsto (fun n : ℕ => M * (T i j + (β * 6 / 4) ^ n)) Filter.atTop
      (nhds (M * (T i j + 0))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hβ1).const_add _).const_mul _
  rw [add_zero] at lim
  exact ge_of_tendsto' lim fun n => key n A hA i j O M hO

/-- The same with a factor `s` for weak couplings at `i`. -/
theorem mean_scaled {A : P → Op} {i j : I} (hij : i ≠ j) {s : ℝ} (hs : 0 ≤ s)
    (hA : Bd N (fun _ => β) i s A) {O : Op} {M : ℝ} (hO : ‖O‖ ≤ M) :
    |Ex (N.En A) (bf i j O)| ≤ M * (s * T i j) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hO
  have h1 := mean_step (N := N) (A := A) hij (O := O) (B := fun e => s * β * M * T (N.tgt e) j)
    (fun r r0 r1 e he => by
      rw [flip_bf]
      exact mean_bound hβ hβ1 hdeg hT (hA.sc r0 r1).1 _ _ (norm_flip (hA.dr he) hO))
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  calc _ = M * s * (β / 4 * ∑ e ∈ N.out i, T (N.tgt e) j) := by ring
    _ ≤ M * s * T i j := mul_le_mul_of_nonneg_left (hT.step i j hij) (mul_nonneg hM hs)
    _ = _ := by ring

end mean

/-! ### Covariances -/

/-- Speed of the mean energy when the radius at `i` moves. -/
def KK (N : Net I P) (β : ℝ) (T : I → I → ℝ) (m : P → ℝ) (x : I → I → ℝ) (i : I) : ℝ :=
  ∑ e ∈ N.out i, (m e.1 * T i (N.tgt e) + β * x i (N.tgt e))

/-- The new bound after one step. -/
def nx (N : Net I P) (β : ℝ) (T : I → I → ℝ) (m : P → ℝ) (x : I → I → ℝ) (i j : I) : ℝ :=
  if i = j then KK N β T m x i / 3 + β / 48 * (∑ e ∈ N.out i, T i (N.tgt e)) * KK N β T m x i
  else (∑ e ∈ N.out i, (m e.1 * T (N.tgt e) j + β * x (N.tgt e) j)) / 4
    + β * (∑ e ∈ N.out i, T (N.tgt e) j) * (KK N β T m x i / 24)

/-- `x` bounds the covariances with every `Σ ⟨x, M_p x⟩`, `‖M_p‖ ≤ m p`. -/
def CC (N : Net I P) (β : ℝ) (m : P → ℝ) (x : I → I → ℝ) : Prop :=
  ∀ A L : P → Op, (∀ p, ‖A p‖ ≤ β) → (∀ p, ‖L p‖ ≤ m p) →
    (∀ i j s O M, i ≠ j → 0 ≤ s → s ≤ 1 → Bd N (fun _ => β) i s A → Bd N m i s L → ‖O‖ ≤ M →
      |Cv (N.En A) (bf i j O) (N.En L)| ≤ M * (s * x i j)) ∧
    ∀ i O M, ‖O‖ ≤ M → |Cv (N.En A) (bf i i O) (N.En L)| ≤ M * x i i

theorem CC.any {β : ℝ} {m : P → ℝ} {x : I → I → ℝ} (h : CC N β m x) {A L : P → Op}
    (hA : ∀ p, ‖A p‖ ≤ β) (hL : ∀ p, ‖L p‖ ≤ m p) (i j : I) {O : Op} {M : ℝ} (hO : ‖O‖ ≤ M) :
    |Cv (N.En A) (bf i j O) (N.En L)| ≤ M * x i j := by
  by_cases hij : i = j
  · subst hij; exact (h A L hA hL).2 i O M hO
  · have := (h A L hA hL).1 i j 1 O M hij zero_le_one le_rfl (Bd.one hA) (Bd.one hL) hO
    rwa [one_mul] at this

theorem abs_En_le (L : P → Op) {m : P → ℝ} (hL : ∀ p, ‖L p‖ ≤ m p) (x : I → S2) :
    |N.En L x| ≤ ∑ p, m p :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun p _ => (abs_bf_le (N.b p) (N.c p) (L p) x).trans (hL p))

section cov

variable {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β * 6 / 4 < 1) (hdeg : ∀ i, (N.out i).card ≤ 6)
  {T : I → I → ℝ} (hT : TOK N β T) {m : P → ℝ} (hm : ∀ p, 0 ≤ m p)
include hβ hβ1 hdeg hT hm

/-- First, crude bound. -/
theorem CC_base : CC N β m fun i j => if i = j then 2 * ∑ p, m p else
    (∑ e ∈ N.out i, (m e.1 * T (N.tgt e) j + β * (2 * ∑ p, m p))) / 4
      + β * (∑ e ∈ N.out i, T (N.tgt e) j) * (2 * (∑ p, m p) / 4) := by
  intro A L hA hL
  set R := ∑ p, m p with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun p _ => hm p
  have crude : ∀ A L : P → Op, (∀ p, ‖L p‖ ≤ m p) → ∀ i j O M, ‖O‖ ≤ M →
      |Cv (N.En A) (bf i j O) (N.En L)| ≤ M * (2 * R) := by
    intro A L hL i j O M hO
    refine (Cv_abs_le (continuous_En N A) (continuous_bf i j O) (continuous_En N L) (abs_bf_le i j O)
      (abs_En_le L hL)).trans ?_
    have := mul_le_mul_of_nonneg_right hO hR0
    linarith
  refine ⟨fun i j s O M hij hs hs1 bA bL hO => ?_, fun i O M hO => ?_⟩
  · have hM : 0 ≤ M := (norm_nonneg _).trans hO
    beta_reduce; rw [if_neg hij]
    have h1 := cov_step (N := N) (A := A) (M := L) hij (O := O)
      (a := fun e => s * m e.1 * M * T (N.tgt e) j) (c := fun e => s * β * M * (2 * R))
      (B := fun e => s * β * M * T (N.tgt e) j) (D := 2 * R) (K := 0)
      (fun r r0 r1 e he => by
        rw [flip_bf]
        exact mean_bound hβ hβ1 hdeg hT (bA.sc r0 r1).1 _ _ (norm_flip (bL.dr he) hO))
      (fun r r0 r1 e he => by
        rw [flip_bf]
        exact crude _ _ (bL.sc r0 r1).1 _ _ _ _ (norm_flip (bA.dr he) hO))
      (fun r r0 r1 e he => by
        rw [flip_bf]
        exact mean_bound hβ hβ1 hdeg hT (bA.sc r0 r1).1 _ _ (norm_flip (bA.dr he) hO))
      (fun r r0 r1 => by
        have a1 := Ex_abs_le (continuous_En N (N.sc i r A)) (continuous_En N _)
          (abs_En_le (N := N) _ (bL.sc r0 r1).1)
        have a2 := Ex_abs_le (continuous_En N A) (continuous_En N _) (abs_En_le (N := N) _ hL)
        refine (abs_sub _ _).trans ?_
        rw [zero_mul, add_zero]; linarith)
    refine h1.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, mul_add,
      add_div, zero_div, add_zero]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun e _ => by ring
    · exact Finset.sum_congr rfl fun e _ => by ring
  · beta_reduce; rw [if_pos rfl]; exact crude A L hL i i O M hO

/-- The mean energy moves by at most `s K (1 - r²)/2`. -/
theorem move_le {x : I → I → ℝ} (hC : CC N β m x) {A L : P → Op} {i : I} {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (bA : Bd N (fun _ => β) i s A) (bL : Bd N m i s L) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    |Ex (N.En (N.sc i r A)) (N.En (N.sc i r L)) - Ex (N.En A) (N.En L)|
      ≤ s * KK N β T m x i * ((1 - r ^ 2) / 2) := by
  refine mean_move (fun r r0 r1 => ?_) r0 r1
  unfold KK
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  have hne : i ≠ N.tgt e := fun h => N.ne e (h.symm.trans (N.mem_out.1 he).symm)
  have hrs : 0 ≤ r * s := mul_nonneg r0 hs
  have hrs1 : r * s ≤ r := mul_le_of_le_one_right r0 hs1
  have a1 := mean_scaled hβ hβ1 hdeg hT hne hrs (bA.sc r0 r1) (bL.dr he)
  have a2 := (hC _ _ (bA.sc r0 r1).1 (bL.sc r0 r1).1).1 i (N.tgt e) (r * s) _ _ hne hrs (hrs1.trans r1)
    (bA.sc r0 r1) (bL.sc r0 r1) (bA.dr he)
  have a3 : s * m e.1 * (r * s * T i (N.tgt e)) ≤ s * m e.1 * (r * T i (N.tgt e)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrs1 (hT.nn _ _)) (mul_nonneg hs (hm _))
  have a4 : 0 ≤ β * (s * x i (N.tgt e)) ∨ β * (s * x i (N.tgt e)) < 0 := le_or_gt _ _
  have a5 : s * β * (r * s * x i (N.tgt e)) ≤ s * β * (r * x i (N.tgt e)) ∨ x i (N.tgt e) < 0 := by
    rcases le_or_gt 0 (x i (N.tgt e)) with h | h
    · exact Or.inl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrs1 h) (mul_nonneg hs hβ))
    · exact Or.inr h
  rcases a5 with a5 | a5
  · nlinarith
  · -- a negative bound forces the covariance to vanish, and the coefficient too
    have b1 : s * β * (r * s * x i (N.tgt e)) ≤ 0 := by
      have := mul_nonneg (mul_nonneg hs hβ) hrs; nlinarith
    have b2 := (abs_nonneg _).trans a2
    have b3 : s * β * (r * s) * x i (N.tgt e) = 0 := by linarith
    rcases mul_eq_zero.1 b3 with b4 | b4
    · have b5 : s * β * r = 0 := by
        rcases eq_or_ne s 0 with rfl | hs'
        · simp
        · have : s * (s * β * r) = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left hs'
      have b6 : s * β * (r * x i (N.tgt e)) = 0 := by rw [← mul_assoc, b5, zero_mul]
      nlinarith
    · exact absurd b4 a5.ne

theorem KK_nn {x : I → I → ℝ} (hx : ∀ i j, 0 ≤ x i j) (i : I) : 0 ≤ KK N β T m x i :=
  Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (hm _) (hT.nn _ _)) (mul_nonneg hβ (hx _ _))

/-- **The recursion.** -/
theorem CC_step {x : I → I → ℝ} (hx : ∀ i j, 0 ≤ x i j) (hC : CC N β m x) : CC N β m (nx N β T m x) := by
  intro A L hA hL
  refine ⟨fun i j s O M hij hs hs1 bA bL hO => ?_, fun i O M hO => ?_⟩
  · have hM : 0 ≤ M := (norm_nonneg _).trans hO
    have hK := KK_nn hβ hβ1 hdeg hT hm hx i
    unfold nx; rw [if_neg hij]
    have h1 := cov_step (N := N) (A := A) (M := L) hij (O := O)
      (a := fun e => s * m e.1 * M * T (N.tgt e) j) (c := fun e => s * β * M * x (N.tgt e) j)
      (B := fun e => s * β * M * T (N.tgt e) j) (D := 0) (K := KK N β T m x i)
      (fun r r0 r1 e he => by
        rw [flip_bf]
        exact mean_bound hβ hβ1 hdeg hT (bA.sc r0 r1).1 _ _ (norm_flip (bL.dr he) hO))
      (fun r r0 r1 e he => by
        rw [flip_bf]
        exact hC.any (bA.sc r0 r1).1 (bL.sc r0 r1).1 _ _ (norm_flip (bA.dr he) hO))
      (fun r r0 r1 e he => by
        rw [flip_bf]
        exact mean_bound hβ hβ1 hdeg hT (bA.sc r0 r1).1 _ _ (norm_flip (bA.dr he) hO))
      (fun r r0 r1 => by
        rw [zero_add]
        refine (move_le hβ hβ1 hdeg hT hm hC hs hs1 bA bL r0 r1).trans ?_
        have : 0 ≤ (1 - r ^ 2) / 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hK hs1) this)
    refine h1.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, mul_add,
      add_div, zero_div, zero_add]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun e _ => by ring
    · exact Finset.sum_congr rfl fun e _ => by ring
  · have hM : 0 ≤ M := (norm_nonneg _).trans hO
    have hK := KK_nn hβ hβ1 hdeg hT hm hx i
    unfold nx; rw [if_pos rfl]
    have bA : Bd N (fun _ => β) i 1 A := Bd.one hA
    have bL : Bd N m i 1 L := Bd.one hL
    have hne : ∀ e ∈ N.out i, i ≠ N.tgt e := fun e he h => N.ne e (h.symm.trans (N.mem_out.1 he).symm)
    have fl : ∀ (e : P × Bool) (L' : Op), (fun x : I → S2 => ⟪O (qt (x i)), L' (qt (x (N.tgt e)))⟫_ℝ)
        = bf i (N.tgt e) (O.adjoint.comp L') := by
      intro e L'; funext x
      simp only [bf, ContinuousLinearMap.comp_apply]
      rw [ContinuousLinearMap.adjoint_inner_right]
    have h1 := cov_diag_step (N := N) (A := A) (M := L) (i := i) (O := O)
      (a := fun e => M * (m e.1 * T i (N.tgt e))) (c := fun e => M * (β * x i (N.tgt e)))
      (B := fun e => M * (β * T i (N.tgt e))) (D := 0) (K := KK N β T m x i) le_rfl hK
      (fun r r0 r1 e he => by
        rw [fl]
        refine (mean_scaled hβ hβ1 hdeg hT (hne e he) (by linarith) (bA.sc r0 r1)
          (norm_flip hO (bL.dr he))).trans (le_of_eq (by ring)))
      (fun r r0 r1 e he => by
        rw [fl]
        refine ((hC _ _ (bA.sc r0 r1).1 (bL.sc r0 r1).1).1 i (N.tgt e) (r * 1) _ _ (hne e he)
          (by linarith) (by linarith) (bA.sc r0 r1) (bL.sc r0 r1)
          (norm_flip hO (bA.dr he))).trans (le_of_eq (by ring)))
      (fun r r0 r1 e he => by
        rw [fl]
        refine (mean_scaled hβ hβ1 hdeg hT (hne e he) (by linarith) (bA.sc r0 r1)
          (norm_flip hO (bA.dr he))).trans (le_of_eq (by ring)))
      (fun r r0 r1 => by
        have := move_le hβ hβ1 hdeg hT hm hC zero_le_one le_rfl bA bL r0 r1
        rwa [one_mul] at this)
    refine h1.trans ?_
    have e1 : ∑ e ∈ N.out i, (M * (m e.1 * T i (N.tgt e)) + M * (β * x i (N.tgt e))) = M * KK N β T m x i := by
      unfold KK; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
    have e2 : ∑ e ∈ N.out i, M * (β * T i (N.tgt e)) = M * β * ∑ e ∈ N.out i, T i (N.tgt e) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right hO hK
    linarith

/-- **The bound along a plaquette that is not in the second energy.** -/
theorem CC_edge {x : I → I → ℝ} (hx : ∀ i j, 0 ≤ x i j) (hC : CC N β m x) {A L : P → Op}
    (hA : ∀ p, ‖A p‖ ≤ β) (hL : ∀ p, ‖L p‖ ≤ m p) {p0 : P} (h0 : L p0 = 0) {O : Op} {M k : ℝ}
    (hO : ‖O‖ ≤ M) (hk : ∀ u : S2, ⟪O (qt u), A p0 (qt u)⟫_ℝ = k) :
    |Cv (N.En A) (bf (N.b p0) (N.c p0) O) (N.En L)|
      ≤ M * ((∑ e ∈ (N.out (N.b p0)).erase (p0, true),
          (m e.1 * T (N.tgt e) (N.c p0) + β * x (N.tgt e) (N.c p0))) / 4
        + β * (∑ e ∈ N.out (N.b p0), T (N.tgt e) (N.c p0)) * (KK N β T m x (N.b p0) / 24)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hO
  set i := N.b p0 with hi
  set j := N.c p0 with hj
  have hij : i ≠ j := N.bc p0 p0
  have bA : Bd N (fun _ => β) i 1 A := Bd.one hA
  have bL : Bd N m i 1 L := Bd.one hL
  have h1 := cov_step (N := N) (A := A) (M := L) hij (O := O)
    (a := fun e => if e = (p0, true) then 0 else m e.1 * M * T (N.tgt e) j)
    (c := fun e => if e = (p0, true) then 0 else β * M * x (N.tgt e) j)
    (B := fun e => β * M * T (N.tgt e) j) (D := 0) (K := KK N β T m x i)
    (fun r r0 r1 e he => by
      split_ifs with h
      · subst h
        have : dr L (p0, true) = 0 := h0
        simp only [this, ContinuousLinearMap.zero_apply, inner_zero_right]
        rw [Ex_const (continuous_En N _), abs_zero]
      · rw [flip_bf]
        refine mean_bound hβ hβ1 hdeg hT (bA.sc r0 r1).1 _ _ (norm_flip ?_ hO)
        rw [norm_dr]; exact hL _)
    (fun r r0 r1 e he => by
      split_ifs with h
      · subst h
        have : (fun x : I → S2 => ⟪O (qt (x j)), dr A (p0, true) (qt (x (N.tgt (p0, true))))⟫_ℝ)
            = fun _ => k := by funext x; exact hk (x j)
        rw [this]
        unfold Cv
        rw [Ex_smul, Ex_const (continuous_En N _), sub_self, abs_zero]
      · rw [flip_bf]
        refine hC.any (bA.sc r0 r1).1 (bL.sc r0 r1).1 _ _ (norm_flip ?_ hO)
        rw [norm_dr]; exact hA _)
    (fun r r0 r1 e he => by
      rw [flip_bf]
      refine mean_bound hβ hβ1 hdeg hT (bA.sc r0 r1).1 _ _ (norm_flip ?_ hO)
      rw [norm_dr]; exact hA _)
    (fun r r0 r1 => by
      rw [zero_add]
      have := move_le hβ hβ1 hdeg hT hm hC zero_le_one le_rfl bA bL r0 r1
      rwa [one_mul] at this)
  refine h1.trans (le_of_eq ?_)
  have hmem : (p0, true) ∈ N.out i := N.mem_out.2 rfl
  rw [← Finset.add_sum_erase _ _ hmem]
  simp only [if_true, zero_add, add_zero, zero_div]
  rw [Finset.sum_congr rfl fun e he => by rw [if_neg (Finset.ne_of_mem_erase he), if_neg (Finset.ne_of_mem_erase he)]]
  simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, mul_add, add_div]
  congr 1
  · congr 1 <;> exact Finset.sum_congr rfl fun e _ => by ring
  · exact Finset.sum_congr rfl fun e _ => by ring

end cov

/-! ### Families -/

theorem KK_sum {κ : Type*} [Fintype κ] {β : ℝ} {T : I → I → ℝ} (w : κ → ℝ) (m : κ → P → ℝ)
    (x : κ → I → I → ℝ) (i : I) : ∑ k, w k * KK N β T (m k) (x k) i
      = KK N β T (fun p => ∑ k, w k * m k p) (fun i j => ∑ k, w k * x k i j) i := by
  unfold KK
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem nx_sum {κ : Type*} [Fintype κ] {β : ℝ} {T : I → I → ℝ} (w : κ → ℝ) (m : κ → P → ℝ)
    (x : κ → I → I → ℝ) (i j : I) : ∑ k, w k * nx N β T (m k) (x k) i j
      = nx N β T (fun p => ∑ k, w k * m k p) (fun i j => ∑ k, w k * x k i j) i j := by
  unfold nx
  rw [← KK_sum]
  split_ifs
  · generalize (∑ e ∈ N.out i, T i (N.tgt e)) = S
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · have e1 : ∑ e ∈ N.out i, ((∑ k, w k * m k e.1) * T (N.tgt e) j + β * ∑ k, w k * x k (N.tgt e) j)
        = ∑ k, w k * ∑ e ∈ N.out i, (m k e.1 * T (N.tgt e) j + β * x k (N.tgt e) j) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1]
    generalize (∑ e ∈ N.out i, T (N.tgt e) j) = S
    rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

theorem KK_mono {β : ℝ} (hβ : 0 ≤ β) {T : I → I → ℝ} (hT : ∀ i j, 0 ≤ T i j) {m : P → ℝ}
    {x y : I → I → ℝ} (h : ∀ i j, x i j ≤ y i j) (i : I) : KK N β T m x i ≤ KK N β T m y i :=
  Finset.sum_le_sum fun e _ => add_le_add le_rfl (mul_le_mul_of_nonneg_left (h _ _) hβ)

theorem nx_mono {β : ℝ} (hβ : 0 ≤ β) {T : I → I → ℝ} (hT : ∀ i j, 0 ≤ T i j) {m : P → ℝ}
    {x y : I → I → ℝ} (h : ∀ i j, x i j ≤ y i j) (i j : I) : nx N β T m x i j ≤ nx N β T m y i j := by
  have hK := KK_mono (N := N) (m := m) hβ hT h i
  have s0 : ∀ f : P × Bool → ℝ, (∀ e, 0 ≤ f e) → 0 ≤ ∑ e ∈ N.out i, f e := fun f hf =>
    Finset.sum_nonneg fun e _ => hf e
  have a1 := s0 (fun e => T i (N.tgt e)) fun e => hT _ _
  have a2 := s0 (fun e => T (N.tgt e) j) fun e => hT _ _
  unfold nx
  split_ifs
  · gcongr
  · gcongr with e
    exact h _ _

theorem nx_affine {β : ℝ} {T : I → I → ℝ} {m : P → ℝ} (x : I → I → ℝ) (t : ℝ) (i j : I) :
    nx N β T m (fun i j => (1 + t) * x i j) i j = nx N β T m x i j + t * nx N β T (fun _ => 0) x i j := by
  have hK : KK N β T m (fun i j => (1 + t) * x i j) i = KK N β T m x i + t * KK N β T (fun _ => 0) x i := by
    unfold KK; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hS : ∑ e ∈ N.out i, (m e.1 * T (N.tgt e) j + β * ((1 + t) * x (N.tgt e) j))
      = ∑ e ∈ N.out i, (m e.1 * T (N.tgt e) j + β * x (N.tgt e) j)
        + t * ∑ e ∈ N.out i, (0 * T (N.tgt e) j + β * x (N.tgt e) j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  unfold nx
  rw [hK, hS]
  split_ifs <;> ring

/-- **A family of second energies.** The weighted sum of the bounds is at most a supersolution, up to a
factor as close to 1 as we like. -/
theorem CC_family {κ : Type*} [Fintype κ] {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β * 6 / 4 < 1)
    (hdeg : ∀ i, (N.out i).card ≤ 6) {T : I → I → ℝ} (hT : TOK N β T) {m : κ → P → ℝ}
    (hm : ∀ k p, 0 ≤ m k p) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) {X : I → I → ℝ} (hX0 : ∀ i j, 0 < X i j)
    {l : ℝ} (hl0 : 0 ≤ l) (hl : l < 1)
    (hX : ∀ i j, nx N β T (fun p => ∑ k, w k * m k p) X i j ≤ X i j)
    (hX1 : ∀ i j, nx N β T (fun _ => 0) X i j ≤ l * X i j) {η : ℝ} (hη : 0 < η) :
    ∃ x : κ → I → I → ℝ, (∀ k i j, 0 ≤ x k i j) ∧ (∀ k, CC N β (m k) (x k)) ∧
      ∀ i j, ∑ k, w k * x k i j ≤ (1 + η) * X i j := by
  have hTn := hT.nn
  -- the start
  have base : ∃ (t0 : ℝ) (x : κ → I → I → ℝ), 0 ≤ t0 ∧ (∀ k i j, 0 ≤ x k i j) ∧ (∀ k, CC N β (m k) (x k)) ∧
      ∀ i j, ∑ k, w k * x k i j ≤ (1 + t0) * X i j := by
    let x : κ → I → I → ℝ := fun k i j => if i = j then 2 * ∑ p, m k p else
      (∑ e ∈ N.out i, (m k e.1 * T (N.tgt e) j + β * (2 * ∑ p, m k p))) / 4
        + β * (∑ e ∈ N.out i, T (N.tgt e) j) * (2 * (∑ p, m k p) / 4)
    have hR : ∀ k, 0 ≤ ∑ p, m k p := fun k => Finset.sum_nonneg fun p _ => hm k p
    have hx : ∀ k i j, 0 ≤ x k i j := by
      intro k i j
      simp only [x]
      have := hR k
      split_ifs
      · positivity
      · have a1 : 0 ≤ ∑ e ∈ N.out i, (m k e.1 * T (N.tgt e) j + β * (2 * ∑ p, m k p)) :=
          Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (hm _ _) (hTn _ _)) (by positivity)
        have a2 : 0 ≤ ∑ e ∈ N.out i, T (N.tgt e) j := Finset.sum_nonneg fun e _ => hTn _ _
        positivity
    have hs : ∀ i j, 0 ≤ (∑ k, w k * x k i j) / X i j := fun i j =>
      div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (hx k i j)) (hX0 i j).le
    refine ⟨∑ i, ∑ j, (∑ k, w k * x k i j) / X i j, x,
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hs i j, hx,
      fun k => CC_base hβ hβ1 hdeg hT (hm k), fun i j => ?_⟩
    have b1 := Finset.single_le_sum (f := fun j => (∑ k, w k * x k i j) / X i j) (fun j _ => hs i j)
      (Finset.mem_univ j)
    have b2 := Finset.single_le_sum (f := fun i => ∑ j, (∑ k, w k * x k i j) / X i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hs i j) (Finset.mem_univ i)
    have b3 := b1.trans b2
    rw [div_le_iff₀ (hX0 i j)] at b3
    have := (hX0 i j).le
    linarith
  obtain ⟨t0, x0, ht0, hx0, hc0, hs0⟩ := base
  have key : ∀ n : ℕ, ∃ x : κ → I → I → ℝ, (∀ k i j, 0 ≤ x k i j) ∧ (∀ k, CC N β (m k) (x k)) ∧
      ∀ i j, ∑ k, w k * x k i j ≤ (1 + l ^ n * t0) * X i j := by
    intro n
    induction n with
    | zero => exact ⟨x0, hx0, hc0, by simpa using hs0⟩
    | succ n ih =>
      obtain ⟨x, h1, h2, h3⟩ := ih
      refine ⟨fun k => nx N β T (m k) (x k), fun k i j => ?_,
        fun k => CC_step hβ hβ1 hdeg hT (hm k) (h1 k) (h2 k), fun i j => ?_⟩
      · have hK := KK_nn hβ hβ1 hdeg hT (hm k) (h1 k) i
        have a1 : 0 ≤ ∑ e ∈ N.out i, T i (N.tgt e) := Finset.sum_nonneg fun e _ => hTn _ _
        have a2 : 0 ≤ ∑ e ∈ N.out i, T (N.tgt e) j := Finset.sum_nonneg fun e _ => hTn _ _
        have a3 : 0 ≤ ∑ e ∈ N.out i, (m k e.1 * T (N.tgt e) j + β * x k (N.tgt e) j) :=
          Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (hm _ _) (hTn _ _)) (mul_nonneg hβ (h1 _ _ _))
        simp only [nx]; split_ifs <;> positivity
      · rw [nx_sum]
        refine (nx_mono hβ hTn h3 i j).trans ?_
        rw [nx_affine]
        have := mul_le_mul_of_nonneg_left (hX1 i j) (by positivity : 0 ≤ l ^ n * t0)
        have := hX i j
        rw [pow_succ]; linarith
  have lim : Filter.Tendsto (fun n : ℕ => l ^ n * t0) Filter.atTop (nhds (0 * t0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hl0 hl).mul_const _
  rw [zero_mul] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hη)).exists
  obtain ⟨x, h1, h2, h3⟩ := key n
  exact ⟨x, h1, h2, fun i j => (h3 i j).trans (mul_le_mul_of_nonneg_right (by linarith) (hX0 i j).le)⟩

end YangMills.TrackBK
