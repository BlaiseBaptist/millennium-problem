import YangMills.TrackMM.Step

/-!
# Track MM (3): the recursion for covariances, with the radius kept

The state `σ` holds bounds for covariances with a second energy `Σ_p ⟨x, L_p x⟩`, `‖L_p‖ ≤ m p`:
`sx i j` for a pair of links, `sa e j + r² sb e j` at the end of the edge `e` when the couplings at its start
are scaled by `r`, and `m/4 + sz e` for a form along `e` that the coupling of `e` does not see.
`QQ_step`: the state may be replaced by `Fs m σ`, which is linear in `(m, σ)` with coefficients `≥ 0`.
`family`: for a family of second energies the weighted sum of the states is controlled by a supersolution.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackMM

open TrackD TrackSD TrackBK Dob

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

/-- Index of the state. -/
abbrev Ix (I P : Type*) := (I × I) ⊕ (((P × Bool) × I) ⊕ (((P × Bool) × I) ⊕ (P × Bool)))

def sx (σ : Ix I P → ℝ) (i j : I) : ℝ := σ (.inl (i, j))
def sa (σ : Ix I P → ℝ) (e : P × Bool) (j : I) : ℝ := σ (.inr (.inl (e, j)))
def sb (σ : Ix I P → ℝ) (e : P × Bool) (j : I) : ℝ := σ (.inr (.inr (.inl (e, j))))
def sz (σ : Ix I P → ℝ) (e : P × Bool) : ℝ := σ (.inr (.inr (.inr e)))

section defs

variable (N : Net I P) (β : ℝ) (T : I → I → ℝ) (W : P × Bool → I → ℝ) (m : P → ℝ) (σ : Ix I P → ℝ)

/-- Contribution of one edge. -/
def gg (e : P × Bool) (j : I) : ℝ := m e.1 / 4 * W e j + β / 4 * (sa σ e j + 2 / 3 * sb σ e j)
/-- Speed of the mean energy. -/
def K1 (i : I) : ℝ := ∑ e ∈ N.out i, (m e.1 * T i (N.tgt e) + β * (m e.1 / 4 + sz σ e))
def K2 (i : I) : ℝ := ∑ e ∈ N.out i, (m e.1 * T i (N.tgt e) + β * sx σ i (N.tgt e))
def fx (i j : I) : ℝ :=
  if i = j then K1 N β T m σ i / 6 + K2 N β T m σ i / 6
      + β / 48 * (∑ e ∈ N.out i, T i (N.tgt e)) * K1 N β T m σ i
  else ∑ e ∈ N.out i, gg β W m σ e j + β / 24 * (∑ e ∈ N.out i, T (N.tgt e) j) * K1 N β T m σ i
def fa (e : P × Bool) (j : I) : ℝ :=
  if N.tgt e = j then sx σ j j
  else ∑ e' ∈ (N.out (N.tgt e)).erase (rv e), gg β W m σ e' j
    + β / 24 * (∑ e' ∈ (N.out (N.tgt e)).erase (rv e), T (N.tgt e') j) * K1 N β T m σ (N.tgt e)
def fb (e : P × Bool) (j : I) : ℝ :=
  if N.tgt e = j then 0
  else m e.1 / 4 * T (N.src e) j + β / 4 * sx σ (N.src e) j
    + β / 24 * T (N.src e) j * K1 N β T m σ (N.tgt e)
def fz (e : P × Bool) : ℝ :=
  ∑ e' ∈ (N.out (N.src e)).erase e, gg β W m σ e' (N.tgt e)
    + β / 24 * (∑ e' ∈ N.out (N.src e), T (N.tgt e') (N.tgt e)) * K1 N β T m σ (N.src e)

/-- **The new state after one step.** -/
def Fs : Ix I P → ℝ
  | .inl (i, j) => fx N β T W m σ i j
  | .inr (.inl (e, j)) => fa N β T W m σ e j
  | .inr (.inr (.inl (e, j))) => fb N β T m σ e j
  | .inr (.inr (.inr e)) => fz N β T W m σ e

end defs

/-- Every coupling and its adjoint is a multiple of an isometry. -/
def Cf (A : P → Op) : Prop := ∀ e : P × Bool, ∃ c : ℝ, ∀ u : S2, ⟪dr A e (qt u), dr A e (qt u)⟫_ℝ = c

theorem Cf.sc {N : Net I P} {A : P → Op} (h : Cf A) (i : I) (r : ℝ) : Cf (N.sc i r A) := by
  intro e
  obtain ⟨c, hc⟩ := h e
  refine ⟨(if N.at e.1 i then r else 1) * ((if N.at e.1 i then r else 1) * c), fun u => ?_⟩
  rw [dr_sc, smul_apply, inner_smul_left, inner_smul_right, hc]; rfl

/-- What the state means. -/
def QQ (N : Net I P) (β : ℝ) (m : P → ℝ) (σ : Ix I P → ℝ) : Prop :=
  ∀ A L : P → Op, (∀ p, ‖A p‖ ≤ β) → (∀ p, ‖L p‖ ≤ m p) → Cf A →
    (∀ i j s O M, i ≠ j → 0 ≤ s → s ≤ 1 → Bd N (fun _ => β) i s A → Bd N m i s L → ‖O‖ ≤ M →
      |Cv (N.En A) (bf i j O) (N.En L)| ≤ M * (s * sx σ i j)) ∧
    (∀ i O M, ‖O‖ ≤ M → |Cv (N.En A) (bf i i O) (N.En L)| ≤ M * sx σ i i) ∧
    (∀ e j r O M, N.src e ≠ j → 0 ≤ r → r ≤ 1 → ‖O‖ ≤ M →
      |Cv (N.En (N.sc (N.src e) r A)) (bf (N.tgt e) j O) (N.En (N.sc (N.src e) r L))|
        ≤ M * (sa σ e j + r ^ 2 * sb σ e j)) ∧
    (∀ e s O M, (∃ c : ℝ, ∀ u : S2, ⟪O (qt u), dr A e (qt u)⟫_ℝ = c) → 0 ≤ s → s ≤ 1 →
      Bd N (fun _ => β) (N.src e) s A → Bd N m (N.src e) s L → ‖O‖ ≤ M →
      |Cv (N.En A) (bf (N.src e) (N.tgt e) O) (N.En L)| ≤ M * (s * (m e.1 / 4 + sz σ e)))

section cov

variable {N : Net I P} {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β * 6 / 4 < 1) (hdeg : ∀ i, (N.out i).card ≤ 6)
  {T : I → I → ℝ} {W : P × Bool → I → ℝ} (hT : TW N β T W) {m : P → ℝ} (hm : ∀ p, 0 ≤ m p)
include hβ hβ1 hdeg hT hm

section one

variable {σ : Ix I P → ℝ} (hσ : ∀ a, 0 ≤ σ a)
include hσ

theorem K1_nn (i : I) : 0 ≤ K1 N β T m σ i :=
  Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (hm _) (hT.Tn _ _))
    (mul_nonneg hβ (add_nonneg (div_nonneg (hm _) (by norm_num)) (hσ _)))

theorem K2_nn (i : I) : 0 ≤ K2 N β T m σ i :=
  Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (hm _) (hT.Tn _ _)) (mul_nonneg hβ (hσ _))

theorem gg_nn (e : P × Bool) (j : I) : 0 ≤ gg β W m σ e j := by
  have h1 := hm e.1; have h2 := hT.Wn e j
  have h3 : 0 ≤ sa σ e j := hσ _
  have h4 : 0 ≤ sb σ e j := hσ _
  unfold gg; positivity

theorem Fs_nn (a : Ix I P) : 0 ≤ Fs N β T W m σ a := by
  have k1 := K1_nn hβ hβ1 hdeg hT hm hσ
  have k2 := K2_nn hβ hβ1 hdeg hT hm hσ
  have g := gg_nn hβ hβ1 hdeg hT hm hσ
  have sT : ∀ (s : Finset (P × Bool)) (f : P × Bool → I) (g : P × Bool → I), 0 ≤ ∑ e ∈ s, T (f e) (g e) :=
    fun s f g => Finset.sum_nonneg fun e _ => hT.Tn _ _
  have sg : ∀ (s : Finset (P × Bool)) j, 0 ≤ ∑ e ∈ s, gg β W m σ e j :=
    fun s j => Finset.sum_nonneg fun e _ => g _ _
  rcases a with ⟨i, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e
  · have := k1 i; have := k2 i; have := sT (N.out i) (fun _ => i) N.tgt
    have := sT (N.out i) N.tgt fun _ => j; have := sg (N.out i) j
    simp only [Fs, fx]; split_ifs <;> positivity
  · have := k1 (N.tgt e); have := sT ((N.out (N.tgt e)).erase (rv e)) N.tgt fun _ => j
    have := sg ((N.out (N.tgt e)).erase (rv e)) j
    have h0 : 0 ≤ sx σ j j := hσ _
    simp only [Fs, fa]; split_ifs <;> positivity
  · have := k1 (N.tgt e); have := hT.Tn (N.src e) j; have := hm e.1
    have h0 : 0 ≤ sx σ (N.src e) j := hσ _
    simp only [Fs, fb]; split_ifs <;> positivity
  · have := k1 (N.src e); have := sT (N.out (N.src e)) N.tgt fun _ => N.tgt e
    have := sg ((N.out (N.src e)).erase e) (N.tgt e)
    simp only [Fs, fz]; positivity

variable (hQ : QQ N β m σ)
include hQ

/-- The mean energy moves by at most `K1 (1 - r²)/2`. -/
theorem move2 {A L : P → Op} (hA : ∀ p, ‖A p‖ ≤ β) (hL : ∀ p, ‖L p‖ ≤ m p) (cA : Cf A) (i : I) {r : ℝ}
    (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    |Ex (N.En (N.sc i r A)) (N.En (N.sc i r L)) - Ex (N.En A) (N.En L)|
      ≤ K1 N β T m σ i * ((1 - r ^ 2) / 2) := by
  refine mean_move (fun r r0 r1 => ?_) r0 r1
  unfold K1
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  have hs := N.mem_out.1 he
  have hne : i ≠ N.tgt e := fun h => N.ne e (h.symm.trans hs.symm)
  have bA := bd_self (N := N) (m := fun _ => β) i hA r0 r1
  have bL := bd_self (N := N) (m := m) i hL r0 r1
  have a1 := mP hβ hβ1 hdeg hT bA.1 hne r0 r1 bA (O := dr L e) (M := m e.1) (by rw [norm_dr]; exact hL _)
  obtain ⟨c, hc⟩ := cA e
  have a2 := (hQ _ _ bA.1 bL.1 (cA.sc i r)).2.2.2 e r (dr A e) β
    ⟨(if N.at e.1 i then r else 1) * c, fun u => by
      rw [dr_sc, smul_apply, inner_smul_right, hc]⟩ r0 r1
    (by rw [hs]; exact bA) (by rw [hs]; exact bL) (by rw [norm_dr]; exact hA _)
  rw [hs] at a2
  linarith

/-- Bounds for the terms of one step at a link. -/
theorem terms {A L : P → Op} (hA : ∀ p, ‖A p‖ ≤ β) (hL : ∀ p, ‖L p‖ ≤ m p) (cA : Cf A) {i j : I}
    (hij : i ≠ j) {s : ℝ} (hs : 0 ≤ s) {O : Op} {M : ℝ} (hO : ‖O‖ ≤ M)
    {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) {e : P × Bool} (he : e ∈ N.out i) (nA : ‖dr A e‖ ≤ s * β)
    (nL : ‖dr L e‖ ≤ s * m e.1) :
    |Ex (N.En (N.sc i r A)) (fun x => ⟪O (qt (x j)), dr L e (qt (x (N.tgt e)))⟫_ℝ)|
        ≤ M * s * m e.1 * wa N β W e j + r ^ 2 * (M * s * m e.1 * wb N β T e j) ∧
    |Cv (N.En (N.sc i r A)) (fun x => ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ) (N.En (N.sc i r L))|
        ≤ M * s * β * sa σ e j + r ^ 2 * (M * s * β * sb σ e j) ∧
    |Ex (N.En (N.sc i r A)) (fun x => ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ)|
        ≤ M * s * β * T (N.tgt e) j := by
  have hsr := N.mem_out.1 he
  have hne : N.src e ≠ j := by rw [hsr]; exact hij
  have a1 := mQ hβ hβ1 hdeg hT hA hne (norm_flip nL hO) r0 r1
  have a2 := (hQ A L hA hL cA).2.2.1 e j r _ _ hne r0 r1 (norm_flip nA hO)
  have a3 := mT hβ hβ1 hdeg hT (bd_self (N := N) (m := fun _ => β) i hA r0 r1).1 (N.tgt e) j (norm_flip nA hO)
  rw [hsr] at a1 a2
  rw [flip_bf, flip_bf]
  exact ⟨a1.trans (le_of_eq (by ring)), a2.trans (le_of_eq (by ring)), a3.trans (le_of_eq (by ring))⟩

/-- **The recursion.** -/
theorem QQ_step : QQ N β m (Fs N β T W m σ) := by
  intro A L hA hL cA
  have hK := K1_nn hβ hβ1 hdeg hT hm hσ
  have mv := fun i r r0 r1 => move2 hβ hβ1 hdeg hT hm hσ hQ hA hL cA i (r := r) r0 r1
  refine ⟨fun i j s O M hij hs hs1 bA bL hO => ?_, fun i O M hO => ?_, fun e j r O M he r0 r1 hO => ?_,
    fun e s O M hk hs hs1 bA bL hO => ?_⟩
  · have hM : 0 ≤ M := (norm_nonneg _).trans hO
    have tm := fun r r0 r1 e he => terms hβ hβ1 hdeg hT hm hσ hQ hA hL cA hij hs hO (r := r) r0 r1 (e := e) he
      (bA.dr he) (bL.dr he)
    have h1 := cov_step2 (N := N) (A := A) (M := L) hij (O := O) (K := K1 N β T m σ i)
      (fun r r0 r1 e he => (tm r r0 r1 e he).1) (fun r r0 r1 e he => (tm r r0 r1 e he).2.1)
      (fun r r0 r1 e he => (tm r r0 r1 e he).2.2) (fun r r0 r1 => mv i r r0 r1)
    refine h1.trans ?_
    have h2 : ∑ e ∈ N.out i, ((M * s * m e.1 * wa N β W e j + M * s * β * sa σ e j) / 4
        + (M * s * m e.1 * wb N β T e j + M * s * β * sb σ e j) / 6) ≤ ∑ e ∈ N.out i, M * s * gg β W m σ e j := by
      refine Finset.sum_le_sum fun e he => ?_
      have h3 := hT.st2 e j (by rw [N.mem_out.1 he]; exact hij)
      have h4 := mul_le_mul_of_nonneg_left h3 (by have := hm e.1; positivity : 0 ≤ M * s * m e.1 / 4)
      unfold gg; linarith
    rw [← Finset.mul_sum] at h2
    rw [← Finset.mul_sum]
    simp only [sx, Fs, fx]; rw [if_neg hij]
    refine (add_le_add h2 le_rfl).trans (le_of_eq ?_); ring
  · have hM : 0 ≤ M := (norm_nonneg _).trans hO
    have fl : ∀ (e : P × Bool) (L' : Op), (fun x : I → S2 => ⟪O (qt (x i)), L' (qt (x (N.tgt e)))⟫_ℝ)
        = bf i (N.tgt e) (O.adjoint.comp L') := by
      intro e L'; funext x
      simp only [bf, ContinuousLinearMap.comp_apply]
      rw [ContinuousLinearMap.adjoint_inner_right]
    have hne : ∀ e ∈ N.out i, i ≠ N.tgt e := fun e he h => N.ne e (h.symm.trans (N.mem_out.1 he).symm)
    have bA := fun r r0 r1 => bd_self (N := N) (m := fun _ => β) i hA (r := r) r0 r1
    have bL := fun r r0 r1 => bd_self (N := N) (m := m) i hL (r := r) r0 r1
    have h1 := cov_diag_step (N := N) (A := A) (M := L) (i := i) (O := O)
      (a := fun e => M * (m e.1 * T i (N.tgt e))) (c := fun e => M * (β * sx σ i (N.tgt e)))
      (B := fun e => M * (β * T i (N.tgt e))) (D := 0) (K := K1 N β T m σ i) le_rfl (hK i)
      (fun r r0 r1 e he => by
        rw [fl]
        refine (mP hβ hβ1 hdeg hT (bA r r0 r1).1 (hne e he) r0 r1 (bA r r0 r1)
          (norm_flip hO (show ‖dr L e‖ ≤ m e.1 by rw [norm_dr]; exact hL _))).trans (le_of_eq (by ring)))
      (fun r r0 r1 e he => by
        rw [fl]
        refine ((hQ _ _ (bA r r0 r1).1 (bL r r0 r1).1 (cA.sc i r)).1 i (N.tgt e) r _ _ (hne e he)
          r0 r1 (bA r r0 r1) (bL r r0 r1)
          (norm_flip hO (show ‖dr A e‖ ≤ β by rw [norm_dr]; exact hA _))).trans (le_of_eq (by ring)))
      (fun r r0 r1 e he => by
        rw [fl]
        refine (mP hβ hβ1 hdeg hT (bA r r0 r1).1 (hne e he) r0 r1 (bA r r0 r1)
          (norm_flip hO (show ‖dr A e‖ ≤ β by rw [norm_dr]; exact hA _))).trans (le_of_eq (by ring)))
      (fun r r0 r1 => mv i r r0 r1)
    refine h1.trans ?_
    have e1 : ∑ e ∈ N.out i, (M * (m e.1 * T i (N.tgt e)) + M * (β * sx σ i (N.tgt e))) = M * K2 N β T m σ i := by
      unfold K2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
    have e2 : ∑ e ∈ N.out i, M * (β * T i (N.tgt e)) = M * β * ∑ e ∈ N.out i, T i (N.tgt e) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right hO (hK i)
    simp only [sx, Fs, fx, if_true]
    linarith
  · have hM : 0 ≤ M := (norm_nonneg _).trans hO
    set A' := N.sc (N.src e) r A with hA'
    set L' := N.sc (N.src e) r L with hL'
    have bA := bd_self (N := N) (m := fun _ => β) (N.src e) hA r0 r1
    have bL := bd_self (N := N) (m := m) (N.src e) hL r0 r1
    have cA' : Cf A' := cA.sc _ r
    by_cases hk : N.tgt e = j
    · have := (hQ A' L' bA.1 bL.1 cA').2.1 j O M hO
      simp only [sa, sb, Fs, fa, fb]
      rw [if_pos hk, if_pos hk, mul_zero, add_zero, hk]; exact this
    · have hr1 : r ^ 2 ≤ 1 := by nlinarith
      have h1 := cov_step2 (N := N) (A := A') (M := L') hk (O := O) (K := K1 N β T m σ (N.tgt e))
        (a0 := fun e' => if e' = rv e then r ^ 2 * M * m e.1 * T (N.src e) j else M * 1 * m e'.1 * wa N β W e' j)
        (a1 := fun e' => if e' = rv e then 0 else M * 1 * m e'.1 * wb N β T e' j)
        (c0 := fun e' => if e' = rv e then r ^ 2 * M * β * sx σ (N.src e) j else M * 1 * β * sa σ e' j)
        (c1 := fun e' => if e' = rv e then 0 else M * 1 * β * sb σ e' j)
        (B := fun e' => if e' = rv e then r ^ 2 * M * β * T (N.src e) j else M * 1 * β * T (N.tgt e') j)
        (fun r' r0' r1' e' he' => by
          split_ifs with h
          · subst h
            rw [flip_bf, tgt_rv]
            refine (mP hβ hβ1 hdeg hT (bd_sc' bA (N.tgt e) r0' r1').1 he r0 r1 (bd_sc' bA (N.tgt e) r0' r1')
              (norm_flip (show ‖dr L' (rv e)‖ ≤ r * m e.1 by
                rw [norm_dr]; exact bL.2 e.1 (at_src e)) hO)).trans (le_of_eq (by ring))
          · exact (terms hβ hβ1 hdeg hT hm hσ hQ bA.1 bL.1 cA' hk zero_le_one hO r0' r1' he'
              (by rw [norm_dr, one_mul]; exact bA.1 _) (by rw [norm_dr, one_mul]; exact bL.1 _)).1)
        (fun r' r0' r1' e' he' => by
          split_ifs with h
          · subst h
            rw [flip_bf, tgt_rv]
            refine ((hQ _ _ (bd_sc' bA (N.tgt e) r0' r1').1 (bd_sc' bL (N.tgt e) r0' r1').1
              (cA'.sc _ r')).1 (N.src e) j r _ _ he r0 r1 (bd_sc' bA (N.tgt e) r0' r1')
              (bd_sc' bL (N.tgt e) r0' r1')
              (norm_flip (show ‖dr A' (rv e)‖ ≤ r * β by
                rw [norm_dr]; exact bA.2 e.1 (at_src e)) hO)).trans (le_of_eq (by ring))
          · exact (terms hβ hβ1 hdeg hT hm hσ hQ bA.1 bL.1 cA' hk zero_le_one hO r0' r1' he'
              (by rw [norm_dr, one_mul]; exact bA.1 _) (by rw [norm_dr, one_mul]; exact bL.1 _)).2.1)
        (fun r' r0' r1' e' he' => by
          split_ifs with h
          · subst h
            rw [flip_bf, tgt_rv]
            refine (mP hβ hβ1 hdeg hT (bd_sc' bA (N.tgt e) r0' r1').1 he r0 r1 (bd_sc' bA (N.tgt e) r0' r1')
              (norm_flip (show ‖dr A' (rv e)‖ ≤ r * β by
                rw [norm_dr]; exact bA.2 e.1 (at_src e)) hO)).trans (le_of_eq (by ring))
          · exact (terms hβ hβ1 hdeg hT hm hσ hQ bA.1 bL.1 cA' hk zero_le_one hO r0' r1' he'
              (by rw [norm_dr, one_mul]; exact bA.1 _) (by rw [norm_dr, one_mul]; exact bL.1 _)).2.2)
        (fun r' r0' r1' => move2 hβ hβ1 hdeg hT hm hσ hQ bA.1 bL.1 cA' (N.tgt e) r0' r1')
      refine h1.trans ?_
      rw [split_rv, split_rv]
      simp only [if_true]
      have h2 : ∑ e' ∈ (N.out (N.tgt e)).erase (rv e),
          (((if e' = rv e then r ^ 2 * M * m e.1 * T (N.src e) j else M * 1 * m e'.1 * wa N β W e' j)
            + (if e' = rv e then r ^ 2 * M * β * sx σ (N.src e) j else M * 1 * β * sa σ e' j)) / 4
          + ((if e' = rv e then 0 else M * 1 * m e'.1 * wb N β T e' j)
            + (if e' = rv e then 0 else M * 1 * β * sb σ e' j)) / 6)
          ≤ ∑ e' ∈ (N.out (N.tgt e)).erase (rv e), M * gg β W m σ e' j := by
        refine Finset.sum_le_sum fun e' he' => ?_
        have hn := Finset.ne_of_mem_erase he'
        rw [if_neg hn, if_neg hn, if_neg hn, if_neg hn]
        have h3 := hT.st2 e' j (by rw [N.mem_out.1 (Finset.mem_of_mem_erase he')]; exact hk)
        have h4 := mul_le_mul_of_nonneg_left h3 (by have := hm e'.1; positivity : 0 ≤ M * m e'.1 / 4)
        unfold gg; linarith
      have h3 : ∑ e' ∈ (N.out (N.tgt e)).erase (rv e),
          (if e' = rv e then r ^ 2 * M * β * T (N.src e) j else M * 1 * β * T (N.tgt e') j)
          = M * β * ∑ e' ∈ (N.out (N.tgt e)).erase (rv e), T (N.tgt e') j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e' he' => ?_
        rw [if_neg (Finset.ne_of_mem_erase he')]; ring
      rw [← Finset.mul_sum] at h2
      rw [h3]
      simp only [sa, sb, Fs, fa, fb]
      rw [if_neg hk, if_neg hk]
      refine (add_le_add (add_le_add le_rfl h2) le_rfl).trans (le_of_eq ?_)
      ring
  · have hM : 0 ≤ M := (norm_nonneg _).trans hO
    have hne : N.src e ≠ N.tgt e := (N.ne e).symm
    obtain ⟨c, hc⟩ := hk
    have tm := fun r r0 r1 e' he' => terms hβ hβ1 hdeg hT hm hσ hQ hA hL cA hne hs hO (r := r) r0 r1 (e := e') he'
      (bA.dr he') (bL.dr he')
    have h1 := cov_step2 (N := N) (A := A) (M := L) hne (O := O) (K := K1 N β T m σ (N.src e))
      (a0 := fun e' => if e' = e then M * s * m e.1 else M * s * m e'.1 * wa N β W e' (N.tgt e))
      (a1 := fun e' => if e' = e then 0 else M * s * m e'.1 * wb N β T e' (N.tgt e))
      (c0 := fun e' => if e' = e then 0 else M * s * β * sa σ e' (N.tgt e))
      (c1 := fun e' => if e' = e then 0 else M * s * β * sb σ e' (N.tgt e))
      (fun r r0 r1 e' he' => by
        split_ifs with h
        · subst h
          rw [flip_bf, mul_zero, add_zero]
          refine (Ex_abs_le (continuous_En N _) (continuous_bf _ _ _) (abs_bf_le _ _ _)).trans
            ((norm_flip (bL.dr he') hO).trans (le_of_eq (by ring)))
        · exact (tm r r0 r1 e' he').1)
      (fun r r0 r1 e' he' => by
        split_ifs with h
        · subst h
          have : (fun x : I → S2 => ⟪O (qt (x (N.tgt e'))), dr A e' (qt (x (N.tgt e')))⟫_ℝ) = fun _ => c := by
            funext x; exact hc _
          rw [this]; unfold Cv
          rw [Ex_smul, Ex_const (continuous_En N _)]; simp
        · exact (tm r r0 r1 e' he').2.1)
      (fun r r0 r1 e' he' => (tm r r0 r1 e' he').2.2) (fun r r0 r1 => mv _ r r0 r1)
    refine h1.trans ?_
    rw [← Finset.add_sum_erase _ _ (N.mem_out.2 rfl : e ∈ N.out (N.src e))]
    simp only [if_true]
    have h2 : ∑ e' ∈ (N.out (N.src e)).erase e,
        (((if e' = e then M * s * m e.1 else M * s * m e'.1 * wa N β W e' (N.tgt e))
          + (if e' = e then 0 else M * s * β * sa σ e' (N.tgt e))) / 4
        + ((if e' = e then 0 else M * s * m e'.1 * wb N β T e' (N.tgt e))
          + (if e' = e then 0 else M * s * β * sb σ e' (N.tgt e))) / 6)
        ≤ ∑ e' ∈ (N.out (N.src e)).erase e, M * s * gg β W m σ e' (N.tgt e) := by
      refine Finset.sum_le_sum fun e' he' => ?_
      have hn := Finset.ne_of_mem_erase he'
      rw [if_neg hn, if_neg hn, if_neg hn, if_neg hn]
      have h3 := hT.st2 e' (N.tgt e) (by rw [N.mem_out.1 (Finset.mem_of_mem_erase he')]; exact hne)
      have h4 := mul_le_mul_of_nonneg_left h3 (by have := hm e'.1; positivity : 0 ≤ M * s * m e'.1 / 4)
      unfold gg; linarith
    rw [← Finset.mul_sum] at h2
    rw [← Finset.mul_sum]
    simp only [sz, Fs, fz]
    refine (add_le_add (add_le_add le_rfl h2) le_rfl).trans (le_of_eq ?_)
    ring

end one

/-- The start: crude bounds. -/
def base (N : Net I P) (β : ℝ) (m : P → ℝ) : Ix I P → ℝ
  | .inl (i, j) => if i = j then 2 * ∑ p, m p else
      (∑ e ∈ N.out i, (m e.1 + β * (2 * ∑ p, m p))) / 4 + β * ((N.out i).card : ℝ) * (2 * (∑ p, m p) / 4)
  | .inr (.inl _) => 2 * ∑ p, m p
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr e)) => (∑ e' ∈ N.out (N.src e), (m e'.1 + β * (2 * ∑ p, m p))) / 4
      + β * ((N.out (N.src e)).card : ℝ) * (2 * (∑ p, m p) / 4)

theorem base_nn (a : Ix I P) : 0 ≤ base N β m a := by
  have hR : 0 ≤ ∑ p, m p := Finset.sum_nonneg fun p _ => hm p
  have hS : ∀ i, 0 ≤ ∑ e ∈ N.out i, (m e.1 + β * (2 * ∑ p, m p)) := fun i =>
    Finset.sum_nonneg fun e _ => add_nonneg (hm _) (by positivity)
  rcases a with ⟨i, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e
  · have := hS i; simp only [base]; split_ifs <;> positivity
  · simp only [base]; positivity
  · simp only [base]; exact le_rfl
  · have := hS (N.src e); simp only [base]; positivity

theorem QQ_base : QQ N β m (base N β m) := by
  intro A L hA hL cA
  set R := ∑ p, m p with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun p _ => hm p
  have crude : ∀ A L : P → Op, (∀ p, ‖L p‖ ≤ m p) → ∀ i j O M, ‖O‖ ≤ M →
      |Cv (N.En A) (bf i j O) (N.En L)| ≤ M * (2 * R) := by
    intro A L hL i j O M hO
    refine (Cv_abs_le (continuous_En N A) (continuous_bf i j O) (continuous_En N L) (abs_bf_le i j O)
      (abs_En_le L hL)).trans ?_
    have := mul_le_mul_of_nonneg_right hO hR0
    linarith
  have triv : ∀ (A : P → Op) (i j : I) (O : Op) (M : ℝ), ‖O‖ ≤ M → |Ex (N.En A) (bf i j O)| ≤ M :=
    fun A i j O M hO => (Ex_abs_le (continuous_En N A) (continuous_bf i j O) (abs_bf_le i j O)).trans hO
  have off : ∀ i j s O M, i ≠ j → 0 ≤ s → s ≤ 1 → Bd N (fun _ => β) i s A → Bd N m i s L → ‖O‖ ≤ M →
      |Cv (N.En A) (bf i j O) (N.En L)| ≤ M * (s * ((∑ e ∈ N.out i, (m e.1 + β * (2 * R))) / 4
        + β * ((N.out i).card : ℝ) * (2 * R / 4))) := by
    intro i j s O M hij hs hs1 bA bL hO
    have hM : 0 ≤ M := (norm_nonneg _).trans hO
    have h1 := cov_step (N := N) (A := A) (M := L) hij (O := O)
      (a := fun e => s * m e.1 * M) (c := fun e => s * β * M * (2 * R))
      (B := fun e => s * β * M) (D := 2 * R) (K := 0)
      (fun r r0 r1 e he => by rw [flip_bf]; exact triv _ _ _ _ _ (norm_flip (bL.dr he) hO))
      (fun r r0 r1 e he => by
        rw [flip_bf]; exact crude _ _ (bL.sc r0 r1).1 _ _ _ _ (norm_flip (bA.dr he) hO))
      (fun r r0 r1 e he => by rw [flip_bf]; exact triv _ _ _ _ _ (norm_flip (bA.dr he) hO))
      (fun r r0 r1 => by
        have a1 := Ex_abs_le (continuous_En N (N.sc i r A)) (continuous_En N _)
          (abs_En_le (N := N) _ (bL.sc r0 r1).1)
        have a2 := Ex_abs_le (continuous_En N A) (continuous_En N _) (abs_En_le (N := N) _ hL)
        refine (abs_sub _ _).trans ?_
        rw [zero_mul, add_zero]; linarith)
    refine h1.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  refine ⟨fun i j s O M hij hs hs1 bA bL hO => ?_, fun i O M hO => ?_, fun e j r O M he r0 r1 hO => ?_,
    fun e s O M hk hs hs1 bA bL hO => ?_⟩
  · simp only [sx, base]; rw [if_neg hij]; exact off i j s O M hij hs hs1 bA bL hO
  · simp only [sx, base, if_true]; exact crude A L hL i i O M hO
  · simp only [sa, sb, base]; rw [mul_zero, add_zero]
    exact crude _ _ (bd_self (N := N) (N.src e) hL r0 r1).1 _ _ O M hO
  · have hM : 0 ≤ M := (norm_nonneg _).trans hO
    refine (off _ _ s O M (N.ne e).symm hs hs1 bA bL hO).trans ?_
    simp only [sz, base]
    have := mul_nonneg (mul_nonneg hM hs) (div_nonneg (hm e.1) (by norm_num : (0:ℝ) ≤ 4))
    linarith

end cov

/-! ### Linearity -/

section lin

variable (N : Net I P) (β : ℝ) (T : I → I → ℝ) (W : P × Bool → I → ℝ)

theorem K1_lin (a b : ℝ) (m m' : P → ℝ) (σ σ' : Ix I P → ℝ) (i : I) :
    K1 N β T (fun p => a * m p + b * m' p) (fun x => a * σ x + b * σ' x) i
      = a * K1 N β T m σ i + b * K1 N β T m' σ' i := by
  unfold K1; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by simp only [sz]; ring

theorem K2_lin (a b : ℝ) (m m' : P → ℝ) (σ σ' : Ix I P → ℝ) (i : I) :
    K2 N β T (fun p => a * m p + b * m' p) (fun x => a * σ x + b * σ' x) i
      = a * K2 N β T m σ i + b * K2 N β T m' σ' i := by
  unfold K2; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by simp only [sx]; ring

theorem gg_lin (a b : ℝ) (m m' : P → ℝ) (σ σ' : Ix I P → ℝ) (s : Finset (P × Bool)) (j : I) :
    ∑ e ∈ s, gg β W (fun p => a * m p + b * m' p) (fun x => a * σ x + b * σ' x) e j
      = a * ∑ e ∈ s, gg β W m σ e j + b * ∑ e ∈ s, gg β W m' σ' e j := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by simp only [gg, sa, sb]; ring

theorem Fs_lin (a b : ℝ) (m m' : P → ℝ) (σ σ' : Ix I P → ℝ) (x : Ix I P) :
    Fs N β T W (fun p => a * m p + b * m' p) (fun x => a * σ x + b * σ' x) x
      = a * Fs N β T W m σ x + b * Fs N β T W m' σ' x := by
  rcases x with ⟨i, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e
  · simp only [Fs, fx, K1_lin, K2_lin, gg_lin]; split_ifs <;> ring
  · simp only [Fs, fa, K1_lin, gg_lin]; split_ifs
    · simp only [sx]
    · ring
  · simp only [Fs, fb, K1_lin]; split_ifs
    · ring
    · simp only [sx]; ring
  · simp only [Fs, fz, K1_lin, gg_lin]; ring

theorem Fs_zero (x : Ix I P) : Fs N β T W (fun _ => 0) (fun _ => 0) x = 0 := by
  have := Fs_lin N β T W 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) x
  simpa using this

theorem Fs_sum {κ : Type*} (s : Finset κ) (w : κ → ℝ) (m : κ → P → ℝ) (σ : κ → Ix I P → ℝ) (x : Ix I P) :
    ∑ k ∈ s, w k * Fs N β T W (m k) (σ k) x
      = Fs N β T W (fun p => ∑ k ∈ s, w k * m k p) (fun y => ∑ k ∈ s, w k * σ k y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (Fs_zero N β T W x).symm
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [ih]
    have := Fs_lin N β T W (w k) 1 (m k) (fun p => ∑ k ∈ s, w k * m k p) (σ k)
      (fun y => ∑ k ∈ s, w k * σ k y) x
    simp only [one_mul] at this
    exact this.symm

end lin

section fam

variable {N : Net I P} {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β * 6 / 4 < 1) (hdeg : ∀ i, (N.out i).card ≤ 6)
  {T : I → I → ℝ} {W : P × Bool → I → ℝ} (hT : TW N β T W)
include hβ hβ1 hdeg hT

theorem Fs_mono {m : P → ℝ} (hm : ∀ p, 0 ≤ m p) {σ τ : Ix I P → ℝ} (h : ∀ a, σ a ≤ τ a) (a : Ix I P) :
    Fs N β T W m σ a ≤ Fs N β T W m τ a := by
  have h1 := Fs_lin N β T W 1 1 m (fun _ => 0) σ (fun y => τ y - σ y) a
  have h2 := Fs_nn hβ hβ1 hdeg hT (m := fun _ => 0) (fun _ => le_rfl) (σ := fun y => τ y - σ y)
    (fun y => sub_nonneg.2 (h y)) a
  simp only [one_mul, add_zero, add_sub_cancel] at h1
  rw [h1]; linarith

/-- **A family of second energies.** If `S` satisfies `Fs m̄ S ≤ l S`, `l < 1`, for the weighted sum `m̄` of
the family, the weighted sum of the states is at most `S`, up to a factor as close to 1 as we like. -/
theorem family {κ : Type*} [Fintype κ] {m : κ → P → ℝ} (hm : ∀ k p, 0 ≤ m k p) {w : κ → ℝ}
    (hw : ∀ k, 0 ≤ w k) {S : Ix I P → ℝ} (hS0 : ∀ a, 0 < S a) {l : ℝ} (hl0 : 0 ≤ l) (hl : l < 1)
    (hS : ∀ a, Fs N β T W (fun p => ∑ k, w k * m k p) S a ≤ l * S a) {η : ℝ} (hη : 0 < η) :
    ∃ σ : κ → Ix I P → ℝ, (∀ k a, 0 ≤ σ k a) ∧ (∀ k, QQ N β (m k) (σ k)) ∧
      ∀ a, ∑ k, w k * σ k a ≤ (1 + η) * S a := by
  have hmb : ∀ p, 0 ≤ ∑ k, w k * m k p := fun p => Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (hm k p)
  have hs : ∀ a, 0 ≤ (∑ k, w k * base N β (m k) a) / S a := fun a =>
    div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (base_nn hβ hβ1 hdeg hT (hm k) a)) (hS0 a).le
  set t0 := ∑ a, (∑ k, w k * base N β (m k) a) / S a with ht0
  have t0n : 0 ≤ t0 := Finset.sum_nonneg fun a _ => hs a
  have hom : ∀ a, Fs N β T W (fun _ => 0) S a ≤ l * S a := by
    intro a
    have h1 := Fs_lin N β T W 1 1 (fun p => ∑ k, w k * m k p) (fun _ => 0) (fun _ => 0) S a
    have h2 := Fs_nn hβ hβ1 hdeg hT hmb (σ := fun _ => 0) (fun _ => le_rfl) a
    simp only [one_mul, add_zero, zero_add] at h1
    have := hS a
    rw [h1] at this; linarith
  have key : ∀ n : ℕ, ∃ σ : κ → Ix I P → ℝ, (∀ k a, 0 ≤ σ k a) ∧ (∀ k, QQ N β (m k) (σ k)) ∧
      ∀ a, ∑ k, w k * σ k a ≤ (1 + l ^ n * t0) * S a := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun k => base N β (m k), fun k => base_nn hβ hβ1 hdeg hT (hm k),
        fun k => QQ_base hβ hβ1 hdeg hT (hm k), fun a => ?_⟩
      have b := Finset.single_le_sum (f := fun a => (∑ k, w k * base N β (m k) a) / S a) (fun a _ => hs a)
        (Finset.mem_univ a)
      rw [← ht0, div_le_iff₀ (hS0 a)] at b
      have := (hS0 a).le
      rw [pow_zero]; linarith
    | succ n ih =>
      obtain ⟨σ, h1, h2, h3⟩ := ih
      refine ⟨fun k => Fs N β T W (m k) (σ k), fun k => Fs_nn hβ hβ1 hdeg hT (hm k) (h1 k),
        fun k => QQ_step hβ hβ1 hdeg hT (hm k) (h1 k) (h2 k), fun a => ?_⟩
      rw [Fs_sum]
      refine (Fs_mono hβ hβ1 hdeg hT hmb h3 a).trans ?_
      have h4 := Fs_lin N β T W 1 (l ^ n * t0) (fun p => ∑ k, w k * m k p) (fun _ => 0) S S a
      simp only [mul_zero, add_zero, one_mul] at h4
      rw [show (fun a => (1 + l ^ n * t0) * S a) = fun x => S x + l ^ n * t0 * S x by funext x; ring, h4]
      have h5 := mul_le_mul_of_nonneg_left (hom a) (by positivity : 0 ≤ l ^ n * t0)
      have h6 := hS a
      have h7 := mul_nonneg (by linarith : 0 ≤ 1 - l) (hS0 a).le
      rw [pow_succ]; linarith
  have lim : Filter.Tendsto (fun n : ℕ => l ^ n * t0) Filter.atTop (nhds (0 * t0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hl0 hl).mul_const _
  rw [zero_mul] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hη)).exists
  obtain ⟨σ, h1, h2, h3⟩ := key n
  exact ⟨σ, h1, h2, fun a => (h3 a).trans (mul_le_mul_of_nonneg_right (by linarith) (hS0 a).le)⟩

end fam

end YangMills.TrackMM
