import YangMills.TrackBK.Marg

/-!
# Track MM (2): one step with the radius kept, and bounds for the means

After one step of Track BK's recursion from the link `i` to a neighbour, the couplings at `i` are scaled by
a radius `r` with density `4 r³`. A walk that comes back to `i` meets the scaled coupling twice, so it
carries `r²`, with mean `2/3`. Track BK bounded this by 1. `W e j` is the bound for the mean at the end of
the directed edge `e`, averaged over the radius at its start.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackMM

open TrackD TrackSD TrackBK Dob

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] {N : Net I P}

/-- The reversed edge. -/
def rv (e : P × Bool) : P × Bool := (e.1, !e.2)

theorem src_rv (e : P × Bool) : N.src (rv e) = N.tgt e := by
  obtain ⟨p, b⟩ := e; cases b <;> rfl
theorem tgt_rv (e : P × Bool) : N.tgt (rv e) = N.src e := by
  obtain ⟨p, b⟩ := e; cases b <;> rfl
theorem rv_mem (e : P × Bool) : rv e ∈ N.out (N.tgt e) := N.mem_out.2 (src_rv e)

theorem at_src (e : P × Bool) : N.at e.1 (N.src e) := N.at_out (N.mem_out.2 rfl)

/-- **One step for a mean**, bounds quadratic in the radius. -/
theorem mean_step2 {A : P → Op} {i j : I} (hij : i ≠ j) {O : Op} {B0 B1 : P × Bool → ℝ}
    (hB : ∀ r, 0 ≤ r → r ≤ 1 → ∀ e ∈ N.out i,
      |Ex (N.En (N.sc i r A)) (fun x => ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ)| ≤ B0 e + r ^ 2 * B1 e) :
    |Ex (N.En A) (bf i j O)| ≤ ∑ e ∈ N.out i, (B0 e / 4 + B1 e / 6) := by
  have cq := continuous_qt
  have cv : Continuous fun x : I → S2 => O (qt (x j)) := by fun_prop
  have h : Loc i (N.rs A i) (fun _ => (1:ℝ)) (N.fd A i) (fun _ => 0) (fun x => O (qt (x j))) :=
    { ck := continuous_rs N A i, cα := continuous_const, cφ := continuous_fd N A i
      cγ := continuous_const, cv := cv, ik := ind_rs N A i, iα := fun _ _ => rfl
      iφ := ind_fd N A i, iγ := fun _ _ => rfl
      iv := fun x s => by simp only [update_of_ne hij.symm] }
  have key := fluxB h (c0 := ∑ e ∈ N.out i, (B0 e + B1 e)) (c1 := -2 * ∑ e ∈ N.out i, B1 e)
    (fun r h0 h1 => by
    rw [← En_eq_Vr]
    have e1 : (fun x : I → S2 => ⟪O (qt (x j)), N.fd A i x⟫_ℝ * (1 + r * ⟪(0 : ℍ[ℝ]), qt (x i)⟫_ℝ)
        + ⟪O (qt (x j)), (0 : ℍ[ℝ])⟫_ℝ)
        = fun x => ∑ e ∈ N.out i, ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ := by
      funext x; simp [Net.fd, inner_sum]
    rw [e1, Ex_sum (continuous_En N _) _ fun e => by fun_prop]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e he => hB r h0 h1 e he).trans
      (le_of_eq ?_))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring)
  rw [← En_eq_Vr, sc_one] at key
  have e2 : bf i j O = fun x => ⟪O (qt (x j)), qt (x i)⟫_ℝ * (1 + 1 * ⟪(0 : ℍ[ℝ]), qt (x i)⟫_ℝ) := by
    funext x; simp [bf, real_inner_comm]
  rw [e2]
  refine key.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]; ring

/-- **One step for a covariance**, bounds quadratic in the radius. -/
theorem cov_step2 {A M : P → Op} {i j : I} (hij : i ≠ j) {O : Op} {a0 a1 c0 c1 B : P × Bool → ℝ} {K : ℝ}
    (ha : ∀ r, 0 ≤ r → r ≤ 1 → ∀ e ∈ N.out i,
      |Ex (N.En (N.sc i r A)) (fun x => ⟪O (qt (x j)), dr M e (qt (x (N.tgt e)))⟫_ℝ)| ≤ a0 e + r ^ 2 * a1 e)
    (hc : ∀ r, 0 ≤ r → r ≤ 1 → ∀ e ∈ N.out i,
      |Cv (N.En (N.sc i r A)) (fun x => ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ)
        (N.En (N.sc i r M))| ≤ c0 e + r ^ 2 * c1 e)
    (hB : ∀ r, 0 ≤ r → r ≤ 1 → ∀ e ∈ N.out i,
      |Ex (N.En (N.sc i r A)) (fun x => ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ)| ≤ B e)
    (hD : ∀ r, 0 ≤ r → r ≤ 1 → |Ex (N.En (N.sc i r A)) (N.En (N.sc i r M)) - Ex (N.En A) (N.En M)|
      ≤ K * ((1 - r ^ 2) / 2)) :
    |Cv (N.En A) (bf i j O) (N.En M)|
      ≤ ∑ e ∈ N.out i, ((a0 e + c0 e) / 4 + (a1 e + c1 e) / 6) + (∑ e ∈ N.out i, B e) * (K / 24) := by
  have cq := continuous_qt
  have cv : Continuous fun x : I → S2 => O (qt (x j)) := by fun_prop
  set g0 := Ex (N.En A) (N.En M) with hg0
  have h := loc N A M i g0 cv fun x s => by simp only [update_of_ne hij.symm]
  have cf : ∀ e : P × Bool, ∀ L : P → Op,
      Continuous fun x : I → S2 => ⟪O (qt (x j)), dr L e (qt (x (N.tgt e)))⟫_ℝ := fun e L => by fun_prop
  have key := fluxB h (c0 := ∑ e ∈ N.out i, ((a0 e + c0 e) + (a1 e + c1 e)))
    (c1 := (∑ e ∈ N.out i, B e) * K - 2 * ∑ e ∈ N.out i, (a1 e + c1 e)) (fun r h0 h1 => by
    rw [← En_eq_Vr]
    have cA := continuous_En N (N.sc i r A)
    have cM := continuous_En N (N.sc i r M)
    have e1 : (fun x : I → S2 => ⟪O (qt (x j)), N.fd A i x⟫_ℝ
          * (N.rs M i x - g0 + r * ⟪N.fd M i x, qt (x i)⟫_ℝ) + ⟪O (qt (x j)), N.fd M i x⟫_ℝ)
        = fun x => ((∑ e ∈ N.out i, ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ) * N.En (N.sc i r M) x
          + -g0 * ∑ e ∈ N.out i, ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ)
          + ∑ e ∈ N.out i, ⟪O (qt (x j)), dr M e (qt (x (N.tgt e)))⟫_ℝ := by
      funext x; rw [En_sc]; simp only [Net.fd, inner_sum]; ring
    have cS : ∀ L : P → Op, Continuous fun x : I → S2 =>
        ∑ e ∈ N.out i, ⟪O (qt (x j)), dr L e (qt (x (N.tgt e)))⟫_ℝ := fun L =>
      continuous_finsetSum _ fun e _ => cf e L
    rw [e1, Ex_add cA (cadd (cmul (cS A) cM) (ccm (-g0) (cS A))) (cS M),
      Ex_add cA (cmul (cS A) cM) (ccm (-g0) (cS A)), Ex_smul]
    have e2 := Cv_sum (V := N.En (N.sc i r A)) (G := N.En (N.sc i r M)) (N.out i) cA
      (fun e => cf e A) cM
    unfold Cv at e2
    set EA := Ex (N.En (N.sc i r A)) fun x => ∑ e ∈ N.out i, ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ
    have b1 : |EA| ≤ ∑ e ∈ N.out i, B e := by
      simp only [EA]
      rw [Ex_sum cA _ fun e => cf e A]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => hB r h0 h1 e he)
    have b2 : |Ex (N.En (N.sc i r A)) fun x => ∑ e ∈ N.out i, ⟪O (qt (x j)), dr M e (qt (x (N.tgt e)))⟫_ℝ|
        ≤ ∑ e ∈ N.out i, (a0 e + r ^ 2 * a1 e) := by
      rw [Ex_sum cA _ fun e => cf e M]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ha r h0 h1 e he)
    have b3 := (Finset.abs_sum_le_sum_abs (fun e => Cv (N.En (N.sc i r A))
      (fun x => ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ) (N.En (N.sc i r M))) (N.out i)).trans
      (Finset.sum_le_sum fun e he => hc r h0 h1 e he)
    unfold Cv at b3
    rw [← e2] at b3
    have b4 := hD r h0 h1
    have b5 := mul_le_mul b1 b4 (abs_nonneg _) ((abs_nonneg _).trans b1)
    rw [← abs_mul] at b5
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at b2 b3 ⊢
    set EM := Ex (N.En (N.sc i r A)) (N.En (N.sc i r M))
    set EAM := Ex (N.En (N.sc i r A)) fun x =>
      (∑ e ∈ N.out i, ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ) * N.En (N.sc i r M) x
    set Ea := Ex (N.En (N.sc i r A)) fun x => ∑ e ∈ N.out i, ⟪O (qt (x j)), dr M e (qt (x (N.tgt e)))⟫_ℝ
    have : EAM + -g0 * EA + Ea = (EAM - EA * EM) + EA * (EM - g0) + Ea := by ring
    rw [this]
    refine (abs_add_three _ _ _).trans ?_
    linarith)
  rw [← En_eq_Vr, sc_one] at key
  have e3 : Cv (N.En A) (bf i j O) (N.En M) = Ex (N.En A) fun x => ⟪O (qt (x j)), qt (x i)⟫_ℝ
      * (N.rs M i x - g0 + 1 * ⟪N.fd M i x, qt (x i)⟫_ℝ) := by
    have : (fun x : I → S2 => ⟪O (qt (x j)), qt (x i)⟫_ℝ
        * (N.rs M i x - g0 + 1 * ⟪N.fd M i x, qt (x i)⟫_ℝ))
        = fun x => bf i j O x * N.En M x + -g0 * bf i j O x := by
      funext x; rw [En_split N M i]; simp only [bf, real_inner_comm (qt (x i))]; ring
    rw [this, Ex_add (continuous_En N A) (cmul (continuous_bf i j O) (continuous_En N M))
      (ccm (-g0) (continuous_bf i j O)), Ex_smul]
    unfold Cv; ring
  rw [e3]
  refine key.trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]; ring

/-! ### Scaling -/

theorem dr_sc (i : I) (r : ℝ) (A : P → Op) (e : P × Bool) :
    dr (N.sc i r A) e = (if N.at e.1 i then r else 1) • dr A e := by
  unfold dr Net.sc
  split_ifs
  · rfl
  · rw [one_smul]
  · exact (map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := ℍ[ℝ]) (F := ℍ[ℝ])) r (A e.1))
  · rw [one_smul]

theorem bd_sc' {m : P → ℝ} {i : I} {s : ℝ} {A : P → Op} (h : Bd N m i s A) (k : I) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1) : Bd N m i s (N.sc k r A) := by
  have key : ∀ p, ‖N.sc k r A p‖ ≤ ‖A p‖ := fun p => by
    unfold Net.sc; split_ifs
    · rw [norm_smul, Real.norm_of_nonneg h0]; exact mul_le_of_le_one_left (norm_nonneg _) h1
    · exact le_rfl
  exact ⟨fun p => (key p).trans (h.1 p), fun p hp => (key p).trans (h.2 p hp)⟩

theorem bd_self {m : P → ℝ} (i : I) {A : P → Op} (h : ∀ p, ‖A p‖ ≤ m p) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    Bd N m i r (N.sc i r A) := by
  have := (Bd.one (N := N) (i := i) h).sc h0 h1; rwa [mul_one] at this

/-- Summation over the edges at the end of `e`, the way back apart. -/
theorem split_rv (e : P × Bool) (f : P × Bool → ℝ) :
    ∑ e' ∈ N.out (N.tgt e), f e' = f (rv e) + ∑ e' ∈ (N.out (N.tgt e)).erase (rv e), f e' :=
  (Finset.add_sum_erase _ _ (rv_mem e)).symm

/-! ### Means -/

/-- Part of the bound along an edge that does not depend on the radius at its start. -/
def wa (N : Net I P) (β : ℝ) (W : P × Bool → I → ℝ) (e : P × Bool) (j : I) : ℝ :=
  if N.tgt e = j then 1 else β / 4 * ∑ e' ∈ (N.out (N.tgt e)).erase (rv e), W e' j
/-- The coefficient of the square of that radius: the way back. -/
def wb (N : Net I P) (β : ℝ) (T : I → I → ℝ) (e : P × Bool) (j : I) : ℝ :=
  if N.tgt e = j then 0 else β / 4 * T (N.src e) j

/-- The supersolution for means. -/
structure TW (N : Net I P) (β : ℝ) (T : I → I → ℝ) (W : P × Bool → I → ℝ) : Prop where
  Tn : ∀ i j, 0 ≤ T i j
  Wn : ∀ e j, 0 ≤ W e j
  diag : ∀ i, T i i = 1
  st1 : ∀ i j, i ≠ j → β / 4 * ∑ e ∈ N.out i, W e j ≤ T i j
  st2 : ∀ e j, N.src e ≠ j → wa N β W e j + 2 / 3 * wb N β T e j ≤ W e j

section mean

variable {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β * 6 / 4 < 1) (hdeg : ∀ i, (N.out i).card ≤ 6)
  {T : I → I → ℝ} {W : P × Bool → I → ℝ} (hT : TW N β T W)
include hβ hβ1 hdeg hT

theorem wa_nn (e : P × Bool) (j : I) : 0 ≤ wa N β W e j := by
  have : 0 ≤ ∑ e' ∈ (N.out (N.tgt e)).erase (rv e), W e' j := Finset.sum_nonneg fun e' _ => hT.Wn _ _
  unfold wa; split_ifs <;> positivity
theorem wb_nn (e : P × Bool) (j : I) : 0 ≤ wb N β T e j := by
  have := hT.Tn (N.src e) j
  unfold wb; split_ifs <;> positivity

theorem mean_ind (n : ℕ) : (∀ A : P → Op, (∀ p, ‖A p‖ ≤ β) → ∀ i j s O M, i ≠ j → 0 ≤ s → s ≤ 1 →
      Bd N (fun _ => β) i s A → ‖O‖ ≤ M →
      |Ex (N.En A) (bf i j O)| ≤ M * (s * (T i j + (β * 6 / 4) ^ n))) ∧
    (∀ A : P → Op, (∀ p, ‖A p‖ ≤ β) → ∀ e j O M, N.src e ≠ j → ‖O‖ ≤ M → ∀ r, 0 ≤ r → r ≤ 1 →
      |Ex (N.En (N.sc (N.src e) r A)) (bf (N.tgt e) j O)|
        ≤ M * (wa N β W e j + r ^ 2 * wb N β T e j + (β * 6 / 4) ^ n)) := by
  have hwa := wa_nn hβ hβ1 hdeg hT
  have hwb := wb_nn hβ hβ1 hdeg hT
  have triv : ∀ (A : P → Op) (i j : I) (O : Op) (M : ℝ), ‖O‖ ≤ M → |Ex (N.En A) (bf i j O)| ≤ M :=
    fun A i j O M hO => (Ex_abs_le (continuous_En N A) (continuous_bf i j O) (abs_bf_le i j O)).trans hO
  induction n with
  | zero =>
    refine ⟨fun A hA i j s O M hij hs hs1 bA hO => ?_, fun A hA e j O M he hO r r0 r1 => ?_⟩
    · have hM : 0 ≤ M := (norm_nonneg _).trans hO
      have h1 := mean_step2 (N := N) (A := A) hij (O := O) (B0 := fun _ => s * β * M) (B1 := fun _ => 0)
        (fun r r0 r1 e he => by
          rw [flip_bf, mul_zero, add_zero]
          exact triv _ _ _ _ _ (norm_flip (bA.dr he) hO))
      refine h1.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, pow_zero]
      have h3 : ((N.out i).card : ℝ) ≤ 6 := by exact_mod_cast hdeg i
      have h4 : 0 ≤ s * β * M := by positivity
      have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ s * β * M / 4 + 0 / 6)
      have h6 := mul_nonneg (mul_nonneg hM hs) (hT.Tn i j)
      have h7 := mul_le_mul_of_nonneg_left hβ1.le (mul_nonneg hM hs)
      linarith
    · have hM : 0 ≤ M := (norm_nonneg _).trans hO
      refine (triv _ _ _ _ _ hO).trans ?_
      have h1 := mul_nonneg hM (hwa e j)
      have h2 := mul_nonneg hM (mul_nonneg (sq_nonneg r) (hwb e j))
      rw [pow_zero]; linarith
  | succ n ih =>
    obtain ⟨ihP, ihQ⟩ := ih
    set ε := (β * 6 / 4) ^ n with hε
    have ε0 : 0 ≤ ε := by positivity
    have esucc : (β * 6 / 4) ^ (n + 1) = β * 6 / 4 * ε := by rw [pow_succ]; ring
    rw [esucc]
    refine ⟨fun A hA i j s O M hij hs hs1 bA hO => ?_, fun A hA e j O M he hO r r0 r1 => ?_⟩
    · have hM : 0 ≤ M := (norm_nonneg _).trans hO
      have h1 := mean_step2 (N := N) (A := A) hij (O := O)
        (B0 := fun e => s * β * M * (wa N β W e j + ε)) (B1 := fun e => s * β * M * wb N β T e j)
        (fun r r0 r1 e he => by
          have hs := N.mem_out.1 he
          have := ihQ A hA e j _ _ (by rw [hs]; exact hij) (norm_flip (bA.dr he) hO) r r0 r1
          rw [hs] at this
          rw [flip_bf]
          exact this.trans (le_of_eq (by ring)))
      refine h1.trans ?_
      have h2 : ∑ e ∈ N.out i, (s * β * M * (wa N β W e j + ε) / 4 + s * β * M * wb N β T e j / 6)
          ≤ ∑ e ∈ N.out i, (M * s * (β / 4) * W e j + M * s * (β / 4) * ε) := by
        refine Finset.sum_le_sum fun e he => ?_
        have h3 := hT.st2 e j (by rw [N.mem_out.1 he]; exact hij)
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ M * s * (β / 4))
        linarith
      refine h2.trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have h3 : ((N.out i).card : ℝ) ≤ 6 := by exact_mod_cast hdeg i
      have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ M * s * (β / 4) * ε)
      have h6 := mul_le_mul_of_nonneg_left (hT.st1 i j hij) (mul_nonneg hM hs)
      linarith
    · have hM : 0 ≤ M := (norm_nonneg _).trans hO
      have h1n := hwa e j
      have h2n := mul_nonneg (sq_nonneg r) (hwb e j)
      by_cases hk : N.tgt e = j
      · refine (triv _ _ _ _ _ hO).trans ?_
        have : wa N β W e j = 1 := by unfold wa; rw [if_pos hk]
        have h3 := mul_nonneg hM h2n
        have h4 := mul_nonneg hM (by positivity : 0 ≤ β * 6 / 4 * ε)
        rw [this]; linarith
      · set A' := N.sc (N.src e) r A with hA'
        have bA := bd_self (N := N) (m := fun _ => β) (N.src e) hA r0 r1
        have h1 := mean_step2 (N := N) (A := A') hk (O := O)
          (B0 := fun e' => if e' = rv e then r ^ 2 * β * M * (T (N.src e) j + ε) else β * M * (wa N β W e' j + ε))
          (B1 := fun e' => if e' = rv e then 0 else β * M * wb N β T e' j)
          (fun r' r0' r1' e' he' => by
            rw [flip_bf]
            split_ifs with h
            · subst h
              rw [tgt_rv]
              have hn : ‖dr A' (rv e)‖ ≤ r * β := by
                rw [norm_dr]; exact bA.2 e.1 (at_src e)
              have := ihP (N.sc (N.tgt e) r' A') (bd_sc' bA _ r0' r1').1 (N.src e) j r _ _ he r0 r1
                (bd_sc' bA _ r0' r1') (norm_flip hn hO)
              exact this.trans (le_of_eq (by ring))
            · have hs := N.mem_out.1 he'
              have := ihQ A' bA.1 e' j _ _ (by rw [hs]; exact hk)
                (norm_flip (show ‖dr A' e'‖ ≤ β by rw [norm_dr]; exact bA.1 _) hO) r' r0' r1'
              rw [hs] at this
              exact this.trans (le_of_eq (by ring)))
        refine h1.trans ?_
        rw [split_rv, if_pos rfl, if_pos rfl]
        have h2 : ∑ e' ∈ (N.out (N.tgt e)).erase (rv e),
              ((if e' = rv e then r ^ 2 * β * M * (T (N.src e) j + ε) else β * M * (wa N β W e' j + ε)) / 4
                + (if e' = rv e then 0 else β * M * wb N β T e' j) / 6)
            ≤ ∑ e' ∈ (N.out (N.tgt e)).erase (rv e), (M * (β / 4) * W e' j + M * (β / 4) * ε) := by
          refine Finset.sum_le_sum fun e' he' => ?_
          rw [if_neg (Finset.ne_of_mem_erase he'), if_neg (Finset.ne_of_mem_erase he')]
          have h3 := hT.st2 e' j (by rw [N.mem_out.1 (Finset.mem_of_mem_erase he')]; exact hk)
          have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ M * (β / 4))
          linarith
        have h3 : (((N.out (N.tgt e)).erase (rv e)).card : ℝ) + 1 ≤ 6 := by
          have := Finset.card_erase_add_one (rv_mem (N := N) e)
          have h4 := hdeg (N.tgt e)
          rw [← this] at h4
          exact_mod_cast h4
        replace h2 := h2.trans (le_of_eq (show _ = M * (β / 4) * ∑ e' ∈ (N.out (N.tgt e)).erase (rv e), W e' j
            + (((N.out (N.tgt e)).erase (rv e)).card : ℝ) * (M * (β / 4) * ε) by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]))
        have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ M * (β / 4) * ε)
        have h6 : r ^ 2 * (M * (β / 4) * ε) ≤ 1 * (M * (β / 4) * ε) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        have e1 : wa N β W e j = β / 4 * ∑ e' ∈ (N.out (N.tgt e)).erase (rv e), W e' j := by
          unfold wa; rw [if_neg hk]
        have e2 : wb N β T e j = β / 4 * T (N.src e) j := by unfold wb; rw [if_neg hk]
        rw [e1, e2]
        linarith

omit hβ1 hdeg hT in
theorem lim_n (hβ1 : β * 6 / 4 < 1) {a M b : ℝ} (h : ∀ n : ℕ, a ≤ M * (b + (β * 6 / 4) ^ n)) : a ≤ M * b := by
  have lim : Filter.Tendsto (fun n : ℕ => M * (b + (β * 6 / 4) ^ n)) Filter.atTop (nhds (M * (b + 0))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hβ1).const_add _).const_mul _
  rw [add_zero] at lim
  exact ge_of_tendsto' lim h

/-- **Means**, with a factor `s` for weak couplings at `i`. -/
theorem mP {A : P → Op} (hA : ∀ p, ‖A p‖ ≤ β) {i j : I} (hij : i ≠ j) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (bA : Bd N (fun _ => β) i s A) {O : Op} {M : ℝ} (hO : ‖O‖ ≤ M) :
    |Ex (N.En A) (bf i j O)| ≤ M * (s * T i j) := by
  have := lim_n hβ hβ1 (M := M * s) (b := T i j) fun n =>
    ((mean_ind hβ hβ1 hdeg hT n).1 A hA i j s O M hij hs hs1 bA hO).trans (le_of_eq (by ring))
  exact this.trans (le_of_eq (by ring))

/-- **Means along an edge.** -/
theorem mQ {A : P → Op} (hA : ∀ p, ‖A p‖ ≤ β) {e : P × Bool} {j : I} (he : N.src e ≠ j) {O : Op} {M : ℝ}
    (hO : ‖O‖ ≤ M) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    |Ex (N.En (N.sc (N.src e) r A)) (bf (N.tgt e) j O)| ≤ M * (wa N β W e j + r ^ 2 * wb N β T e j) :=
  lim_n hβ hβ1 fun n => (mean_ind hβ hβ1 hdeg hT n).2 A hA e j O M he hO r r0 r1

/-- Means for any couplings. -/
theorem mT {A : P → Op} (hA : ∀ p, ‖A p‖ ≤ β) (i j : I) {O : Op} {M : ℝ} (hO : ‖O‖ ≤ M) :
    |Ex (N.En A) (bf i j O)| ≤ M * T i j := by
  by_cases hij : i = j
  · subst hij
    rw [hT.diag, mul_one]
    exact (Ex_abs_le (continuous_En N A) (continuous_bf i i O) (abs_bf_le i i O)).trans hO
  · have := mP hβ hβ1 hdeg hT hA hij zero_le_one le_rfl (Bd.one hA) hO
    rwa [one_mul] at this

/-- **The mean of a bilinear form along an edge**, when the edge's own coupling does not see it. -/
theorem mean_edge {A : P → Op} (hA : ∀ p, ‖A p‖ ≤ β) (e : P × Bool) {O : Op} {M : ℝ} (hO : ‖O‖ ≤ M)
    (h0 : ∀ u : S2, ⟪O (qt u), dr A e (qt u)⟫_ℝ = 0) :
    |Ex (N.En A) (bf (N.src e) (N.tgt e) O)|
      ≤ M * (β / 4 * ∑ e' ∈ (N.out (N.src e)).erase e, W e' (N.tgt e)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hO
  have hne : N.src e ≠ N.tgt e := (N.ne e).symm
  have h1 := mean_step2 (N := N) (A := A) hne (O := O)
    (B0 := fun e' => if e' = e then 0 else β * M * wa N β W e' (N.tgt e))
    (B1 := fun e' => if e' = e then 0 else β * M * wb N β T e' (N.tgt e))
    (fun r r0 r1 e' he' => by
      split_ifs with h
      · subst h; simp only [h0]; rw [Ex_const (continuous_En N _)]; simp
      · have hs := N.mem_out.1 he'
        have := mQ hβ hβ1 hdeg hT hA (e := e') (j := N.tgt e) (by rw [hs]; exact hne)
          (norm_flip (show ‖dr A e'‖ ≤ β by rw [norm_dr]; exact hA _) hO) r0 r1
        rw [hs] at this
        rw [flip_bf]
        exact this.trans (le_of_eq (by ring)))
  refine h1.trans ?_
  rw [← Finset.add_sum_erase _ _ (N.mem_out.2 rfl : e ∈ N.out (N.src e)), if_pos rfl, if_pos rfl,
    Finset.mul_sum, Finset.mul_sum]
  simp only [zero_div, add_zero, zero_add]
  refine Finset.sum_le_sum fun e' he' => ?_
  rw [if_neg (Finset.ne_of_mem_erase he'), if_neg (Finset.ne_of_mem_erase he')]
  have h3 := hT.st2 e' (N.tgt e) (by rw [N.mem_out.1 (Finset.mem_of_mem_erase he')]; exact hne)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ M * (β / 4))
  linarith

end mean

end YangMills.TrackMM
