import YangMills.TrackBK.Flow

/-!
# Track BK (2): bilinear couplings between two colours, and the exact one-step recursion

`En N A x = Σ_p ⟨x_{b p}, A_p x_{c p}⟩` for a net `N` with ends `b p`, `c p` and linear maps `A_p`.
With the B- and C-links given the D-links the Wilson action has this form.

`mean_step`, `cov_step`, `cov_diag_step`: a mean or a covariance of a bilinear form at the link `i` is
bounded by the same quantities with `i` replaced by its neighbours. No expansion and no error term.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackBK

open TrackD TrackSD Dob

/-- Linear maps of the quaternions. -/
abbrev Op := ℍ[ℝ] →L[ℝ] ℍ[ℝ]

instance : NormedAddCommGroup Op := ContinuousLinearMap.toNormedAddCommGroup
instance : NormedSpace ℝ Op := ContinuousLinearMap.toNormedSpace
instance : Module ℝ Op := NormedSpace.toModule
instance : MulAction ℝ Op := Module.toDistribMulAction.toMulAction

/-- Two colours of links joined by plaquettes. -/
structure Net (I P : Type*) where
  b : P → I
  c : P → I
  bc : ∀ p p', b p ≠ c p'

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] (N : Net I P)

/-- Start of a directed edge. -/
def Net.src (e : P × Bool) : I := if e.2 then N.b e.1 else N.c e.1
/-- End of a directed edge. -/
def Net.tgt (e : P × Bool) : I := if e.2 then N.c e.1 else N.b e.1

theorem Net.ne (e : P × Bool) : N.tgt e ≠ N.src e := by
  unfold Net.src Net.tgt; split_ifs
  · exact (N.bc _ _).symm
  · exact N.bc _ _

/-- Edges leaving `i`. -/
def Net.out (i : I) : Finset (P × Bool) := Finset.univ.filter fun e => N.src e = i

theorem Net.mem_out {i : I} {e : P × Bool} : e ∈ N.out i ↔ N.src e = i := by simp [Net.out]

/-- The plaquette `p` contains the link `i`. -/
def Net.at (p : P) (i : I) : Prop := N.b p = i ∨ N.c p = i

instance (p : P) (i : I) : Decidable (N.at p i) := by unfold Net.at; infer_instance

theorem Net.at_out {i : I} {e : P × Bool} (h : e ∈ N.out i) : N.at e.1 i := by
  rw [N.mem_out] at h
  unfold Net.src at h; unfold Net.at
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr h

/-- The coupling along a directed edge. -/
def dr (A : P → Op) (e : P × Bool) : Op := if e.2 then A e.1 else (A e.1).adjoint

theorem norm_dr (A : P → Op) (e : P × Bool) : ‖dr A e‖ = ‖A e.1‖ := by
  unfold dr; split_ifs
  · rfl
  · exact LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (A e.1)

/-- The energy. -/
def Net.En (A : P → Op) (x : I → S2) : ℝ := ∑ p, ⟪qt (x (N.b p)), A p (qt (x (N.c p)))⟫_ℝ

/-- The field at `i`. -/
def Net.fd (A : P → Op) (i : I) (x : I → S2) : ℍ[ℝ] := ∑ e ∈ N.out i, dr A e (qt (x (N.tgt e)))

/-- The part of the energy without `i`. -/
def Net.rs (A : P → Op) (i : I) (x : I → S2) : ℝ :=
  ∑ p, if N.at p i then 0 else ⟪qt (x (N.b p)), A p (qt (x (N.c p)))⟫_ℝ

/-- Couplings at `i` scaled by `r`. -/
def Net.sc (i : I) (r : ℝ) (A : P → Op) (p : P) : Op := if N.at p i then r • A p else A p

theorem continuous_En (A : P → Op) : Continuous (N.En A) := by
  have cq := continuous_qt
  unfold Net.En; fun_prop

theorem continuous_fd (A : P → Op) (i : I) : Continuous (N.fd A i) := by
  have cq := continuous_qt
  unfold Net.fd; fun_prop

theorem continuous_rs (A : P → Op) (i : I) : Continuous (N.rs A i) := by
  have cq := continuous_qt
  unfold Net.rs
  refine continuous_finsetSum _ fun p _ => ?_
  split_ifs <;> fun_prop

theorem ind_fd (A : P → Op) (i : I) : Ind i (N.fd A i) := by
  intro x s
  unfold Net.fd
  refine Finset.sum_congr rfl fun e he => ?_
  rw [update_of_ne (fun h => N.ne e (h.trans (N.mem_out.1 he).symm))]

theorem ind_rs (A : P → Op) (i : I) : Ind i (N.rs A i) := by
  intro x s
  unfold Net.rs
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · rfl
  · unfold Net.at at h; push Not at h
    rw [update_of_ne h.1, update_of_ne h.2]

/-- **The energy scaled at `i`.** -/
theorem En_sc (A : P → Op) (i : I) (r : ℝ) (x : I → S2) :
    N.En (N.sc i r A) x = N.rs A i x + r * ⟪N.fd A i x, qt (x i)⟫_ℝ := by
  have e1 : ⟪N.fd A i x, qt (x i)⟫_ℝ
      = ∑ p, if N.at p i then ⟪qt (x (N.b p)), A p (qt (x (N.c p)))⟫_ℝ else 0 := by
    unfold Net.fd Net.out
    rw [sum_inner, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Fintype.sum_bool, Net.src, Net.tgt, dr, if_true, Bool.false_eq_true, if_false, Net.at]
    by_cases hb : N.b p = i
    · have hc : N.c p ≠ i := fun e => N.bc p p (hb.trans e.symm)
      simp only [hb, hc, if_true, if_false, add_zero, true_or]
      exact real_inner_comm _ _
    · by_cases hc : N.c p = i
      · simp only [hb, hc, if_true, if_false, zero_add, or_true]
        rw [ContinuousLinearMap.adjoint_inner_left]
      · simp [hb, hc]
  rw [e1]
  unfold Net.En Net.rs Net.sc
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · simp [inner_smul_right]
  · simp

theorem sc_one (A : P → Op) (i : I) : N.sc i 1 A = A := by
  funext p; unfold Net.sc; split_ifs <;> simp

theorem En_eq_Vr (A : P → Op) (i : I) (r : ℝ) :
    N.En (N.sc i r A) = Vr i (N.rs A i) (N.fd A i) r := by
  funext x; exact En_sc N A i r x

theorem En_split (A : P → Op) (i : I) (x : I → S2) :
    N.En A x = N.rs A i x + 1 * ⟪N.fd A i x, qt (x i)⟫_ℝ := by
  have := En_sc N A i 1 x
  rwa [sc_one] at this

/-- A bilinear form. -/
def bf (i j : I) (O : Op) (x : I → S2) : ℝ := ⟪qt (x i), O (qt (x j))⟫_ℝ

theorem continuous_bf (i j : I) (O : Op) : Continuous (bf i j O) := by
  have cq := continuous_qt
  unfold bf; fun_prop

theorem abs_bf_le (i j : I) (O : Op) (x : I → S2) : |bf i j O x| ≤ ‖O‖ := by
  unfold bf
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := O.le_opNorm (qt (x j))
  rw [norm_qt, mul_one] at this
  rwa [norm_qt, one_mul]

theorem bf_symm (i j : I) (O : Op) : bf i j O = bf j i O.adjoint := by
  funext x; unfold bf
  rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

theorem cmul {F G : (I → S2) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Continuous fun x => F x * G x := hF.mul hG
theorem cadd {F G : (I → S2) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Continuous fun x => F x + G x := hF.add hG
theorem csub {F G : (I → S2) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Continuous fun x => F x - G x := hF.sub hG
theorem ccm (r : ℝ) {F : (I → S2) → ℝ} (hF : Continuous F) : Continuous fun x => r * F x :=
  continuous_const.mul hF

/-- Covariance. -/
def Cv (V F G : (I → S2) → ℝ) : ℝ := Ex V (fun x => F x * G x) - Ex V F * Ex V G

theorem Cv_abs_le {V F G : (I → S2) → ℝ} (hV : Continuous V) (hF : Continuous F) (hG : Continuous G)
    {a b : ℝ} (ha : ∀ x, |F x| ≤ a) (hb : ∀ x, |G x| ≤ b) : |Cv V F G| ≤ 2 * (a * b) := by
  have h0 : 0 ≤ a := (abs_nonneg _).trans (ha fun _ => 1)
  have h1 := Ex_abs_le hV (cmul hF hG) (M := a * b) fun x => by
    rw [abs_mul]; exact mul_le_mul (ha x) (hb x) (abs_nonneg _) h0
  have h2 : |Ex V F * Ex V G| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul (Ex_abs_le hV hF ha) (Ex_abs_le hV hG hb) (abs_nonneg _) h0
  unfold Cv
  refine (abs_sub _ _).trans ?_
  linarith

theorem Cv_sum {κ : Type*} (s : Finset κ) {V G : (I → S2) → ℝ} {F : κ → (I → S2) → ℝ}
    (hV : Continuous V) (hF : ∀ k, Continuous (F k)) (hG : Continuous G) :
    Cv V (fun x => ∑ k ∈ s, F k x) G = ∑ k ∈ s, Cv V (F k) G := by
  unfold Cv
  simp only [Finset.sum_mul]
  rw [Ex_sum hV s fun k => cmul (hF k) hG, Ex_sum hV s hF, Finset.sum_mul, ← Finset.sum_sub_distrib]

/-! ### The local data of a net -/

theorem loc (A M : P → Op) (i : I) (g0 : ℝ) {v : (I → S2) → ℍ[ℝ]} (cv : Continuous v) (iv : Ind i v) :
    Loc i (N.rs A i) (fun x => N.rs M i x - g0) (N.fd A i) (N.fd M i) v where
  ck := continuous_rs N A i
  cα := (continuous_rs N M i).sub continuous_const
  cφ := continuous_fd N A i
  cγ := continuous_fd N M i
  cv := cv
  ik := ind_rs N A i
  iα := fun x s => by simp only [ind_rs N M i x s]
  iφ := ind_fd N A i
  iγ := ind_fd N M i
  iv := iv

variable {N}

/-- **One step for a mean.** -/
theorem mean_step {A : P → Op} {i j : I} (hij : i ≠ j) {O : Op} {B : P × Bool → ℝ}
    (hB : ∀ r, 0 ≤ r → r ≤ 1 → ∀ e ∈ N.out i,
      |Ex (N.En (N.sc i r A)) (fun x => ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ)| ≤ B e) :
    |Ex (N.En A) (bf i j O)| ≤ (∑ e ∈ N.out i, B e) / 4 := by
  have cq := continuous_qt
  have cv : Continuous fun x : I → S2 => O (qt (x j)) := by fun_prop
  have h : Loc i (N.rs A i) (fun _ => (1:ℝ)) (N.fd A i) (fun _ => 0) (fun x => O (qt (x j))) :=
    { ck := continuous_rs N A i, cα := continuous_const, cφ := continuous_fd N A i
      cγ := continuous_const, cv := cv, ik := ind_rs N A i, iα := fun _ _ => rfl
      iφ := ind_fd N A i, iγ := fun _ _ => rfl
      iv := fun x s => by simp only [update_of_ne hij.symm] }
  have key := fluxB h (c0 := ∑ e ∈ N.out i, B e) (c1 := 0) (fun r h0 h1 => by
    rw [zero_mul, add_zero, ← En_eq_Vr]
    have e1 : (fun x : I → S2 => ⟪O (qt (x j)), N.fd A i x⟫_ℝ * (1 + r * ⟪(0 : ℍ[ℝ]), qt (x i)⟫_ℝ)
        + ⟪O (qt (x j)), (0 : ℍ[ℝ])⟫_ℝ)
        = fun x => ∑ e ∈ N.out i, ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ := by
      funext x; simp [Net.fd, inner_sum]
    rw [e1, Ex_sum (continuous_En N _) _ fun e => by fun_prop]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => hB r h0 h1 e he))
  rw [← En_eq_Vr, sc_one, zero_div, add_zero] at key
  have e2 : bf i j O = fun x => ⟪O (qt (x j)), qt (x i)⟫_ℝ * (1 + 1 * ⟪(0 : ℍ[ℝ]), qt (x i)⟫_ℝ) := by
    funext x; simp [bf, real_inner_comm]
  rw [e2]; exact key

/-- **One step for a covariance.** -/
theorem cov_step {A M : P → Op} {i j : I} (hij : i ≠ j) {O : Op} {a c B : P × Bool → ℝ} {D K : ℝ}
    (ha : ∀ r, 0 ≤ r → r ≤ 1 → ∀ e ∈ N.out i,
      |Ex (N.En (N.sc i r A)) (fun x => ⟪O (qt (x j)), dr M e (qt (x (N.tgt e)))⟫_ℝ)| ≤ a e)
    (hc : ∀ r, 0 ≤ r → r ≤ 1 → ∀ e ∈ N.out i,
      |Cv (N.En (N.sc i r A)) (fun x => ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ)
        (N.En (N.sc i r M))| ≤ c e)
    (hB : ∀ r, 0 ≤ r → r ≤ 1 → ∀ e ∈ N.out i,
      |Ex (N.En (N.sc i r A)) (fun x => ⟪O (qt (x j)), dr A e (qt (x (N.tgt e)))⟫_ℝ)| ≤ B e)
    (hD : ∀ r, 0 ≤ r → r ≤ 1 → |Ex (N.En (N.sc i r A)) (N.En (N.sc i r M)) - Ex (N.En A) (N.En M)|
      ≤ D + K * ((1 - r ^ 2) / 2)) :
    |Cv (N.En A) (bf i j O) (N.En M)|
      ≤ (∑ e ∈ N.out i, (a e + c e)) / 4 + (∑ e ∈ N.out i, B e) * (D / 4 + K / 24) := by
  have cq := continuous_qt
  have cv : Continuous fun x : I → S2 => O (qt (x j)) := by fun_prop
  set g0 := Ex (N.En A) (N.En M) with hg0
  have h := loc N A M i g0 cv fun x s => by simp only [update_of_ne hij.symm]
  have cf : ∀ e : P × Bool, ∀ L : P → Op,
      Continuous fun x : I → S2 => ⟪O (qt (x j)), dr L e (qt (x (N.tgt e)))⟫_ℝ := fun e L => by fun_prop
  have key := fluxB h (c0 := ∑ e ∈ N.out i, (a e + c e) + (∑ e ∈ N.out i, B e) * D)
    (c1 := (∑ e ∈ N.out i, B e) * K) (fun r h0 h1 => by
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
        ≤ ∑ e ∈ N.out i, a e := by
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
    rw [Finset.sum_add_distrib]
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
  refine key.trans (le_of_eq ?_); ring

/-- **One step for a quadratic form.** -/
theorem cov_diag_step {A M : P → Op} {i : I} {O : Op} {a c B : P × Bool → ℝ} {D K : ℝ}
    (hD0 : 0 ≤ D) (hK0 : 0 ≤ K)
    (ha : ∀ r, 0 ≤ r → r ≤ 1 → ∀ e ∈ N.out i,
      |Ex (N.En (N.sc i r A)) (fun x => ⟪O (qt (x i)), dr M e (qt (x (N.tgt e)))⟫_ℝ)| ≤ r * a e)
    (hc : ∀ r, 0 ≤ r → r ≤ 1 → ∀ e ∈ N.out i,
      |Cv (N.En (N.sc i r A)) (fun x => ⟪O (qt (x i)), dr A e (qt (x (N.tgt e)))⟫_ℝ)
        (N.En (N.sc i r M))| ≤ r * c e)
    (hB : ∀ r, 0 ≤ r → r ≤ 1 → ∀ e ∈ N.out i,
      |Ex (N.En (N.sc i r A)) (fun x => ⟪O (qt (x i)), dr A e (qt (x (N.tgt e)))⟫_ℝ)| ≤ r * B e)
    (hD : ∀ r, 0 ≤ r → r ≤ 1 → |Ex (N.En (N.sc i r A)) (N.En (N.sc i r M)) - Ex (N.En A) (N.En M)|
      ≤ K * ((1 - r ^ 2) / 2)) :
    |Cv (N.En A) (bf i i O) (N.En M)|
      ≤ ‖O‖ * K / 6 + (∑ e ∈ N.out i, (a e + c e)) / 6 + (∑ e ∈ N.out i, B e) * K / 48 := by
  have cq := continuous_qt
  set g0 := Ex (N.En A) (N.En M) with hg0
  have h := loc N A M i g0 (v := fun _ => 0) continuous_const fun x s => rfl
  have cf : ∀ e : P × Bool, ∀ L : P → Op,
      Continuous fun x : I → S2 => ⟪O (qt (x i)), dr L e (qt (x (N.tgt e)))⟫_ℝ := fun e L => by fun_prop
  have key := quadB h O (c0 := 4 * ‖O‖ * K) (c1 := ∑ e ∈ N.out i, (a e + c e))
    (c2 := (∑ e ∈ N.out i, B e) * K) (d := 0) (fun r h0 h1 => by
    rw [← En_eq_Vr]
    have cA := continuous_En N (N.sc i r A)
    have cM := continuous_En N (N.sc i r M)
    have e1 : (fun x : I → S2 => trq O * (N.rs M i x - g0 + r * ⟪N.fd M i x, qt (x i)⟫_ℝ)
          + r * (⟪O (qt (x i)), N.fd A i x⟫_ℝ
          * (N.rs M i x - g0 + r * ⟪N.fd M i x, qt (x i)⟫_ℝ) + ⟪O (qt (x i)), N.fd M i x⟫_ℝ))
        = fun x => (trq O * (N.En (N.sc i r M) x - g0)
          + r * ((∑ e ∈ N.out i, ⟪O (qt (x i)), dr A e (qt (x (N.tgt e)))⟫_ℝ) * N.En (N.sc i r M) x))
          + r * (-g0 * (∑ e ∈ N.out i, ⟪O (qt (x i)), dr A e (qt (x (N.tgt e)))⟫_ℝ)
          + ∑ e ∈ N.out i, ⟪O (qt (x i)), dr M e (qt (x (N.tgt e)))⟫_ℝ) := by
      funext x; rw [En_sc]; simp only [Net.fd, inner_sum]; ring
    have cS : ∀ L : P → Op, Continuous fun x : I → S2 =>
        ∑ e ∈ N.out i, ⟪O (qt (x i)), dr L e (qt (x (N.tgt e)))⟫_ℝ := fun L =>
      continuous_finsetSum _ fun e _ => cf e L
    rw [e1, Ex_add cA (cadd (ccm (trq O) (csub cM continuous_const)) (ccm r (cmul (cS A) cM)))
        (ccm r (cadd (ccm (-g0) (cS A)) (cS M))),
      Ex_add cA (ccm (trq O) (csub cM continuous_const)) (ccm r (cmul (cS A) cM)),
      Ex_smul, Ex_smul, Ex_smul, Ex_sub cA cM continuous_const, Ex_const cA,
      Ex_add cA (ccm (-g0) (cS A)) (cS M), Ex_smul]
    have e2 := Cv_sum (V := N.En (N.sc i r A)) (G := N.En (N.sc i r M)) (N.out i) cA
      (fun e => cf e A) cM
    unfold Cv at e2
    set EA := Ex (N.En (N.sc i r A)) fun x => ∑ e ∈ N.out i, ⟪O (qt (x i)), dr A e (qt (x (N.tgt e)))⟫_ℝ
    have b1 : |EA| ≤ r * ∑ e ∈ N.out i, B e := by
      simp only [EA]
      rw [Ex_sum cA _ fun e => cf e A, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => hB r h0 h1 e he)
    have b2 : |Ex (N.En (N.sc i r A)) fun x => ∑ e ∈ N.out i, ⟪O (qt (x i)), dr M e (qt (x (N.tgt e)))⟫_ℝ|
        ≤ r * ∑ e ∈ N.out i, a e := by
      rw [Ex_sum cA _ fun e => cf e M, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ha r h0 h1 e he)
    have b3 := (Finset.abs_sum_le_sum_abs (fun e => Cv (N.En (N.sc i r A))
      (fun x => ⟪O (qt (x i)), dr A e (qt (x (N.tgt e)))⟫_ℝ) (N.En (N.sc i r M))) (N.out i)).trans
      (Finset.sum_le_sum fun e he => hc r h0 h1 e he)
    unfold Cv at b3
    rw [← e2, ← Finset.mul_sum] at b3
    have b4 := hD r h0 h1
    have b5 := mul_le_mul b1 b4 (abs_nonneg _) ((abs_nonneg _).trans b1)
    rw [← abs_mul] at b5
    have b6 := mul_le_mul (abs_trq_le O) b4 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at b6
    rw [Finset.sum_add_distrib]
    set EM := Ex (N.En (N.sc i r A)) (N.En (N.sc i r M))
    set EAM := Ex (N.En (N.sc i r A)) fun x =>
      (∑ e ∈ N.out i, ⟪O (qt (x i)), dr A e (qt (x (N.tgt e)))⟫_ℝ) * N.En (N.sc i r M) x
    set Ea := Ex (N.En (N.sc i r A)) fun x => ∑ e ∈ N.out i, ⟪O (qt (x i)), dr M e (qt (x (N.tgt e)))⟫_ℝ
    have : trq O * (EM - g0) + r * EAM + r * (-g0 * EA + Ea)
        = trq O * (EM - g0) + r * ((EAM - EA * EM) + EA * (EM - g0) + Ea) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have b7 : |(EAM - EA * EM) + EA * (EM - g0) + Ea| ≤ r * ∑ e ∈ N.out i, c e
        + (r * ∑ e ∈ N.out i, B e) * (K * ((1 - r ^ 2) / 2)) + r * ∑ e ∈ N.out i, a e :=
      (abs_add_three _ _ _).trans (by linarith)
    have b8 := mul_le_mul_of_nonneg_left b7 h0
    rw [abs_mul r, abs_of_nonneg h0]
    refine (add_le_add b6 b8).trans (le_of_eq ?_)
    ring)
  rw [← En_eq_Vr, sc_one] at key
  have e3 : Cv (N.En A) (bf i i O) (N.En M) = Ex (N.En A) fun x => ⟪O (qt (x i)), qt (x i)⟫_ℝ
      * (N.rs M i x - g0 + 1 * ⟪N.fd M i x, qt (x i)⟫_ℝ) := by
    have : (fun x : I → S2 => ⟪O (qt (x i)), qt (x i)⟫_ℝ
        * (N.rs M i x - g0 + 1 * ⟪N.fd M i x, qt (x i)⟫_ℝ))
        = fun x => bf i i O x * N.En M x + -g0 * bf i i O x := by
      funext x; rw [En_split N M i]; simp only [bf, real_inner_comm (qt (x i))]; ring
    rw [this, Ex_add (continuous_En N A) (cmul (continuous_bf i i O) (continuous_En N M))
      (ccm (-g0) (continuous_bf i i O)), Ex_smul]
    unfold Cv; ring
  rw [e3]
  refine key.trans (le_of_eq ?_); ring

/-- The mean of the second energy moves little with the radius. -/
theorem mean_move {A M : P → Op} {i : I} {K : ℝ}
    (hb : ∀ r, 0 ≤ r → r ≤ 1 → ∑ e ∈ N.out i,
      (|Ex (N.En (N.sc i r A)) (bf i (N.tgt e) (dr M e))|
        + |Cv (N.En (N.sc i r A)) (bf i (N.tgt e) (dr A e)) (N.En (N.sc i r M))|) ≤ K * r)
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    |Ex (N.En (N.sc i r A)) (N.En (N.sc i r M)) - Ex (N.En A) (N.En M)| ≤ K * ((1 - r ^ 2) / 2) := by
  have h := loc N A M i 0 (v := fun _ => 0) continuous_const fun x s => rfl
  have eM : ∀ r, (fun x => N.rs M i x - 0 + r * ⟪N.fd M i x, qt (x i)⟫_ℝ) = N.En (N.sc i r M) := by
    intro r; funext x; rw [En_sc]; ring
  have key := meanB h (K := K) (fun r h0 h1 => by
    rw [← En_eq_Vr]
    have cA := continuous_En N (N.sc i r A)
    have cM := continuous_En N (N.sc i r M)
    have e1 : ∀ L : P → Op, (fun x : I → S2 => ⟪N.fd L i x, qt (x i)⟫_ℝ)
        = fun x => ∑ e ∈ N.out i, bf i (N.tgt e) (dr L e) x := by
      intro L; funext x; simp only [Net.fd, bf]; rw [real_inner_comm, inner_sum]
    have e2 := Cv_sum (V := N.En (N.sc i r A)) (G := N.En (N.sc i r M)) (N.out i) cA
      (fun e => continuous_bf i (N.tgt e) (dr A e)) cM
    have e3 : (fun x => ⟪N.fd A i x, qt (x i)⟫_ℝ * (N.rs M i x - 0 + r * ⟪N.fd M i x, qt (x i)⟫_ℝ))
        = fun x => (∑ e ∈ N.out i, bf i (N.tgt e) (dr A e) x) * N.En (N.sc i r M) x := by
      funext x; rw [← congrFun (e1 A) x, ← congrFun (eM r) x]
    rw [e3, eM r, e1 A, e1 M]
    change |_ + Cv _ _ _| ≤ _
    rw [e2, Ex_sum cA _ fun e => continuous_bf i (N.tgt e) (dr M e), ← Finset.sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun e _ => abs_add_le _ _).trans (hb r h0 h1))) h0 h1
  rw [eM r, eM 1, ← En_eq_Vr, ← En_eq_Vr, sc_one, sc_one] at key
  exact key

end YangMills.TrackBK
