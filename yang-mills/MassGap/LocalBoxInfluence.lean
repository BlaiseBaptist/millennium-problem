import MassGap.LocalBoxHeat

/-! # A finite-box influence condition gives mixing in mean square

`BlockContracts` is a Dobrushin-Shlosman condition for blocks of cells: `k i y z` bounds the
influence of the boundary cell `y` on the cell `z` of block `i`, and for each cell `z` the total
influence, summed over the blocks that contain it, is below the number of those blocks. It speaks
only about conditional laws in one block at a time.

`weight_mixing`: it gives decay of correlations of far observables with the product of their
**mean-square** norms as constant. Usual forms have sup norms, which are useless for fields whose
sup norm diverges with the inverse spacing.

`conserved_of_mixing`: the price. A quantity that can be read off in two far places must be almost
constant. So with several magnetic flux classes the condition can hold only class by class. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [MeasurableSpace X]

/-- `a y` bounds the change of `f` when only the cell `y` changes, inside the support of `w`. -/
def Osc (cell : T → Q) (w : (T → X) → ℝ) (f : (T → X) → ℂ) (a : Q → ℝ) : Prop :=
  ∀ (y : Q) (U V : T → X), 0 < w U → 0 < w V → (∀ e, cell e ≠ y → U e = V e) → ‖f U - f V‖ ≤ a y

/-- **The finite-box condition**, with margin `δ`. The first clause bounds the effect on the heat
bath of block `i` of a change in one cell `y`: the direct term if `y` is outside the block, and the
influences of `y` on the cells of the block. The second clause asks that influences received by a
cell are on average below `1`. -/
def BlockContracts (μ : Measure X) (cell : T → Q) (w : (T → X) → ℝ) (Λ : ι → Finset Q)
    (δ : ℝ) : Prop :=
  ∃ k : ι → Q → Q → ℝ, (∀ i y z, 0 ≤ k i y z) ∧
    (∀ i, ∀ f ∈ bounded T X, ∀ a : Q → ℝ, (∀ z, 0 ≤ a z) → Osc cell w f a →
      Osc cell w (heat μ cell w (Λ i) f) fun y =>
        (if y ∈ Λ i then 0 else a y) + ∑ z ∈ Λ i, k i y z * a z) ∧
    ∀ z, (∑ i with z ∈ Λ i, ∑ y, k i y z) + δ ≤ #{i | z ∈ Λ i}

/-- Any two configurations of the support are joined by a bounded number of changes of one cell
that stay in the support. Automatic if the weight is positive everywhere. -/
def Joined (cell : T → Q) (w : (T → X) → ℝ) : Prop :=
  ∃ M : ℕ, ∀ U V : T → X, 0 < w U → 0 < w V → ∃ path : ℕ → T → X, path 0 = U ∧ path M = V ∧
    (∀ j, 0 < w (path j)) ∧ ∀ j, ∃ y, ∀ e, cell e ≠ y → path j e = path (j + 1) e

theorem joined_of_pos [Nonempty Q] (cell : T → Q) {w : (T → X) → ℝ} (hw : ∀ U, 0 < w U) : Joined cell w := by
  classical
  let n := Fintype.card Q
  let en := Fintype.equivFin Q
  refine ⟨n, fun U V _ _ => ⟨fun j e => if (en (cell e) : ℕ) < j then V e else U e, ?_, ?_,
    fun j => hw _, fun j => ?_⟩⟩
  · funext e; simp
  · funext e; exact if_pos (en (cell e)).2
  · by_cases hj : j < n
    · refine ⟨en.symm ⟨j, hj⟩, fun e he => ?_⟩
      have h1 : (en (cell e) : ℕ) ≠ j := fun h => he (by
        rw [Equiv.eq_symm_apply]; exact Fin.ext h)
      by_cases h2 : (en (cell e) : ℕ) < j
      · simp only [if_pos h2, if_pos (Nat.lt_succ_of_lt h2)]
      · have h3 : ¬ (en (cell e) : ℕ) < j + 1 := by omega
        simp only [if_neg h2, if_neg h3]
    · refine ⟨Classical.arbitrary Q, fun e _ => ?_⟩
      have h1 : (en (cell e) : ℕ) < j := lt_of_lt_of_le (en (cell e)).2 (not_lt.1 hj)
      simp only [if_pos h1, if_pos (Nat.lt_succ_of_lt h1)]

variable {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ}
  {Λ Λ' : ι → Finset Q}

theorem osc_avg [Nonempty ι] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) {δ : ℝ}
    (h : BlockContracts μ cell w.toFun Λ δ) (g : Obs w) {a : Q → ℝ} (ha : ∀ z, 0 ≤ a z)
    (hg : Osc cell w.toFun g a) :
    ∃ a' : Q → ℝ, (∀ z, 0 ≤ a' z) ∧ Osc cell w.toFun (avg (fun i => (s i).map w) g) a' ∧
      ∑ z, a' z ≤ Real.exp (-(δ / Fintype.card ι)) * ∑ z, a z := by
  classical
  obtain ⟨k, k0, k1, k2⟩ := h
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card ι : ℝ) with hndef
  let b : ι → Q → ℝ := fun i y => (if y ∈ Λ i then 0 else a y) + ∑ z ∈ Λ i, k i y z * a z
  have b0 : ∀ i y, 0 ≤ b i y := fun i y => add_nonneg (by split_ifs; exacts [le_rfl, ha y])
    (sum_nonneg fun z _ => mul_nonneg (k0 i y z) (ha z))
  refine ⟨fun y => n⁻¹ * ∑ i, b i y, fun y => mul_nonneg (inv_nonneg.2 hn.le)
    (sum_nonneg fun i _ => b0 i y), ?_, ?_⟩
  · intro y U V hU hV hUV
    have e : ∀ W, 0 < w.toFun W → avg (fun i => (s i).map w) g W =
        (Fintype.card ι : ℂ)⁻¹ * ∑ i, heat μ cell w.toFun (Λ i) g.1 W := fun W hW => by
      rw [avg_apply]
      have : ∀ t : Finset ι, (∑ i ∈ t, (s i).map w g : Obs w) W =
          ∑ i ∈ t, heat μ cell w.toFun (Λ i) g.1 W := fun t => by
        induction t using Finset.induction_on with
        | empty => rfl
        | insert i t hi ih =>
          rw [sum_insert hi, sum_insert hi, ← ih, (s i).heat_eq g.1 hW]; rfl
      rw [← this]; rfl
    show ‖avg (fun i => (s i).map w) g U - avg (fun i => (s i).map w) g V‖ ≤ _
    rw [e U hU, e V hV, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (sum_le_sum fun i _ => k1 i g.1 g.2 a ha hg y U V hU hV hUV)) (inv_nonneg.2 hn.le)
  · rw [← mul_sum, inv_mul_le_iff₀ hn, sum_comm]
    have e1 : ∀ i, ∑ y, b i y = ∑ z, ((if z ∈ Λ i then 0 else a z) +
        if z ∈ Λ i then (∑ y, k i y z) * a z else 0) := fun i => by
      simp only [b, sum_add_distrib]
      congr 1
      rw [sum_comm, ← sum_filter, filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun z _ => (sum_mul _ _ _).symm
    simp_rw [e1]
    rw [sum_comm, mul_left_comm, mul_sum, mul_sum]
    refine sum_le_sum fun z _ => ?_
    have e2 : ∑ i, ((if z ∈ Λ i then 0 else a z) + if z ∈ Λ i then (∑ y, k i y z) * a z else 0) =
        (n - #{i | z ∈ Λ i} + ∑ i with z ∈ Λ i, ∑ y, k i y z) * a z := by
      have e3 : ∀ i, (if z ∈ Λ i then 0 else a z) = a z - if z ∈ Λ i then a z else 0 := fun i => by
        split_ifs <;> simp
      rw [sum_add_distrib]
      simp_rw [e3]
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter, ← sum_filter,
        sum_const, nsmul_eq_mul, ← sum_mul]
      ring
    rw [e2]
    have h3 : 1 - δ / n ≤ Real.exp (-(δ / n)) := by
      linarith [Real.add_one_le_exp (-(δ / n))]
    have h4 : n - #{i | z ∈ Λ i} + ∑ i with z ∈ Λ i, ∑ y, k i y z ≤ n * (1 - δ / n) := by
      have : n * (1 - δ / n) = n - δ := by field_simp
      rw [this]; linarith [k2 z]
    calc _ ≤ n * (1 - δ / n) * a z := mul_le_mul_of_nonneg_right h4 (ha z)
      _ ≤ n * Real.exp (-(δ / n)) * a z := by gcongr; exact ha z
      _ = _ := by ring

theorem osc_iterate [Nonempty ι] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) {δ : ℝ}
    (h : BlockContracts μ cell w.toFun Λ δ) (f : Obs w) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      ∃ a : Q → ℝ, (∀ z, 0 ≤ a z) ∧ Osc cell w.toFun ((avg (fun i => (s i).map w) ^ m) f) a ∧
        ∑ z, a z ≤ C * Real.exp (-(δ / Fintype.card ι)) ^ m := by
  obtain ⟨-, C, hC⟩ := f.2
  have hC' : ∀ U, ‖f U‖ ≤ max C 0 := fun U => (hC U).trans (le_max_left _ _)
  have h0 : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨∑ _z : Q, 2 * max C 0, sum_nonneg fun _ _ => by positivity, fun m => ?_⟩
  induction m with
  | zero =>
    exact ⟨fun _ => 2 * max C 0, fun _ => by positivity, fun y U V _ _ _ =>
      (norm_sub_le (f U) (f V)).trans (by linarith [hC' U, hC' V]), by simp⟩
  | succ m ih =>
    obtain ⟨a, a0, a1, a2⟩ := ih
    obtain ⟨b, b0, b1, b2⟩ := osc_avg s h _ a0 a1
    refine ⟨b, b0, by rw [pow_succ', Module.End.mul_apply]; exact b1, b2.trans ?_⟩
    calc _ ≤ Real.exp (-(δ / Fintype.card ι)) * _ :=
          mul_le_mul_of_nonneg_left a2 (Real.exp_pos _).le
      _ = _ := by ring

theorem norm_sub_le_of_joined (J : Joined cell w.toFun) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (f : (T → X) → ℂ) (a : Q → ℝ), (∀ z, 0 ≤ a z) → Osc cell w.toFun f a →
      ∀ U V, 0 < w.toFun U → 0 < w.toFun V → ‖f U - f V‖ ≤ M * ∑ z, a z := by
  obtain ⟨M, J⟩ := J
  refine ⟨M, Nat.cast_nonneg M, fun f a ha hf U V hU hV => ?_⟩
  obtain ⟨path, p0, pM, pw, pj⟩ := J U V hU hV
  have key : ∀ j : ℕ, ‖f (path 0) - f (path j)‖ ≤ j * ∑ z, a z := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨y, hy⟩ := pj j
      have h1 := hf y _ _ (pw j) (pw (j + 1)) hy
      have h2 : a y ≤ ∑ z, a z := single_le_sum (fun z _ => ha z) (mem_univ y)
      calc _ ≤ ‖f (path 0) - f (path j)‖ + ‖f (path j) - f (path (j + 1))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ j * ∑ z, a z + ∑ z, a z := add_le_add ih (h1.trans h2)
        _ = _ := by push_cast; ring
  have := key M
  rwa [p0, pM] at this

theorem bath_one (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hsub : ∀ i, Λ i ⊆ Λ' i) (i : ι) :
    (s i).map w (Obs.one w) = Obs.one w :=
  (local_bath cell w Λ Λ' hsub s).fix i ∅ _ (fun _ _ _ => rfl) (disjoint_empty_left _)

/-- Every observable relaxes to its mean at the rate of the finite-box condition. -/
theorem relax [Nonempty ι] (hsub : ∀ i, Λ i ⊆ Λ' i) (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i))
    {δ : ℝ} (h : BlockContracts μ cell w.toFun Λ δ) (J : Joined cell w.toFun) (f : Obs w) :
    ∃ C : ℝ, ∀ m : ℕ, ‖(avg (fun i => (s i).map w) ^ m) (f - ⟪Obs.one w, f⟫_ℂ • Obs.one w)‖ ≤
      C * Real.exp (-(δ / Fintype.card ι)) ^ m := by
  obtain ⟨C, hC, it⟩ := osc_iterate s h f
  obtain ⟨M, hM, jo⟩ := norm_sub_le_of_joined J
  have loc := local_bath cell w Λ Λ' hsub s
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have fix1 : avg (fun i => (s i).map w) (Obs.one w) = Obs.one w := by
    rw [avg_apply]; simp only [bath_one s hsub, sum_const, card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have fixp : ∀ m : ℕ, (avg (fun i => (s i).map w) ^ m) (Obs.one w) = Obs.one w := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Module.End.mul_apply, fix1, ih]
  have inv : ∀ m : ℕ, ⟪Obs.one w, (avg (fun i => (s i).map w) ^ m) f⟫_ℂ = ⟪Obs.one w, f⟫_ℂ :=
    fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Module.End.mul_apply, ← loc.avg_sym, fix1, ih]
  refine ⟨M * C, fun m => ?_⟩
  obtain ⟨a, a0, a1, a2⟩ := it m
  set g : Obs w := (avg (fun i => (s i).map w) ^ m) f with hg
  have e : (avg (fun i => (s i).map w) ^ m) (f - ⟪Obs.one w, f⟫_ℂ • Obs.one w) =
      g - ⟪Obs.one w, g⟫_ℂ • Obs.one w := by rw [map_sub, map_smul, fixp, inv]
  have hS : 0 ≤ M * ∑ z, a z := mul_nonneg hM (sum_nonneg fun z _ => a0 z)
  rw [e]
  refine (Obs.norm_le_of_support w hS fun U hU => ?_).trans
    ((mul_le_mul_of_nonneg_left a2 hM).trans_eq (by ring))
  have e2 : (g - ⟪Obs.one w, g⟫_ℂ • Obs.one w : Obs w) U = w.mean fun V => g U - g V := by
    have h1 : (w.mean fun V => g U - g V) = g U - w.mean g := by
      have h2 := w.mean_add (F := fun _ => g U) (G := fun V => (-1 : ℂ) * g V)
        (⟨measurable_const, ‖g U‖, fun _ => le_rfl⟩) ((bounded T X).smul_mem (-1 : ℂ) g.2)
      rw [w.mean_const, w.mean_smul] at h2
      rw [sub_eq_add_neg, ← neg_one_mul, ← h2]
      congr 1; funext V; ring
    rw [h1, Obs.one_inner]
    show g U - w.mean g * 1 = _
    rw [mul_one]
  rw [e2]
  exact w.norm_mean_le fun V hV => jo _ a a0 a1 U V hU hV

/-- **Mixing in mean square from the finite-box condition.** `ψ` is a weight on cells, at least `1`
where `A` lives, and `n` is the number of blocks; `m` counts sweeps. -/
theorem weight_mixing [Nonempty ι] (hsub : ∀ i, Λ i ⊆ Λ' i)
    (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) {δ : ℝ} (h : BlockContracts μ cell w.toFun Λ δ)
    (J : Joined cell w.toFun) {ψ : Q → ℝ} (hψ : ∀ z, 0 ≤ ψ z) {L : ℝ} (hL : 0 ≤ L)
    (hstep : ∀ z, ∑ i with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' ≤ L * ψ z) {A B : Obs w}
    {YA YB : Finset Q} (hA : A ∈ reads cell w YA) (hB : B ∈ reads cell w YB)
    (h1 : ∀ z ∈ YA, 1 ≤ ψ z) (m : ℕ) :
    ‖(w.mean fun U => conj (A U) * B U) - conj (w.mean A) * w.mean B‖ ≤
      2 * ‖A‖ * ‖B‖ * (Real.exp (-(δ * m)) + (∑ z ∈ YB, ψ z) * Real.exp (L * m)) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have key := abstract_mixing (local_bath cell w Λ Λ' hsub s) (Obs.norm_one w)
    (bath_one s hsub) (Real.exp_pos _) (relax hsub s h J) hψ hL hstep hA hB h1
    (Fintype.card ι * m)
  rw [Obs.inner_one, Obs.one_inner, Obs.inner_eq] at key
  refine key.trans (mul_le_mul_of_nonneg_left (add_le_add (le_of_eq ?_) ?_) (by positivity))
  · rw [← Real.exp_nat_mul]
    congr 1; push_cast; field_simp
  · refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun z _ => hψ z)
    calc (1 + L / Fintype.card ι) ^ (Fintype.card ι * m)
        ≤ Real.exp (L / Fintype.card ι) ^ (Fintype.card ι * m) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          linarith [Real.add_one_le_exp (L / Fintype.card ι)]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp

/-- **Why flux classes must be separated.** Let `A` read the cells `YA` and `B` the far cells `YB`, and
let `A` and `B` be close in mean square, like a nearly conserved flux read on two slices. Then under
the finite-box condition the variance of `A` is small. -/
theorem conserved_of_mixing [Nonempty ι] (hsub : ∀ i, Λ i ⊆ Λ' i)
    (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) {δ : ℝ} (h : BlockContracts μ cell w.toFun Λ δ)
    (J : Joined cell w.toFun) {ψ : Q → ℝ} (hψ : ∀ z, 0 ≤ ψ z) {L : ℝ} (hL : 0 ≤ L)
    (hstep : ∀ z, ∑ i with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' ≤ L * ψ z) {A B : Obs w}
    {YA YB : Finset Q} (hA : A ∈ reads cell w YA) (hB : B ∈ reads cell w YB)
    (h1 : ∀ z ∈ YA, 1 ≤ ψ z) (m : ℕ) :
    ‖A‖ ^ 2 - ‖w.mean A‖ ^ 2 ≤ 2 * ‖A‖ * ‖A - B‖ +
      2 * ‖A‖ * ‖B‖ * (Real.exp (-(δ * m)) + (∑ z ∈ YB, ψ z) * Real.exp (L * m)) := by
  have key := weight_mixing hsub s h J hψ hL hstep hA hB h1 m
  rw [← Obs.inner_eq, ← Obs.inner_one, ← Obs.one_inner] at key
  have e1 : ((‖A‖ ^ 2 - ‖w.mean A‖ ^ 2 : ℝ) : ℂ) =
      (⟪A, B⟫_ℂ - ⟪A, Obs.one w⟫_ℂ * ⟪Obs.one w, B⟫_ℂ) +
        (⟪A, A - B⟫_ℂ - ⟪A, Obs.one w⟫_ℂ * ⟪Obs.one w, A - B⟫_ℂ) := by
    have e2 : ((‖w.mean A‖ ^ 2 : ℝ) : ℂ) = ⟪A, Obs.one w⟫_ℂ * ⟪Obs.one w, A⟫_ℂ := by
      rw [Obs.inner_one, Obs.one_inner, Complex.conj_mul']; push_cast; rfl
    have e3 : ((‖A‖ ^ 2 : ℝ) : ℂ) = ⟪A, A⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [Complex.ofReal_sub, e2, e3, inner_sub_right, inner_sub_right]; ring
  have a1 : ‖⟪A, A - B⟫_ℂ - ⟪A, Obs.one w⟫_ℂ * ⟪Obs.one w, A - B⟫_ℂ‖ ≤ 2 * ‖A‖ * ‖A - B‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have b1 := norm_inner_le_norm (𝕜 := ℂ) A (A - B)
    have b2 := norm_inner_le_norm (𝕜 := ℂ) A (Obs.one w)
    have b3 := norm_inner_le_norm (𝕜 := ℂ) (Obs.one w) (A - B)
    rw [Obs.norm_one, mul_one] at b2
    rw [Obs.norm_one, one_mul] at b3
    have := mul_le_mul b2 b3 (norm_nonneg _) (norm_nonneg _)
    linarith
  calc _ ≤ ‖((‖A‖ ^ 2 - ‖w.mean A‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]; exact le_abs_self _
    _ ≤ _ := by rw [e1]; exact (norm_add_le _ _).trans (by linarith)

/-- Sanity check: for independent variables the condition holds with margin `1`, for any blocks
that cover the cells. -/
theorem blockContracts_free (hcov : ∀ z, ∃ i, z ∈ Λ i) :
    BlockContracts μ cell (fun _ : T → X => (1 : ℝ)) Λ 1 := by
  refine ⟨fun _ _ _ => 0, fun _ _ _ => le_rfl, fun i f hf a ha hosc y U V hU hV hUV => ?_,
    fun z => ?_⟩
  · have e : ∀ W : T → X, heat μ cell (fun _ => (1 : ℝ)) (Λ i) f W =
        ∫ V, f (glue cell (Λ i) W V) ∂(Measure.pi fun _ : T => μ) := fun W => by
      unfold heat; simp
    obtain ⟨hm, C, hC⟩ := hf
    have hint : ∀ W : T → X, Integrable (fun V => f (glue cell (Λ i) W V))
        (Measure.pi fun _ : T => μ) := fun W =>
      Integrable.of_bound (hm.comp (Split.meas_glue W)).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun V => hC _)
    rw [e, e, ← integral_sub (hint U) (hint V)]
    have hb : ∀ W, ‖f (glue cell (Λ i) U W) - f (glue cell (Λ i) V W)‖ ≤
        if y ∈ Λ i then 0 else a y := fun W => by
      split_ifs with hy
      · have : glue cell (Λ i) U W = glue cell (Λ i) V W := by
          funext e; by_cases he : cell e ∈ Λ i
          · simp [glue, he]
          · simp only [glue, if_neg he]; exact hUV e fun h => he (h ▸ hy)
        rw [this, sub_self, norm_zero]
      · exact hosc y _ _ one_pos one_pos fun e he => by
          by_cases h : cell e ∈ Λ i <;> simp [glue, h, hUV e he]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hb)).trans ?_
    simp
  · obtain ⟨i, hi⟩ := hcov z
    simp only [sum_const_zero, zero_add]
    exact_mod_cast card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩

end YangMills.LocalBox
