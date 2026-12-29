import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Mixing from local projections: the abstract part

`κ i` are symmetric contractions of a pre-Hilbert space, each acting near one block, and `avg` is
their mean. Two facts give decay of correlations with the **norms of the two vectors** only:

* `norm_pow_le_of_decay`: if the iterates of a symmetric map decay at rate `ρ` on a vector, with
  any constant, they decay at rate `ρ` with constant `1`;
* `cone_bound`: `avg ^ k` moves a localized vector only a little, so it cannot reach a far one.

`abstract_mixing` puts them together. No gap of a transfer operator is used. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.LocalBox
open Finset
open scoped InnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem norm_pow_le_of_decay (S : E →ₗ[ℂ] E) (sym : ∀ f g, ⟪S f, g⟫_ℂ = ⟪f, S g⟫_ℂ) {ρ C : ℝ}
    (hρ : 0 < ρ) (f : E) (h : ∀ m : ℕ, ‖(S ^ m) f‖ ≤ C * ρ ^ m) :
    ∀ m : ℕ, ‖(S ^ m) f‖ ≤ ρ ^ m * ‖f‖ := by
  set u : ℕ → ℝ := fun m => ‖(S ^ m) f‖ with hu
  have h0 : ∀ m, 0 ≤ u m := fun m => norm_nonneg _
  have conv : ∀ m, u (m + 1) ^ 2 ≤ u m * u (m + 2) := fun m => by
    have e : ⟪(S ^ (m + 1)) f, (S ^ (m + 1)) f⟫_ℂ = ⟪(S ^ m) f, (S ^ (m + 2)) f⟫_ℂ := by
      rw [show m + 2 = (m + 1) + 1 by ring, pow_succ' S (m + 1), pow_succ' S m]
      exact sym _ _
    have h1 : u (m + 1) ^ 2 = ‖⟪(S ^ (m + 1)) f, (S ^ (m + 1)) f⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K]; simp [hu]
    rw [h1, e]
    exact norm_inner_le_norm _ _
  have step : ∀ m, u (m + 1) ≤ ρ * u m := fun m => by
    by_contra hlt
    rw [not_le] at hlt
    have hm : 0 < u m := by
      refine lt_of_le_of_ne (h0 m) fun hz => ?_
      have := conv m
      rw [← hz, zero_mul] at this
      have h2 : u (m + 1) = 0 := by nlinarith [h0 (m + 1)]
      rw [← hz, h2] at hlt; simp at hlt
    set r := u (m + 1) / u m with hr
    have hρr : ρ < r := by rw [hr, lt_div_iff₀ hm]; exact hlt
    have hr0 : 0 < r := hρ.trans hρr
    have grow : ∀ j, 0 < u (m + j) ∧ r * u (m + j) ≤ u (m + j + 1) := fun j => by
      induction j with
      | zero => exact ⟨hm, by rw [hr, add_zero, div_mul_cancel₀ _ hm.ne']⟩
      | succ j ih =>
        have h1 : 0 < u (m + j + 1) := lt_of_lt_of_le (mul_pos hr0 ih.1) ih.2
        refine ⟨h1, ?_⟩
        have h2 := conv (m + j)
        have h3 : r * u (m + j) * u (m + j + 1) ≤ u (m + j) * u (m + j + 2) :=
          (mul_le_mul_of_nonneg_right ih.2 h1.le).trans (by rw [← sq]; exact h2)
        have h4 : u (m + j) * (r * u (m + j + 1)) ≤ u (m + j) * u (m + j + 2) := by linarith
        exact le_of_mul_le_mul_left h4 ih.1
    have low : ∀ j, r ^ j * u m ≤ u (m + j) := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        calc r ^ (j + 1) * u m = r * (r ^ j * u m) := by ring
          _ ≤ r * u (m + j) := mul_le_mul_of_nonneg_left ih hr0.le
          _ ≤ _ := (grow j).2
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C * ρ ^ m / u m) ((one_lt_div hρ).2 hρr)
    rw [div_pow, div_lt_div_iff₀ hm (by positivity)] at hj
    have h5 := (low j).trans (h (m + j))
    rw [pow_add] at h5
    linarith
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    calc u (m + 1) ≤ ρ * u m := step m
      _ ≤ ρ * (ρ ^ m * ‖f‖) := mul_le_mul_of_nonneg_left ih hρ.le
      _ = _ := by ring

variable {ι Q : Type*} [Fintype ι] [DecidableEq Q]

/-- The mean of the local maps. -/
def avg (κ : ι → E →ₗ[ℂ] E) : E →ₗ[ℂ] E := ((Fintype.card ι : ℂ)⁻¹) • ∑ i, κ i

theorem avg_apply (κ : ι → E →ₗ[ℂ] E) (f : E) :
    avg κ f = ((Fintype.card ι : ℂ)⁻¹) • ∑ i, κ i f := by
  simp [avg, LinearMap.sum_apply]

/-- `κ i` acts on the cells `Λ i` and reads the cells `Λ' i`; `V Y` are the vectors localized in
the set of cells `Y`. -/
structure Local (κ : ι → E →ₗ[ℂ] E) (V : Finset Q → Set E) (Λ Λ' : ι → Finset Q) : Prop where
  sub : ∀ i, Λ i ⊆ Λ' i
  sym : ∀ i f g, ⟪κ i f, g⟫_ℂ = ⟪f, κ i g⟫_ℂ
  contr : ∀ i f, ‖κ i f‖ ≤ ‖f‖
  fix : ∀ i Y f, f ∈ V Y → Disjoint Y (Λ i) → κ i f = f
  grow : ∀ i Y f, f ∈ V Y → κ i f ∈ V (Y ∪ Λ' i)

variable {κ : ι → E →ₗ[ℂ] E} {V : Finset Q → Set E} {Λ Λ' : ι → Finset Q}

theorem Local.avg_sym (h : Local κ V Λ Λ') (f g : E) : ⟪avg κ f, g⟫_ℂ = ⟪f, avg κ g⟫_ℂ := by
  rw [avg_apply, avg_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  simp [h.sym]

/-- **Finite speed.** `ψ` is a weight on cells, at least `1` on the cells of `A`, which changes by
a bounded factor between nearby cells. -/
theorem cone_bound [Nonempty ι] (h : Local κ V Λ Λ') {ψ : Q → ℝ} (hψ : ∀ z, 0 ≤ ψ z) {L : ℝ}
    (hL : 0 ≤ L) (hstep : ∀ z, ∑ i with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' ≤ L * ψ z) {A : E}
    {YA : Finset Q} (hA : A ∈ V YA) (h1 : ∀ z ∈ YA, 1 ≤ ψ z) (k : ℕ) :
    ∀ (Y : Finset Q) (B : E), B ∈ V Y → ‖⟪A, (avg κ ^ k) B⟫_ℂ - ⟪A, B⟫_ℂ‖ ≤
      2 * ‖A‖ * ‖B‖ * (∑ z ∈ Y, ψ z) * ((1 + L / Fintype.card ι) ^ k - 1) := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hnc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  induction k with
  | zero => intro Y B _; simp
  | succ k ih =>
    intro Y B hB
    set n : ℝ := (Fintype.card ι : ℝ) with hndef
    set c := (1 + L / n) ^ k - 1 with hc
    have hc0 : 0 ≤ c := by
      have : (1 : ℝ) ≤ (1 + L / n) ^ k := one_le_pow₀ (by linarith [div_nonneg hL hn.le])
      linarith
    set Φ := ∑ z ∈ Y, ψ z with hΦ
    have hΦ0 : 0 ≤ Φ := sum_nonneg fun z _ => hψ z
    let t : ι → ℝ := fun i => if Disjoint Y (Λ i) then 0 else ∑ z' ∈ Λ' i, ψ z'
    have ht : ∑ i, t i ≤ L * Φ := by
      calc ∑ i, t i ≤ ∑ i, ∑ z ∈ Y with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' := by
            refine sum_le_sum fun i _ => ?_
            by_cases hd : Disjoint Y (Λ i)
            · simp only [t, if_pos hd]
              exact sum_nonneg fun _ _ => sum_nonneg fun z _ => hψ z
            · simp only [t, if_neg hd]
              obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.1 hd
              exact single_le_sum (f := fun _ => ∑ z' ∈ Λ' i, ψ z')
                (fun _ _ => sum_nonneg fun z _ => hψ z) (mem_filter.2 ⟨hz1, hz2⟩)
        _ = ∑ z ∈ Y, ∑ i with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' := by
            simp_rw [sum_filter]; exact sum_comm
        _ ≤ ∑ z ∈ Y, L * ψ z := sum_le_sum fun z _ => hstep z
        _ = _ := by rw [hΦ, mul_sum]
    have term : ∀ i, ‖⟪A, (avg κ ^ k) (κ i B)⟫_ℂ - ⟪A, B⟫_ℂ‖ ≤
        2 * ‖A‖ * ‖B‖ * (Φ * c + t i * (c + 1)) := fun i => by
      have hAB : 0 ≤ 2 * ‖A‖ * ‖B‖ := by positivity
      by_cases hd : Disjoint Y (Λ i)
      · rw [h.fix i Y B hB hd]
        simp only [t, if_pos hd, zero_mul, add_zero]
        exact (ih Y B hB).trans_eq (by ring)
      · have e : ⟪A, (avg κ ^ k) (κ i B)⟫_ℂ - ⟪A, B⟫_ℂ =
            (⟪A, (avg κ ^ k) (κ i B)⟫_ℂ - ⟪A, κ i B⟫_ℂ) + (⟪A, κ i B⟫_ℂ - ⟪A, B⟫_ℂ) := by ring
        have ht' : t i = ∑ z' ∈ Λ' i, ψ z' := by simp only [t, if_neg hd]
        have ht0 : 0 ≤ t i := by rw [ht']; exact sum_nonneg fun z _ => hψ z
        have a1 := ih _ _ (h.grow i Y B hB)
        have a2 : ∑ z ∈ Y ∪ Λ' i, ψ z ≤ Φ + t i := by
          rw [ht', hΦ, ← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun z _ => hψ z)
        have a3 : ‖⟪A, (avg κ ^ k) (κ i B)⟫_ℂ - ⟪A, κ i B⟫_ℂ‖ ≤
            2 * ‖A‖ * ‖B‖ * ((Φ + t i) * c) := by
          refine a1.trans ?_
          rw [mul_assoc (2 * ‖A‖ * ‖κ i B‖)]
          gcongr
          · exact mul_nonneg (sum_nonneg fun z _ => hψ z) hc0
          · exact h.contr i B
        have a4 : ‖⟪A, κ i B⟫_ℂ - ⟪A, B⟫_ℂ‖ ≤ 2 * ‖A‖ * ‖B‖ * t i := by
          by_cases hd' : Disjoint YA (Λ i)
          · rw [← h.sym, h.fix i YA A hA hd', sub_self, norm_zero]
            exact mul_nonneg hAB ht0
          · obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.1 hd'
            have : 1 ≤ t i := by
              rw [ht']
              exact (h1 z hz1).trans (single_le_sum (fun z _ => hψ z) (h.sub i hz2))
            calc _ ≤ ‖⟪A, κ i B⟫_ℂ‖ + ‖⟪A, B⟫_ℂ‖ := norm_sub_le _ _
              _ ≤ ‖A‖ * ‖κ i B‖ + ‖A‖ * ‖B‖ :=
                add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
              _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ := by gcongr; exact h.contr i B
              _ = 2 * ‖A‖ * ‖B‖ * 1 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left this hAB
        rw [e]
        refine (norm_add_le _ _).trans ((add_le_add a3 a4).trans_eq ?_)
        ring
    have key : ⟪A, (avg κ ^ (k + 1)) B⟫_ℂ - ⟪A, B⟫_ℂ =
        (Fintype.card ι : ℂ)⁻¹ * ∑ i, (⟪A, (avg κ ^ k) (κ i B)⟫_ℂ - ⟪A, B⟫_ℂ) := by
      rw [pow_succ, Module.End.mul_apply, avg_apply, map_smul, map_sum, inner_smul_right,
        inner_sum, sum_sub_distrib, mul_sub]
      congr 1
      rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hnc]
    rw [key, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => term i).trans ?_)
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
    have h2 : (∑ i, t i) * (c + 1) ≤ L * Φ * (c + 1) :=
      mul_le_mul_of_nonneg_right ht (by linarith)
    calc 2 * ‖A‖ * ‖B‖ * (n * (Φ * c) + (∑ i, t i) * (c + 1))
        ≤ 2 * ‖A‖ * ‖B‖ * (n * (Φ * c) + L * Φ * (c + 1)) := by gcongr
      _ = n * (2 * ‖A‖ * ‖B‖ * Φ * ((c + 1) * (1 + L / n) - 1)) := by field_simp; ring
      _ = _ := by rw [hc, sub_add_cancel, ← pow_succ]

/-- **Abstract mixing.** `o` is the constant function: a unit vector fixed by all maps. If the
iterates of `avg` bring every vector to its mean at rate `ρ`, with any constant, then far localized
vectors decorrelate, with the product of their norms as the only constant. -/
theorem abstract_mixing [Nonempty ι] (h : Local κ V Λ Λ') {o : E} (ho : ‖o‖ = 1)
    (fixo : ∀ i, κ i o = o) {ρ : ℝ} (hρ : 0 < ρ)
    (dec : ∀ f : E, ∃ C : ℝ, ∀ m : ℕ, ‖(avg κ ^ m) (f - ⟪o, f⟫_ℂ • o)‖ ≤ C * ρ ^ m)
    {ψ : Q → ℝ} (hψ : ∀ z, 0 ≤ ψ z) {L : ℝ} (hL : 0 ≤ L)
    (hstep : ∀ z, ∑ i with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' ≤ L * ψ z) {A B : E}
    {YA YB : Finset Q} (hA : A ∈ V YA) (hB : B ∈ V YB) (h1 : ∀ z ∈ YA, 1 ≤ ψ z) (k : ℕ) :
    ‖⟪A, B⟫_ℂ - ⟪A, o⟫_ℂ * ⟪o, B⟫_ℂ‖ ≤
      2 * ‖A‖ * ‖B‖ * (ρ ^ k + (∑ z ∈ YB, ψ z) * (1 + L / Fintype.card ι) ^ k) := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have fixp : ∀ m : ℕ, (avg κ ^ m) o = o := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have : avg κ o = o := by
        rw [avg_apply]; simp only [fixo, sum_const, card_univ]
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn, one_smul]
      rw [pow_succ, Module.End.mul_apply, this, ih]
  obtain ⟨C, hC⟩ := dec B
  have d := norm_pow_le_of_decay (avg κ) h.avg_sym hρ _ hC k
  have hB0 : ‖B - ⟪o, B⟫_ℂ • o‖ ≤ 2 * ‖B‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, ho, mul_one]
    have := norm_inner_le_norm (𝕜 := ℂ) o B
    rw [ho, one_mul] at this
    linarith
  have e : ⟪A, B⟫_ℂ - ⟪A, o⟫_ℂ * ⟪o, B⟫_ℂ =
      ⟪A, (avg κ ^ k) (B - ⟪o, B⟫_ℂ • o)⟫_ℂ - (⟪A, (avg κ ^ k) B⟫_ℂ - ⟪A, B⟫_ℂ) := by
    rw [map_sub, map_smul, fixp, inner_sub_right, inner_smul_right]; ring
  have c := cone_bound h hψ hL hstep hA h1 k YB B hB
  have hS : 0 ≤ ∑ z ∈ YB, ψ z := sum_nonneg fun z _ => hψ z
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  calc _ ≤ ‖A‖ * (ρ ^ k * (2 * ‖B‖)) +
        2 * ‖A‖ * ‖B‖ * (∑ z ∈ YB, ψ z) * (1 + L / Fintype.card ι) ^ k := by
        refine add_le_add ((norm_inner_le_norm _ _).trans ?_) (c.trans ?_)
        · exact mul_le_mul_of_nonneg_left (d.trans (mul_le_mul_of_nonneg_left hB0
            (pow_nonneg hρ.le _))) (norm_nonneg _)
        · refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end YangMills.LocalBox
