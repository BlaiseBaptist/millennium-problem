import YangMills.TrackVL.Sum

/-!
# Track VL, part 4: twisted determinants in a box and in the enlarged box

`rho N φ = (N 0)² det Δ_φ / det' Δ_0`: the twisted determinant, normalised by its value at the trivial holonomies. It depends on
the box only through its shape, up to a relative error of order `|φ|² / L²`:

`rho_compare`: `|log rho (b N) φ - log rho N φ| ≤ K₃ |φ|² / L²` for every `b`, every box with sides between `L` and `2 L`, and
all holonomies `|φ μ| ≤ π`, `φ ≠ 0`.

The proof switches the twists off one at a time. Each time the direction of the twist is taken as the time direction, so that
only the time product is needed: there is no sum over the zero-point energies of the modes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset YangMillsMassGap YangMillsMassGap.R5 YangMills.TrackWC

namespace YangMills.TrackVL

/-- The three other directions. -/
def rs {α : Type*} (f : Fin 4 → α) (i : Fin 4) (j : Fin 3) : α := f (i.succAbove j)

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

instance rs_ne (i : Fin 4) : ∀ j, NeZero (rs N i j) := fun j => (inferInstance : NeZero (N (i.succAbove j)))

/-- Momenta split into one direction and the rest. -/
def spE (N : Fin 4 → ℕ) (i : Fin 4) : ZMod (N i) × (∀ j, ZMod (rs N i j)) ≃ QTorus N :=
  Fin.insertNthEquiv (fun μ => ZMod (N μ)) i

theorem spE_same (i : Fin 4) (p : ZMod (N i) × (∀ j, ZMod (rs N i j))) : spE N i p i = p.1 :=
  Fin.insertNth_apply_same (α := fun μ => ZMod (N μ)) i p.1 p.2

theorem spE_rest (i : Fin 4) (p : ZMod (N i) × (∀ j, ZMod (rs N i j))) (j : Fin 3) :
    spE N i p (i.succAbove j) = p.2 j :=
  Fin.insertNth_apply_succAbove (α := fun μ => ZMod (N μ)) i p.1 p.2 j

theorem et_sp (i : Fin 4) (φ : Fin 4 → ℝ) (p : ZMod (N i) × (∀ j, ZMod (rs N i j))) :
    et N φ (spE N i p) = ∑ j, xt (rs N i j) (rs φ i j) (p.2 j) + xt (N i) (φ i) p.1 := by
  unfold et
  rw [Fin.sum_univ_succAbove _ i, spE_same, add_comm]
  congr 1
  exact sum_congr rfl fun j _ => by rw [spE_rest]; rfl

theorem Dt_split (i : Fin 4) (φ : Fin 4 → ℝ) :
    Dt N φ = ∏ κ : ∀ j, ZMod (rs N i j), (PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j)) + cw (φ i)) := by
  unfold Dt
  rw [← Equiv.prod_comp (spE N i), Fintype.prod_prod_type_right]
  refine prod_congr rfl fun κ _ => ?_
  rw [← PC_twist (N i) (φ i) (sum_nonneg fun j _ => xt_nonneg _ _ _)]
  exact prod_congr rfl fun a _ => et_sp i φ (a, κ)

theorem ev_eq (k : QTorus N) : ev k = et N 0 k := sum_congr rfl fun _ _ => (xt_zero _ _).symm

theorem det_split (i : Fin 4) : (Am N).det =
    (N i : ℝ) ^ 2 * ∏ κ ∈ univ.erase (0 : ∀ j, ZMod (rs N i j)), PC (N i) (∑ j, xt (rs N i j) 0 (κ j)) := by
  have h0 : spE N i 0 = 0 := by
    funext μ
    rcases Fin.eq_self_or_eq_succAbove i μ with rfl | ⟨j, rfl⟩
    · rw [spE_same]; rfl
    · rw [spE_rest]; rfl
  have h1 : (Am N).det = ∏ k : QTorus N, if k = 0 then 1 else et N 0 k := by
    rw [det_Am, ← mul_prod_erase _ _ (mem_univ (0 : QTorus N)), if_pos rfl, one_mul]
    exact prod_congr rfl fun k hk => by rw [if_neg (ne_of_mem_erase hk), ev_eq]
  rw [h1, ← Equiv.prod_comp (spE N i), Fintype.prod_prod_type_right, ← mul_prod_erase _ _ (mem_univ 0)]
  have h2 : ∀ p, spE N i p = 0 ↔ p = 0 := fun p => by rw [← h0]; exact (spE N i).apply_eq_iff_eq
  congr 1
  · rw [← prod_xi (N i), ← mul_prod_erase _ _ (mem_univ (0 : ZMod (N i))), if_pos ((h2 (0, 0)).2 rfl), one_mul]
    refine prod_congr rfl fun a ha => ?_
    rw [if_neg fun h => ne_of_mem_erase ha (congrArg Prod.fst ((h2 _).1 h)), et_sp]
    have z : ∑ j, xt (rs N i j) (rs (0 : Fin 4 → ℝ) i j) ((0 : ∀ j, ZMod (rs N i j)) j) = 0 :=
      sum_eq_zero fun j _ => (xt_zero _ _).trans (xi_zero _)
    exact (congrArg₂ (· + ·) z (xt_zero (N i) a)).trans (zero_add _)
  · refine prod_congr rfl fun κ hκ => ?_
    rw [← PC_prod (N i) (sum_nonneg fun j _ => xt_nonneg _ _ _)]
    refine prod_congr rfl fun a _ => ?_
    rw [if_neg fun h => ne_of_mem_erase hκ (congrArg Prod.snd ((h2 _).1 h)), et_sp]
    exact congrArg₂ (· + ·) rfl (xt_zero (N i) a)

/-- Boxes with sides between `L` and `2 L`. -/
structure Bx (L : ℕ) (N : Fin 4 → ℕ) : Prop where
  four : 4 ≤ L
  lo : ∀ μ, L ≤ N μ
  hi : ∀ μ, N μ ≤ 2 * L

theorem Bx.scale {L : ℕ} (h : Bx L N) {b : ℕ} (hb : b ≠ 0) : Bx (b * L) fun μ => b * N μ where
  four := h.four.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hb))
  lo μ := Nat.mul_le_mul_left b (h.lo μ)
  hi μ := by have := Nat.mul_le_mul_left b (h.hi μ); linarith

section
variable {L : ℕ} (hB : Bx L N) {φ : Fin 4 → ℝ} (hφ : ∀ μ, |φ μ| ≤ Real.pi) (i : Fin 4)
include hB hφ

theorem PC_term_pos {k : Fin 3 → ℤ} (hk : k ∈ Rm (rs N i)) (h : k ≠ 0 ∨ rs φ i ≠ 0) :
    0 < PC (N i) (X (um (rs N i) (rs φ i) k)) := by
  have hn : N i ≠ 0 := NeZero.ne _
  have h4 : ∀ j, 4 ≤ rs N i j := fun j => hB.four.trans (hB.lo _)
  have hu := um_le (M := rs N i) (θ := rs φ i) (fun j => hφ _) h4 hk
  refine (mode_old hn one_ne_zero hu ?_).1
  by_cases h0 : k = 0
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.resolve_left (not_not.2 h0))
    refine lt_of_lt_of_le (abs_pos.2 ?_) (le_Vn _ j)
    rw [um, h0]
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_add]
    exact div_ne_zero hj (Nat.cast_ne_zero.2 (NeZero.ne _))
  · have := (nV_ge (n := N i) (M := rs N i) (θ := rs φ i) (fun j => hφ _)
      (fun j => (hB.hi _).trans (Nat.mul_le_mul_left 2 (hB.lo i))) h0).1
    by_contra hc
    have h5 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (N i)) (not_lt.1 hc)
    linarith

theorem rep_mem (κ : ∀ j, ZMod (rs N i j)) : (fun j => (κ j).valMinAbs) ∈ Rm (rs N i) :=
  Fintype.mem_piFinset.2 fun _ => mem_image_of_mem _ (mem_univ _)

/-- Switching off one twist, the others not all zero. -/
theorem step_log (h : rs φ i ≠ 0) : 0 < Dt N φ ∧ Real.log (Dt N φ) = Real.log (Dt N (Function.update φ i 0)) +
    (Fk (N i) (rs N i) (rs φ i) (cw (φ i)) 0 + ∑ k ∈ (Rm (rs N i)).erase 0, Fk (N i) (rs N i) (rs φ i) (cw (φ i)) k) := by
  have hr : rs (Function.update φ i 0) i = rs φ i := by
    funext j; exact Function.update_of_ne (Fin.succAbove_ne i j) _ _
  have hp : ∀ κ : ∀ j, ZMod (rs N i j), 0 < PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j)) := fun κ => by
    rw [X_rep]; exact PC_term_pos hB hφ i (rep_mem hB hφ i κ) (Or.inr h)
  have hc := cw_nonneg (φ i)
  have e : ∀ κ : ∀ j, ZMod (rs N i j), PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j)) + cw (φ i) =
      PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j)) *
        (1 + cw (φ i) / PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j))) := fun κ => by
    have := (hp κ).ne'; field_simp
  have q : ∀ κ : ∀ j, ZMod (rs N i j), 0 < 1 + cw (φ i) / PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j)) := fun κ => by
    have := div_nonneg hc (hp κ).le; linarith
  refine ⟨by rw [Dt_split i]; exact prod_pos fun κ _ => by linarith [hp κ], ?_⟩
  rw [Dt_split i, Dt_split i, hr, Function.update_self, cw_zero]
  simp only [add_zero]
  rw [prod_congr rfl fun κ _ => e κ, prod_mul_distrib, Real.log_mul (prod_ne_zero_iff.2 fun κ _ => (hp κ).ne')
    (prod_ne_zero_iff.2 fun κ _ => (q κ).ne'), Real.log_prod fun κ _ => (q κ).ne']
  congr 1
  rw [← add_sum_erase _ _ (mem_univ (0 : ∀ j, ZMod (rs N i j)))]
  congr 1
  · rw [X_rep]; unfold Fk; congr 6; funext j; simp
  · rw [← sum_rep]
    exact sum_congr rfl fun κ _ => by rw [X_rep]; rfl

/-- The last twist. -/
theorem last_log (h : rs φ i = 0) (hi : φ i ≠ 0) : 0 < Dt N φ ∧
    Real.log (Dt N φ) = Real.log (Am N).det - 2 * Real.log (N i) + Real.log (cw (φ i)) +
      ∑ k ∈ (Rm (rs N i)).erase 0, Fk (N i) (rs N i) (rs φ i) (cw (φ i)) k := by
  have hc : 0 < cw (φ i) := by
    have h1 := (two_sub_cos_ge ((hφ i).trans (by linarith [Real.pi_lt_four]))).1
    have : 0 < φ i ^ 2 := by positivity
    unfold cw; linarith
  have hn : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have hp : ∀ κ ∈ univ.erase (0 : ∀ j, ZMod (rs N i j)), 0 < PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j)) :=
    fun κ hκ => by
      rw [X_rep]
      refine PC_term_pos hB hφ i (rep_mem hB hφ i κ) (Or.inl fun h0 => ne_of_mem_erase hκ ?_)
      funext j; exact (ZMod.valMinAbs_eq_zero _).1 (congrFun h0 j)
  have e : ∀ κ ∈ univ.erase (0 : ∀ j, ZMod (rs N i j)), PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j)) + cw (φ i) =
      PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j)) *
        (1 + cw (φ i) / PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j))) := fun κ hκ => by
    have := (hp κ hκ).ne'; field_simp
  have q : ∀ κ ∈ univ.erase (0 : ∀ j, ZMod (rs N i j)),
      0 < 1 + cw (φ i) / PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j)) := fun κ hκ => by
    have := div_nonneg hc.le (hp κ hκ).le; linarith
  have hz : PC (N i) (∑ j, xt (rs N i j) (rs φ i j) ((0 : ∀ j, ZMod (rs N i j)) j)) = 0 := by
    rw [h, sum_eq_zero fun j _ => by rw [Pi.zero_apply, Pi.zero_apply, xt_zero, xi_zero]]
    unfold PC; rw [zero_mul]
  have hD : Dt N φ = cw (φ i) * (((Am N).det / (N i : ℝ) ^ 2) *
      ∏ κ ∈ univ.erase (0 : ∀ j, ZMod (rs N i j)), (1 + cw (φ i) / PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j)))) := by
    rw [Dt_split i, ← mul_prod_erase _ _ (mem_univ (0 : ∀ j, ZMod (rs N i j))), hz, zero_add, prod_congr rfl e,
      prod_mul_distrib]
    have e5 : ∏ κ ∈ univ.erase (0 : ∀ j, ZMod (rs N i j)), PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j)) =
        (Am N).det / (N i : ℝ) ^ 2 := by
      rw [det_split i, h, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)]; rfl
    rw [e5]
  have hA := det_Am_pos (N := N)
  have hQ : 0 < ∏ κ ∈ univ.erase (0 : ∀ j, ZMod (rs N i j)),
      (1 + cw (φ i) / PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j))) := prod_pos q
  have hn2 : (0 : ℝ) < (N i : ℝ) ^ 2 := by positivity
  refine ⟨by rw [hD]; exact mul_pos hc (mul_pos (div_pos hA hn2) hQ), ?_⟩
  have hF : Real.log (∏ κ ∈ univ.erase (0 : ∀ j, ZMod (rs N i j)),
      (1 + cw (φ i) / PC (N i) (∑ j, xt (rs N i j) (rs φ i j) (κ j)))) =
        ∑ k ∈ (Rm (rs N i)).erase 0, Fk (N i) (rs N i) (rs φ i) (cw (φ i)) k := by
    rw [Real.log_prod fun κ hκ => (q κ hκ).ne', ← sum_rep]
    exact sum_congr rfl fun κ _ => by rw [X_rep]; rfl
  rw [hD, Real.log_mul hc.ne' (mul_pos (div_pos hA hn2) hQ).ne', Real.log_mul (div_pos hA hn2).ne' hQ.ne',
    Real.log_div hA.ne' hn2.ne', Real.log_pow, hF]
  push_cast; ring

/-- The change of the comparison when one twist is switched off. -/
theorem step_E {b : ℕ} [NeZero b] [∀ μ, NeZero ((fun μ => b * N μ) μ)] (h : rs φ i ≠ 0) :
    |(Real.log (Dt (fun μ => b * N μ) φ) - Real.log (Dt N φ)) -
      (Real.log (Dt (fun μ => b * N μ) (Function.update φ i 0)) - Real.log (Dt N (Function.update φ i 0)))| ≤
        (K2 + 25) * (∑ μ, φ μ ^ 2) / (L : ℝ) ^ 2 := by
  have hb := NeZero.ne b
  have hL : L ≠ 0 := by have := hB.four; omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero hL)
  have hNi : (L : ℝ) ≤ N i := by exact_mod_cast hB.lo i
  obtain ⟨_, e1⟩ := step_log hB hφ i h
  obtain ⟨_, e2⟩ := step_log (hB.scale hb) hφ i h
  rw [e1, e2]
  have hc := cw_nonneg (φ i)
  have s1 := sum_compare (b := b) (n := N i) (M := rs N i) (θ := rs φ i) (NeZero.ne _) hc (fun j => hφ _)
    (fun j => hB.four.trans (hB.lo _)) fun j => (hB.hi _).trans (Nat.mul_le_mul_left 2 (hB.lo i))
  have s2 := zero_compare (b := b) (n := N i) (M := rs N i) (θ := rs φ i) (c := cw (φ i)) hL (NeZero.ne _) (hB.hi i) hc
    (fun j => hφ _) h fun j => hB.lo _
  have hS : ∑ μ, φ μ ^ 2 = φ i ^ 2 + ∑ j, rs φ i j ^ 2 := Fin.sum_univ_succAbove _ i
  have hr : 0 ≤ ∑ j, rs φ i j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hK := K2_nonneg
  have s3 : K2 * cw (φ i) / (N i : ℝ) ^ 2 ≤ K2 * (∑ μ, φ μ ^ 2) / (L : ℝ) ^ 2 := by
    have : cw (φ i) ≤ ∑ μ, φ μ ^ 2 := by linarith [cw_le_sq (φ i)]
    gcongr
  have s4 : 25 * (∑ j, rs φ i j ^ 2) / (L : ℝ) ^ 2 ≤ 25 * (∑ μ, φ μ ^ 2) / (L : ℝ) ^ 2 := by
    gcongr; linarith [sq_nonneg (φ i)]
  have e3 : (K2 + 25) * (∑ μ, φ μ ^ 2) / (L : ℝ) ^ 2 =
      K2 * (∑ μ, φ μ ^ 2) / (L : ℝ) ^ 2 + 25 * (∑ μ, φ μ ^ 2) / (L : ℝ) ^ 2 := by ring
  rw [e3]
  have s1' := abs_le.1 s1
  have s2' := abs_le.1 s2
  change |(_ + (Fk (b * N i) (fun j => b * rs N i j) (rs φ i) (cw (φ i)) 0 +
    ∑ k ∈ (Rm fun j => b * rs N i j).erase 0, Fk (b * N i) (fun j => b * rs N i j) (rs φ i) (cw (φ i)) k) - _) - _| ≤ _
  rw [abs_le]
  constructor <;> linarith [s1'.1, s1'.2, s2'.1, s2'.2]

theorem last_E {b : ℕ} [NeZero b] [∀ μ, NeZero ((fun μ => b * N μ) μ)] (h : rs φ i = 0) (hi : φ i ≠ 0) :
    |(Real.log (Dt (fun μ => b * N μ) φ) - Real.log (Dt N φ)) -
      (Real.log (Am fun μ => b * N μ).det - Real.log (Am N).det - 2 * Real.log b)| ≤
        K2 * (∑ μ, φ μ ^ 2) / (L : ℝ) ^ 2 := by
  have hb := NeZero.ne b
  have hL : L ≠ 0 := by have := hB.four; omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero hL)
  have hNi : (L : ℝ) ≤ N i := by exact_mod_cast hB.lo i
  obtain ⟨_, e1⟩ := last_log hB hφ i h hi
  obtain ⟨_, e2⟩ := last_log (hB.scale hb) hφ i h hi
  rw [e1, e2]
  have s1 := sum_compare (b := b) (n := N i) (M := rs N i) (θ := rs φ i) (NeZero.ne _) (cw_nonneg (φ i)) (fun j => hφ _)
    (fun j => hB.four.trans (hB.lo _)) fun j => (hB.hi _).trans (Nat.mul_le_mul_left 2 (hB.lo i))
  have hS : φ i ^ 2 ≤ ∑ μ, φ μ ^ 2 := single_le_sum (f := fun μ => φ μ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hK := K2_nonneg
  have s3 : K2 * cw (φ i) / (N i : ℝ) ^ 2 ≤ K2 * (∑ μ, φ μ ^ 2) / (L : ℝ) ^ 2 := by
    have : cw (φ i) ≤ ∑ μ, φ μ ^ 2 := by linarith [cw_le_sq (φ i)]
    gcongr
  have e4 : Real.log ((b * N i : ℕ) : ℝ) = Real.log b + Real.log (N i) := by
    push_cast; exact Real.log_mul (Nat.cast_ne_zero.2 hb) (Nat.cast_ne_zero.2 (NeZero.ne _))
  have s1' := abs_le.1 (s1.trans s3)
  change |(_ - 2 * Real.log ((b * N i : ℕ) : ℝ) + _ +
    ∑ k ∈ (Rm fun j => b * rs N i j).erase 0, Fk (b * N i) (fun j => b * rs N i j) (rs φ i) (cw (φ i)) k - _) - _| ≤ _
  rw [e4, abs_le]
  constructor <;> linarith [s1'.1, s1'.2]

theorem Dt_pos (h : φ ≠ 0) : 0 < Dt N φ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  by_cases h0 : rs φ i = 0
  · exact (last_log hB hφ i h0 hi).1
  · exact (step_log hB hφ i h0).1

end

/-- The constant of the comparison. -/
def K3 : ℝ := 4 * K2 + 75

theorem K3_pos : 0 < K3 := by unfold K3; linarith [K2_nonneg]

/-- The normalised twisted determinant. -/
def rho (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (φ : Fin 4 → ℝ) : ℝ := (N 0 : ℝ) ^ 2 * Dt N φ / (Am N).det

theorem rho_pos {L : ℕ} (hB : Bx L N) {φ : Fin 4 → ℝ} (hφ : ∀ μ, |φ μ| ≤ Real.pi) (h : φ ≠ 0) : 0 < rho N φ := by
  have h1 := Dt_pos hB hφ h
  have h2 := det_Am_pos (N := N)
  have : (0 : ℝ) < N 0 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  unfold rho; positivity

/-- **Twisted determinants are compared between a box and the box enlarged by any factor `b`, for all holonomies.** -/
theorem rho_compare {L b : ℕ} [NeZero b] [∀ μ, NeZero ((fun μ => b * N μ) μ)] (hB : Bx L N) {φ : Fin 4 → ℝ}
    (hφ : ∀ μ, |φ μ| ≤ Real.pi) (h : φ ≠ 0) :
    |Real.log (rho (fun μ => b * N μ) φ) - Real.log (rho N φ)| ≤ K3 * (∑ μ, φ μ ^ 2) / (L : ℝ) ^ 2 := by
  have hb := NeZero.ne b
  have hB' := hB.scale hb
  have hN0 : (0 : ℝ) < N 0 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 (Nat.pos_of_ne_zero hb)
  have l1 : Real.log (rho N φ) = 2 * Real.log (N 0) + Real.log (Dt N φ) - Real.log (Am N).det := by
    have h1 := Dt_pos hB hφ h
    rw [rho, Real.log_div (by positivity) det_Am_pos.ne', Real.log_mul (by positivity) h1.ne', Real.log_pow]; push_cast; ring
  have l2 : Real.log (rho (fun μ => b * N μ) φ) =
      2 * (Real.log b + Real.log (N 0)) + Real.log (Dt (fun μ => b * N μ) φ) - Real.log (Am fun μ => b * N μ).det := by
    have h1 := Dt_pos hB' hφ h
    have e : Real.log ((b * N 0 : ℕ) : ℝ) = Real.log b + Real.log (N 0) := by
      push_cast; exact Real.log_mul hb0.ne' hN0.ne'
    have : (0 : ℝ) < ((b * N 0 : ℕ) : ℝ) := by push_cast; positivity
    rw [rho, Real.log_div (by positivity) det_Am_pos.ne', Real.log_mul (by positivity) h1.ne', Real.log_pow, e]
    push_cast; ring
  rw [l1, l2]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  set S := ∑ μ, φ μ ^ 2 with hS
  -- switch off the three other twists
  have key : ∀ (ψ : Fin 4 → ℝ) (j : Fin 3), (∀ μ, |ψ μ| ≤ Real.pi) → ψ i = φ i → ∑ μ, ψ μ ^ 2 ≤ S →
      (∀ μ, |Function.update ψ (i.succAbove j) 0 μ| ≤ Real.pi) ∧ Function.update ψ (i.succAbove j) 0 i = φ i ∧
      ∑ μ, Function.update ψ (i.succAbove j) 0 μ ^ 2 ≤ S ∧
      |(Real.log (Dt (fun μ => b * N μ) ψ) - Real.log (Dt N ψ)) -
        (Real.log (Dt (fun μ => b * N μ) (Function.update ψ (i.succAbove j) 0)) -
          Real.log (Dt N (Function.update ψ (i.succAbove j) 0)))| ≤ (K2 + 25) * S / (L : ℝ) ^ 2 := by
    intro ψ j h1 h2 h3
    have hle : ∀ μ, |Function.update ψ (i.succAbove j) 0 μ| ≤ |ψ μ| := fun μ => by
      by_cases hμ : μ = i.succAbove j
      · rw [hμ, Function.update_self, abs_zero]; exact abs_nonneg _
      · rw [Function.update_of_ne hμ]
    refine ⟨fun μ => (hle μ).trans (h1 μ), ?_, le_trans (sum_le_sum fun μ _ => sq_le_sq.2 (hle μ)) h3, ?_⟩
    · rw [Function.update_of_ne (Fin.succAbove_ne i j).symm, h2]
    · refine (step_E hB h1 (i.succAbove j) ?_).trans ?_
      · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne i j).symm
        intro h0
        have := congrFun h0 l
        rw [rs, hl, h2] at this
        exact hi this
      · have := K2_nonneg; gcongr
  obtain ⟨a1, a2, a3, a4⟩ := key φ 0 hφ rfl le_rfl
  obtain ⟨b1, b2, b3, b4⟩ := key _ 1 a1 a2 a3
  obtain ⟨c1, c2, c3, c4⟩ := key _ 2 b1 b2 b3
  have hlast := last_E (b := b) hB c1 i (by
    funext j
    show Function.update _ (i.succAbove 2) 0 (i.succAbove j) = 0
    fin_cases j <;> simp) (by rw [c2]; exact hi)
  have hK := K2_nonneg
  have c5 := hlast.trans (show _ ≤ K2 * S / (L : ℝ) ^ 2 by gcongr)
  have e3 : K3 * S / (L : ℝ) ^ 2 = 3 * ((K2 + 25) * S / (L : ℝ) ^ 2) + K2 * S / (L : ℝ) ^ 2 := by unfold K3; ring
  rw [e3]
  rw [abs_le] at a4 b4 c4 c5 ⊢
  constructor <;> linarith [a4.1, a4.2, b4.1, b4.2, c4.1, c4.2, c5.1, c5.2]

end YangMills.TrackVL
