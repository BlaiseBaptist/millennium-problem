import YangMills.TrackWC.Modes

/-!
# Track WC, part 31: the size of the decrease

`hS_gap_two`, `hS_gap_three`: `hS (b L) + 1 / (20 L²) ≤ hS L` for `b = 2, 3` and `L ≥ 8`. The true decrease is also of order
`L^(-2)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace YangMills.TrackWC

/-- **`hS` decreases by at least `1 / (20 L²)`**, from a lower bound `ν` for the new modes. The proof is that of `hS_lt_of`,
with half of the gain kept. -/
theorem hS_gap_of {b L : ℕ} [NeZero b] [NeZero L] [NeZero (b * L)] (hb : 2 ≤ b) (hL : 3 ≤ L) {ν : ℝ} (hν0 : 0 < ν)
    (hν : ∀ x : ℝ, 4 * Real.sin (Real.pi / (2 * b)) ^ 2 ≤ x → ν ≤ PC b x)
    (hnum : 240 * (2 * ((b : ℝ) * L)) ^ 3 * (L : ℝ) ^ 2 < ν * (ν + 1) ^ (L - 1)) :
    hS (b * L) + 1 / (20 * (L : ℝ) ^ 2) ≤ hS L := by
  have hL0 : L ≠ 0 := NeZero.ne L
  have hLp : 0 < L := Nat.pos_of_ne_zero hL0
  have hbp : 0 < b := by omega
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 hLp
  let rp : (Fin 3 → ZMod (2 * L)) → Fin 3 → ℤ := fun κ i => (κ i).valMinAbs
  let em : (Fin 3 → ZMod (2 * L)) → Fin 3 → ZMod (2 * (b * L)) := fun κ i => ((κ i).valMinAbs : ZMod (2 * (b * L)))
  have hrp : ∀ κ, (fun i => (rp κ i : ZMod (2 * L))) = κ := fun κ => funext fun i => ZMod.coe_valMinAbs _
  have hioc : ∀ (κ : Fin 3 → ZMod (2 * L)) i, (κ i).valMinAbs * 2 ∈ Set.Ioc (-((2 * (b * L) : ℕ) : ℤ)) (2 * (b * L) : ℕ) :=
    fun κ i => by
      have h := (κ i).valMinAbs_mem_Ioc
      have h9 : (L : ℤ) ≤ b * L := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hbp)
      push_cast at h ⊢
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hinj : Function.Injective em := fun κ κ' h => by
    funext i
    have h1 : (((κ i).valMinAbs : ℤ) : ZMod (2 * (b * L))) = ((κ' i).valMinAbs : ℤ) := congrFun h i
    have h2 := (ZMod.valMinAbs_spec _ _).2 ⟨rfl, hioc κ i⟩
    have h3 := (ZMod.valMinAbs_spec _ _).2 ⟨rfl, hioc κ' i⟩
    have h4 : (κ i).valMinAbs = (κ' i).valMinAbs := by rw [← h2, h1, h3]
    exact ZMod.injective_valMinAbs h4
  have hem0 : em 0 = 0 := funext fun i => by simp [em]
  have hold : ∀ κ, mu (2 * (b * L)) (em κ) = mz (2 * (b * L)) (rp κ) := fun κ => mu_int _ _
  have hmu : ∀ κ, mu (2 * L) κ = mz (2 * L) (rp κ) := fun κ => by
    conv_lhs => rw [← hrp κ]
    exact mu_int _ _
  have hmupos : ∀ κ : Fin 3 → ZMod (2 * L), κ ≠ 0 → 0 < mu (2 * L) κ := fun κ hκ => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hκ
    refine sum_pos' (fun _ _ => xi_nonneg _ _) ⟨i, mem_univ i, ?_⟩
    have hv0 : (κ i).val ≠ 0 := fun h => hi ((ZMod.val_eq_zero _).1 h)
    have hv1 : (κ i).val < 2 * L := ZMod.val_lt _
    have e := xi_int (2 * L) ((κ i).val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at e
    rw [e]
    have h5 : 0 < Real.sin (Real.pi * ((κ i).val : ℤ) / (2 * L : ℕ)) := by
      have hv0' : (0 : ℝ) < (κ i).val := Nat.cast_pos.2 (Nat.pos_of_ne_zero hv0)
      have hv1' : ((κ i).val : ℝ) < (2 * L : ℕ) := Nat.cast_lt.2 hv1
      have hM : (0 : ℝ) < (2 * L : ℕ) := hv0'.trans hv1'
      rw [Int.cast_natCast]
      refine Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) ?_
      rw [div_lt_iff₀ hM]
      exact mul_lt_mul_of_pos_left hv1' Real.pi_pos
    positivity
  -- the old modes
  set S := univ.erase (0 : Fin 3 → ZMod (2 * L)) with hS'
  set κ₁ : Fin 3 → ZMod (2 * L) := fun i => (e1 i : ZMod (2 * L)) with hκ₁
  have hrp1 : rp κ₁ = e1 := funext fun i => by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
    have : e1 i = 0 ∨ e1 i = 1 := by fin_cases i <;> simp [e1]
    rcases this with h | h <;> rw [h] <;> push_cast <;> constructor <;> omega
  have hκ₁0 : κ₁ ∈ S := by
    refine mem_erase.2 ⟨fun h => ?_, mem_univ _⟩
    have : rp κ₁ 0 = 0 := by rw [h]; simp [rp]
    rw [hrp1] at this
    simp [e1] at this
  have hsum_old : ∑ κ ∈ S, tL (b * L) (mu (2 * (b * L)) (em κ)) + 1 / (30 * (L : ℝ) ^ 2) ≤
      ∑ κ ∈ S, tL L (mu (2 * L) κ) := by
    rw [← add_sum_erase _ _ hκ₁0, ← add_sum_erase _ _ hκ₁0]
    have g1 := gain (b := b) (L := L) hb hL
    have g2 : ∑ κ ∈ S.erase κ₁, tL (b * L) (mu (2 * (b * L)) (em κ)) ≤ ∑ κ ∈ S.erase κ₁, tL L (mu (2 * L) κ) := by
      refine sum_le_sum fun κ hκ => ?_
      have hκ0 := (mem_erase.1 (mem_erase.1 hκ).2).1
      have := hmupos κ hκ0
      rw [hmu] at this
      rw [hold, hmu]
      exact old_le this
    rw [hold κ₁, hmu κ₁, hrp1]
    linarith
  -- the new modes
  set S2 := univ.erase (0 : Fin 3 → ZMod (2 * (b * L))) with hS2
  have hsub : S.image em ⊆ S2 := fun κ' h => by
    obtain ⟨κ, hκ, rfl⟩ := mem_image.1 h
    refine mem_erase.2 ⟨fun h0 => (mem_erase.1 hκ).1 (hinj (h0.trans hem0.symm)), mem_univ _⟩
  have hnew : ∀ κ' ∈ S2 \ S.image em, tL (b * L) (mu (2 * (b * L)) κ') ≤ 4 / (ν * (ν + 1) ^ (L - 1)) := fun κ' h => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 h
    let v : Fin 3 → ℤ := fun i => (κ' i).valMinAbs
    have hv : (fun i => (v i : ZMod (2 * (b * L)))) = κ' := funext fun i => ZMod.coe_valMinAbs _
    have hvI : ∀ i, v i * 2 ∈ Set.Ioc (-((2 * (b * L) : ℕ) : ℤ)) (2 * (b * L) : ℕ) := fun i =>
      (κ' i).valMinAbs_mem_Ioc
    have hex : ∃ i, (L : ℤ) ≤ |v i| := by
      by_contra hc
      push Not at hc
      have e0 : em (fun i => (v i : ZMod (2 * L))) = κ' := by
        rw [← hv]
        funext i
        have : ((v i : ZMod (2 * L))).valMinAbs = v i := by
          refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
          have := abs_lt.1 (hc i)
          push_cast
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        simp only [em, this]
      refine h2 (mem_image.2 ⟨_, mem_erase.2 ⟨fun h0 => ?_, mem_univ _⟩, e0⟩)
      rw [h0, hem0] at e0
      exact (mem_erase.1 h1).1 e0.symm
    obtain ⟨i, hi⟩ := hex
    have hi2 : |v i| ≤ (b * L : ℕ) := by
      have := hvI i
      push_cast at this ⊢
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    have h3 := new_ge hi hi2
    have h4 := hν _ h3
    have hz : 0 ≤ mz (2 * (b * L)) v := sum_nonneg fun _ _ => by positivity
    have h5 : mu (2 * (b * L)) κ' = mz (2 * (b * L)) v := by
      conv_lhs => rw [← hv]
      exact mu_int _ _
    have h6 : tL (b * L) (mz (2 * (b * L)) v) = tL L (PC b (mz (2 * (b * L)) v)) := by
      unfold tL; rw [mul_comm b L, PC_mul _ _ (by rwa [mul_comm L b])]
    rw [h5, h6]
    refine (tL_anti hL0 hν0 h4).trans ((tL_le hL0 hν0).trans ?_)
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have := PC_growth hν0.le (L - 1)
    rwa [Nat.sub_add_cancel hLp] at this
  have hsum_new : ∑ κ' ∈ S2 \ S.image em, tL (b * L) (mu (2 * (b * L)) κ') ≤
      (2 * ((b : ℝ) * L)) ^ 3 * (4 / (ν * (ν + 1) ^ (L - 1))) := by
    refine (sum_le_sum hnew).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (S2 \ S.image em).card ≤ (2 * (b * L)) ^ 3 := by
      refine (card_le_univ _).trans (le_of_eq ?_)
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact_mod_cast h1
  have hfin : (2 * ((b : ℝ) * L)) ^ 3 * (4 / (ν * (ν + 1) ^ (L - 1))) < 1 / (60 * (L : ℝ) ^ 2) := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have htot : ∑ κ' ∈ S2, tL (b * L) (mu (2 * (b * L)) κ') =
      ∑ κ' ∈ S2 \ S.image em, tL (b * L) (mu (2 * (b * L)) κ') + ∑ κ ∈ S, tL (b * L) (mu (2 * (b * L)) (em κ)) := by
    rw [← sum_sdiff hsub, sum_image fun _ _ _ _ h => hinj h]
  unfold hS
  rw [← hS2, ← hS', htot]
  have e1 : 1 / (30 * (L : ℝ) ^ 2) = 2 * (1 / (60 * (L : ℝ) ^ 2)) := by field_simp; norm_num
  have e2 : 1 / (20 * (L : ℝ) ^ 2) = 3 * (1 / (60 * (L : ℝ) ^ 2)) := by field_simp; norm_num
  rw [e1] at hsum_old
  rw [e2]
  linarith

/-- **Factor 2.** -/
theorem hS_gap_two {L : ℕ} [NeZero L] [NeZero (2 * L)] (hL : 8 ≤ L) :
    hS (2 * L) + 1 / (20 * (L : ℝ) ^ 2) ≤ hS L := by
  refine hS_gap_of (b := 2) le_rfl (by omega) (ν := 12) (by norm_num) (fun x hx => ?_) ?_
  · have e : Real.sin (Real.pi / (2 * (2 : ℕ))) ^ 2 = 1 / 2 := by
      rw [show Real.pi / (2 * (2 : ℕ)) = Real.pi / 4 by push_cast; ring, Real.sin_pi_div_four, div_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    rw [e] at hx
    have : PC 2 x = x * (x + 4) := by show x * ((x + 2) * 1 - 0 + 2) = _; ring
    rw [this]; nlinarith
  · have := pow_num (a := 1280) (c := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) L hL
    rw [show (12 : ℝ) + 1 = 13 by norm_num]
    push_cast
    linarith

/-- **Factor 3.** -/
theorem hS_gap_three {L : ℕ} [NeZero L] [NeZero (3 * L)] (hL : 8 ≤ L) :
    hS (3 * L) + 1 / (20 * (L : ℝ) ^ 2) ≤ hS L := by
  refine hS_gap_of (b := 3) (by norm_num) (by omega) (ν := 16) (by norm_num) (fun x hx => ?_) ?_
  · have e : Real.sin (Real.pi / (2 * (3 : ℕ))) ^ 2 = 1 / 4 := by
      rw [show Real.pi / (2 * (3 : ℕ)) = Real.pi / 6 by push_cast; ring, Real.sin_pi_div_six]; norm_num
    rw [e] at hx
    have : PC 3 x = x * (x + 3) ^ 2 := by show x * ((x + 2) * ((x + 2) * 1 - 0 + 2) - 1 + 2) = _; ring
    rw [this]
    have h1 : 1 ≤ x := by linarith
    have h2 : 16 ≤ (x + 3) ^ 2 := by nlinarith
    nlinarith
  · have := pow_num (a := 3240) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) L hL
    rw [show (16 : ℝ) + 1 = 17 by norm_num]
    push_cast
    linarith

/-- Boxes from `L₀` on, for which the scale factor `b` lowers the constant by a fixed multiple of `L^(-2)`. -/
def Gap (b L₀ : ℕ) : Prop := ∀ L : ℕ, L₀ ≤ L → ∀ (_ : NeZero L) (_ : NeZero (b * L)),
  hS (b * L) + 1 / (20 * (L : ℝ) ^ 2) ≤ hS L

theorem gap_two : Gap 2 8 := fun _ h _ _ => hS_gap_two h
theorem gap_three : Gap 3 8 := fun _ h _ _ => hS_gap_three h

/-- The same for the powers of `b`. -/
theorem Gap.pow {b L₀ : ℕ} (hb : 1 ≤ b) (h : Gap b L₀) (k : ℕ) : Gap (b ^ (k + 1)) L₀ := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro L hL i1 i2
    have i3 : NeZero (b * L) := ⟨Nat.mul_ne_zero (by omega) i1.ne⟩
    have hp : b ^ (k + 1) ≠ 0 := pow_ne_zero _ (by omega)
    have i4 : NeZero (b ^ (k + 1) * (b * L)) := ⟨Nat.mul_ne_zero hp i3.ne⟩
    have h1 := ih (b * L) (hL.trans (Nat.le_mul_of_pos_left L hb)) i3 i4
    have h2 := h L hL i1 i3
    have h3 : 0 ≤ 1 / (20 * ((b * L : ℕ) : ℝ) ^ 2) := by positivity
    have e : b ^ (k + 1 + 1) * L = b ^ (k + 1) * (b * L) := by ring
    simp only [e]
    linarith

end YangMills.TrackWC
