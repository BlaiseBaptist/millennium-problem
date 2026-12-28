import YangMills.TrackWC.Cheb

/-!
# Track WC, part 16: the one-loop constant decreases with the box

`hS L = 3 Σ_{κ ≠ 0} log (1 + 4 / PC L (mu κ))`, the sum over the spatial momenta of the box of side `2 L`; in closed
form `6 Σ log coth (L ω / 2)`. `hS_lt`: `hS (b L) < hS L`. The old momenta all contribute less in the larger box; the
new ones are exponentially small in `L`.
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace YangMills.TrackWC

/-- Spatial Laplace eigenvalue. -/
def mu (M : ℕ) (κ : Fin 3 → ZMod M) : ℝ := ∑ i, xi M (κ i)

theorem mu_nonneg (M : ℕ) (κ : Fin 3 → ZMod M) : 0 ≤ mu M κ := sum_nonneg fun _ _ => xi_nonneg _ _

/-- Contribution of one mode. -/
def tL (L : ℕ) (x : ℝ) : ℝ := Real.log (1 + 4 / PC L x)

/-- **The one-loop constant**, up to `9 log 2`. -/
def hS (L : ℕ) [NeZero L] : ℝ := 3 * ∑ κ ∈ univ.erase (0 : Fin 3 → ZMod (2 * L)), tL L (mu (2 * L) κ)

theorem abs_sin_mul_le (b : ℕ) (α : ℝ) : |Real.sin (b * α)| ≤ b * |Real.sin α| := by
  induction b with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_of_le_one_right (abs_nonneg (Real.sin (n * α))) (Real.abs_cos_le_one α)
    have h2 := mul_le_of_le_one_left (abs_nonneg (Real.sin α)) (Real.abs_cos_le_one (n * α))
    linarith

theorem tL_anti {L : ℕ} (hL : L ≠ 0) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : tL L y ≤ tL L x := by
  have h1 := PC_pos hx hL
  have h2 := PC_mono hx.le hxy L
  refine Real.log_le_log (by have := h1.trans_le h2; positivity) ?_
  have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) h1 h2
  linarith

theorem tL_nonneg (L : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tL L x :=
  Real.log_nonneg (by have := div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (PC_nonneg hx L); linarith)

theorem tL_le {L : ℕ} (hL : L ≠ 0) {x : ℝ} (hx : 0 < x) : tL L x ≤ 4 / PC L x := by
  have h1 := PC_pos hx hL
  have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 4 / PC L x)
  unfold tL; linarith

/-! ## Representatives of the momenta -/

/-- Eigenvalue at integer momenta. -/
def mz (M : ℕ) (v : Fin 3 → ℤ) : ℝ := ∑ i, 4 * Real.sin (Real.pi * v i / M) ^ 2

theorem mu_int (M : ℕ) [NeZero M] (v : Fin 3 → ℤ) : mu M (fun i => (v i : ZMod M)) = mz M v :=
  sum_congr rfl fun i _ => xi_int M (v i)

/-- The old momentum as a momentum of the larger box. -/
theorem mz_old (b M : ℕ) [NeZero b] [NeZero M] (v : Fin 3 → ℤ) : mz M v ≤ (b : ℝ) ^ 2 * mz (b * M) v := by
  have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne b)
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  unfold mz
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := abs_sin_mul_le b (Real.pi * v i / (b * M : ℕ))
  have e : (b : ℝ) * (Real.pi * v i / (b * M : ℕ)) = Real.pi * v i / M := by push_cast; field_simp
  rw [e] at h
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [mul_pow, sq_abs, sq_abs] at h2
  linarith

/-- Lower bound for a momentum of the larger box after `b` steps. -/
theorem PC_b_ge (b : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (b : ℝ) ^ 2 * x + (b : ℝ) ^ 2 * ((b : ℝ) ^ 2 - 1) / 12 * x ^ 2 ≤ PC b x := by
  have := mul_le_mul_of_nonneg_left (QC_ge hx b) hx
  unfold PC; nlinarith

theorem cast_mz (b L : ℕ) (v : Fin 3 → ℤ) : mz (2 * (b * L)) v = mz (b * (2 * L)) v := by
  rw [show 2 * (b * L) = b * (2 * L) by ring]

theorem old_le {b L : ℕ} [NeZero b] [NeZero L] {v : Fin 3 → ℤ} (h0 : 0 < mz (2 * L) v) :
    tL (b * L) (mz (2 * (b * L)) v) ≤ tL L (mz (2 * L) v) := by
  have hx : 0 ≤ mz (2 * (b * L)) v := sum_nonneg fun _ _ => by positivity
  have h1 := mz_old b (2 * L) v
  rw [← cast_mz] at h1
  have hb : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne b))
  have h2 := PC_b_ge b hx
  have h3 : 0 ≤ (b : ℝ) ^ 2 * ((b : ℝ) ^ 2 - 1) / 12 * mz (2 * (b * L)) v ^ 2 := by
    have : 0 ≤ (b : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have e : tL (b * L) (mz (2 * (b * L)) v) = tL L (PC b (mz (2 * (b * L)) v)) := by
    unfold tL; rw [mul_comm b L, PC_mul _ _ (by rwa [mul_comm L b])]
  rw [e]
  exact tL_anti (NeZero.ne L) h0 (by linarith)

/-! ## The gain of the lowest mode -/

/-- The lowest mode. -/
def e1 : Fin 3 → ℤ := Pi.single 0 1

theorem mz_e1 (M : ℕ) : mz M e1 = 4 * Real.sin (Real.pi / M) ^ 2 := by
  simp [mz, e1, Fin.sum_univ_three]

theorem exp_pi_le : Real.exp Real.pi ≤ 25 := by
  have h1 : Real.pi ≤ 3 + 3 / 20 := by linarith [Real.pi_lt_d2]
  have h2 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp (3 / 20) ≤ 20 / 17 := by
    have := Real.one_sub_le_exp_neg (3 / 20)
    rw [Real.exp_neg] at this
    rw [show (20 / 17 : ℝ) = (17 / 20)⁻¹ by norm_num]
    exact (le_inv_comm₀ (Real.exp_pos _) (by norm_num)).2 (by linarith)
  calc Real.exp Real.pi ≤ Real.exp (3 + 3 / 20) := Real.exp_le_exp.2 h1
    _ = Real.exp 1 ^ 3 * Real.exp (3 / 20) := by rw [Real.exp_add, h3]
    _ ≤ 2.7182818286 ^ 3 * (20 / 17) := by gcongr
    _ ≤ 25 := by norm_num

theorem PC_low {L : ℕ} [NeZero L] : PC L (mz (2 * L) e1) ≤ 25 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  obtain ⟨ω, hω, h⟩ := exists_cosh (x := mz (2 * L) e1) (by rw [mz_e1]; positivity)
  rw [h, PC_cosh]
  rw [mz_e1] at h
  have h1 : Real.sinh (ω / 2) ^ 2 = Real.sin (Real.pi / (2 * L : ℕ)) ^ 2 := by
    have := Real.cosh_two_mul (ω / 2)
    rw [Real.cosh_sq, mul_div_cancel₀ _ (two_ne_zero)] at this
    linarith
  have h2 : Real.sinh (ω / 2) ≤ Real.pi / (2 * L : ℕ) := by
    have h3 : |Real.sinh (ω / 2)| = |Real.sin (Real.pi / (2 * L : ℕ))| := (sq_eq_sq_iff_abs_eq_abs _ _).1 h1
    refine (le_abs_self _).trans (h3.trans_le (Real.abs_sin_le_abs.trans (le_of_eq (abs_of_nonneg ?_))))
    positivity
  have h4 : ω / 2 ≤ Real.sinh (ω / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have h5 : L * ω ≤ Real.pi := by
    have : ω / 2 ≤ Real.pi / (2 * L) := by have := h4.trans h2; push_cast at this; exact this
    rw [div_le_div_iff₀ two_pos (by positivity)] at this
    linarith
  have h6 : 0 ≤ L * ω := by positivity
  have h7 : Real.exp (-(L * ω)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h8 := (Real.exp_le_exp.2 h5).trans exp_pi_le
  rw [Real.cosh_eq]; linarith

theorem sin_ge {n : ℝ} (hn : 1 ≤ n) : 1 / n ≤ Real.sin (Real.pi / (2 * n)) := by
  have hp := Real.pi_pos
  have h1 : Real.pi / (2 * n) ≤ Real.pi / 2 := div_le_div_of_nonneg_left hp.le two_pos (by linarith)
  have h2 := Real.mul_le_sin (x := Real.pi / (2 * n)) (by positivity) h1
  refine le_trans (le_of_eq ?_) h2
  field_simp

/-- **Gain.** -/
theorem gain {b L : ℕ} [NeZero L] (hb : 2 ≤ b) (hL : 3 ≤ L) :
    tL (b * L) (mz (2 * (b * L)) e1) + 1 / (30 * (L : ℝ) ^ 2) ≤ tL L (mz (2 * L) e1) := by
  haveI : NeZero b := ⟨by omega⟩
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : L ≠ 0 := NeZero.ne L
  set y := mz (2 * (b * L)) e1 with hy
  set x := mz (2 * L) e1 with hx
  have hy1 : 4 / ((b : ℝ) * L) ^ 2 ≤ y := by
    have := sin_ge (n := (b : ℝ) * L) (by nlinarith)
    rw [hy, mz_e1]
    push_cast
    have h2 := pow_le_pow_left₀ (by positivity) this 2
    rw [div_pow, one_pow] at h2
    calc _ = 4 * (1 / ((b : ℝ) * L) ^ 2) := by ring
      _ ≤ _ := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy1
  have hx0 : 0 < x := by
    have := sin_ge (n := (L : ℝ)) (by linarith)
    have h2 : 0 < Real.sin (Real.pi / (2 * L)) := lt_of_lt_of_le (by positivity) this
    rw [hx, mz_e1]; push_cast; positivity
  have hxy : x ≤ (b : ℝ) ^ 2 * y := by
    have h1 := mz_old b (2 * L) e1
    rwa [← cast_mz] at h1
  have e : tL (b * L) y = tL L (PC b y) := by
    unfold tL; rw [mul_comm b L, PC_mul _ _ hy0.le]
  rw [e]
  set ν := PC b y with hν
  set g : ℝ := 1 / (4 * (L : ℝ) ^ 2) with hg
  have hg0 : 0 < g := by positivity
  have hν1 : (1 + g) * x ≤ ν := by
    have h1 := PC_b_ge b hy0.le
    have h2 : g ≤ ((b : ℝ) ^ 2 - 1) / 12 * y := by
      have h3 : (3 : ℝ) / 4 * b ^ 2 ≤ b ^ 2 - 1 := by nlinarith
      calc g = (3 / 4 * (b : ℝ) ^ 2) / 12 * (4 / ((b : ℝ) * L) ^ 2) := by rw [hg]; field_simp; norm_num
        _ ≤ _ := mul_le_mul (by linarith) hy1 (by positivity) (by nlinarith)
    have h4 : g * x ≤ ((b : ℝ) ^ 2 - 1) / 12 * y * ((b : ℝ) ^ 2 * y) :=
      mul_le_mul h2 hxy hx0.le (hg0.le.trans h2)
    nlinarith
  set P := PC L x with hP
  have hP0 : 0 < P := PC_pos hx0 hL0
  have hP25 : P ≤ 25 := PC_low
  have hP' : (1 + g) * P ≤ PC L ν := by
    have h1 : QC L x ≤ QC L ν := QC_mono hx0.le (by nlinarith) L
    calc (1 + g) * P = (1 + g) * x * QC L x := by rw [hP, PC]; ring
      _ ≤ ν * QC L ν := mul_le_mul hν1 h1 (QC_nonneg hx0.le L) ((by positivity : 0 ≤ (1 + g) * x).trans hν1)
      _ = _ := rfl
  have hν0 : 0 < PC L ν := lt_of_lt_of_le (by positivity) hP'
  set A := 1 + 4 / P with hA
  set A' := 1 + 4 / PC L ν with hA'
  have hA0 : 0 < A := by positivity
  have hA'0 : 0 < A' := by positivity
  have h1 : Real.log A' - Real.log A ≤ A' / A - 1 := by
    rw [← Real.log_div hA'0.ne' hA0.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have h2 : A' ≤ 1 + 4 / ((1 + g) * P) := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by positivity) hP'
    rw [hA']; linarith
  have h3 : A' / A - 1 ≤ -(4 * g / ((1 + g) * (P + 4))) := by
    calc A' / A - 1 ≤ (1 + 4 / ((1 + g) * P)) / A - 1 := by gcongr
      _ = _ := by rw [hA]; field_simp; ring
  have hg9 : g ≤ 1 / 36 := by
    rw [hg]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
  have h4 : 1 / (30 * (L : ℝ) ^ 2) ≤ 4 * g / ((1 + g) * (P + 4)) := by
    have e5 : 1 / (30 * (L : ℝ) ^ 2) = 4 * g / 30 := by rw [hg]; field_simp
    rw [e5]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith
  show Real.log A' + _ ≤ Real.log A
  linarith

/-! ## New modes -/

/-- A new mode. -/
theorem new_ge {b L : ℕ} [NeZero b] [NeZero L] {v : Fin 3 → ℤ} {i : Fin 3} (h1 : (L : ℤ) ≤ |v i|)
    (h2 : |v i| ≤ (b * L : ℕ)) : 4 * Real.sin (Real.pi / (2 * b)) ^ 2 ≤ mz (2 * (b * L)) v := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne b))
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hp := Real.pi_pos
  have h1' : (L : ℝ) ≤ |(v i : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
  have h2' : |(v i : ℝ)| ≤ b * L := by rw [← Int.cast_abs]; exact_mod_cast h2
  have h3 : 4 * Real.sin (Real.pi * v i / (2 * (b * L) : ℕ)) ^ 2 ≤ mz (2 * (b * L)) v :=
    single_le_sum (f := fun i => 4 * Real.sin (Real.pi * v i / (2 * (b * L) : ℕ)) ^ 2)
      (fun _ _ => by positivity) (mem_univ i)
  refine le_trans ?_ h3
  have e : Real.sin (Real.pi * v i / (2 * (b * L) : ℕ)) ^ 2 =
      Real.sin (Real.pi * |(v i : ℝ)| / (2 * (b * L) : ℕ)) ^ 2 := by
    rcases abs_choice (v i : ℝ) with h | h <;> rw [h]
    rw [mul_neg, neg_div, Real.sin_neg, neg_sq]
  rw [e]
  push_cast
  have h5 : Real.pi / (2 * b) ≤ Real.pi * |(v i : ℝ)| / (2 * (b * L)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ Real.pi * (2 * b))]
  have h6 : Real.pi * |(v i : ℝ)| / (2 * (b * L)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_le_mul_of_nonneg_left h2' hp.le]
  have h7 : 0 ≤ Real.sin (Real.pi / (2 * b)) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have h8 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [show 0 < Real.pi / (2 * b) by positivity]) h6 h5
  have := pow_le_pow_left₀ h7 h8 2
  linarith

/-- **`hS` decreases**, from a lower bound `ν` for the new modes. -/
theorem hS_lt_of {b L : ℕ} [NeZero b] [NeZero L] [NeZero (b * L)] (hb : 2 ≤ b) (hL : 3 ≤ L) {ν : ℝ} (hν0 : 0 < ν)
    (hν : ∀ x : ℝ, 4 * Real.sin (Real.pi / (2 * b)) ^ 2 ≤ x → ν ≤ PC b x)
    (hnum : 120 * (2 * ((b : ℝ) * L)) ^ 3 * (L : ℝ) ^ 2 < ν * (ν + 1) ^ (L - 1)) : hS (b * L) < hS L := by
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
  have hfin : (2 * ((b : ℝ) * L)) ^ 3 * (4 / (ν * (ν + 1) ^ (L - 1))) < 1 / (30 * (L : ℝ) ^ 2) := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have htot : ∑ κ' ∈ S2, tL (b * L) (mu (2 * (b * L)) κ') =
      ∑ κ' ∈ S2 \ S.image em, tL (b * L) (mu (2 * (b * L)) κ') + ∑ κ ∈ S, tL (b * L) (mu (2 * (b * L)) (em κ)) := by
    rw [← sum_sdiff hsub, sum_image fun _ _ _ _ h => hinj h]
  unfold hS
  rw [← hS2, ← hS', htot]
  linarith

theorem pow_num {a c : ℝ} (hc : 2 ≤ c) (h8 : a * 8 ^ 5 < c ^ 7) (ha : 0 ≤ a) (hc' : (9 / 8 : ℝ) ^ 5 ≤ c) :
    ∀ L : ℕ, 8 ≤ L → a * (L : ℝ) ^ 5 < c ^ (L - 1) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => simpa using h8
  | succ n hn ih =>
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ((n + 1 : ℕ) : ℝ) ^ 5 ≤ c * (n : ℝ) ^ 5 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ 9 / 8 * n := by push_cast; linarith
      calc _ ≤ (9 / 8 * (n : ℝ)) ^ 5 := by gcongr
        _ = (9 / 8) ^ 5 * (n : ℝ) ^ 5 := by ring
        _ ≤ _ := by gcongr
    have e : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [e, pow_succ]
    calc _ ≤ a * (c * (n : ℝ) ^ 5) := mul_le_mul_of_nonneg_left h1 ha
      _ = a * (n : ℝ) ^ 5 * c := by ring
      _ < _ := mul_lt_mul_of_pos_right ih (by linarith)

/-- **Factor 2.** -/
theorem hS_two {L : ℕ} [NeZero L] [NeZero (2 * L)] (hL : 8 ≤ L) : hS (2 * L) < hS L := by
  refine hS_lt_of (b := 2) le_rfl (by omega) (ν := 12) (by norm_num) (fun x hx => ?_) ?_
  · have e : Real.sin (Real.pi / (2 * (2 : ℕ))) ^ 2 = 1 / 2 := by
      rw [show Real.pi / (2 * (2 : ℕ)) = Real.pi / 4 by push_cast; ring, Real.sin_pi_div_four, div_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    rw [e] at hx
    have : PC 2 x = x * (x + 4) := by show x * ((x + 2) * 1 - 0 + 2) = _; ring
    rw [this]; nlinarith
  · have := pow_num (a := 640) (c := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) L hL
    rw [show (12 : ℝ) + 1 = 13 by norm_num]
    push_cast
    linarith

/-- **Factor 3.** -/
theorem hS_three {L : ℕ} [NeZero L] [NeZero (3 * L)] (hL : 8 ≤ L) : hS (3 * L) < hS L := by
  refine hS_lt_of (b := 3) (by norm_num) (by omega) (ν := 16) (by norm_num) (fun x hx => ?_) ?_
  · have e : Real.sin (Real.pi / (2 * (3 : ℕ))) ^ 2 = 1 / 4 := by
      rw [show Real.pi / (2 * (3 : ℕ)) = Real.pi / 6 by push_cast; ring, Real.sin_pi_div_six]; norm_num
    rw [e] at hx
    have : PC 3 x = x * (x + 3) ^ 2 := by show x * ((x + 2) * ((x + 2) * 1 - 0 + 2) - 1 + 2) = _; ring
    rw [this]
    have h1 : 1 ≤ x := by linarith
    have h2 : 16 ≤ (x + 3) ^ 2 := by nlinarith
    nlinarith
  · have := pow_num (a := 1620) (c := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) L hL
    rw [show (16 : ℝ) + 1 = 17 by norm_num]
    push_cast
    linarith

/-- **Every factor**, for boxes that are not too small. -/
theorem hS_lt {b L : ℕ} [NeZero L] [NeZero (b * L)] (hb : 2 ≤ b) (hL : 3 ≤ L)
    (h : 192 * (b : ℝ) ^ 3 * (L : ℝ) ^ 5 < 6 ^ (L - 1)) : hS (b * L) < hS L := by
  haveI : NeZero b := ⟨by omega⟩
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  refine hS_lt_of (b := b) hb hL (ν := 5) (by norm_num) (fun x hx => ?_) ?_
  · have h1 := sin_ge (n := (b : ℝ)) (by linarith)
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow, one_pow] at h2
    have h3 : 4 / (b : ℝ) ^ 2 ≤ x := by
      calc _ = 4 * (1 / (b : ℝ) ^ 2) := by ring
        _ ≤ _ := by linarith
    have hx0 : 0 ≤ x := le_trans (by positivity) h3
    have h4 := PC_b_ge b hx0
    have h5 : 4 ≤ (b : ℝ) ^ 2 * x := by rw [div_le_iff₀ (by positivity)] at h3; linarith
    have h6 : 1 ≤ (b : ℝ) ^ 2 * ((b : ℝ) ^ 2 - 1) / 12 * x ^ 2 := by
      have h7 : (3 : ℝ) / 4 * b ^ 2 ≤ b ^ 2 - 1 := by nlinarith
      calc (1 : ℝ) ≤ ((b : ℝ) ^ 2 * x) ^ 2 / 16 := by nlinarith
        _ = (b : ℝ) ^ 2 * (3 / 4 * b ^ 2) / 12 * x ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith
  · have e : ((5 : ℝ) + 1) = 6 := by norm_num
    rw [e]; nlinarith

end YangMills.TrackWC
