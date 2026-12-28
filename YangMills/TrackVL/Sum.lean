import YangMills.TrackVL.Mode
import YangMills.TrackVL.Twist

/-!
# Track VL, part 3: the sum over the modes, in a box and in the enlarged box

`Fk n M θ c k = log (1 + c / PC n (X u))`, `u j = (2π k j + θ j) / M j`: the change of the logarithm of the determinant when a
twist of weight `c` is switched on in a direction of side `n`, for the mode `k` of the three other directions (sides `M`,
twists `θ`).

* `sum_compare`: the sum over the modes `k ≠ 0` changes by at most `K₂ c / n²` when all sides are multiplied by `b`, for every `b`.
* `zero_compare`: the mode `k = 0` changes by at most `25 |θ|² / m²`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset YangMills.TrackWC

namespace YangMills.TrackVL

/-- Scaled momentum. -/
def um (M : Fin 3 → ℕ) (θ : Fin 3 → ℝ) (k : Fin 3 → ℤ) (j : Fin 3) : ℝ := (2 * Real.pi * k j + θ j) / M j

/-- The term of a mode. -/
def Fk (n : ℕ) (M : Fin 3 → ℕ) (θ : Fin 3 → ℝ) (c : ℝ) (k : Fin 3 → ℤ) : ℝ := Real.log (1 + c / PC n (X (um M θ k)))

/-- Representatives of the momenta. -/
def Rm (M : Fin 3 → ℕ) [∀ j, NeZero (M j)] : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun j => (univ : Finset (ZMod (M j))).image ZMod.valMinAbs

variable {M : Fin 3 → ℕ} [∀ j, NeZero (M j)]

theorem mem_Rm {k : Fin 3 → ℤ} : k ∈ Rm M ↔ ∀ j, k j * 2 ∈ Set.Ioc (-(M j : ℤ)) (M j) := by
  unfold Rm
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun j => ?_
  rw [mem_image]
  constructor
  · rintro ⟨a, _, h⟩; rw [← h]; exact a.valMinAbs_mem_Ioc
  · intro h; exact ⟨(k j : ZMod (M j)), mem_univ _, (ZMod.valMinAbs_spec _ _).2 ⟨rfl, h⟩⟩

theorem xt_int (T : ℕ) [NeZero T] (φ : ℝ) (v : ℤ) : xt T φ (v : ZMod T) = 2 - 2 * Real.cos ((2 * Real.pi * v + φ) / T) := by
  have hT : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne T)
  have h1 : (((v : ZMod T).val : ℕ) : ℤ) = v % T := ZMod.val_intCast v
  have h2 : v = T * (v / T) + v % T := (Int.mul_ediv_add_emod v T).symm
  have h3 : (v : ℝ) = T * ((v / T : ℤ) : ℝ) + ((v : ZMod T).val : ℝ) := by
    have : (v : ℝ) = ((T * (v / T) + v % T : ℤ) : ℝ) := by rw [← h2]
    rw [this, ← h1]; push_cast; ring
  unfold xt
  rw [← Real.cos_add_int_mul_two_pi ((2 * Real.pi * (v : ZMod T).val + φ) / T) (v / T : ℤ)]
  congr 3
  rw [h3]; field_simp; ring

/-- A sum over the momenta as a sum over their representatives. -/
theorem sum_rep (F : (Fin 3 → ℤ) → ℝ) :
    ∑ κ ∈ univ.erase (0 : ∀ j, ZMod (M j)), F (fun j => (κ j).valMinAbs) = ∑ k ∈ (Rm M).erase 0, F k := by
  refine sum_bij (fun κ _ j => (κ j).valMinAbs) (fun κ hκ => ?_) (fun κ _ κ' _ h => ?_) (fun k hk => ?_) fun _ _ => rfl
  · refine mem_erase.2 ⟨fun h => (mem_erase.1 hκ).1 ?_, ?_⟩
    · funext j; exact (ZMod.valMinAbs_eq_zero _).1 (congrFun h j)
    · exact Fintype.mem_piFinset.2 fun j => mem_image_of_mem _ (mem_univ _)
  · funext j; exact ZMod.injective_valMinAbs (congrFun h j)
  · obtain ⟨h0, h1⟩ := mem_erase.1 hk
    have h2 : ∀ j, ((k j : ZMod (M j))).valMinAbs = k j := fun j => (ZMod.valMinAbs_spec _ _).2 ⟨rfl, mem_Rm.1 h1 j⟩
    refine ⟨fun j => (k j : ZMod (M j)), mem_erase.2 ⟨fun h => h0 ?_, mem_univ _⟩, funext h2⟩
    funext j
    rw [← h2 j, show ((k j : ZMod (M j))) = 0 from congrFun h j]; simp

theorem X_rep (θ : Fin 3 → ℝ) (κ : ∀ j, ZMod (M j)) :
    ∑ j, xt (M j) (θ j) (κ j) = X (um M θ fun j => (κ j).valMinAbs) := by
  refine sum_congr rfl fun j _ => ?_
  rw [um, ← xt_int, ZMod.coe_valMinAbs]

/-! ## Sizes -/

theorem um_le {θ : Fin 3 → ℝ} (hθ : ∀ j, |θ j| ≤ Real.pi) (hM : ∀ j, 4 ≤ M j) {k : Fin 3 → ℤ} (hk : k ∈ Rm M)
    (j : Fin 3) : |um M θ k j| ≤ 4 := by
  have h4 : (4 : ℝ) ≤ M j := by exact_mod_cast hM j
  have h := mem_Rm.1 hk j
  have h1 : |(k j : ℝ)| * 2 ≤ M j := by
    have a1 : -(M j : ℝ) < k j * 2 := by exact_mod_cast h.1
    have a2 : (k j : ℝ) * 2 ≤ M j := by exact_mod_cast h.2
    rcases abs_cases (k j : ℝ) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  rw [um, abs_div, abs_of_pos (by linarith : (0 : ℝ) < M j), div_le_iff₀ (by linarith)]
  have h2 : |2 * Real.pi * k j + θ j| ≤ 2 * Real.pi * |(k j : ℝ)| + Real.pi := by
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) (hθ j))
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
  nlinarith [Real.pi_pos, Real.pi_lt_d2, mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]

theorem num_ge {θ : Fin 3 → ℝ} (hθ : ∀ j, |θ j| ≤ Real.pi) (k : Fin 3 → ℤ) (j : Fin 3) :
    2 * Real.pi * |(k j : ℝ)| - Real.pi ≤ |2 * Real.pi * k j + θ j| := by
  have h := abs_sub_abs_le_abs_sub (2 * Real.pi * k j) (-θ j)
  rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos] at h
  linarith [hθ j]

/-- A nonzero mode is not small. -/
theorem nV_ge {n : ℕ} {θ : Fin 3 → ℝ} (hθ : ∀ j, |θ j| ≤ Real.pi) (hM : ∀ j, M j ≤ 2 * n) {k : Fin 3 → ℤ}
    (hk : k ≠ 0) : 1 ≤ n * Vn (um M θ k) ∧ ∀ j, 1 + |(k j : ℝ)| ≤ 2 * (n * Vn (um M θ k)) := by
  have hp := Real.pi_gt_three
  have key : ∀ j, k j ≠ 0 → Real.pi / 2 * |(k j : ℝ)| ≤ n * Vn (um M θ k) ∧ 1 ≤ |(k j : ℝ)| := fun j hj => by
    have h1 : (1 : ℝ) ≤ |(k j : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
    refine ⟨?_, h1⟩
    have hM0 : (0 : ℝ) < M j := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have hM2 : (M j : ℝ) ≤ 2 * n := by exact_mod_cast hM j
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_Vn (um M θ k) j) (Nat.cast_nonneg n))
    rw [um, abs_div, abs_of_pos hM0, mul_div_assoc', le_div_iff₀ hM0]
    have h2 := num_ge hθ k j
    have h3 : Real.pi * |(k j : ℝ)| ≤ |2 * Real.pi * k j + θ j| := by nlinarith
    calc _ ≤ Real.pi / 2 * |(k j : ℝ)| * (2 * n) := by gcongr
      _ = n * (Real.pi * |(k j : ℝ)|) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  obtain ⟨a1, a2⟩ := key i hi
  have h1 : Real.pi / 2 ≤ n * Vn (um M θ k) := by nlinarith
  refine ⟨by linarith, fun j => ?_⟩
  by_cases hj : k j = 0
  · rw [hj]; simp; linarith
  · obtain ⟨b1, _⟩ := key j hj
    nlinarith [abs_nonneg (k j : ℝ)]

/-- Summable majorant. -/
def gm (k : Fin 3 → ℤ) : ℝ := ∏ j, ((1 + |(k j : ℝ)|) ^ 2)⁻¹

theorem gm_nonneg (k : Fin 3 → ℤ) : 0 ≤ gm k := prod_nonneg fun _ _ => by positivity

theorem inv_le_gm {s : ℝ} {k : Fin 3 → ℤ} (hs : 0 < s) (h : ∀ j, 1 + |(k j : ℝ)| ≤ 2 * s) : (s ^ 6)⁻¹ ≤ 64 * gm k := by
  have h1 : (((2 * s) ^ 2)⁻¹) ^ 3 ≤ gm k := by
    have e : (((2 * s) ^ 2)⁻¹) ^ 3 = ∏ _j : Fin 3, ((2 * s) ^ 2)⁻¹ := by simp
    rw [e]
    exact prod_le_prod (fun _ _ => by positivity) fun j _ => inv_anti₀ (by positivity) (by gcongr; exact h j)
  have e : (s ^ 6)⁻¹ = 64 * (((2 * s) ^ 2)⁻¹) ^ 3 := by field_simp; norm_num
  rw [e]; linarith

theorem summable_one : Summable fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
  have h : Summable fun k : ℕ => ((1 + (k : ℝ)) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2))
    refine this.congr fun k => ?_
    push_cast; rw [add_comm]
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using h
  · simpa using h

/-- The constant of the majorant. -/
def A0 : ℝ := ∑' k : ℤ, ((1 + |(k : ℝ)|) ^ 2)⁻¹

theorem A0_nonneg : 0 ≤ A0 := tsum_nonneg fun _ => by positivity

theorem sum_gm (M : Fin 3 → ℕ) [∀ j, NeZero (M j)] : ∑ k ∈ Rm M, gm k ≤ A0 ^ 3 := by
  unfold Rm gm
  rw [← Finset.prod_univ_sum (fun j => (univ : Finset (ZMod (M j))).image ZMod.valMinAbs)
    fun _ (k : ℤ) => ((1 + |(k : ℝ)|) ^ 2)⁻¹]
  calc _ ≤ ∏ _j : Fin 3, A0 := prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity) fun j _ =>
        summable_one.sum_le_tsum _ fun _ _ => by positivity
    _ = _ := by simp

/-! ## The comparison -/

/-- The constant of `sum_compare`. -/
def K2 : ℝ := 960 * K1 * A0 ^ 3

theorem K2_nonneg : 0 ≤ K2 := by
  unfold K2; have := K1_pos; have := A0_nonneg; positivity

variable {b n : ℕ} [NeZero b] {θ : Fin 3 → ℝ} {c : ℝ}

instance bM_ne : ∀ j, NeZero ((fun j => b * M j) j) := fun j => ⟨Nat.mul_ne_zero (NeZero.ne b) (NeZero.ne (M j))⟩

theorem um_scale (θ : Fin 3 → ℝ) (k : Fin 3 → ℤ) : um (fun j => b * M j) θ k = fun j => um M θ k j / b := by
  funext j; unfold um; push_cast; rw [div_div, mul_comm (M j : ℝ)]

theorem Rm_sub : Rm M ⊆ Rm fun j => b * M j := fun k hk => mem_Rm.2 fun j => by
  have h := mem_Rm.1 hk j
  have h1 : (M j : ℤ) ≤ ((b * M j : ℕ) : ℤ) := by
    exact_mod_cast Nat.le_mul_of_pos_left (M j) (Nat.pos_of_ne_zero (NeZero.ne b))
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem inv_PC_le {n : ℕ} {u : Fin 3 → ℝ} (hu : ∀ j, |u j| ≤ 4) (hs : 0 < n * Vn u) (hc : 0 ≤ c) :
    c / PC n (X u) ≤ c * K1 * ((n * Vn u) ^ 10)⁻¹ := by
  have h1 := PC_X_ge n hu
  have h2 : 0 < (n * Vn u) ^ 10 := by positivity
  have h3 : 0 < PC n (X u) := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos K1_pos.le (not_lt.1 h)
    linarith
  rw [← div_eq_mul_inv, div_le_div_iff₀ h3 h2, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 hc

theorem old_bound (hn : n ≠ 0) (hc : 0 ≤ c) (hθ : ∀ j, |θ j| ≤ Real.pi) (hM4 : ∀ j, 4 ≤ M j)
    (hM : ∀ j, M j ≤ 2 * n) {k : Fin 3 → ℤ} (hk : k ∈ Rm M) (h0 : k ≠ 0) :
    |Fk (b * n) (fun j => b * M j) θ c k - Fk n M θ c k| ≤ 960 * K1 * c / (n : ℝ) ^ 2 * gm k := by
  have hu := um_le hθ hM4 hk
  obtain ⟨s1, s2⟩ := nV_ge hθ hM h0
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hV : 0 < Vn (um M θ k) := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hn0.le (not_lt.1 h); linarith
  obtain ⟨p1, p2, p3⟩ := mode_old hn (NeZero.ne b) hu hV
  obtain ⟨q1, _, q3⟩ := log_term hc p1 p2
  unfold Fk
  rw [um_scale, abs_sub_comm, abs_of_nonneg q1]
  refine q3.trans ?_
  set V := Vn (um M θ k)
  set s := n * V with hs
  have hK := K1_pos
  have h1 := inv_PC_le hu (by linarith) hc
  have h2 : V ^ 2 * (s + 14) ≤ s ^ 3 * (15 / (n : ℝ) ^ 2) := by
    have e : V ^ 2 = s ^ 2 / (n : ℝ) ^ 2 := by rw [hs]; field_simp
    rw [e]
    calc _ ≤ s ^ 2 / (n : ℝ) ^ 2 * (15 * s) := by gcongr; linarith
      _ = _ := by ring
  have h3 : ((s : ℝ) ^ 7)⁻¹ ≤ (s ^ 6)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ s1 (by norm_num))
  have h4 := inv_le_gm (by linarith) s2
  calc _ ≤ c * K1 * (s ^ 10)⁻¹ * (V ^ 2 * (s + 14)) := mul_le_mul h1 p3 (by
        have := Real.log_le_log p1 p2; linarith) (by positivity)
    _ ≤ c * K1 * (s ^ 10)⁻¹ * (s ^ 3 * (15 / (n : ℝ) ^ 2)) := by gcongr
    _ = 15 * c * K1 / (n : ℝ) ^ 2 * (s ^ 7)⁻¹ := by field_simp
    _ ≤ 15 * c * K1 / (n : ℝ) ^ 2 * (64 * gm k) := by gcongr; exact h3.trans h4
    _ = _ := by ring

theorem new_bound (hn : n ≠ 0) (hc : 0 ≤ c) (hθ : ∀ j, |θ j| ≤ Real.pi) (hM4 : ∀ j, 4 ≤ M j)
    (hM : ∀ j, M j ≤ 2 * n) {k : Fin 3 → ℤ} (hk : k ∈ Rm fun j => b * M j) (hk' : k ∉ Rm M) (h0 : k ≠ 0) :
    |Fk (b * n) (fun j => b * M j) θ c k| ≤ 960 * K1 * c / (n : ℝ) ^ 2 * gm k := by
  have hu : ∀ j, |um (fun j => b * M j) θ k j| ≤ 4 :=
    um_le hθ (fun j => (hM4 j).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne b)))) hk
  obtain ⟨s1, s2⟩ := nV_ge hθ hM h0
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have es : ((b * n : ℕ) : ℝ) * Vn (um (fun j => b * M j) θ k) = n * Vn (um M θ k) := by
    rw [um_scale, ← Vn_div (um M θ k) b (NeZero.ne b)]; push_cast; ring
  have hsn : (n : ℝ) ≤ n * Vn (um M θ k) := by
    obtain ⟨j, hj⟩ := not_forall.1 (fun h => hk' (mem_Rm.2 h))
    have hMj : (4 : ℝ) ≤ M j := by exact_mod_cast hM4 j
    have h1 : (M j : ℝ) ≤ 2 * |(k j : ℝ)| := by
      have h2 : (M j : ℤ) ≤ 2 * |k j| := by
        by_contra hc
        have h3 := abs_lt.1 (by linarith : |k j| < (|k j| + 1))
        refine hj ⟨?_, ?_⟩
        · linarith [neg_abs_le (k j)]
        · linarith [le_abs_self (k j)]
      rw [← Int.cast_abs]; exact_mod_cast h2
    have h2 := num_ge hθ k j
    have h3 : 1 ≤ |um M θ k j| := by
      rw [um, abs_div, abs_of_pos (by linarith : (0 : ℝ) < M j), le_div_iff₀ (by linarith)]
      nlinarith [Real.pi_gt_three]
    exact le_mul_of_one_le_right hn0.le (h3.trans (le_Vn _ j))
  have h1 := inv_PC_le hu (by rw [es]; linarith) hc
  have hP0 : 0 ≤ c / PC (b * n) (X (um (fun j => b * M j) θ k)) := div_nonneg hc (PC_nonneg (X_nonneg _) _)
  rw [es] at h1
  set s := n * Vn (um M θ k)
  have hK := K1_pos
  unfold Fk
  rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
  have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + c / PC (b * n) (X (um (fun j => b * M j) θ k)))
  have h3 : (s ^ 10)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ * (s ^ 6)⁻¹ := by
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    calc (n : ℝ) ^ 2 * s ^ 6 ≤ s ^ 2 * s ^ 6 := by gcongr
      _ = s ^ 8 := by ring
      _ ≤ _ := pow_le_pow_right₀ s1 (by norm_num)
  have h4 := inv_le_gm (by linarith) s2
  have hg := gm_nonneg k
  calc _ ≤ c * K1 * (s ^ 10)⁻¹ := by linarith
    _ ≤ c * K1 * (((n : ℝ) ^ 2)⁻¹ * (64 * gm k)) := by gcongr; exact h3.trans (by gcongr)
    _ = 64 * (K1 * c / (n : ℝ) ^ 2 * gm k) := by ring
    _ ≤ 960 * (K1 * c / (n : ℝ) ^ 2 * gm k) := by gcongr; norm_num
    _ = _ := by ring

/-- **The nonzero modes.** The bound does not depend on `b`. -/
theorem sum_compare (hn : n ≠ 0) (hc : 0 ≤ c) (hθ : ∀ j, |θ j| ≤ Real.pi) (hM4 : ∀ j, 4 ≤ M j)
    (hM : ∀ j, M j ≤ 2 * n) :
    |∑ k ∈ (Rm fun j => b * M j).erase 0, Fk (b * n) (fun j => b * M j) θ c k - ∑ k ∈ (Rm M).erase 0, Fk n M θ c k| ≤
      K2 * c / (n : ℝ) ^ 2 := by
  have hsub : (Rm M).erase 0 ⊆ (Rm fun j => b * M j).erase 0 := erase_subset_erase _ Rm_sub
  rw [← sum_sdiff hsub, add_sub_assoc, ← sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  have hB : 0 ≤ 960 * K1 * c / (n : ℝ) ^ 2 := by have := K1_pos; positivity
  have h1 : |∑ k ∈ (Rm fun j => b * M j).erase 0 \ (Rm M).erase 0, Fk (b * n) (fun j => b * M j) θ c k| ≤
      ∑ k ∈ (Rm fun j => b * M j).erase 0 \ (Rm M).erase 0, 960 * K1 * c / (n : ℝ) ^ 2 * gm k := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    obtain ⟨a1, a2⟩ := mem_sdiff.1 hk
    obtain ⟨a3, a4⟩ := mem_erase.1 a1
    exact new_bound hn hc hθ hM4 hM a4 (fun h => a2 (mem_erase.2 ⟨a3, h⟩)) a3
  have h2 : |∑ k ∈ (Rm M).erase 0, (Fk (b * n) (fun j => b * M j) θ c k - Fk n M θ c k)| ≤
      ∑ k ∈ (Rm M).erase 0, 960 * K1 * c / (n : ℝ) ^ 2 * gm k := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    obtain ⟨a3, a4⟩ := mem_erase.1 hk
    exact old_bound hn hc hθ hM4 hM a4 a3
  calc _ ≤ ∑ k ∈ (Rm fun j => b * M j).erase 0, 960 * K1 * c / (n : ℝ) ^ 2 * gm k := by
        rw [← sum_sdiff hsub]; exact add_le_add h1 h2
    _ ≤ ∑ k ∈ Rm fun j => b * M j, 960 * K1 * c / (n : ℝ) ^ 2 * gm k :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => mul_nonneg hB (gm_nonneg _)
    _ = 960 * K1 * c / (n : ℝ) ^ 2 * ∑ k ∈ Rm fun j => b * M j, gm k := by rw [mul_sum]
    _ ≤ 960 * K1 * c / (n : ℝ) ^ 2 * A0 ^ 3 := mul_le_mul_of_nonneg_left (sum_gm _) hB
    _ = _ := by unfold K2; ring

/-- **The zero mode.** -/
theorem zero_compare {m : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hnm : n ≤ 2 * m) (hc : 0 ≤ c)
    (hθ : ∀ j, |θ j| ≤ Real.pi) (h0 : θ ≠ 0) (hMm : ∀ j, m ≤ M j) :
    |Fk (b * n) (fun j => b * M j) θ c 0 - Fk n M θ c 0| ≤ 25 * (∑ j, θ j ^ 2) / (m : ℝ) ^ 2 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hm)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hM : ∀ j, (m : ℝ) ≤ M j := fun j => by exact_mod_cast hMm j
  have hum : ∀ j, um M θ 0 j = θ j / M j := fun j => by simp [um]
  have hu : ∀ j, |um M θ 0 j| ≤ 4 := fun j => by
    rw [hum, abs_div, abs_of_pos (hm0.trans_le (hM j)), div_le_iff₀ (hm0.trans_le (hM j))]
    nlinarith [hθ j, Real.pi_lt_d2, hM j]
  have hV2 : Vn (um M θ 0) ^ 2 ≤ (∑ j, θ j ^ 2) / (m : ℝ) ^ 2 := by
    rw [Vn_sq, sum_div]
    refine sum_le_sum fun j _ => ?_
    rw [hum, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hm0.le (hM j) 2)
  have hV : 0 < Vn (um M θ 0) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    refine lt_of_lt_of_le (abs_pos.2 ?_) (le_Vn _ i)
    rw [hum]; exact div_ne_zero hi (hm0.trans_le (hM i)).ne'
  have hs : ∑ j, θ j ^ 2 ≤ 30 := by
    have : ∀ j, θ j ^ 2 ≤ 10 := fun j => by
      nlinarith [hθ j, abs_nonneg (θ j), sq_abs (θ j), Real.pi_lt_d2, Real.pi_pos]
    rw [Fin.sum_univ_three]; linarith [this 0, this 1, this 2]
  have hnV : n * Vn (um M θ 0) ≤ 11 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    have h2 : (n : ℝ) ≤ 2 * m := by exact_mod_cast hnm
    rw [mul_pow]
    calc _ ≤ (2 * (m : ℝ)) ^ 2 * ((∑ j, θ j ^ 2) / (m : ℝ) ^ 2) := by gcongr
      _ = 4 * ∑ j, θ j ^ 2 := by field_simp; ring
      _ ≤ _ := by linarith
  obtain ⟨p1, p2, p3⟩ := mode_old hn (NeZero.ne b) hu hV
  obtain ⟨q1, q2, _⟩ := log_term hc p1 p2
  unfold Fk
  rw [um_scale, abs_sub_comm, abs_of_nonneg q1]
  calc _ ≤ Vn (um M θ 0) ^ 2 * (n * Vn (um M θ 0) + 14) := q2.trans p3
    _ ≤ (∑ j, θ j ^ 2) / (m : ℝ) ^ 2 * 25 := by
        refine mul_le_mul hV2 (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

end YangMills.TrackVL
