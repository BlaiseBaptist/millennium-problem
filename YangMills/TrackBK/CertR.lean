import YangMills.TrackBK.Blk
import YangMills.TrackBK.Grid

/-!
# Track BK (9): from the certificate to the supersolution, for `β ≤ 11/20`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Function YangMillsMassGap.G5A YangMillsMassGap.G5B

noncomputable section

namespace YangMills.TrackBK

open TrackD TrackSD Dob

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

/-- Classes of pairs of links that pass the check. -/
structure ClsOK (N : Net I P) (cl : I → I → ℕ) : Prop where
  self : ∀ i, cl i i = 1
  adj : ∀ i, ∀ e ∈ N.out i, cl i (N.tgt e) = 2
  ineq : ∀ i j, i ≠ j → ineq (cl i j) (∑ e ∈ N.out i, tT (cl (N.tgt e) j)) (∑ e ∈ N.out i, tX (cl (N.tgt e) j)) = true
  deg : ∀ i, (N.out i).card ≤ 6

/-- Values. -/
def vT (cl : I → I → ℕ) (i j : I) : ℝ := (tT (cl i j) : ℝ) / 1000000
def vX (cl : I → I → ℕ) (i j : I) : ℝ := (tX (cl i j) : ℝ) / 1000000

theorem vT_nn (cl : I → I → ℕ) (i j : I) : 0 ≤ vT cl i j := by unfold vT; positivity

theorem tX_pos (k : ℕ) : 0 < tX k := by unfold tX; repeat' split
                                        all_goals norm_num

theorem vX_pos (cl : I → I → ℕ) (i j : I) : 0 < vX cl i j := by
  have : (0 : ℝ) < tX (cl i j) := by exact_mod_cast tX_pos _
  unfold vX; positivity

variable {N : Net I P} {cl : I → I → ℕ} (hc : ClsOK N cl)
include hc

theorem ineqR {i j : I} (hij : i ≠ j) :
    11 / 80 * ∑ e ∈ N.out i, vT cl (N.tgt e) j ≤ vT cl i j ∧
    0.348028125 * ∑ e ∈ N.out i, vT cl (N.tgt e) j + 0.138875 * ∑ e ∈ N.out i, vX cl (N.tgt e) j ≤ vX cl i j ∧
    0.072692 * ∑ e ∈ N.out i, vT cl (N.tgt e) j + 0.138875 * ∑ e ∈ N.out i, vX cl (N.tgt e) j
      ≤ 0.93 * vX cl i j ∧
    (cl i j = 2 → 0.348028125 * ∑ e ∈ N.out i, vT cl (N.tgt e) j
      + 0.138875 * ∑ e ∈ N.out i, vX cl (N.tgt e) j ≤ 0.51 + 0.2525 + 0.138875 * 1.436644) := by
  have h := hc.ineq i j hij
  unfold vT vX
  rw [← Finset.sum_div, ← Finset.sum_div, ← Nat.cast_sum, ← Nat.cast_sum]
  generalize (∑ e ∈ N.out i, tT (cl (N.tgt e) j)) = A at *
  generalize (∑ e ∈ N.out i, tX (cl (N.tgt e) j)) = B at *
  unfold TrackBK.ineq at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1' : (11 : ℝ) * A ≤ 80 * tT (cl i j) := by exact_mod_cast h1
  have h2' : (348028125 : ℝ) * A + 138875000 * B ≤ 1000000000 * tX (cl i j) := by exact_mod_cast h2
  have h3' : (72692000 : ℝ) * A + 138875000 * B ≤ 930000000 * tX (cl i j) := by exact_mod_cast h3
  refine ⟨by linarith, by linarith, by linarith, fun e => ?_⟩
  rw [e] at h4
  have h5 := h4.resolve_left (by decide)
  have h5' : (348028125 : ℝ) * A + 138875000 * B
      ≤ 510000 * 1000000000 + 252500000 * 1000000 + 138875000 * 1436644 := by exact_mod_cast h5
  linarith

variable {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 11 / 20)
include hβ hb

theorem tok : TOK N β (vT cl) where
  nn := vT_nn cl
  diag i := by unfold vT; rw [hc.self]; norm_num [tT]
  step i j hij := by
    have h0 : 0 ≤ ∑ e ∈ N.out i, vT cl (N.tgt e) j := Finset.sum_nonneg fun e _ => vT_nn _ _ _
    have := mul_le_mul_of_nonneg_right (by linarith : β / 4 ≤ 11 / 80) h0
    exact this.trans (ineqR hc hij).1

variable {w : I → ℝ} (hw : ∀ i, 0 < w i) {m : P → ℝ} (hm : ∀ p, 0 ≤ m p)
  (h1 : ∀ i, ∀ e ∈ N.out i, w (N.tgt e) ≤ 1.01 * w i) (h2 : ∀ i, ∀ e ∈ N.out i, m e.1 ≤ 1.01 * w i)
include hw

theorem KK0_le (i : I) :
    KK N β (vT cl) (fun _ => 0) (fun i j => vX cl i j * w i) i ≤ 3.171993 * w i := by
  unfold KK
  have hwi := hw i
  refine (Finset.sum_le_card_nsmul _ _ (0.55 * 0.96121 * w i) fun e he => ?_).trans ?_
  · have e2 : vX cl i (N.tgt e) = 0.96121 := by unfold vX; rw [hc.adj i e he]; norm_num [tX]
    beta_reduce
    rw [e2]
    have := mul_le_mul_of_nonneg_right hb hwi.le
    linarith
  · rw [nsmul_eq_mul]
    have : ((N.out i).card : ℝ) ≤ 6 := by exact_mod_cast hc.deg i
    nlinarith

theorem STa (i : I) : ∑ e ∈ N.out i, vT cl i (N.tgt e) ≤ 6 * 0.164436 := by
  refine (Finset.sum_le_card_nsmul _ _ 0.164436 fun e he => ?_).trans ?_
  · unfold vT; rw [hc.adj i e he]; norm_num [tT]
  · rw [nsmul_eq_mul]
    have : ((N.out i).card : ℝ) ≤ 6 := by exact_mod_cast hc.deg i
    linarith

theorem supX0 (h1 : ∀ i, ∀ e ∈ N.out i, w (N.tgt e) ≤ 1.01 * w i) (i j : I) :
    nx N β (vT cl) (fun _ => 0) (fun i j => vX cl i j * w i) i j ≤ 0.93 * (vX cl i j * w i) := by
  have hwi := hw i
  have hK := KK0_le hc hβ hb hw i
  have hK0 : 0 ≤ KK N β (vT cl) (fun _ => 0) (fun i j => vX cl i j * w i) i :=
    Finset.sum_nonneg fun e _ => add_nonneg (by simp)
      (mul_nonneg hβ (mul_nonneg (vX_pos _ _ _).le (hw _).le))
  unfold nx
  split_ifs with hij
  · subst hij
    have e : vX cl i i = 1.436644 := by unfold vX; rw [hc.self]; norm_num [tX]
    have a1 := STa hc hβ hb hw i
    have a0 : 0 ≤ ∑ e ∈ N.out i, vT cl i (N.tgt e) := Finset.sum_nonneg fun e _ => vT_nn _ _ _
    have a2 : β / 48 * ∑ e ∈ N.out i, vT cl i (N.tgt e) ≤ 0.55 / 48 * (6 * 0.164436) :=
      mul_le_mul (by linarith) a1 a0 (by norm_num)
    have a3 := mul_le_mul a2 hK hK0 (by norm_num)
    rw [e]; nlinarith
  · obtain ⟨-, -, k3, -⟩ := ineqR hc hij
    set A := ∑ e ∈ N.out i, vT cl (N.tgt e) j
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun e _ => vT_nn _ _ _
    have a1 : ∑ e ∈ N.out i, (0 * vT cl (N.tgt e) j + β * (vX cl (N.tgt e) j * w (N.tgt e)))
        ≤ 0.5555 * w i * ∑ e ∈ N.out i, vX cl (N.tgt e) j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      have b1 := h1 i e he
      have b2 := (vX_pos cl (N.tgt e) j).le
      have b3 := mul_le_mul hb b1 (hw _).le (by norm_num)
      have b4 := mul_le_mul_of_nonneg_left b3 b2
      linarith
    have a2 : β * A * (KK N β (vT cl) (fun _ => 0) (fun i j => vX cl i j * w i) i / 24)
        ≤ 0.55 * A * (3.171993 * w i / 24) := by
      refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) hA0
    have a3 := mul_le_mul_of_nonneg_right k3 hwi.le
    have a4 := mul_nonneg hA0 hwi.le
    nlinarith

include hm h1 h2

theorem KKm_le (i : I) : KK N β (vT cl) m (fun i j => vX cl i j * w i) i ≤ 4.1685 * w i := by
  unfold KK
  have hwi := hw i
  refine (Finset.sum_le_card_nsmul _ _ (0.694746 * w i) fun e he => ?_).trans ?_
  · have e1 : vT cl i (N.tgt e) = 0.164436 := by unfold vT; rw [hc.adj i e he]; norm_num [tT]
    have e2 : vX cl i (N.tgt e) = 0.96121 := by unfold vX; rw [hc.adj i e he]; norm_num [tX]
    have := h2 i e he
    beta_reduce
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right hb hwi.le
    linarith
  · rw [nsmul_eq_mul]
    have : ((N.out i).card : ℝ) ≤ 6 := by exact_mod_cast hc.deg i
    nlinarith

theorem KKm_nn (i : I) : 0 ≤ KK N β (vT cl) m (fun i j => vX cl i j * w i) i :=
  Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (hm _) (vT_nn _ _ _))
    (mul_nonneg hβ (mul_nonneg (vX_pos _ _ _).le (hw _).le))

theorem edge_le {i : I} (s : Finset (P × Bool)) (hs : s ⊆ N.out i) (j : I) :
    ∑ e ∈ s, (m e.1 * vT cl (N.tgt e) j + β * (vX cl (N.tgt e) j * w (N.tgt e)))
      ≤ 1.01 * w i * ∑ e ∈ s, vT cl (N.tgt e) j + 0.5555 * w i * ∑ e ∈ s, vX cl (N.tgt e) j := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have b1 := h1 i e (hs he)
  have b2 := (vX_pos cl (N.tgt e) j).le
  have b3 := mul_le_mul hb b1 (hw _).le (by norm_num)
  have b4 := mul_le_mul_of_nonneg_left b3 b2
  have b5 := mul_le_mul_of_nonneg_right (h2 i e (hs he)) (vT_nn cl (N.tgt e) j)
  linarith

theorem loop_le (i j : I) : β * (∑ e ∈ N.out i, vT cl (N.tgt e) j)
      * (KK N β (vT cl) m (fun i j => vX cl i j * w i) i / 24)
    ≤ 0.095528125 * w i * ∑ e ∈ N.out i, vT cl (N.tgt e) j := by
  have hA0 : 0 ≤ ∑ e ∈ N.out i, vT cl (N.tgt e) j := Finset.sum_nonneg fun e _ => vT_nn _ _ _
  have hK := KKm_le hc hβ hb hw hm h1 h2 i
  have hK0 := KKm_nn hc hβ hb hw hm h1 h2 i
  set A := ∑ e ∈ N.out i, vT cl (N.tgt e) j
  calc _ ≤ 11 / 20 * A * (4.1685 * w i / 24) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hb hA0) (by linarith) (by linarith) (by positivity)
    _ = _ := by ring

theorem supX (i j : I) :
    nx N β (vT cl) m (fun i j => vX cl i j * w i) i j ≤ vX cl i j * w i := by
  have hwi := hw i
  have hK := KKm_le hc hβ hb hw hm h1 h2 i
  have hK0 := KKm_nn hc hβ hb hw hm h1 h2 i
  unfold nx
  split_ifs with hij
  · subst hij
    have e : vX cl i i = 1.436644 := by unfold vX; rw [hc.self]; norm_num [tX]
    have a1 := STa hc hβ hb hw i
    have a0 : 0 ≤ ∑ e ∈ N.out i, vT cl i (N.tgt e) := Finset.sum_nonneg fun e _ => vT_nn _ _ _
    have a2 : β / 48 * ∑ e ∈ N.out i, vT cl i (N.tgt e) ≤ 0.55 / 48 * (6 * 0.164436) :=
      mul_le_mul (by linarith) a1 a0 (by norm_num)
    have a3 := mul_le_mul a2 hK hK0 (by norm_num)
    rw [e]; nlinarith
  · obtain ⟨-, k2, -, -⟩ := ineqR hc hij
    have a1 := edge_le hc hβ hb hw hm h1 h2 (N.out i) (Finset.Subset.refl _) j
    have a2 := loop_le hc hβ hb hw hm h1 h2 i j
    have a3 := mul_le_mul_of_nonneg_right k2 hwi.le
    linarith

theorem yy_cert (p0 : P) :
    yy N β (vT cl) m (fun i j => vX cl i j * w i) p0 ≤ 0.51 * w (N.b p0) := by
  have hwi := hw (N.b p0)
  have hmem : (p0, true) ∈ N.out (N.b p0) := N.mem_out.2 rfl
  have htg : N.tgt (p0, true) = N.c p0 := rfl
  have hcl : cl (N.b p0) (N.c p0) = 2 := hc.adj _ _ hmem
  have k := (ineqR hc (N.bc p0 p0)).2.2.2 hcl
  have a1 := edge_le hc hβ hb hw hm h1 h2 _ (Finset.erase_subset (p0, true) (N.out (N.b p0))) (N.c p0)
  have a2 := loop_le hc hβ hb hw hm h1 h2 (N.b p0) (N.c p0)
  have s1 := Finset.add_sum_erase _ (fun e => vT cl (N.tgt e) (N.c p0)) hmem
  have s2 := Finset.add_sum_erase _ (fun e => vX cl (N.tgt e) (N.c p0)) hmem
  have e1 : vT cl (N.c p0) (N.c p0) = 1 := by unfold vT; rw [hc.self]; norm_num [tT]
  have e2 : vX cl (N.c p0) (N.c p0) = 1.436644 := by unfold vX; rw [hc.self]; norm_num [tX]
  beta_reduce at s1 s2
  rw [htg, e1] at s1
  rw [htg, e2] at s2
  rw [← s1, ← s2] at k
  rw [← s1] at a2
  have a3 := mul_le_mul_of_nonneg_right k hwi.le
  unfold yy
  rw [← s1]
  linarith

theorem row_cert {d : P → I} (i : I) (hdd : (Finset.univ.filter fun p => d p = i).card ≤ 6)
    (h3 : ∀ p, d p = i → w (N.b p) ≤ 1.01 * w i) :
    β ^ 2 * ∑ p, mk d i p * yy N β (vT cl) m (fun i j => vX cl i j * w i) p ≤ 0.94 * w i := by
  have hwi := hw i
  have a1 : ∑ p, mk d i p * yy N β (vT cl) m (fun i j => vX cl i j * w i) p ≤ 6 * (0.51 * 1.01 * w i) := by
    have e : ∑ p, mk d i p * yy N β (vT cl) m (fun i j => vX cl i j * w i) p
        = ∑ p ∈ Finset.univ.filter (fun p => d p = i), yy N β (vT cl) m (fun i j => vX cl i j * w i) p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold mk; split_ifs <;> simp
    rw [e]
    refine (Finset.sum_le_card_nsmul _ _ (0.51 * 1.01 * w i) fun p hp => ?_).trans ?_
    · have b1 := yy_cert hc hβ hb hw hm h1 h2 p
      have b2 := h3 p (Finset.mem_filter.1 hp).2
      linarith
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdd) (by positivity)
  have a2 : β ^ 2 ≤ 0.3025 := by nlinarith
  have a3 := mul_le_mul_of_nonneg_left a1 (sq_nonneg β)
  have a4 := mul_le_mul_of_nonneg_right a2 (by positivity : 0 ≤ 6 * (0.51 * 1.01 * w i))
  linarith

end YangMills.TrackBK
