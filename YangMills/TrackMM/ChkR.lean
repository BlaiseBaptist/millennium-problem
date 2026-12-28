import YangMills.TrackMM.CertM
import YangMills.TrackMM.Cert

/-!
# Track MM (9): what the kernel check says in real numbers
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackMM

theorem find_all {p : ℕ → ℕ → Bool} {k : ℕ} : ∀ {t : BT}, t.all p = true → t.find k ≠ 0 → p k (t.find k) = true
  | .e, _, h => absurd rfl h
  | .n l k' v r, h, h0 => by
    have h1 : (p k' v && (l.all p && r.all p)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    have e : (BT.n l k' v r).find k = cond (Nat.blt k k') (l.find k) (cond (Nat.beq k k') v (r.find k)) := rfl
    rw [e] at h0 ⊢
    cases c1 : Nat.blt k k' with
    | true => rw [c1] at h0; exact find_all h1.2.1 h0
    | false =>
      rw [c1] at h0
      cases c2 : Nat.beq k k' with
      | true => rw [Nat.eq_of_beq_eq_true c2]; exact h1.1
      | false => rw [c2] at h0; exact find_all h1.2.2 h0

set_option maxRecDepth 100000 in
theorem cert_pos : tab.all (fun _ v => Nat.ble 1 (vx v)) = true := by decide +kernel

/-- The value at a key. -/
def val (k : ℕ) : ℕ := fv (tab.find k)

theorem fv_ne {v : ℕ} (h : v ≠ 0) : fv v = v := by
  unfold fv
  cases c : Nat.beq v 0 with
  | true => exact absurd (Nat.eq_of_beq_eq_true c) h
  | false => rfl

theorem val_far {k : ℕ} (h : tab.find k = 0) : val k = FAR := by unfold val; rw [h]; rfl

theorem XX_far : 0 < XX FAR := by
  unfold XX; rw [show vx FAR = 79085310 from by decide +kernel]; norm_num

theorem val_pos (k : ℕ) : 0 < XX (val k) := by
  by_cases h : tab.find k = 0
  · rw [val_far h]; exact XX_far
  · have h1 := Nat.le_of_ble_eq_true (find_all (p := fun _ v => Nat.ble 1 (vx v)) cert_pos h)
    unfold val XX; rw [fv_ne h]
    have : (1 : ℝ) ≤ vx (tab.find k) := by exact_mod_cast h1
    positivity

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩
theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases c : Nat.beq a b with
  | true => exact absurd (beq_iff.1 c) h
  | false => rfl

/-- **One entry of the table.** -/
theorem row_ok {k : ℕ} (h : tab.find k ≠ 0) :
    (inb k = true ∧ inb (k / 32) = true ∧ inb (k / 1024) = true ∧ inb (k / 32768) = true) ∧
    (tab.find k = FAR ∨ ∀ j ∈ nks k, tab.find j ≠ 0) ∧ (k = bk → tab.find k = V1) ∧
    (k ≠ bk → tab.find k ≠ V1 ∧ chk (tab.find k) ((nks k).map val) = true) := by
  have h1 := find_all cert h
  unfold rowchk at h1
  rw [frcL_eq] at h1
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Bool.not_eq_true', frcL_eq] at h1
  obtain ⟨h2, h3, h4⟩ := h1
  refine ⟨h2, h3.imp beq_iff.1 fun h3 j hj e => ?_, fun e => ?_, fun e => ?_⟩
  · have := h3 j hj; rw [e] at this; exact absurd this (by decide)
  · rw [beq_iff.2 e] at h4; exact beq_iff.1 h4
  · rw [beq_false e] at h4
    simp only [cond_false, Bool.and_eq_true, Bool.not_eq_true', List.map_map] at h4
    exact ⟨fun e => by rw [beq_iff.2 e] at h4; exact absurd h4.1 (by decide), h4.2⟩

/-- With the loop term. -/
def Gr (v w : ℕ) : ℝ := G0 v w + 372 / 3125 * TT w

theorem TTV : TT V1 = 1 := by unfold TT; rw [show vt V1 = 1000000000 from by decide +kernel]; norm_num

theorem Wr_ne {v w : ℕ} (hv : v ≠ V1) (hw : w ≠ V1) : Wr v w = (1843 * TT w - 100 * TT v) / 1827 := by
  unfold Wr; rw [if_neg hw, if_neg hv]
theorem Wr_base (v : ℕ) : Wr v V1 = 1 := if_pos rfl
theorem Gr_ne {v w : ℕ} (hv : v ≠ V1) (hw : w ≠ V1) : Gr v w = (1650473244210000 * XX w
    + 3852136120057133 * TT w - 89823932766400 * XX v - 354158633299400 * TT v) / 10220433757800000 := by
  unfold Gr G0 YA YB; rw [Wr_ne hv hw, if_neg hw, if_neg hv, if_neg hw]; ring
theorem Gr_base (v : ℕ) : Gr v V1 ≤ 6614662381258235677618218 / 10220433757800000000000000 := by
  unfold Gr G0 YA YB; rw [Wr_base, if_pos rfl, if_pos rfl, TTV]; norm_num

theorem smc (f : ℕ → ℕ) (w : ℕ) (L : List ℕ) :
    sm' f (w :: L) = cond (Nat.beq w V1) (sm' f L) (f w + sm' f L) := rfl
theorem nbc (w : ℕ) (L : List ℕ) : nb1 (w :: L) = cond (Nat.beq w V1) (1 + nb1 L) (nb1 L) := rfl

variable {v : ℕ} (hv : v ≠ V1)
include hv

theorem sumW (L : List ℕ) : (L.map (Wr v)).sum = ((sm' (fun w => 1843 * vt w) L : ℕ) : ℝ) / 1827000000000
    - ((sm' (fun _ => 400 * vt v) L : ℕ) : ℝ) / (4 * 1827000000000) + (nb1 L : ℝ) := by
  induction L with
  | nil => simp [sm', nb1]
  | cons w L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    rw [smc, smc, nbc]
    by_cases h : w = V1
    · subst h; rw [beq_iff.2 rfl, Wr_base]; simp only [cond_true]; push_cast; ring
    · rw [beq_false h, Wr_ne hv h]; simp only [cond_false]; push_cast; unfold TT; ring

theorem sumW0 (L : List ℕ) : (L.map fun w => if w = V1 then 0 else Wr v w).sum
    = ((sm' (fun w => 1843 * vt w) L : ℕ) : ℝ) / 1827000000000
    - ((sm' (fun _ => 400 * vt v) L : ℕ) : ℝ) / (4 * 1827000000000) := by
  induction L with
  | nil => simp [sm']
  | cons w L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    rw [smc, smc]
    by_cases h : w = V1
    · subst h; rw [beq_iff.2 rfl, if_pos rfl]; simp only [cond_true]; ring
    · rw [beq_false h, if_neg h, Wr_ne hv h]; simp only [cond_false]; push_cast; unfold TT; ring

theorem sumG0 (L : List ℕ) : (L.map fun w => if w = V1 then 0 else Gr v w).sum
    = ((sm' (fun w => 1650473244210000 * vx w + 3852136120057133 * vt w) L : ℕ) : ℝ) / 10220433757800000000000000
    - ((sm' (fun _ => 89823932766400 * vx v + 354158633299400 * vt v) L : ℕ) : ℝ) / 10220433757800000000000000 := by
  induction L with
  | nil => simp [sm']
  | cons w L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    rw [smc, smc]
    by_cases h : w = V1
    · subst h; rw [beq_iff.2 rfl, if_pos rfl]; simp only [cond_true]; ring
    · rw [beq_false h, if_neg h, Gr_ne hv h]; simp only [cond_false]; push_cast; unfold TT XX; ring

omit hv in
theorem sumG (L : List ℕ) : (L.map (Gr v)).sum ≤ (L.map fun w => if w = V1 then 0 else Gr v w).sum
    + (nb1 L : ℝ) * (6614662381258235677618218 / 10220433757800000000000000) := by
  induction L with
  | nil => simp [nb1]
  | cons w L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    rw [nbc]
    by_cases h : w = V1
    · subst h
      have := Gr_base v
      rw [beq_iff.2 rfl, if_pos rfl]; simp only [cond_true]; push_cast; linarith
    · rw [beq_false h, if_neg h]; simp only [cond_false]; linarith

omit hv in
theorem nb1_zero : ∀ {L : List ℕ}, nb1 L = 0 → V1 ∉ L
  | [], _ => by simp
  | w :: L, h => by
    rw [nbc] at h
    by_cases h1 : w = V1
    · rw [beq_iff.2 h1] at h; simp only [cond_true] at h; omega
    · rw [beq_false h1] at h
      exact fun hm => (List.mem_cons.1 hm).elim (fun e => h1 e.symm) (nb1_zero h)

/-- **The check in real numbers.** -/
theorem chk_real {L : List ℕ} (h : chk v L = true) :
    (∀ w ∈ L, 0 ≤ Wr v w ∧ 0 < YA v w) ∧ 4 / 25 * (L.map (Wr v)).sum ≤ TT v ∧
    (L.map (Gr v)).sum ≤ 1999 / 2000 * XX v ∧
    (V1 ∈ L → TT v ≤ 0.193212518 ∧ XX v ≤ 1.138753591 ∧
      (L.map fun w => if w = V1 then 0 else Gr v w).sum + 372 / 3125 ≤ 1999 / 2000 * 0.610328454 ∧
      4 / 25 * (L.map fun w => if w = V1 then 0 else Wr v w).sum ≤ 0.033211745) := by
  unfold chk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hE, hA, hB, hD⟩ := h
  refine ⟨fun w hw => ?_, ?_, ?_, fun hm => ?_⟩
  · have := hE w hw
    unfold edgechk at this
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff, Nat.ble_eq] at this
    by_cases h1 : w = V1
    · subst h1; rw [Wr_base]; unfold YA; rw [if_pos rfl]; norm_num
    · obtain ⟨a, b⟩ := this.resolve_left h1
      have a' : (100 : ℝ) * vt v ≤ 1843 * vt w := by exact_mod_cast a
      have b' : (1100865653888070000 : ℝ) * vx v + 2569374792078107711 * vt v + 1
        ≤ 6873533364949562500 * vx w + 236223808410699800 * vt w := by exact_mod_cast b
      rw [Wr_ne hv h1]; unfold YA; rw [if_neg h1, if_neg hv]; unfold TT XX
      constructor
      · apply div_nonneg _ (by norm_num); linarith
      · apply div_pos _ (by norm_num); linarith
  · unfold chA at hA; rw [Nat.ble_eq] at hA
    have a : (4 : ℝ) * ((sm' (fun w => 1843 * vt w) L : ℕ) + (nb1 L : ℝ) * 1827000000000)
      ≤ 45675 * vt v + (sm' (fun _ => 400 * vt v) L : ℕ) := by exact_mod_cast hA
    rw [sumW hv]; unfold TT; linarith
  · unfold chB at hB; rw [Nat.ble_eq] at hB
    have a : (2000 : ℝ) * ((sm' (fun w => 1650473244210000 * vx w + 3852136120057133 * vt w) L : ℕ)
      + (nb1 L : ℝ) * 6614662381258235677618218) ≤ 20430647081842200000 * vx v
        + 2000 * (sm' (fun _ => 89823932766400 * vx v + 354158633299400 * vt v) L : ℕ) := by exact_mod_cast hB
    refine (sumG L).trans ?_
    rw [sumG0 hv]; unfold XX; linarith
  · unfold chD at hD
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff, Nat.ble_eq] at hD
    obtain ⟨a, b, c, d⟩ := hD.resolve_left fun h0 => nb1_zero h0 hm
    have a' : (vt v : ℝ) ≤ 193212518 := by exact_mod_cast a
    have b' : (vx v : ℝ) ≤ 1138753591 := by exact_mod_cast b
    have c' : (2000 : ℝ) * ((sm' (fun w => 1650473244210000 * vx w + 3852136120057133 * vt w) L : ℕ)
      + 1216640434528512000000000) ≤ 12469405247680361397958800000
        + 2000 * (sm' (fun _ => 89823932766400 * vx v + 354158633299400 * vt v) L : ℕ) := by exact_mod_cast c
    have d' : (4 : ℝ) * (sm' (fun w => 1843 * vt w) L : ℕ) ≤ 1516946452875 + (sm' (fun _ => 400 * vt v) L : ℕ) := by
      exact_mod_cast d
    rw [sumG0 hv, sumW0 hv]
    unfold TT XX
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

omit hv
theorem far_ok : chk FAR (List.replicate 6 FAR) = true := by decide +kernel
theorem far_ne : FAR ≠ V1 := by decide +kernel

end YangMills.TrackMM
