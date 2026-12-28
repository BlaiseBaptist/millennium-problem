import SylInd

/-!
# Track X, part 1: the purity induction with free parameters

`Syl.purity_abstract` fixes three numbers: the barrier constant `c = 3.4835`, the margin `0.01`
(which is also the decay rate) and `L ≥ 256`.  Here the induction of SYLforge (one-box.tex,
section 4; Lean proof by José Cláudio da Silva Junior, `Purity/SylInd.lean`, which this file
follows line by line) is redone with

* any barrier constant `q` for which the barrier inequality holds on `(0, e^{-q}]`
  (no margin: the barrier is used up to `e^{-q}` itself),
* any rate `κ ≥ 0`, including `κ = 0`,
* any `L ≥ 2`.

Consequences, all for an abstract `Z` with `Syl.SymSpec`:

* `purity_general`: `a(L) ≤ φ(exp(-(κ + q + q/L)))` gives
  `a(S) ≤ φ(exp(-(κ S/L + q + q/S)))` for all `S ≥ L`;
* `defect_antitone`: below `φ(exp(-(q + 2q/L)))` the isotropic defect is antitone on `[L, ∞)`;
* `defect_doubling`: `a(L) ≤ φ(B)` gives `a(2L) ≤ φ(B² e^{q + 3q/(2L)})`;
* `log_Z_le_volume`: `log Z` per unit volume is antitone in every side (the consequence of
  reflection positivity that chessboard estimates use).
-/

set_option autoImplicit false

open Real

namespace YangMills.TrackX

open Syl

/-- `q` is an admissible barrier constant: the barrier inequality `Syl.HypC (q/3)` holds on
`(0, e^{-q}]`. -/
def Barrier (q : ℝ) : Prop :=
  0 < q ∧ Real.exp (-q) ≤ 1 / 4 ∧ ∀ r, 0 < r → r ≤ Real.exp (-q) → HypC (q / 3) r

/-- The invariant bound `exp(-(m s + q + q/s))`. -/
noncomputable def Bq (q m : ℝ) (s : ℕ) : ℝ := Real.exp (-(m * s + q + q / s))

lemma Bq_pos (q m : ℝ) (s : ℕ) : 0 < Bq q m s := Real.exp_pos _

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ} {q : ℝ}

/-- Crossing along axis `1` at cost `e^{q/(3s)}`. -/
lemma cross1 (hq : Barrier q) (hZ : SymSpec Z) {s w c d : ℕ} (hs : 2 ≤ s) (hc : 2 ≤ c)
    (hd : 2 ≤ d) (hw1 : 2 * s ≤ w) (hw2 : w ≤ 2 * s + 2) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρb : ρ * Real.exp (q / 3 / s) ≤ Real.exp (-q)) (hA : A4 Z s (2 * s) c d ≤ phi ρ) :
    A4 Z s w c d ≤ phi (ρ * Real.exp (q / 3 / s)) := by
  obtain ⟨hq0, hq4, hC⟩ := hq
  have hs0 : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hv : ((w : ℝ) / (2 * s) - 1) * (q / 3) ≤ q / 3 / s := by
    have : (w : ℝ) / (2 * s) - 1 ≤ 1 / s := by
      rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) hs0]
      have : (w : ℝ) ≤ 2 * s + 2 := by exact_mod_cast hw2
      nlinarith
    calc ((w : ℝ) / (2 * s) - 1) * (q / 3) ≤ 1 / s * (q / 3) :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ = q / 3 / s := by ring
  have hmono : ρ * Real.exp (((w : ℝ) / (2 * s) - 1) * (q / 3)) ≤ ρ * Real.exp (q / 3 / s) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hv) hρ0
  have hX := cross (fun a x => Z a x c d) (fun a b => hZ.s01 a b c d)
    (fun x hx => hZ.spec x c d hx hc hd) hs hw1 hρ0 (by linarith) hq4
    (hmono.trans hρb) (fun r hr hrb => hC r hr hrb) hA
  exact hX.trans (phi_mono (by positivity) hmono (hρb.trans (by linarith)))

/-- The invariant: every box of time `s` with transverse sides in `[2L, 2s]`. -/
def Inv (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (q m : ℝ) (L s : ℕ) : Prop :=
  ∀ b c d, 2 * L ≤ b → b ≤ 2 * s → 2 * L ≤ c → c ≤ 2 * s → 2 * L ≤ d → d ≤ 2 * s →
    A4 Z s b c d ≤ phi (Bq q m s)

/-- Induction step, for any `m ≥ 0`. -/
theorem inv_step (hq : Barrier q) (hZ : SymSpec Z) {m : ℝ} (hm : 0 ≤ m) {L s : ℕ} (hL : 1 ≤ L)
    (hLs : L ≤ s) (hs : 2 ≤ s) (hI : Inv Z q m L s) : Inv Z q m L (s + 1) := by
  have hq0 : 0 < q := hq.1
  have hq4 : Real.exp (-q) ≤ 1 / 4 := hq.2.1
  have hs0 : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  set e := Real.exp (q / 3 / s) with he
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  set ρ0 := Bq q m s
  have hρ0 : 0 < ρ0 := Bq_pos q m s
  have hρ3 : ρ0 * e * e * e = Real.exp (-(m * s + q)) := by
    simp only [ρ0, Bq, he, ← Real.exp_add]; congr 1; field_simp; ring
  have hρ3b : ρ0 * e * e * e ≤ Real.exp (-q) := by
    rw [hρ3]; exact Real.exp_le_exp.2 (by nlinarith)
  have hpos : 0 < e := Real.exp_pos _
  have h1b : ρ0 * e * e ≤ Real.exp (-q) :=
    le_trans (le_mul_of_one_le_right (by positivity) he1) hρ3b
  have h0b : ρ0 * e ≤ Real.exp (-q) := le_trans (le_mul_of_one_le_right (by positivity) he1) h1b
  have st1 : ∀ b c d, 2 * L ≤ b → b ≤ 2 * s + 2 → 2 * L ≤ c → c ≤ 2 * s → 2 * L ≤ d →
      d ≤ 2 * s → A4 Z s b c d ≤ phi (ρ0 * e) := by
    intro b c d hb1 hb2 hc1 hc2 hd1 hd2
    by_cases hb : b ≤ 2 * s
    · exact (hI b c d hb1 hb hc1 hc2 hd1 hd2).trans
        (phi_mono hρ0.le (le_mul_of_one_le_right hρ0.le he1) (by linarith))
    · push Not at hb
      exact cross1 hq hZ hs (by omega) (by omega) hb.le hb2 hρ0.le h0b
        (hI (2 * s) c d (by omega) le_rfl hc1 hc2 hd1 hd2)
  have st2 : ∀ b c d, 2 * L ≤ b → b ≤ 2 * s + 2 → 2 * L ≤ c → c ≤ 2 * s + 2 → 2 * L ≤ d →
      d ≤ 2 * s → A4 Z s b c d ≤ phi (ρ0 * e * e) := by
    intro b c d hb1 hb2 hc1 hc2 hd1 hd2
    by_cases hc : c ≤ 2 * s
    · exact (st1 b c d hb1 hb2 hc1 hc hd1 hd2).trans
        (phi_mono (by positivity) (le_mul_of_one_le_right (by positivity) he1) (by linarith))
    · push Not at hc
      rw [A4_swap12 hZ]
      refine cross1 hq hZ hs (by omega) (by omega) hc.le hc2 (by positivity) h1b ?_
      rw [← A4_swap12 hZ]
      exact st1 b (2 * s) d hb1 hb2 (by omega) le_rfl hd1 hd2
  have st3 : ∀ b c d, 2 * L ≤ b → b ≤ 2 * s + 2 → 2 * L ≤ c → c ≤ 2 * s + 2 → 2 * L ≤ d →
      d ≤ 2 * s + 2 → A4 Z s b c d ≤ phi (ρ0 * e * e * e) := by
    intro b c d hb1 hb2 hc1 hc2 hd1 hd2
    by_cases hd : d ≤ 2 * s
    · exact (st2 b c d hb1 hb2 hc1 hc2 hd1 hd).trans
        (phi_mono (by positivity) (le_mul_of_one_le_right (by positivity) he1) (by linarith))
    · push Not at hd
      rw [A4_rot3 hZ]
      refine cross1 hq hZ hs (by omega) (by omega) hd.le hd2 (by positivity) hρ3b ?_
      rw [← A4_rot3 hZ]
      exact st2 b c (2 * s) hb1 hb2 hc1 hc2 (by omega) le_rfl
  intro b c d hb1 hb2 hc1 hc2 hd1 hd2
  have hS := hZ.spec b c d (by omega) (by omega) (by omega)
  have hT := hS.time_step hs (by positivity) (by linarith)
    (st3 b c d hb1 (by omega) hc1 (by omega) hd1 (by omega))
  have hB1 : Bq q m (s + 1) ≤ 1 := by
    unfold Bq
    rw [← Real.exp_zero]
    refine Real.exp_le_exp.2 (neg_nonpos.2 ?_)
    have h1 : 0 ≤ m * ((s + 1 : ℕ) : ℝ) := by positivity
    have h2 : 0 ≤ q / ((s + 1 : ℕ) : ℝ) := div_nonneg hq0.le (by positivity)
    linarith
  refine hT.trans (phi_mono (by positivity) ?_ hB1)
  rw [hρ3, ← Real.exp_mul]
  unfold Bq
  refine Real.exp_le_exp.2 ?_
  push_cast
  have e1 : -(m * s + q) * (((s:ℝ) + 1) / s) = -(m * (s + 1) + q + q / s) := by
    field_simp; ring
  rw [e1]
  have : q / ((s:ℝ) + 1) ≤ q / s := div_le_div_of_nonneg_left hq0.le hs0 (by linarith)
  linarith

/-- **Purity with free parameters.** For an admissible barrier constant `q`, any `κ ≥ 0` and any
`L ≥ 2`: if `a(L) ≤ φ(exp(-(κ + q + q/L)))` then `a(S) ≤ φ(exp(-(κ S/L + q + q/S)))` for all
`S ≥ L`. -/
theorem purity_general (hq : Barrier q) (hZ : SymSpec Z) {L : ℕ} (hL : 2 ≤ L) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ phi (Real.exp (-(κ + q + q / L)))) :
    ∀ S, L ≤ S →
      A4 Z S (2 * S) (2 * S) (2 * S) ≤ phi (Real.exp (-(κ * S / L + q + q / S))) := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hInv : ∀ S, L ≤ S → Inv Z q (κ / L) L S := by
    intro S hS
    induction S, hS using Nat.le_induction with
    | base =>
      intro b c d hb1 hb2 hc1 hc2 hd1 hd2
      obtain rfl : b = 2 * L := by omega
      obtain rfl : c = 2 * L := by omega
      obtain rfl : d = 2 * L := by omega
      have e1 : Bq q (κ / L) L = Real.exp (-(κ + q + q / L)) := by
        unfold Bq; congr 2; field_simp
      rw [e1]; exact h0
    | succ n hn ih => exact inv_step hq hZ (by positivity) (by omega) hn (by omega) ih
  intro S hS
  have h := hInv S hS (2 * S) (2 * S) (2 * S) (by omega) le_rfl (by omega) le_rfl (by omega) le_rfl
  have e1 : Bq q (κ / L) S = Real.exp (-(κ * S / L + q + q / S)) := by
    unfold Bq; congr 2; ring
  rwa [e1] at h

/-- Exponential decay with rate `κ/L`: `a(S) ≤ 2 exp(-κ S/L)`. -/
theorem purity_decay (hq : Barrier q) (hZ : SymSpec Z) {L : ℕ} (hL : 2 ≤ L) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ phi (Real.exp (-(κ + q + q / L)))) :
    ∀ S, L ≤ S → A4 Z S (2 * S) (2 * S) (2 * S) ≤ 2 * Real.exp (-(κ * S / L)) := by
  intro S hS
  refine (purity_general hq hZ hL hκ h0 S hS).trans
    ((phi_le_two_mul (Real.exp_pos _).le).trans ?_)
  have hS0 : (0:ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have := div_pos hq.1 hS0
  have : Real.exp (-(κ * S / L + q + q / S)) ≤ Real.exp (-(κ * S / L)) :=
    Real.exp_le_exp.2 (by linarith [hq.1])
  linarith

/-- Form with an arbitrary bound `B`: `a(L) ≤ φ(B)`, `0 < B ≤ e^{-(q + q/L)}`. -/
theorem purity_of_le (hq : Barrier q) (hZ : SymSpec Z) {L : ℕ} (hL : 2 ≤ L) {B : ℝ}
    (hB0 : 0 < B) (hB : B ≤ Real.exp (-(q + q / L)))
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ phi B) :
    ∀ S, L ≤ S → A4 Z S (2 * S) (2 * S) (2 * S) ≤
      phi (Real.exp (-((-Real.log B - q - q / L) * S / L + q + q / S))) := by
  have hκ : 0 ≤ -Real.log B - q - q / L := by
    have := (Real.log_le_iff_le_exp hB0).2 hB
    linarith
  refine purity_general hq hZ hL hκ ?_
  have : -(-Real.log B - q - q / (L:ℝ) + q + q / L) = Real.log B := by ring
  rwa [this, Real.exp_log hB0]

/-- **Doubling.** `a(L) ≤ φ(B)` with `0 < B ≤ e^{-(q + q/L)}` gives
`a(2L) ≤ φ(B² · e^{q + 3q/(2L)})`. -/
theorem defect_doubling (hq : Barrier q) (hZ : SymSpec Z) {L : ℕ} (hL : 2 ≤ L) {B : ℝ}
    (hB0 : 0 < B) (hB : B ≤ Real.exp (-(q + q / L)))
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ phi B) :
    A4 Z (2 * L) (2 * (2 * L)) (2 * (2 * L)) (2 * (2 * L)) ≤
      phi (B ^ 2 * Real.exp (q + 3 * q / (2 * L))) := by
  have h := purity_of_le hq hZ hL hB0 hB h0 (2 * L) (by omega)
  have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have e : Real.exp (-((-Real.log B - q - q / L) * ((2 * L : ℕ) : ℝ) / L + q
      + q / ((2 * L : ℕ) : ℝ))) = B ^ 2 * Real.exp (q + 3 * q / (2 * L)) := by
    have e2 : B ^ 2 = Real.exp (2 * Real.log B) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hB0]; norm_num
    rw [e2, ← Real.exp_add]; congr 1; push_cast; field_simp; ring
  rwa [e] at h

/-- Below `φ(B)`, `B ≤ e^{-(q + 2q/L)}`, the bound `φ(B)` propagates to every `S ≥ L`. -/
theorem defect_le_of_le (hq : Barrier q) (hZ : SymSpec Z) {L : ℕ} (hL : 2 ≤ L) {B : ℝ}
    (hB0 : 0 < B) (hB : B ≤ Real.exp (-(q + 2 * q / L)))
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ phi B) :
    ∀ S, L ≤ S → A4 Z S (2 * S) (2 * S) (2 * S) ≤ phi B := by
  have hq0 := hq.1
  have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hqL : 0 < q / L := div_pos hq0 hL0
  have h2q : 2 * q / (L:ℝ) = 2 * (q / L) := by ring
  have hB' : B ≤ Real.exp (-(q + q / L)) := hB.trans (Real.exp_le_exp.2 (by linarith))
  have hlog : Real.log B ≤ -(q + 2 * q / L) := (Real.log_le_iff_le_exp hB0).2 hB
  have hB1 : B ≤ 1 := hB'.trans (Real.exp_le_one_iff.2 (by linarith))
  intro S hS
  refine (purity_of_le hq hZ hL hB0 hB' h0 S hS).trans (phi_mono (Real.exp_pos _).le ?_ hB1)
  have hS0 : (0:ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hSL : (L:ℝ) ≤ S := by exact_mod_cast hS
  rw [← Real.le_log_iff_exp_le hB0]
  set κ := -Real.log B - q - q / L with hκd
  have hκ : q / L ≤ κ := by
    have : 2 * q / (L:ℝ) = 2 * (q / L) := by ring
    linarith
  -- κ S/L + q/S ≥ κ + q/L
  have h1 : κ + q / L ≤ κ * S / L + q / S := by
    have hd : κ * S / L + q / S - (κ + q / L) = (S - L) * (κ * S - q) / (L * S) := by
      field_simp; ring
    have hκS : q ≤ κ * S := by
      have : q ≤ κ * L := by rwa [div_le_iff₀ hL0] at hκ
      nlinarith [hqL.le.trans hκ]
    have : 0 ≤ (S - L) * (κ * S - q) / (L * S) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  linarith

/-- **Antitone below the threshold.** If `a(L) ≤ φ(e^{-(q + 2q/L)})` then the isotropic defect is
antitone on `[L, ∞)`. -/
theorem defect_antitone (hq : Barrier q) (hZ : SymSpec Z) {L : ℕ} (hL : 2 ≤ L)
    (h0 : A4 Z L (2 * L) (2 * L) (2 * L) ≤ phi (Real.exp (-(q + 2 * q / L)))) :
    ∀ S S', L ≤ S → S ≤ S' →
      A4 Z S' (2 * S') (2 * S') (2 * S') ≤ A4 Z S (2 * S) (2 * S) (2 * S) := by
  have hq0 := hq.1
  -- one step: from any scale `M ≥ 2` under the hypothesis at `M`
  have key : ∀ M, 2 ≤ M →
      A4 Z M (2 * M) (2 * M) (2 * M) ≤ phi (Real.exp (-(q + 2 * q / M))) →
      ∀ S, M ≤ S → A4 Z S (2 * S) (2 * S) (2 * S) ≤ A4 Z M (2 * M) (2 * M) (2 * M) := by
    intro M hM hA S hS
    have hM0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hpos : 0 < 2 * q / (M:ℝ) := by positivity
    have hBs : Real.exp (-(q + 2 * q / M)) ≤ 1 / 4 :=
      (Real.exp_le_exp.2 (by linarith)).trans hq.2.1
    have hSp := hZ.spec (2 * M) (2 * M) (2 * M) (by omega) (by omega) (by omega)
    obtain ⟨hhalf, hr⟩ := hSp.of_A_le hM (Real.exp_pos _).le hBs hA
    have hP1 := hSp.P_le_one hM
    have hAeq : A4 Z M (2 * M) (2 * M) (2 * M) =
        phi (rho (Pf (fun t => Z t (2 * M) (2 * M) (2 * M)) M)) := hSp.A_eq_phi hM hhalf.le
    set r := rho (Pf (fun t => Z t (2 * M) (2 * M) (2 * M)) M) with hrd
    have hr0 : 0 ≤ r := rho_nonneg hP1
    rcases hr0.eq_or_lt with h0' | hpos'
    · -- defect zero at `M`: zero at `S`
      rw [hAeq, ← h0', phi_zero]
      by_contra hc
      push Not at hc
      set x := A4 Z S (2 * S) (2 * S) (2 * S) with hx
      set B := min (Real.exp (-(q + 2 * q / M))) (x / 4) with hBd
      have hB0 : 0 < B := lt_min (Real.exp_pos _) (by linarith)
      have hle : A4 Z M (2 * M) (2 * M) (2 * M) ≤ phi B := by
        rw [hAeq, ← h0', phi_zero]
        exact phi_nonneg hB0.le ((min_le_left _ _).trans (by linarith))
      have h2 := defect_le_of_le hq hZ hM hB0 (min_le_left _ _) hle S hS
      have h3 := phi_le_two_mul hB0.le
      have h4 : B ≤ x / 4 := min_le_right _ _
      linarith
    · rw [hAeq]
      exact defect_le_of_le hq hZ hM hpos' hr (by rw [← hAeq]) S hS
  intro S S' hS hSS'
  have hLS := key L hL h0 S hS
  refine key S (by omega) (hLS.trans (h0.trans ?_)) S' hSS'
  have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hSL : (L:ℝ) ≤ S := by exact_mod_cast hS
  have hS0 : (0:ℝ) < S := by linarith
  have hle : Real.exp (-(q + 2 * q / L)) ≤ Real.exp (-(q + 2 * q / S)) := by
    refine Real.exp_le_exp.2 ?_
    have : 2 * q / (S:ℝ) ≤ 2 * q / L := div_le_div_of_nonneg_left (by linarith) hL0 hSL
    linarith
  refine phi_mono (Real.exp_pos _).le hle (Real.exp_le_one_iff.2 ?_)
  have : 0 < 2 * q / (S:ℝ) := by positivity
  linarith

/-! ## Pressure: `log Z` per unit volume is antitone in each side -/

/-- One axis: `log Z(a',b,c,d) ≤ (a'/a) log Z(a,b,c,d)` for `2 ≤ a ≤ a'`. -/
lemma log_Z_le_axis0 (hZ : SymSpec Z) {a a' b c d : ℕ} (ha : 2 ≤ a) (haa : a ≤ a')
    (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    Real.log (Z a' b c d) ≤ ((a' : ℝ) / a) * Real.log (Z a b c d) :=
  (hZ.spec b c d hb hc hd).log_le ha haa

/-- **Pressure monotonicity.** For boxes `2 ≤ (a,b,c,d) ≤ (a',b',c',d')` coordinatewise,
`log Z(a',b',c',d') ≤ (a'b'c'd' / abcd) · log Z(a,b,c,d)`. -/
theorem log_Z_le_volume (hZ : SymSpec Z) {a a' b b' c c' d d' : ℕ} (ha : 2 ≤ a) (haa : a ≤ a')
    (hb : 2 ≤ b) (hbb : b ≤ b') (hc : 2 ≤ c) (hcc : c ≤ c') (hd : 2 ≤ d) (hdd : d ≤ d') :
    Real.log (Z a' b' c' d') ≤
      ((a' : ℝ) / a) * ((b' : ℝ) / b) * ((c' : ℝ) / c) * ((d' : ℝ) / d) *
        Real.log (Z a b c d) := by
  have h0 := log_Z_le_axis0 hZ ha haa (by omega : 2 ≤ b') (by omega : 2 ≤ c') (by omega : 2 ≤ d')
  have h1 := log_Z_le_axis0 hZ hb hbb ha (by omega : 2 ≤ c') (by omega : 2 ≤ d')
  rw [← hZ.s01 a b' c' d', ← hZ.s01 a b c' d'] at h1
  have h2 := log_Z_le_axis0 hZ hc hcc ha hb (by omega : 2 ≤ d')
  rw [← hZ.s01 a c' b d', ← hZ.s12 a b c' d', ← hZ.s01 a c b d', ← hZ.s12 a b c d'] at h2
  have h3 := log_Z_le_axis0 hZ hd hdd ha hb hc
  rw [← hZ.s01 a d' b c, ← hZ.s12 a b d' c, ← hZ.s23 a b c d',
    ← hZ.s01 a d b c, ← hZ.s12 a b d c, ← hZ.s23 a b c d] at h3
  have pa : (0:ℝ) ≤ (a' : ℝ) / a := by positivity
  have pb : (0:ℝ) ≤ (b' : ℝ) / b := by positivity
  have pc : (0:ℝ) ≤ (c' : ℝ) / c := by positivity
  calc Real.log (Z a' b' c' d') ≤ (a' : ℝ) / a * Real.log (Z a b' c' d') := h0
    _ ≤ (a' : ℝ) / a * ((b' : ℝ) / b * Real.log (Z a b c' d')) :=
        mul_le_mul_of_nonneg_left h1 pa
    _ ≤ (a' : ℝ) / a * ((b' : ℝ) / b * ((c' : ℝ) / c * Real.log (Z a b c d'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 pb) pa
    _ ≤ (a' : ℝ) / a * ((b' : ℝ) / b * ((c' : ℝ) / c * ((d' : ℝ) / d * Real.log (Z a b c d)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 pc) pb) pa
    _ = _ := by ring

end YangMills.TrackX

#print axioms YangMills.TrackX.purity_general
#print axioms YangMills.TrackX.purity_decay
#print axioms YangMills.TrackX.defect_doubling
#print axioms YangMills.TrackX.defect_antitone
#print axioms YangMills.TrackX.log_Z_le_volume
