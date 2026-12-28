import YangMills.TrackMM.Cmp
import YangMills.TrackMM.TabD

/-!
# Track MM (8): from the table to the supersolution at `β0 = 16/25`

`VOK N v`: the values `v i j` of the pairs of links satisfy the inequalities of the table, as real numbers.
`tw`, `sup` give the two supersolutions (means and covariances), `row2` the row sums of the influences.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Function YangMillsMassGap.G5A YangMillsMassGap.G5B

noncomputable section

namespace YangMills.TrackMM

open TrackD TrackSD TrackBK Dob

/-- Bounds for the mean and for the covariance. -/
def TT (v : ℕ) : ℝ := (vt v : ℝ) / 1000000000
def XX (v : ℕ) : ℝ := (vx v : ℝ) / 1000000000
/-- Values derived for an edge from `v` to `w`. -/
def Wr (v w : ℕ) : ℝ := if w = V1 then 1 else if v = V1 then 1 else (1843 * TT w - 100 * TT v) / 1827
def YA (v w : ℕ) : ℝ := if w = V1 then 2001 / 1999 * 1.735979467 else if v = V1 then 2001 / 2000 * XX w else
  (6873533364949562500 * XX w + 236223808410699800 * TT w - 1100865653888070000 * XX v
    - 2569374792078107711 * TT v) / 6810215693947400000
def YB (v w : ℕ) : ℝ := if w = V1 then 3 / 2000000 else
  ((2001 / 8000 + 2001 / 2000 * (372 / 3125)) * TT v + 4 / 25 * XX v) / (1999 / 2000)
def G0 (v w : ℕ) : ℝ := 2001 / 8000 * Wr v w + 4 / 25 * (YA v w + 2 / 3 * YB v w)

theorem TT_nn (v : ℕ) : 0 ≤ TT v := by unfold TT; positivity
theorem XX_nn (v : ℕ) : 0 ≤ XX v := by unfold XX; positivity
theorem YB_nn (v w : ℕ) : 0 ≤ YB v w := by
  have := TT_nn v; have := XX_nn v
  unfold YB; split_ifs <;> positivity

theorem G0_nn {v w : ℕ} (h : 0 ≤ Wr v w) (h' : 0 < YA v w) : 0 ≤ G0 v w := by
  have := YB_nn v w
  unfold G0; positivity

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

/-- The inequalities of the table. -/
structure VOK (N : Net I P) (v : I → I → ℕ) : Prop where
  self : ∀ i, v i i = V1
  ne : ∀ i j, i ≠ j → v i j ≠ V1
  deg : ∀ i, (N.out i).card ≤ 6
  xp : ∀ i j, 0 < XX (v i j)
  pos : ∀ i j, i ≠ j → ∀ e ∈ N.out i, 0 ≤ Wr (v i j) (v (N.tgt e) j) ∧ 0 < YA (v i j) (v (N.tgt e) j)
  A : ∀ i j, i ≠ j → 4 / 25 * ∑ e ∈ N.out i, Wr (v i j) (v (N.tgt e) j) ≤ TT (v i j)
  B : ∀ i j, i ≠ j → ∑ e ∈ N.out i, (G0 (v i j) (v (N.tgt e) j) + 372 / 3125 * TT (v (N.tgt e) j))
    ≤ 1999 / 2000 * XX (v i j)
  D : ∀ i, ∀ e ∈ N.out i, TT (v i (N.tgt e)) ≤ 0.193212518 ∧ XX (v i (N.tgt e)) ≤ 1.138753591 ∧
    ∑ e' ∈ (N.out i).erase e, G0 (v i (N.tgt e)) (v (N.tgt e') (N.tgt e))
      + 372 / 3125 * ∑ e' ∈ N.out i, TT (v (N.tgt e') (N.tgt e)) ≤ 1999 / 2000 * 0.610328454 ∧
    4 / 25 * ∑ e' ∈ (N.out i).erase e, Wr (v i (N.tgt e)) (v (N.tgt e') (N.tgt e)) ≤ 0.033211745

variable {N : Net I P} {v : I → I → ℕ} (hv : VOK N v)
include hv

theorem VOK.eq_iff {i j : I} : v i j = V1 ↔ i = j :=
  ⟨fun h => by_contra fun hn => hv.ne i j hn h, fun h => h ▸ hv.self i⟩

theorem TT_V1 : TT V1 = 1 := by unfold TT vt V1; norm_num [Nat.shiftRight_eq_div_pow]
theorem XX_V1 : XX V1 = 1.735979467 := by unfold XX; rw [show vx V1 = 1735979467 from by decide +kernel]; norm_num

/-- **The supersolution for means.** -/
theorem tw : TW N (16 / 25) (fun i j => TT (v i j)) (fun e j => Wr (v (N.src e) j) (v (N.tgt e) j)) where
  Tn i j := TT_nn _
  Wn e j := by
    by_cases h : N.src e = j
    · skip
      rw [h, hv.self]; unfold Wr; rw [if_pos rfl]; split_ifs <;> norm_num
    · exact (hv.pos _ _ h e (N.mem_out.2 rfl)).1
  diag i := by beta_reduce; rw [hv.self]; exact TT_V1 hv
  st1 i j hij := by
    have h := hv.A i j hij
    rw [Finset.sum_congr rfl fun e he => by rw [N.mem_out.1 he]]
    linarith
  st2 e j he := by
    have hs : v (N.src e) j ≠ V1 := hv.ne _ _ he
    unfold wa wb
    by_cases hk : N.tgt e = j
    · rw [if_pos hk, if_pos hk]
      unfold Wr; rw [hk, hv.self, if_pos rfl]; norm_num
    · rw [if_neg hk, if_neg hk]
      have ht : v (N.tgt e) j ≠ V1 := hv.ne _ _ hk
      have h := hv.A _ _ hk
      rw [split_rv, tgt_rv] at h
      have e1 : ∑ e' ∈ (N.out (N.tgt e)).erase (rv e), Wr (v (N.src e') j) (v (N.tgt e') j)
          = ∑ e' ∈ (N.out (N.tgt e)).erase (rv e), Wr (v (N.tgt e) j) (v (N.tgt e') j) :=
        Finset.sum_congr rfl fun e' he' => by rw [N.mem_out.1 (Finset.mem_of_mem_erase he')]
      rw [e1]
      set Q := ∑ e' ∈ (N.out (N.tgt e)).erase (rv e), Wr (v (N.tgt e) j) (v (N.tgt e') j)
      have a1 : Wr (v (N.tgt e) j) (v (N.src e) j) = (1843 * TT (v (N.src e) j) - 100 * TT (v (N.tgt e) j)) / 1827 := by
        unfold Wr; rw [if_neg hs, if_neg ht]
      have a2 : Wr (v (N.src e) j) (v (N.tgt e) j) = (1843 * TT (v (N.tgt e) j) - 100 * TT (v (N.src e) j)) / 1827 := by
        unfold Wr; rw [if_neg ht, if_neg hs]
      rw [a1] at h
      rw [a2]
      linarith

/-- The state. -/
def SS (N : Net I P) (v : I → I → ℕ) (w : I → ℝ) : Ix I P → ℝ
  | .inl (i, j) => XX (v i j) * w i
  | .inr (.inl (e, j)) => YA (v (N.src e) j) (v (N.tgt e) j) * w (N.src e)
  | .inr (.inr (.inl (e, j))) => YB (v (N.src e) j) (v (N.tgt e) j) * w (N.src e)
  | .inr (.inr (.inr e)) => 0.610328454 * w (N.src e)

variable {w : I → ℝ} (hw : ∀ i, 0 < w i)
include hw

theorem SS_pos (a : Ix I P) : 0 < SS N v w a := by
  rcases a with ⟨i, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e
  · exact mul_pos (hv.xp i j) (hw _)
  · refine mul_pos ?_ (hw _)
    by_cases h : N.src e = j
    · skip
      rw [h, hv.self]; unfold YA; rw [if_pos rfl]
      have := hv.xp (N.tgt e) j
      split_ifs <;> positivity
    · exact (hv.pos _ _ h e (N.mem_out.2 rfl)).2
  · refine mul_pos ?_ (hw _)
    have h1 := hv.xp (N.src e) j; have h2 := TT_nn (v (N.src e) j)
    unfold YB; split_ifs <;> positivity
  · exact mul_pos (by norm_num) (hw _)

variable {m : P → ℝ} (hm : ∀ p, 0 ≤ m p) (h1 : ∀ i, ∀ e ∈ N.out i, w (N.tgt e) ≤ 2001 / 2000 * w i)
  (h2 : ∀ i, ∀ e ∈ N.out i, m e.1 ≤ 2001 / 2000 * w i)
include hm h1 h2

theorem K1_le (i : I) : K1 N (16 / 25) (fun i j => TT (v i j)) m (SS N v w) i ≤ 4.464 * w i := by
  unfold K1
  have hwi := hw i
  refine (Finset.sum_le_card_nsmul _ _ (0.744 * w i) fun e he => ?_).trans ?_
  · have hs := N.mem_out.1 he
    have b1 := h2 i e he
    have b2 := mul_le_mul b1 (hv.D i e he).1 (TT_nn _) (by positivity)
    simp only [sz, SS]
    rw [hs]; linarith
  · rw [nsmul_eq_mul]
    have : ((N.out i).card : ℝ) ≤ 6 := by exact_mod_cast hv.deg i
    nlinarith

theorem K2_le (i : I) : K2 N (16 / 25) (fun i j => TT (v i j)) m (SS N v w) i ≤ 5.532668534994 * w i := by
  unfold K2
  have hwi := hw i
  refine (Finset.sum_le_card_nsmul _ _ (0.922111422499 * w i) fun e he => ?_).trans ?_
  · have b1 := h2 i e he
    have b2 := mul_le_mul b1 (hv.D i e he).1 (TT_nn _) (by positivity)
    have b3 := mul_le_mul_of_nonneg_right (hv.D i e he).2.1 hwi.le
    simp only [sx, SS]
    linarith
  · rw [nsmul_eq_mul]
    have : ((N.out i).card : ℝ) ≤ 6 := by exact_mod_cast hv.deg i
    nlinarith

theorem gg_le {i j : I} (hij : i ≠ j) {e : P × Bool} (he : e ∈ N.out i) :
    gg (16 / 25) (fun e j => Wr (v (N.src e) j) (v (N.tgt e) j)) m (SS N v w) e j
      ≤ G0 (v i j) (v (N.tgt e) j) * w i := by
  have hs := N.mem_out.1 he
  have b1 := mul_le_mul_of_nonneg_right (h2 i e he) (hv.pos i j hij e he).1
  simp only [gg, sa, sb, SS]
  unfold G0
  rw [hs]; linarith

/-- The loop term. -/
theorem lp_le (i : I) {A : ℝ} (hA : 0 ≤ A) : 16 / 25 / 24 * A * K1 N (16 / 25) (fun i j => TT (v i j)) m (SS N v w) i
    ≤ 372 / 3125 * A * w i := by
  have := mul_le_mul_of_nonneg_left (K1_le hv hw hm h1 h2 i) (by positivity : 0 ≤ 16 / 25 / 24 * A)
  refine this.trans (le_of_eq ?_); norm_num; ring

/-- **The supersolution for covariances.** -/
theorem sup (a : Ix I P) : Fs N (16 / 25) (fun i j => TT (v i j)) (fun e j => Wr (v (N.src e) j) (v (N.tgt e) j)) m
    (SS N v w) a ≤ 1999 / 2000 * SS N v w a := by
  have sT : ∀ (s : Finset (P × Bool)) j, 0 ≤ ∑ e ∈ s, TT (v (N.tgt e) j) := fun s j =>
    Finset.sum_nonneg fun e _ => TT_nn _
  rcases a with ⟨i, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e
  · simp only [Fs, fx]
    have hwi := hw i
    split_ifs with hij
    · subst hij
      have k1 := K1_le hv hw hm h1 h2 i
      have k2 := K2_le hv hw hm h1 h2 i
      have a1 : ∑ e ∈ N.out i, TT (v i (N.tgt e)) ≤ 6 * 0.193212518 := by
        refine (Finset.sum_le_card_nsmul _ _ 0.193212518 fun e he => (hv.D i e he).1).trans ?_
        rw [nsmul_eq_mul]
        have : ((N.out i).card : ℝ) ≤ 6 := by exact_mod_cast hv.deg i
        linarith
      have a0 : 0 ≤ ∑ e ∈ N.out i, TT (v i (N.tgt e)) := Finset.sum_nonneg fun e _ => TT_nn _
      have a2 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 16 / 25 / 48 * ∑ e ∈ N.out i, TT (v i (N.tgt e)))
      have a3 := mul_le_mul_of_nonneg_right a1 hwi.le
      simp only [SS]
      rw [hv.self, XX_V1 hv]
      linarith
    · have b := mul_le_mul_of_nonneg_right (hv.B i j hij) hwi.le
      have a1 : ∑ e ∈ N.out i, gg (16 / 25) (fun e j => Wr (v (N.src e) j) (v (N.tgt e) j)) m (SS N v w) e j
          ≤ (∑ e ∈ N.out i, G0 (v i j) (v (N.tgt e) j)) * w i := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun e he => gg_le hv hw hm h1 h2 hij he
      have a2 := lp_le hv hw hm h1 h2 i (sT (N.out i) j)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at b
      simp only [SS]
      linarith
  · simp only [Fs, fa]
    have hwi := hw (N.src e)
    have hwk := hw (N.tgt e)
    have hwt := h1 _ e (N.mem_out.2 rfl)
    split_ifs with hk
    · simp only [sx, SS]
      rw [hk, hv.self, XX_V1 hv]
      unfold YA; rw [if_pos rfl]
      rw [hk] at hwt
      linarith
    · have b := hv.B _ _ hk
      rw [split_rv, tgt_rv] at b
      have a1 : ∑ e' ∈ (N.out (N.tgt e)).erase (rv e),
          gg (16 / 25) (fun e j => Wr (v (N.src e) j) (v (N.tgt e) j)) m (SS N v w) e' j
          ≤ (∑ e' ∈ (N.out (N.tgt e)).erase (rv e), G0 (v (N.tgt e) j) (v (N.tgt e') j)) * w (N.tgt e) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun e' he' => gg_le hv hw hm h1 h2 hk (Finset.mem_of_mem_erase he')
      have a2 := lp_le hv hw hm h1 h2 (N.tgt e) (sT ((N.out (N.tgt e)).erase (rv e)) j)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at b
      set Q1 := ∑ e' ∈ (N.out (N.tgt e)).erase (rv e), G0 (v (N.tgt e) j) (v (N.tgt e') j)
      set Q2 := ∑ e' ∈ (N.out (N.tgt e)).erase (rv e), TT (v (N.tgt e') j)
      have q1 : 0 ≤ Q1 := Finset.sum_nonneg fun e' he' => by
        have := hv.pos _ _ hk e' (Finset.mem_of_mem_erase he')
        exact G0_nn this.1 this.2
      have q2 : 0 ≤ Q2 := sT _ _
      have c1 := mul_le_mul_of_nonneg_left hwt (by positivity : 0 ≤ Q1 + 372 / 3125 * Q2)
      have key : (Q1 + 372 / 3125 * Q2) * (2001 / 2000) ≤ 1999 / 2000 * YA (v (N.src e) j) (v (N.tgt e) j) := by
        have ht : v (N.tgt e) j ≠ V1 := hv.ne _ _ hk
        by_cases hs : v (N.src e) j = V1
        · have g : 0 ≤ G0 (v (N.tgt e) j) (v (N.src e) j) := by
            have := hv.pos _ _ hk (rv e) (rv_mem e)
            rw [tgt_rv] at this
            exact G0_nn this.1 this.2
          have t := TT_nn (v (N.src e) j)
          have : YA (v (N.src e) j) (v (N.tgt e) j) = 2001 / 2000 * XX (v (N.tgt e) j) := by
            unfold YA; rw [if_neg ht, if_pos hs]
          rw [this]; linarith
        · have e1 : YA (v (N.src e) j) (v (N.tgt e) j) = 2001 / 2000 * (2000 / 1999) * (1999 / 2000 * XX (v (N.tgt e) j)
              - (G0 (v (N.tgt e) j) (v (N.src e) j) + 372 / 3125 * TT (v (N.src e) j))) := by
            unfold G0 YA YB Wr
            rw [if_neg ht, if_neg hs, if_neg hs, if_neg ht, if_neg hs, if_neg ht, if_neg hs]
            ring
          rw [e1]; linarith
      have c2 := mul_le_mul_of_nonneg_right key hwi.le
      simp only [SS]
      linarith
  · simp only [Fs, fb]
    have hwi := hw (N.src e)
    have hwt := h1 _ e (N.mem_out.2 rfl)
    split_ifs with hk
    · exact mul_nonneg (by norm_num) (SS_pos hv hw _).le
    · have hT := TT_nn (v (N.src e) j)
      have a2 := lp_le hv hw hm h1 h2 (N.tgt e) hT
      have a1 := mul_le_mul_of_nonneg_right (h2 _ e (N.mem_out.2 rfl)) hT
      have a3 := mul_le_mul_of_nonneg_left hwt hT
      simp only [sx, SS]
      unfold YB; rw [if_neg (hv.ne _ _ hk)]
      linarith
  · simp only [Fs, fz]
    have hwi := hw (N.src e)
    have he : e ∈ N.out (N.src e) := N.mem_out.2 rfl
    have b := mul_le_mul_of_nonneg_right (hv.D _ e he).2.2.1 hwi.le
    have a1 : ∑ e' ∈ (N.out (N.src e)).erase e,
        gg (16 / 25) (fun e j => Wr (v (N.src e) j) (v (N.tgt e) j)) m (SS N v w) e' (N.tgt e)
        ≤ (∑ e' ∈ (N.out (N.src e)).erase e, G0 (v (N.src e) (N.tgt e)) (v (N.tgt e') (N.tgt e))) * w (N.src e) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun e' he' => gg_le hv hw hm h1 h2 (N.ne e).symm (Finset.mem_of_mem_erase he')
    have a2 := lp_le hv hw hm h1 h2 (N.src e) (sT (N.out (N.src e)) (N.tgt e))
    simp only [SS]
    linarith

omit hv hw hm h1 h2

/-- The constant of the covariance, as a number. -/
theorem cv_num {l : ℝ} (hl : l ≤ 0.1275332) : cv l ≤ 0.6431 := by
  have p0 := Real.pi_pos
  have p1 := Real.pi_lt_d4
  have x1 : l * Real.pi / 2 ≤ 0.20033 := by nlinarith
  have e1 : Real.exp (l * Real.pi / 2) ≤ 1.250516 := by
    refine (Real.exp_le_exp.2 x1).trans ?_
    have h := Real.add_one_le_exp (-0.20033 : ℝ)
    have hp := Real.exp_pos (0.20033 : ℝ)
    have h3 : Real.exp (0.20033 : ℝ) * Real.exp (-0.20033 : ℝ) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have p2 : 5 * Real.pi ^ 2 / 96 ≤ 0.51406 := by nlinarith
  unfold cv
  exact (mul_le_mul p2 e1 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

/-- **The row sums.** -/
theorem row2 {T : Tri I P} (h : T.Ok) {v : I → I → ℕ} (hv : VOK (nt h) v) {w : I → ℝ} (hw : ∀ i, 0 < w i)
    {d : P → I} (i : I) (hdd : (Finset.univ.filter fun p => d p = i).card ≤ 6)
    (h3 : ∀ p, d p = i → w (T.b p) ≤ 2001 / 2000 * w i) :
    cv (ell h d (16 / 25) (fun e j => Wr (v ((nt h).src e) j) (v ((nt h).tgt e) j)) i)
      * ((16 / 25) ^ 2 * ∑ p, mk d i p * sz (SS (nt h) v w) (p, true)) ≤ 0.98 * w i := by
  have hwi := hw i
  have cnt : ∀ (f : P → ℝ) (c : ℝ), 0 ≤ c → (∀ p, d p = i → f p ≤ c) → ∑ p, mk d i p * f p ≤ 6 * c := by
    intro f c hc hf
    have e : ∑ p, mk d i p * f p = ∑ p ∈ Finset.univ.filter (fun p => d p = i), f p := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ => by unfold mk; split_ifs <;> simp
    rw [e]
    refine (Finset.sum_le_card_nsmul _ _ c fun p hp => hf p (Finset.mem_filter.1 hp).2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdd) hc
  have a1 := cnt (fun p => sz (SS (nt h) v w) (p, true)) (0.610328454 * (2001 / 2000 * w i)) (by positivity)
    fun p hp => mul_le_mul_of_nonneg_left (h3 p hp) (by norm_num)
  have a2 : ell h d (16 / 25) (fun e j => Wr (v ((nt h).src e) j) (v ((nt h).tgt e) j)) i ≤ 0.1275332 := by
    unfold ell
    have := cnt (fun p => 16 / 25 / 4 * ∑ e ∈ ((nt h).out ((nt h).b p)).erase (p, true),
      Wr (v ((nt h).src e) ((nt h).c p)) (v ((nt h).tgt e) ((nt h).c p))) 0.033211745 (by norm_num) fun p _ => by
        have b := (hv.D ((nt h).b p) (p, true) ((nt h).mem_out.2 rfl)).2.2.2
        rw [Finset.sum_congr rfl fun e he => by rw [(nt h).mem_out.1 (Finset.mem_of_mem_erase he)]]
        refine le_trans (le_of_eq ?_) b
        norm_num; rfl
    linarith
  have a0 : 0 ≤ ∑ p, mk d i p * sz (SS (nt h) v w) (p, true) :=
    Finset.sum_nonneg fun p _ => mul_nonneg (mk_nn _ _ _) (mul_nonneg (by norm_num) (hw _).le)
  have a3 := mul_le_mul (cv_num a2) (mul_le_mul_of_nonneg_left a1 (by norm_num : (0:ℝ) ≤ (16 / 25) ^ 2))
    (by positivity) (by norm_num)
  refine a3.trans ?_
  nlinarith

end YangMills.TrackMM
