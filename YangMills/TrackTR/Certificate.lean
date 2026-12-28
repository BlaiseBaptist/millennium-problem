import Mathlib

/-!
# Track TR: what an enclosure of `D(L)` implies in two dimensions

`TorusZ` is the partition function of a two-dimensional nearest neighbour model as a function of the two periods:
`Z t s = ∑ᵢ (lam s i) ^ t`, with `lam s` the nonnegative eigenvalues of the transfer operator on a ring of `s` sites, and `Z t s = Z s t`.
The hypothesis of the main theorem is the number a computation can certify, `D(L) = 2 log Z(L, 2L) - log Z(2L, 2L) ≤ 0.223`.
The conclusion is a gap on every ring of `2^(k+1) L` sites, uniform in `k`. This is two-dimensional and at one fixed coupling.
No enclosure is proved here: it is a hypothesis.
-/

set_option autoImplicit false

namespace YangMills.TrackTR

/-- For a normalized nonnegative sequence, `(∑ a²)² - ∑ a⁴ ≤ (1 - ∑ a²)² / 2`. -/
theorem fourth_ge {ι : Type*} {a : ι → ℝ} (h0 : ∀ i, 0 ≤ a i) (hs : Summable a) (h1 : ∑' i, a i = 1) :
    (∑' i, a i ^ 2) ^ 2 - (1 - ∑' i, a i ^ 2) ^ 2 / 2 ≤ ∑' i, a i ^ 4 := by
  classical
  have le1 : ∀ i, a i ≤ 1 := fun i => h1 ▸ hs.le_tsum i (fun j _ => h0 j)
  have s2 : Summable fun i => a i ^ 2 :=
    Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => by nlinarith [h0 i, le1 i]) hs
  have s4 : Summable fun i => a i ^ 4 :=
    Summable.of_nonneg_of_le (fun i => pow_nonneg (h0 i) 4)
      (fun i => pow_le_pow_of_le_one (h0 i) (le1 i) (by norm_num)) s2
  set S := ∑' i, a i ^ 2 with hS
  -- x i = a i (1 - a i), total 1 - S
  have sx : Summable fun i => a i * (1 - a i) := by
    have := hs.sub s2; refine this.congr fun i => ?_; ring
  have tx : ∑' i, a i * (1 - a i) = 1 - S := by
    have e := hs.tsum_sub s2
    rw [h1] at e; rw [hS, ← e]; exact tsum_congr fun i => by ring
  have x0 : ∀ i, 0 ≤ a i * (1 - a i) := fun i => mul_nonneg (h0 i) (sub_nonneg.2 (le1 i))
  -- the part of a sum away from i
  have split : ∀ {f : ι → ℝ}, Summable f → ∀ i, ∑' j, f j = f i + ∑' j, if j = i then 0 else f j :=
    fun hf i => hf.tsum_eq_add_tsum_ite i
  have sne : ∀ {f : ι → ℝ}, Summable f → ∀ i, Summable fun j => if j = i then 0 else f j := by
    intro f hf i
    have := hf.sub ((hasSum_ite_eq i (f i)).summable)
    refine this.congr fun j => ?_
    by_cases h : j = i <;> simp [h]
  have half : ∀ i, a i * (1 - a i) ≤ (1 - S) / 2 := by
    intro i
    have e := split hs i
    rw [h1] at e
    have e2 := split sx i
    rw [tx] at e2
    have : a i * (1 - a i) ≤ ∑' j, if j = i then 0 else a j * (1 - a j) := by
      have r : 1 - a i = ∑' j, if j = i then 0 else a j := by linarith
      rw [r, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun j => ?_) ((sne hs i).mul_left _) (sne sx i)
      by_cases h : j = i
      · simp [h]
      · simp only [h, if_false]
        have : a i + a j ≤ 1 := by
          have := hs.sum_le_tsum {i, j} (fun k _ => h0 k)
          rw [h1, Finset.sum_pair (Ne.symm h)] at this
          exact this
        nlinarith [h0 j]
    linarith
  -- ∑_{j ≠ i} a j ^ 2 ≤ (1 - a i) ^ 2
  have rest : ∀ i, S - a i ^ 2 ≤ (1 - a i) ^ 2 := by
    intro i
    have e := split hs i
    have e2 := split s2 i
    rw [h1] at e
    have hr : ∀ j, (if j = i then 0 else a j) ≤ 1 - a i := by
      intro j
      have := (sne hs i).le_tsum j (fun k _ => by by_cases h : k = i <;> simp [h, h0 k])
      linarith
    have : (∑' j, if j = i then 0 else a j ^ 2) ≤ ∑' j, (1 - a i) * (if j = i then 0 else a j) := by
      refine Summable.tsum_le_tsum (fun j => ?_) (sne s2 i) ((sne hs i).mul_left _)
      have := hr j
      by_cases h : j = i
      · simp [h]
      · simp only [h, if_false] at this ⊢
        nlinarith [h0 j]
    rw [tsum_mul_left] at this
    nlinarith
  have key : ∑' i, a i ^ 2 * (S - a i ^ 2) ≤ (1 - S) ^ 2 / 2 := by
    have sL : Summable fun i => a i ^ 2 * (S - a i ^ 2) := by
      refine ((s2.mul_left S).sub s4).congr fun i => ?_; ring
    calc ∑' i, a i ^ 2 * (S - a i ^ 2) ≤ ∑' i, (1 - S) / 2 * (a i * (1 - a i)) := by
          refine Summable.tsum_le_tsum (fun i => ?_) sL (sx.mul_left _)
          calc a i ^ 2 * (S - a i ^ 2) ≤ a i ^ 2 * (1 - a i) ^ 2 := mul_le_mul_of_nonneg_left (rest i) (sq_nonneg _)
            _ = (a i * (1 - a i)) * (a i * (1 - a i)) := by ring
            _ ≤ (1 - S) / 2 * (a i * (1 - a i)) := mul_le_mul_of_nonneg_right (half i) (x0 i)
      _ = (1 - S) ^ 2 / 2 := by rw [tsum_mul_left, tx]; ring
  have : ∑' i, a i ^ 2 * (S - a i ^ 2) = S ^ 2 - ∑' i, a i ^ 4 := by
    rw [sq S]; nth_rewrite 2 [hS]
    rw [← tsum_mul_left, ← (s2.mul_left S).tsum_sub s4]
    exact tsum_congr fun i => by ring
  linarith

/-- Partition function of a two-dimensional model on a torus, through its transfer operators. -/
structure TorusZ where
  ι : ℕ → Type
  lam : ∀ s, ι s → ℝ
  nonneg : ∀ s i, 0 ≤ lam s i
  summable : ∀ s t, 1 ≤ s → 1 ≤ t → Summable fun i => lam s i ^ t
  symm : ∀ s t, 1 ≤ s → 1 ≤ t → ∑' i, lam s i ^ t = ∑' i, lam t i ^ s
  pos : ∀ s t, 1 ≤ s → 1 ≤ t → 0 < ∑' i, lam s i ^ t

namespace TorusZ
variable (M : TorusZ)

/-- Partition function: `t` steps of the transfer operator on a ring of `s` sites. -/
noncomputable def Z (t s : ℕ) : ℝ := ∑' i, M.lam s i ^ t

/-- The two-dimensional box test `D(L) = 2 log Z(L x 2L) - log Z(2L x 2L)`. -/
noncomputable def D (L : ℕ) : ℝ := 2 * Real.log (M.Z L (2 * L)) - Real.log (M.Z (2 * L) (2 * L))

/-- Purity of the state after `t` steps on a ring of `s` sites. -/
noncomputable def pur (t s : ℕ) : ℝ := M.Z (2 * t) s / M.Z t s ^ 2

variable {M}

theorem Z_pos {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) : 0 < M.Z t s := M.pos s t hs ht
theorem Z_symm {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) : M.Z t s = M.Z s t := M.symm s t hs ht

private theorem norm_seq {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (∀ i, 0 ≤ M.lam s i ^ t / M.Z t s) ∧ Summable (fun i => M.lam s i ^ t / M.Z t s) ∧
      ∑' i, M.lam s i ^ t / M.Z t s = 1 ∧ ∑' i, (M.lam s i ^ t / M.Z t s) ^ 2 = M.pur t s ∧
      ∑' i, (M.lam s i ^ t / M.Z t s) ^ 4 = M.Z (4 * t) s / M.Z t s ^ 4 := by
  have hZ := Z_pos (M := M) ht hs
  refine ⟨fun i => div_nonneg (pow_nonneg (M.nonneg s i) _) hZ.le, (M.summable s t hs ht).div_const _, ?_, ?_, ?_⟩
  · rw [tsum_div_const]; exact div_self hZ.ne'
  · simp only [div_pow, ← pow_mul]; rw [tsum_div_const, mul_comm t 2]; rfl
  · simp only [div_pow, ← pow_mul]; rw [tsum_div_const, mul_comm t 4]; rfl

theorem pur_le_one {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) : M.pur t s ≤ 1 := by
  obtain ⟨h0, h1, h2, h3, -⟩ := norm_seq (M := M) ht hs
  rw [← h3, ← h2]
  have le1 : ∀ i, M.lam s i ^ t / M.Z t s ≤ 1 := fun i => h2 ▸ h1.le_tsum i (fun j _ => h0 j)
  have hle : ∀ i, (M.lam s i ^ t / M.Z t s) ^ 2 ≤ M.lam s i ^ t / M.Z t s := fun i => by nlinarith [h0 i, le1 i]
  exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun i => sq_nonneg _) hle h1) h1

theorem pur_pos {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) : 0 < M.pur t s :=
  div_pos (Z_pos (by omega) hs) (pow_pos (Z_pos ht hs) 2)

/-- Four steps against one: `Z(4t,s)/Z(t,s)^4 ≥ p² - (1-p)²/2`. -/
theorem four_ge {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    M.pur t s ^ 2 - (1 - M.pur t s) ^ 2 / 2 ≤ M.Z (4 * t) s / M.Z t s ^ 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := norm_seq (M := M) ht hs
  have := fourth_ge h0 h1 h2
  rwa [h3, h4] at this

/-- Doubling the ring at fixed time costs at most the loss of `four_ge`. This uses the symmetry of the torus. -/
theorem pur_double_ring {L : ℕ} (hL : 1 ≤ L) :
    M.pur L (2 * L) ^ 2 - (1 - M.pur L (2 * L)) ^ 2 / 2 ≤ M.pur L (4 * L) := by
  refine (four_ge hL (by omega)).trans ?_
  have hsub : M.Z L (4 * L) ≤ M.Z L (2 * L) ^ 2 := by
    rw [Z_symm hL (by omega : 1 ≤ 4 * L), Z_symm hL (by omega : 1 ≤ 2 * L)]
    have h := pur_le_one (M := M) (t := 2 * L) (s := L) (by omega) hL
    unfold pur at h
    rw [div_le_one (pow_pos (Z_pos (by omega) hL) 2)] at h
    rwa [show 2 * (2 * L) = 4 * L by ring] at h
  have e : M.Z (4 * L) (2 * L) = M.Z (2 * L) (4 * L) := Z_symm (by omega) (by omega)
  unfold pur
  rw [e]
  have h1 := Z_pos (M := M) hL (by omega : 1 ≤ 4 * L)
  have h2 := Z_pos (M := M) (by omega : 1 ≤ 2 * L) (by omega : 1 ≤ 4 * L)
  refine div_le_div_of_nonneg_left h2.le (pow_pos h1 2) ?_
  calc M.Z L (4 * L) ^ 2 ≤ (M.Z L (2 * L) ^ 2) ^ 2 := pow_le_pow_left₀ h1.le hsub 2
    _ = _ := by ring

/-- Doubling the time squares the impurity. -/
theorem pur_double_time {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) {q : ℝ} (hq : 0 < q) (h : q ≤ M.pur t s) :
    1 - (1 - q) ^ 2 / (2 * q ^ 2) ≤ M.pur (2 * t) s := by
  set p := M.pur t s with hp
  have hp1 : p ≤ 1 := pur_le_one ht hs
  have hp0 : 0 < p := hq.trans_le h
  have e : M.pur (2 * t) s = M.Z (4 * t) s / M.Z t s ^ 4 / p ^ 2 := by
    have := Z_pos (M := M) ht hs
    have := Z_pos (M := M) (t := 2 * t) (s := s) (by omega) hs
    rw [hp]; unfold pur; rw [show 2 * (2 * t) = 4 * t by ring]; field_simp
  rw [e, le_div_iff₀ (pow_pos hp0 2)]
  refine le_trans ?_ (four_ge ht hs)
  rw [← hp]
  have : (1 - p) ^ 2 / (2 * p ^ 2) ≤ (1 - q) ^ 2 / (2 * q ^ 2) := by
    apply div_le_div₀ (sq_nonneg _) (by nlinarith) (by positivity) (by nlinarith)
  calc (1 - (1 - q) ^ 2 / (2 * q ^ 2)) * p ^ 2 ≤ (1 - (1 - p) ^ 2 / (2 * p ^ 2)) * p ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); linarith
    _ = p ^ 2 - (1 - p) ^ 2 / 2 := by field_simp

/-- One doubling of the box: impurity `x ≤ 1/5` becomes at most `4.7 x²`. -/
theorem step {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : x ≤ 1 / 5) (h : 1 - M.pur L (2 * L) ≤ x) :
    1 - M.pur (2 * L) (4 * L) ≤ 47 / 10 * x ^ 2 := by
  have hx0 : 0 ≤ x := by linarith [pur_le_one (M := M) hL (by omega : 1 ≤ 2 * L)]
  set q : ℝ := (1 - x) ^ 2 - x ^ 2 / 2 with hq
  have hq0 : 0.62 ≤ q := by rw [hq]; nlinarith
  have hqp : q ≤ M.pur L (4 * L) := by
    refine le_trans ?_ (pur_double_ring hL)
    have := pur_le_one (M := M) hL (by omega : 1 ≤ 2 * L)
    rw [hq]; nlinarith
  have := pur_double_time hL (by omega : 1 ≤ 4 * L) (by linarith : 0 < q) hqp
  have b : (1 - q) ^ 2 / (2 * q ^ 2) ≤ 47 / 10 * x ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have e : 1 - q = x * (2 - x / 2) := by rw [hq]; ring
    rw [e]
    have h1 : (2 - x / 2) ^ 2 ≤ 47 / 5 * q ^ 2 := by
      -- 2 - x/2 ≤ (3.0659) q on [0, 1/5]
      have : 2 - x / 2 ≤ 3.0659 * q := by rw [hq]; nlinarith
      nlinarith [sq_nonneg (3.0659 * q - (2 - x / 2))]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg x)]
  linarith

/-- The certificate, iterated: impurity at side `2^k L`. -/
theorem impurity_le {L : ℕ} (hL : 1 ≤ L) (h : 1 - M.pur L (2 * L) ≤ 1 / 5) (k : ℕ) :
    1 - M.pur (2 ^ k * L) (2 * (2 ^ k * L)) ≤ (94 / 100 : ℝ) ^ (2 ^ k) / (47 / 10) := by
  induction k with
  | zero => simpa using h.trans (by norm_num)
  | succ k ih =>
    have hL' : 1 ≤ 2 ^ k * L := Nat.mul_pos (by positivity) hL
    have hp : (94 / 100 : ℝ) ^ (2 ^ k) ≤ 94 / 100 := by
      simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (94 / 100 : ℝ) ≤ 1) (Nat.one_le_two_pow (n := k))
    have := step hL' (x := (94 / 100 : ℝ) ^ (2 ^ k) / (47 / 10)) (by linarith) ih
    have e1 : 2 ^ (k + 1) * L = 2 * (2 ^ k * L) := by ring
    have e2 : 2 * (2 ^ (k + 1) * L) = 4 * (2 ^ k * L) := by ring
    rw [e2, e1]
    refine this.trans (le_of_eq ?_)
    rw [show (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 by ring, pow_mul]; ring

/-- `D ≤ 0.223` is purity at least `4/5`. -/
theorem impurity_of_D {L : ℕ} (hL : 1 ≤ L) (h : M.D L ≤ 0.223) : 1 - M.pur L (2 * L) ≤ 1 / 5 := by
  have hp := pur_pos (M := M) hL (by omega : 1 ≤ 2 * L)
  have e : Real.log (M.pur L (2 * L)) = - M.D L := by
    have h1 := Z_pos (M := M) hL (by omega : 1 ≤ 2 * L)
    have h2 := Z_pos (M := M) (by omega : 1 ≤ 2 * L) (by omega : 1 ≤ 2 * L)
    unfold pur D
    rw [Real.log_div h2.ne' (pow_pos h1 2).ne', Real.log_pow]; push_cast; ring
  have : Real.log (4 / 5) ≤ Real.log (M.pur L (2 * L)) := by
    rw [e]
    have : (0.223 : ℝ) ≤ Real.log (5 / 4) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_bound' (x := 0.223) (by norm_num) (by norm_num) (n := 5) (by norm_num)
      refine this.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h45 : Real.log (4 / 5) = - Real.log (5 / 4) := by rw [← Real.log_inv]; norm_num
    linarith
  have := (Real.log_le_log_iff (by norm_num) hp).1 this
  linarith

/-- **What the certificate implies.** If `D(L) ≤ 0.223` at one `L`, then on every ring of `2^(k+1) L` sites one eigenvalue of the
transfer operator is separated from all others: `λᵢ^t ≤ (5/4) 0.94^(2^k) λ₀^t` with `t = 2^k L`. -/
theorem gap_of_certificate {L : ℕ} (hL : 1 ≤ L) (h : M.D L ≤ 0.223) (k : ℕ) :
    ∃ i₀ : M.ι (2 * (2 ^ k * L)), ∀ i ≠ i₀,
      M.lam _ i ^ (2 ^ k * L) ≤ 5 / 4 * (94 / 100 : ℝ) ^ (2 ^ k) * M.lam _ i₀ ^ (2 ^ k * L) := by
  classical
  set t := 2 ^ k * L with ht
  have ht1 : 1 ≤ t := Nat.mul_pos (by positivity) hL
  have hs1 : 1 ≤ 2 * t := by omega
  have imp := impurity_le hL (impurity_of_D hL h) k
  rw [← ht] at imp
  have hr : (94 / 100 : ℝ) ^ (2 ^ k) ≤ 94 / 100 := by
    simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (94 / 100 : ℝ) ≤ 1) (Nat.one_le_two_pow (n := k))
  have hr0 : 0 < (94 / 100 : ℝ) ^ (2 ^ k) := by positivity
  set r := (94 / 100 : ℝ) ^ (2 ^ k)
  obtain ⟨h0, h1, h2, h3, -⟩ := norm_seq (M := M) ht1 hs1
  set a := fun i => M.lam (2 * t) i ^ t / M.Z t (2 * t) with ha
  -- some a i exceeds every number below the purity
  have ex : ∃ i, 1 - r / (47 / 10) ≤ a i := by
    by_contra hcon
    push Not at hcon
    have hne : ∃ i, 0 < a i := by
      by_contra hz; push Not at hz
      have : ∑' i, a i = 0 := by
        rw [tsum_congr (fun i => le_antisymm (hz i) (h0 i))]; exact tsum_zero
      rw [h2] at this; norm_num at this
    obtain ⟨j, hj⟩ := hne
    have lt : ∑' i, a i ^ 2 < ∑' i, (1 - r / (47 / 10)) * a i := by
      refine Summable.tsum_lt_tsum (i := j) (fun i => ?_) ?_ ?_ (h1.mul_left _)
      · nlinarith [h0 i, hcon i]
      · nlinarith [hcon j]
      · exact Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => by nlinarith [h0 i, hcon i]) (h1.mul_left (1 - r / (47 / 10)))
    rw [tsum_mul_left, h2, h3] at lt
    linarith
  obtain ⟨i₀, hi₀⟩ := ex
  refine ⟨i₀, fun i hi => ?_⟩
  have two : a i + a i₀ ≤ 1 := by
    have := h1.sum_le_tsum {i, i₀} (fun k _ => h0 k)
    rwa [h2, Finset.sum_pair hi] at this
  have hZ := Z_pos (M := M) ht1 hs1
  have : a i ≤ 5 / 4 * r * a i₀ := by nlinarith
  have := mul_le_mul_of_nonneg_right this hZ.le
  have e : ∀ j, a j * M.Z t (2 * t) = M.lam (2 * t) j ^ t := fun j => div_mul_cancel₀ _ hZ.ne'
  rw [mul_assoc, e, e] at this
  exact this

/-- The same as a mass gap, uniform in the size of the ring: from the second doubling on, `λᵢ ≤ e^(-1/(200 L)) λ₀`. -/
theorem uniform_gap_of_certificate {L : ℕ} (hL : 1 ≤ L) (h : M.D L ≤ 0.223) (k : ℕ) (hk : 2 ≤ k) :
    ∃ i₀ : M.ι (2 * (2 ^ k * L)), ∀ i ≠ i₀,
      M.lam _ i ≤ Real.exp (-(1 / (200 * L))) * M.lam _ i₀ := by
  obtain ⟨i₀, H⟩ := gap_of_certificate hL h k
  refine ⟨i₀, fun i hi => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have ht : 2 ^ k * L ≠ 0 := by positivity
  refine le_of_pow_le_pow_left₀ ht (mul_nonneg (Real.exp_pos _).le (M.nonneg _ _)) ((H i hi).trans ?_)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (M.nonneg _ _) _)
  have e : Real.exp (-(1 / (200 * (L : ℝ)))) ^ (2 ^ k * L) = Real.exp (-(1 / 200)) ^ (2 ^ k) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  rw [e]
  have h1 : (0.995 : ℝ) ≤ Real.exp (-(1 / 200)) := by
    have := Real.add_one_le_exp (-(1 / 200) : ℝ); linarith
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h1 _)
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ k = 4 + n := ⟨2 ^ k - 4, by have := Nat.pow_le_pow_right (n := 2) (by norm_num) hk; omega⟩
  rw [hn, pow_add, pow_add]
  have h2 : (94 / 100 : ℝ) ^ n ≤ 0.995 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h3 : (0 : ℝ) ≤ 0.995 ^ n := by positivity
  nlinarith

end TorusZ
end YangMills.TrackTR
