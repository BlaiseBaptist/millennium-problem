import MassGap.FluxSeed
import MassGap.FluxSectors

/-! # From the flux class zero to all flux classes

**The mass gap is not proved.** This file is about real functions of a flux and four sides.

`Twisted Z ε lo hi` collects what an operator that also carries the electric flux gives for the partition functions `Z φ` of the flux classes, up to a
relative error `ε`. For a direction `a` and a class `φ` without flux in the planes through `a`, the classes `φ + k`, with `k` in the planes
through `a`, are the traces of one nonnegative operator times commuting signs. Only the class zero is symmetric in the sides.

* `Twisted.near`: the class zero satisfies `Near`, so its defect descends from one box;
* `Twisted.le_zero`: no class is larger than the class zero;
* `Twisted.all_close`: if the class zero has a small defect, all `64` classes have nearly the same partition function on the large torus. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FluxSeed
open YangMillsMassGap Real Set Syl Function

/-! ## One spectrum -/

section Spectrum
variable {ι : Type} {μ : ι → ℝ} {j0 : ι}

/-- **The tail at double time**, from comparison of the traces with a pair of numbers of small defect. -/
theorem tail_sq (h0 : ∀ i, 0 ≤ μ i) (top : ∀ i, μ i ≤ μ j0) (hp : 0 < μ j0) (sm : ∀ t, 2 ≤ t → Summable fun i => μ i ^ t) {n : ℕ} (hn : 2 ≤ n)
    {x y α β q : ℝ} (hx : 0 < x) (hy : 0 < y) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hβ2 : β ≤ 1 / 2) (h1 : ∑' i, μ i ^ n ≤ (1 + α) * x)
    (h2 : (1 - β) * y ≤ ∑' i, μ i ^ (2 * n)) (hq : 2 * log x - log y ≤ q) (hd : q + 2 * α + 2 * β ≤ 1 / 4) :
    ∑' i, μ i ^ (2 * n) ≤ (1 + (q + 2 * α + 2 * β) ^ 2) * μ j0 ^ (2 * n) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun t => ∑' i, μ i ^ t := ⟨_, rfl⟩
  have Sf : Spec f := ⟨ι, μ, j0, h0, top, hp, fun t ht => by rw [hf]; exact (sm t ht).hasSum⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = q + 2 * α + 2 * β := ⟨_, rfl⟩
  have fn := Sf.pos hn
  have f2 := Sf.pos (by omega : 2 ≤ 2 * n)
  have e1 : f n = ∑' i, μ i ^ n := by rw [hf]
  have e2 : f (2 * n) = ∑' i, μ i ^ (2 * n) := by rw [hf]
  rw [← e1] at h1
  rw [← e2] at h2 ⊢
  rw [← hdd] at hd ⊢
  have l1 : log (f n) ≤ α + log x := by
    refine (log_le_log fn h1).trans ?_
    rw [log_mul (by linarith) hx.ne']
    have := log_le_sub_one_of_pos (show 0 < 1 + α by linarith)
    linarith
  have l2 : log y - 2 * β ≤ log (f (2 * n)) := by
    refine le_trans ?_ (log_le_log (mul_pos (by linarith) hy) h2)
    rw [log_mul (by linarith) hy.ne']
    have := one_sub_inv_le_log_of_pos (show 0 < 1 - β by linarith)
    have : (1 - β)⁻¹ ≤ 1 + 2 * β := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  have A : Af f n ≤ d := by unfold Af; linarith
  have d0 : 0 ≤ d := by
    refine le_trans ?_ A
    rw [Sf.A_eq hn]
    have := log_nonpos (Sf.P_pos hn).le (Sf.P_le_one hn)
    linarith
  obtain ⟨half, hr⟩ := Sf.of_A_le hn d0 hd (A.trans (le_trans (by nlinarith) (phi_ge_lin d0 hd)))
  -- the tail
  have hμ : ∀ t, 0 < μ j0 ^ t := fun t => pow_pos hp t
  obtain ⟨z, hz⟩ : ∃ z : ι → ℝ, z = fun i => if i = j0 then 0 else (μ i / μ j0) ^ n := ⟨_, rfl⟩
  have z0 : ∀ i, 0 ≤ z i := fun i => by
    rw [hz]; dsimp only; split_ifs
    · exact le_rfl
    · exact pow_nonneg (div_nonneg (h0 i) hp.le) n
  have key : ∀ m, 1 ≤ m → 2 ≤ n * m → HasSum (fun i => z i ^ m) (f (n * m) / μ j0 ^ (n * m) - 1) := fun m hm h => by
    have a := ((show HasSum (fun i => μ i ^ (n * m)) (f (n * m)) by rw [hf]; exact (sm _ h).hasSum).div_const (μ j0 ^ (n * m))).update j0 0
    rw [div_self (hμ _).ne'] at a
    rw [show f (n * m) / μ j0 ^ (n * m) - 1 = 0 - 1 + f (n * m) / μ j0 ^ (n * m) by ring]
    have e : (fun i => z i ^ m) = update (fun i => μ i ^ (n * m) / μ j0 ^ (n * m)) j0 0 := by
     funext i
     rw [hz]
     by_cases hi : i = j0
     · simp [hi, zero_pow (by omega : m ≠ 0)]
     · simp only [if_neg hi, update_of_ne hi]; rw [← pow_mul, div_pow]
    rw [e]; exact a
  have s1 := key 1 le_rfl (by omega)
  have s2 := key 2 (by omega) (by omega)
  simp only [mul_one, pow_one] at s1
  rw [mul_comm n 2] at s2
  have X1 : 0 ≤ f n / μ j0 ^ n - 1 := hasSum_le z0 hasSum_zero s1
  have X2 : 0 ≤ f (2 * n) / μ j0 ^ (2 * n) - 1 := hasSum_le (fun i => sq_nonneg (z i)) hasSum_zero s2
  have z1 : ∀ i, z i ≤ 1 := fun i => by
    rw [hz]; dsimp only; split_ifs
    · norm_num
    · exact pow_le_one₀ (div_nonneg (h0 i) hp.le) ((div_le_one hp).2 (top i))
  have X21 := hasSum_le (fun i => (by nlinarith [z0 i, z1 i] : z i ^ 2 ≤ z i)) s2 s1
  have Xs : f (2 * n) / μ j0 ^ (2 * n) - 1 ≤ (f n / μ j0 ^ n - 1) ^ 2 := by
    refine hasSum_le_of_sum_le s2 fun s => ?_
    exact (SylLoss.sumsq_le_sq_sum s z z0).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => z0 i) (sum_le_hasSum s (fun i _ => z0 i) s1) 2)
  have hP : Pf f n = (1 + (f (2 * n) / μ j0 ^ (2 * n) - 1)) / (1 + (f n / μ j0 ^ n - 1)) ^ 2 := by
    unfold Pf
    have := (hμ n).ne'
    rw [add_sub_cancel, add_sub_cancel, div_pow, ← pow_mul, mul_comm n 2]
    field_simp
  have T := (tail_le_rho X2 X1 X21 Xs hP half).trans hr
  have T2 : f (2 * n) / μ j0 ^ (2 * n) ≤ 1 + d ^ 2 := by
    have := pow_le_pow_left₀ X1 T 2
    linarith
  rwa [div_le_iff₀ (hμ _)] at T2

/-- **A sign cannot matter** when one state dominates and the signed trace is not negative. -/
theorem signed_ge (h0 : ∀ i, 0 ≤ μ i) (hp : 0 < μ j0) {t : ℕ} (sm : Summable fun i => μ i ^ t) {χ : ι → ℝ} (hχ : ∀ i, χ i = 1 ∨ χ i = -1)
    {e : ℝ} (he : e ≤ 1 / 4) (h1 : ∑' i, μ i ^ t ≤ (1 + e) * μ j0 ^ t) (h2 : -(1 / 4) * ∑' i, μ i ^ t ≤ ∑' i, χ i * μ i ^ t) :
    (1 - 2 * e) * ∑' i, μ i ^ t ≤ ∑' i, χ i * μ i ^ t := by
  classical
  have hm := pow_pos hp t
  have le1 : ∀ i, |χ i * μ i ^ t| ≤ μ i ^ t := fun i => by
    rcases hχ i with h | h <;> simp [h, abs_of_nonneg (pow_nonneg (h0 i) t)]
  have sχ : Summable fun i => χ i * μ i ^ t := Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) le1 sm)
  have e0 : 0 ≤ e := by
    have := sm.le_tsum j0 fun i _ => pow_nonneg (h0 i) t
    nlinarith
  rcases hχ j0 with hj | hj
  · -- the sum of `(1 - χ) μ^t` avoids the top state
    have d1 : ∑' i, (μ i ^ t - χ i * μ i ^ t) ≤ 2 * (e * μ j0 ^ t) := by
      have a : HasSum (fun i => 2 * (μ i ^ t - if i = j0 then μ j0 ^ t else 0)) (2 * (∑' i, μ i ^ t - μ j0 ^ t)) := by
        exact (sm.hasSum.sub (hasSum_ite_eq j0 (μ j0 ^ t))).mul_left 2
      refine (hasSum_le (fun i => ?_) (sm.sub sχ).hasSum a).trans (by linarith)
      by_cases hi : i = j0
      · subst hi; simp [hj]
      · have := (abs_le.1 (le1 i)).1
        simp only [if_neg hi]; linarith
    rw [sm.tsum_sub sχ] at d1
    have := sm.le_tsum j0 fun i _ => pow_nonneg (h0 i) t
    nlinarith
  · exfalso
    have d1 : ∑' i, (μ i ^ t + χ i * μ i ^ t) ≤ 2 * (e * μ j0 ^ t) := by
      have a : HasSum (fun i => 2 * (μ i ^ t - if i = j0 then μ j0 ^ t else 0)) (2 * (∑' i, μ i ^ t - μ j0 ^ t)) := by
        exact (sm.hasSum.sub (hasSum_ite_eq j0 (μ j0 ^ t))).mul_left 2
      refine (hasSum_le (fun i => ?_) (sm.add sχ).hasSum a).trans (by linarith)
      by_cases hi : i = j0
      · subst hi; simp [hj]
      · have := (abs_le.1 (le1 i)).2
        simp only [if_neg hi]; linarith
    rw [sm.tsum_add sχ] at d1
    have := sm.le_tsum j0 fun i _ => pow_nonneg (h0 i) t
    nlinarith

end Spectrum

/-! ## All classes -/

/-- The plane `p` contains the direction `a`. -/
def Through (a : Axis) (p : Directions) : Prop := p.val.1 = a ∨ p.val.2 = a

/-- The part of the flux in the planes through `a`, and the rest. -/
def onPart (a : Axis) (φ : Directions → ZMod 2) : Directions → ZMod 2 := open Classical in fun p => if Through a p then φ p else 0
def offPart (a : Axis) (φ : Directions → ZMod 2) : Directions → ZMod 2 := open Classical in fun p => if Through a p then 0 else φ p

theorem off_add_on (a : Axis) (φ : Directions → ZMod 2) : offPart a φ + onPart a φ = φ := by
  funext p; by_cases h : Through a p <;> simp [offPart, onPart, h]

/-- The partition functions `Z φ s` of the flux classes for the sides `s`, and what positivity in each direction gives for them. -/
structure Twisted (Z : (Directions → ZMod 2) → (Axis → ℕ) → ℝ) (ε : ℝ) (lo hi : ℕ) : Prop where
  nonneg : ∀ φ s, 0 ≤ Z φ s
  pos : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → 0 < Z 0 s
  symm : ∀ (τ : Equiv.Perm Axis) (s : Axis → ℕ), Z 0 (s ∘ τ) = Z 0 s
  spec : ∀ (a : Axis) (φ : Directions → ZMod 2) (s : Axis → ℕ), (∀ p, Through a p → φ p = 0) → (∀ i, lo ≤ s i ∧ s i ≤ hi) →
    ∃ (ι : Type) (μ : ι → ℝ) (j0 : ι) (χ : (Directions → ZMod 2) → ι → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
      (∀ t, 2 ≤ t → Summable fun i => μ i ^ t) ∧ (∀ i, χ 0 i = 1) ∧ (∀ k i, χ k i = 1 ∨ χ k i = -1) ∧
      ∀ k : Directions → ZMod 2, (∀ p, ¬ Through a p → k p = 0) → ∀ t, lo ≤ t → t ≤ hi →
        |8 * Z (φ + k) (update s a t) - ∑' i, χ k i * μ i ^ t| ≤ ε * (8 * Z 0 (update s a t))

section Classes
variable {Z : (Directions → ZMod 2) → (Axis → ℕ) → ℝ} {ε : ℝ} {lo hi : ℕ}

/-- The class zero as a function of four sides. -/
def zeroClass (Z : (Directions → ZMod 2) → (Axis → ℕ) → ℝ) (t b c d : ℕ) : ℝ := 8 * Z 0 ![t, b, c, d]

theorem Twisted.update_eq (h : Twisted Z ε lo hi) (s : Axis → ℕ) (a : Axis) (t : ℕ) :
    8 * Z 0 (update s a t) = zeroClass Z t (s (Equiv.swap 0 a 1)) (s (Equiv.swap 0 a 2)) (s (Equiv.swap 0 a 3)) := by
  unfold zeroClass
  rw [← h.symm (Equiv.swap 0 a)]
  congr 2
  funext i
  fin_cases a <;> fin_cases i <;> rfl

theorem abs_log_sub_le {x y e : ℝ} (hx : 0 < x) (e0 : 0 ≤ e) (he : e ≤ 1 / 2) (h : |x - y| ≤ e * x) : |log x - log y| ≤ 2 * e := by
  have h := abs_le.1 h
  have hy : 0 < y := by nlinarith
  have a1 : y / x ≤ 1 + e := by rw [div_le_iff₀ hx]; linarith
  have a2 : 1 - e ≤ y / x := by rw [le_div_iff₀ hx]; linarith
  have hz : 0 < y / x := div_pos hy hx
  have b1 := log_le_sub_one_of_pos hz
  have b2 := one_sub_inv_le_log_of_pos hz
  have b3 : (y / x)⁻¹ ≤ 1 + 2 * e := by
    rw [inv_le_iff_one_le_mul₀ hz]; nlinarith
  rw [log_div hy.ne' hx.ne'] at b1 b2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The class zero descends.** -/
theorem Twisted.near (h : Twisted Z ε lo hi) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 2) : Near (zeroClass Z) (2 * ε) lo hi where
  s01 a b c d := by
    unfold zeroClass; rw [← h.symm (Equiv.swap 0 1)]; congr 2; funext i; fin_cases i <;> rfl
  s12 a b c d := by
    unfold zeroClass; rw [← h.symm (Equiv.swap 1 2)]; congr 2; funext i; fin_cases i <;> rfl
  s23 a b c d := by
    unfold zeroClass; rw [← h.symm (Equiv.swap 2 3)]; congr 2; funext i; fin_cases i <;> rfl
  spec b c d b1 b2 c1 c2 d1 d2 := by
    have hs : ∀ i, lo ≤ (![b, b, c, d] : Axis → ℕ) i ∧ (![b, b, c, d] : Axis → ℕ) i ≤ hi := fun i => by fin_cases i <;> simp [*]
    obtain ⟨ι, μ, j0, χ, m0, top, mp, sm, χ0, -, cl⟩ := h.spec 0 0 _ (fun _ _ => rfl) hs
    refine ⟨fun t => ∑' i, μ i ^ t, ⟨ι, μ, j0, m0, top, mp, fun t ht => (sm t ht).hasSum⟩, fun t t1 t2 => ?_⟩
    have := cl 0 (fun _ _ => rfl) t t1 t2
    simp only [χ0, one_mul, add_zero] at this
    have e : update (![b, b, c, d] : Axis → ℕ) 0 t = ![t, b, c, d] := by funext i; fin_cases i <;> rfl
    rw [e] at this
    exact abs_log_sub_le (mul_pos (by norm_num) (h.pos _ fun i => by fin_cases i <;> simp [*])) ε0 ε1 this

/-- One direction: flux in the planes through `a` does not increase the partition function. -/
theorem Twisted.le_off (h : Twisted Z ε lo hi) (a : Axis) (φ : Directions → ZMod 2) (l2 : 2 ≤ lo) {s : Axis → ℕ}
    (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) : Z φ s ≤ Z (offPart a φ) s + 2 * ε * Z 0 s := by
  obtain ⟨ι, μ, j0, χ, m0, -, -, sm, χ0, χs, cl⟩ := h.spec a (offPart a φ) s (fun p hp => by simp [offPart, hp]) hs
  have h1 := cl (onPart a φ) (fun p hp => by simp [onPart, hp]) (s a) (hs a).1 (hs a).2
  have h2 := cl 0 (fun _ _ => rfl) (s a) (hs a).1 (hs a).2
  rw [off_add_on, update_eq_self] at h1
  simp only [χ0, one_mul, add_zero, update_eq_self] at h2
  have sm := sm (s a) (l2.trans (hs a).1)
  have le1 : ∀ i, χ (onPart a φ) i * μ i ^ s a ≤ μ i ^ s a := fun i => by
    have := pow_nonneg (m0 i) (s a)
    rcases χs (onPart a φ) i with e | e <;> rw [e] <;> linarith
  have t : ∑' i, χ (onPart a φ) i * μ i ^ s a ≤ ∑' i, μ i ^ s a := by
    refine Summable.tsum_le_tsum le1 (Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_) sm)) sm
    rcases χs (onPart a φ) i with e | e <;> simp [e, abs_of_nonneg (pow_nonneg (m0 i) (s a))]
  have := abs_le.1 h1
  have := abs_le.1 h2
  linarith

/-- Three directions meet every plane. -/
theorem off_all (φ : Directions → ZMod 2) : offPart 1 (offPart 2 (offPart 3 φ)) = 0 := by
  funext p
  obtain ⟨⟨i, j⟩, hp⟩ := p
  have hp : i < j := hp
  simp only [offPart, Through, Pi.zero_apply]
  fin_cases j
  · exact absurd hp (Fin.not_lt_zero i)
  · simp
  · simp
  · simp

/-- **No class is larger than the class zero.** -/
theorem Twisted.le_zero (h : Twisted Z ε lo hi) (φ : Directions → ZMod 2) (l2 : 2 ≤ lo) {s : Axis → ℕ}
    (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) : Z φ s ≤ (1 + 6 * ε) * Z 0 s := by
  have h1 := h.le_off 3 φ l2 hs
  have h2 := h.le_off 2 (offPart 3 φ) l2 hs
  have h3 := h.le_off 1 (offPart 2 (offPart 3 φ)) l2 hs
  rw [off_all] at h3
  linarith

/-- One direction, from below. `q` bounds the defect of the class zero in the direction `a`. -/
theorem Twisted.ge_off (h : Twisted Z ε lo hi) (ε0 : 0 ≤ ε) (a : Axis) (φ : Directions → ZMod 2) (l2 : 2 ≤ lo) {n : ℕ} (ln : lo ≤ n) {s : Axis → ℕ}
    (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) (sa : s a = 2 * n) {q η : ℝ} (η0 : 0 ≤ η)
    (hq : 2 * log (8 * Z 0 (update s a n)) - log (8 * Z 0 s) ≤ q) (low : (1 - η) * Z 0 s ≤ Z (offPart a φ) s)
    (small : q + 16 * ε + 2 * η ≤ 1 / 4) (q0 : 0 ≤ q) :
    (1 - (η + 2 * ε + 2 * (q + 16 * ε + 2 * η) ^ 2)) * Z 0 s ≤ Z φ s := by
  have hn : n ≤ hi := by have := (hs a).2; omega
  have hs' : ∀ i, lo ≤ update s a n i ∧ update s a n i ≤ hi := fun i => by
    by_cases hi' : i = a
    · subst hi'; simpa using ⟨ln, hn⟩
    · simpa [update_of_ne hi'] using hs i
  obtain ⟨ι, μ, j0, χ, m0, top, mp, sm, χ0, χs, cl⟩ := h.spec a (offPart a φ) s (fun p hp => by simp [offPart, hp]) hs
  have h1 := cl (onPart a φ) (fun p hp => by simp [onPart, hp]) (s a) (hs a).1 (hs a).2
  have h2 := cl 0 (fun _ _ => rfl) (s a) (hs a).1 (hs a).2
  have h3 := cl 0 (fun _ _ => rfl) n ln hn
  rw [off_add_on, update_eq_self] at h1
  simp only [χ0, one_mul, add_zero, update_eq_self] at h2 h3
  have up := h.le_zero (offPart a φ) l2 hs'
  have p1 := h.pos _ hs
  have p2 := h.pos _ hs'
  have h1 := abs_le.1 h1
  have h2 := abs_le.1 h2
  have h3 := abs_le.1 h3
  rw [sa] at h1 h2
  have T := tail_sq m0 top mp sm (by omega : 2 ≤ n) (x := 8 * Z 0 (update s a n)) (y := 8 * Z 0 s) (α := 7 * ε) (β := η + ε) (q := q) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hq (by linarith)
  obtain ⟨d, hd⟩ : ∃ d, d = q + 16 * ε + 2 * η := ⟨_, rfl⟩
  rw [show q + 2 * (7 * ε) + 2 * (η + ε) = d by rw [hd]; ring] at T
  rw [← hd] at small ⊢
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have d2 : d ^ 2 ≤ 1 / 16 := by nlinarith
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' i, μ i ^ (2 * n) := ⟨_, rfl⟩
  have zφ := h.nonneg φ s
  rw [← hS] at h2
  have Slow : 1 / 2 * (8 * Z 0 s) ≤ S := by nlinarith
  have G := signed_ge m0 mp (sm (2 * n) (by omega)) (χs (onPart a φ)) (by linarith : d ^ 2 ≤ 1 / 4) T (by rw [← hS]; nlinarith)
  rw [← hS] at G
  have a1 : (1 - η - ε) * (8 * Z 0 s) ≤ S := by linarith
  have a2 : (1 - 2 * d ^ 2) * ((1 - η - ε) * (8 * Z 0 s)) ≤ (1 - 2 * d ^ 2) * S := mul_le_mul_of_nonneg_left a1 (by linarith)
  have a3 : (1 - η - ε - 2 * d ^ 2) * (8 * Z 0 s) ≤ (1 - 2 * d ^ 2) * ((1 - η - ε) * (8 * Z 0 s)) := by
    have : 0 ≤ 2 * d ^ 2 * (η + ε) * (8 * Z 0 s) := by positivity
    nlinarith
  nlinarith

/-- **All classes agree on the large torus** `(2 n)⁴`, if the defect of the class zero at `n × (2 n)³` is at most `q`. -/
theorem Twisted.all_close (h : Twisted Z ε lo hi) (ε0 : 0 ≤ ε) (φ : Directions → ZMod 2) (l2 : 2 ≤ lo) {n : ℕ} (ln : lo ≤ n) (hn : 2 * n ≤ hi) {q : ℝ}
    (q0 : 0 ≤ q) (hq : A4 (zeroClass Z) n (2 * n) (2 * n) (2 * n) ≤ q) (small : q + 16 * ε ≤ 1 / 20) :
    (1 - 2 * (q + 16 * ε)) * Z 0 (fun _ => 2 * n) ≤ Z φ fun _ => 2 * n := by
  have hs : ∀ i : Axis, lo ≤ (fun _ : Axis => 2 * n) i ∧ (fun _ : Axis => 2 * n) i ≤ hi := fun _ => ⟨by dsimp only; omega, hn⟩
  have hq' : ∀ a, 2 * log (8 * Z 0 (update (fun _ => 2 * n) a n)) - log (8 * Z 0 fun _ => 2 * n) ≤ q := fun a => by
    have e := h.update_eq (fun _ => 2 * n) a n
    have e' := h.update_eq (fun _ => 2 * n) a (2 * n)
    rw [show update (fun _ : Axis => 2 * n) a (2 * n) = fun _ => 2 * n from update_eq_self a _] at e'
    rw [e, e']; exact hq
  obtain ⟨u, hu⟩ : ∃ u, u = q + 16 * ε := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have ue : 2 * ε ≤ u / 8 := by rw [hu]; linarith
  rw [← hu] at small ⊢
  have p1 := h.pos _ hs
  have uu : u ^ 2 ≤ u / 20 := by nlinarith
  have w1 : (1 - 0.225 * u) * Z 0 (fun _ => 2 * n) ≤ Z (offPart 2 (offPart 3 φ)) fun _ => 2 * n := by
    have := h.ge_off ε0 1 (offPart 2 (offPart 3 φ)) l2 ln hs rfl le_rfl (hq' 1) (by rw [off_all]; linarith) (by rw [← hu]; linarith) q0
    rw [← hu] at this
    refine (mul_le_mul_of_nonneg_right ?_ p1.le).trans this
    nlinarith
  have w2 : (1 - 0.565 * u) * Z 0 (fun _ => 2 * n) ≤ Z (offPart 3 φ) fun _ => 2 * n := by
    have := h.ge_off ε0 2 (offPart 3 φ) l2 ln hs rfl (by positivity) (hq' 2) w1 (by rw [← hu]; linarith) q0
    rw [← hu] at this
    refine (mul_le_mul_of_nonneg_right ?_ p1.le).trans this
    nlinarith
  have := h.ge_off ε0 3 φ l2 ln hs rfl (by positivity) (hq' 3) w2 (by rw [← hu]; linarith) q0
  rw [← hu] at this
  refine (mul_le_mul_of_nonneg_right ?_ p1.le).trans this
  nlinarith

end Classes
end YangMills.FluxSeed

#print axioms YangMills.FluxSeed.Twisted.all_close
#print axioms YangMills.FluxSeed.Twisted.near
