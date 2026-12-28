import MassGap.NeutralReferee
import MassGap.ThresholdLimit

/-! # A box test that does not count the flux states: what works and what does not

**The mass gap is not proved.** `NeutralSeed` is **open**. This file is about real functions of a flux and four sides. See `LocalClause.md`.

Dead: a test that allows `m` light states without saying which ones.

* `log_clause_massless`: a massless model meets `defect ≤ log m + 0.05` at every size, for every `m ≥ 2`;
* `free_integer`: if `m` is free, every defect above `log 20` is within `0.05` of some `log m`;
* `diluted`: `n` vacua hide a bounded factor `Y`, up to `2 c / n`.

Alive: a test that names the symmetry of the extra states, that is `NeutralSeed` with the exact twisted partition functions.

* `flat_defect`, `neutralSeed_flat`: a decoupled flat gauge field changes nothing in `NeutralSeed`. In `Seed` it costs `3 log |A₂|` (`flat_seed`);
* `electric_light`, `electric_light_of_box`: if the sum over **all** fluxes passes on one box, then on every larger box **each** electric sector without magnetic flux has one light state. This is what
  the periodic torus needs, where all electric sectors are present. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.CoverSeed.LocalClause
open Real Function Filter Neutral
open FluxSeed (Through exists_top)

variable {A : Type} [AddCommGroup A] [Fintype A]

/-! ## Dead: an unnamed number of light states -/

/-- **A massless model passes `defect ≤ log m + 0.05` at every size, for every `m ≥ 2`**, with the exact structure, and its defect never decays. -/
theorem log_clause_massless (A : Type) [AddCommGroup A] [Fintype A] : ∃ Z : (Directions → A) → (Axis → ℕ) → ℝ, (∀ lo hi, 1 ≤ lo → Twisted Z 0 lo hi) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ L, 4096 ≤ L → Syl.A4 (zeroClass Z) L (2 * L) (2 * L) (2 * L) ≤ log m + 0.05) ∧
    ∀ L, 1 ≤ L → 0.12 ≤ Syl.A4 (zeroClass Z) L (2 * L) (2 * L) (2 * L) := by
  obtain ⟨Z, h1, -, h3, h4⟩ := Threshold.no_threshold A
  refine ⟨Z, h1, fun m hm L hL => (h3 L hL).trans ?_, h4⟩
  have := log_le_log two_pos (show (2 : ℝ) ≤ m by exact_mod_cast hm)
  linarith [log_two_gt_d9]

/-- **With `m` free the test is empty** above `log 20`. -/
theorem free_integer {D : ℝ} (hD : log 20 ≤ D) : ∃ m : ℕ, |D - log m| ≤ 0.05 := by
  have e : 20 ≤ exp D := (log_le_iff_le_exp (by norm_num)).1 hD
  have a := Nat.floor_le (exp_pos D).le
  have b := Nat.lt_floor_add_one (exp D)
  have m0 : (19 : ℝ) < ⌊exp D⌋₊ := by linarith
  have m20 : (20 : ℝ) ≤ ⌊exp D⌋₊ := by
    have : 19 < ⌊exp D⌋₊ := by exact_mod_cast m0
    exact_mod_cast this
  have mp : (0 : ℝ) < ⌊exp D⌋₊ := by linarith
  refine ⟨⌊exp D⌋₊, abs_le.2 ⟨?_, ?_⟩⟩
  · have := log_le_log mp a
    rw [log_exp] at this; linarith
  · have h := log_le_sub_one_of_pos (div_pos (exp_pos D) mp)
    rw [log_div (exp_pos D).ne' mp.ne', log_exp] at h
    refine h.trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ mp]; linarith

/-- **`n` equal vacua hide a bounded factor.** The defect is within `2 c / n` of `log n`, whatever `Y` does between `0` and `c`. -/
theorem diluted {Y : ℕ → ℕ → ℕ → ℕ → ℝ} {c : ℝ} (h0 : ∀ t b c' d, 0 ≤ Y t b c' d) (h1 : ∀ t b c' d, Y t b c' d ≤ c) {n : ℕ} (hn : 1 ≤ n) (t b c' d : ℕ) :
    |Syl.A4 (fun t b c' d => n + Y t b c' d) t b c' d - log n| ≤ 2 * c / n := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ c → 0 ≤ log (n + y) - log n ∧ log (n + y) - log n ≤ c / n := fun y y0 y1 => by
    refine ⟨sub_nonneg.2 (log_le_log np (by linarith)), ?_⟩
    rw [← log_div (by positivity) np.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_div, div_self np.ne']
    have := div_le_div_of_nonneg_right y1 np.le
    linarith
  have k1 := key _ (h0 t b c' d) (h1 t b c' d)
  have k2 := key _ (h0 (2 * t) b c' d) (h1 (2 * t) b c' d)
  simp only [Syl.A4, Syl.Af]
  rw [mul_div_assoc, abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-! ## A decoupled flat gauge field -/

variable {A₂ : Type} [AddCommGroup A₂] [Fintype A₂]

/-- `Z` times a flat gauge field with the group `A₂`: a flat field has no flux of its own. -/
def flat (A₂ : Type) [AddCommGroup A₂] (Z : (Directions → A) → (Axis → ℕ) → ℝ) (φ : Directions → A × A₂) (s : Axis → ℕ) : ℝ :=
  open Classical in if (fun p => (φ p).2) = 0 then Z (fun p => (φ p).1) s else 0

theorem coarse_flat (B : AddSubgroup A) (Z : (Directions → A) → (Axis → ℕ) → ℝ) (s : Axis → ℕ) :
    coarse (B.prod (⊤ : AddSubgroup A₂)) (flat A₂ Z) 0 s = coarse B Z 0 s := by
  classical
  unfold coarse
  rw [← (Equiv.arrowProdEquivProdArrow Directions (fun _ => A) (fun _ => A₂)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Fintype.sum_eq_single 0]
  · have : red (B.prod (⊤ : AddSubgroup A₂)) ((Equiv.arrowProdEquivProdArrow Directions (fun _ => A) (fun _ => A₂)).symm (φ, 0)) = 0 ↔ red B φ = 0 := by
      rw [red_eq_zero, red_eq_zero]
      exact forall_congr' fun p => by simp [Equiv.arrowProdEquivProdArrow, AddSubgroup.mem_prod]
    simp only [this]
    split_ifs
    · rw [flat, if_pos (by funext p; rfl)]; rfl
    · rfl
  · intro x hx
    have z : flat A₂ Z ((Equiv.arrowProdEquivProdArrow Directions (fun _ => A) (fun _ => A₂)).symm (φ, x)) s = 0 := if_neg fun h => hx h
    rw [z, ite_self]

theorem wgt_flat (B : AddSubgroup A) : wgt ((A × A₂) ⧸ B.prod (⊤ : AddSubgroup A₂)) = wgt (A ⧸ B) := by
  have h : (B.prod (⊤ : AddSubgroup A₂)).index = B.index := by
    have e : B.prod (⊤ : AddSubgroup A₂) = B.comap (AddMonoidHom.fst A A₂) := by ext x; simp [AddSubgroup.mem_prod]
    rw [e, AddSubgroup.index_comap_of_surjective _ Prod.fst_surjective]
  unfold wgt
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact congrArg (fun n : ℕ => (n : ℝ) ^ 3) h

/-- **A flat field costs nothing**, if its own fluxes are summed. -/
theorem flat_defect (B : AddSubgroup A) (Z : (Directions → A) → (Axis → ℕ) → ℝ) :
    zeroClass (coarse (B.prod (⊤ : AddSubgroup A₂)) (flat A₂ Z)) = zeroClass (coarse B Z) := by
  funext t b c d
  unfold zeroClass
  rw [wgt_flat, coarse_flat]

/-- **`NeutralSeed` passes for the theory with a flat field whenever it passes without.** -/
theorem neutralSeed_flat {g : GaugeGroup} {C : WilsonFamily g} {Z : ℕ → ℕ → (Directions → A) → (Axis → ℕ) → ℝ} (h : NeutralSeed C Z) :
    NeutralSeed C fun N p => flat A₂ (Z N p) := by
  obtain ⟨K, h⟩ := h
  refine ⟨K, h.mono fun p hp => hp.mono fun N hN => ?_⟩
  obtain ⟨B, L, h1, h2, h3, h4⟩ := hN
  exact ⟨B.prod ⊤, L, h1, h2, h3, by rw [flat_defect]; exact h4⟩

/-- In the class zero alone the flat field costs `3 log |A₂|`. For `ℤ₂` this is `log 8`. -/
theorem flat_seed (Z : (Directions → A) → (Axis → ℕ) → ℝ) {t b c d : ℕ} (h1 : 0 < Z 0 ![t, b, c, d]) (h2 : 0 < Z 0 ![2 * t, b, c, d]) :
    Syl.A4 (zeroClass (flat A₂ Z)) t b c d = Syl.A4 (zeroClass Z) t b c d + 3 * log (Fintype.card A₂) := by
  have c1 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have c2 : (0 : ℝ) < Fintype.card A₂ := by exact_mod_cast Fintype.card_pos
  have e : ∀ t, zeroClass (flat A₂ Z) t b c d = (Fintype.card A₂ : ℝ) ^ 3 * zeroClass Z t b c d := fun t => by
    unfold zeroClass flat wgt
    rw [if_pos (by funext p; rfl), Fintype.card_prod]; push_cast
    rw [show (fun p : Directions => ((0 : Directions → A × A₂) p).1) = 0 from rfl]; ring
  have p1 : 0 < zeroClass Z t b c d := mul_pos wgt_pos h1
  have p2 : 0 < zeroClass Z (2 * t) b c d := mul_pos wgt_pos h2
  simp only [Syl.A4, Syl.Af, e]
  rw [log_mul (by positivity) p1.ne', log_mul (by positivity) p2.ne', log_pow]; push_cast; ring

/-! ## The neutral trace is the largest, in every direction -/

section Drop
variable {Z : (Directions → A) → (Axis → ℕ) → ℝ} {lo hi : ℕ}

/-- `Neutral.drop_part` for the trace in any direction `c`. Same proof. -/
theorem drop_part' (h : Twisted Z 0 lo hi) (l2 : 2 ≤ lo) (c a : Axis) (φ : Directions → A) {s : Axis → ℕ} (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) :
    ∑ k : thr (⊤ : AddSubgroup A) c, Z (φ + k) s ≤ ∑ k : thr (⊤ : AddSubgroup A) c, Z (offPart a φ + k) s := by
  classical
  let K : AddSubgroup (Directions → A) := thr ⊤ c ⊓ thr ⊤ a
  have onp : ∀ k : Directions → A, onPart a k ∈ thr (⊤ : AddSubgroup A) a := fun k => onPart_mem ⊤ a fun _ => AddSubgroup.mem_top _
  have avg : ∀ ψ : Directions → A, ∑ r : K, ∑ k : thr (⊤ : AddSubgroup A) c, Z (ψ + (k.1 + r.1)) s = Fintype.card K * ∑ k : thr (⊤ : AddSubgroup A) c, Z (ψ + k) s := fun ψ => by
    have : ∀ r : K, ∑ k : thr (⊤ : AddSubgroup A) c, Z (ψ + (k.1 + r.1)) s = ∑ k : thr (⊤ : AddSubgroup A) c, Z (ψ + k) s := fun r =>
      Equiv.sum_comp (Equiv.addRight (⟨r.1, r.2.1⟩ : thr (⊤ : AddSubgroup A) c)) fun k : thr (⊤ : AddSubgroup A) c => Z (ψ + k) s
    rw [Finset.sum_congr rfl fun r _ => this r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have c0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ c0
  rw [← avg, ← avg, Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset K))]
  refine Finset.sum_le_sum fun k _ => ?_
  have mk : onPart a k.1 ∈ K := ⟨⟨fun p hp => by unfold onPart; split_ifs <;> [exact k.2.1 p hp; rfl], fun _ => AddSubgroup.mem_top _⟩, onp k⟩
  have d := drop_one h l2 a (offPart a (φ + k)) (onPart a (φ + k)) hs (fun p hp => by simp [offPart, hp]) (onp _) K inf_le_right
  have e1 : ∀ r : K, offPart a (φ + k.1) + (onPart a (φ + k.1) + r.1) = φ + (k.1 + r.1) := fun r => by rw [← add_assoc, off_add_on, add_assoc]
  have e2 : ∀ r : K, offPart a φ + (k.1 + r.1) = offPart a (φ + k.1) + (onPart a k.1 + r.1) := fun r => funext fun p => by
    by_cases hp : Through a p <;> simp [offPart, onPart, hp, add_assoc]
  simp only [e1] at d
  simp only [e2]
  refine d.trans (le_of_eq ?_)
  exact (Equiv.sum_comp (Equiv.addLeft (⟨onPart a k.1, mk⟩ : K)) fun r : K => Z (offPart a (φ + k.1) + r) s).symm

theorem drop_all' (h : Twisted Z 0 lo hi) (l2 : 2 ≤ lo) (c : Axis) (φ : Directions → A) {s : Axis → ℕ} (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) :
    ∑ k : thr (⊤ : AddSubgroup A) c, Z (φ + k) s ≤ ∑ k : thr (⊤ : AddSubgroup A) c, Z k s := by
  have := (drop_part' h l2 c 3 φ hs).trans ((drop_part' h l2 c 2 _ hs).trans (drop_part' h l2 c 1 _ hs))
  rw [off_all] at this
  simpa using this

/-! ## If the sum over all fluxes is close to one state, every flux is heavy -/

/-- The sum over all fluxes. -/
def total (Z : (Directions → A) → (Axis → ℕ) → ℝ) (s : Axis → ℕ) : ℝ := ∑ φ, Z φ s

theorem coarse_top (Z : (Directions → A) → (Axis → ℕ) → ℝ) (s : Axis → ℕ) : wgt (A ⧸ (⊤ : AddSubgroup A)) * coarse (⊤ : AddSubgroup A) Z 0 s = total Z s := by
  classical
  rw [wgt_top, one_mul, coarse, total]
  exact Finset.sum_congr rfl fun φ _ => if_pos (red_eq_zero.2 fun _ => AddSubgroup.mem_top _)

/-- Numbers `x` with a largest `x 0`, and `y ≤ x²`. If the sum of the `y` is close to the square of the sum of the `x`, the `y` away from `0` are small. -/
theorem others_small {J : Type} [Fintype J] [DecidableEq J] {x y : J → ℝ} (o : J) (x0 : ∀ j, 0 ≤ x j) (top : ∀ j, x j ≤ x o) (yx : ∀ j, y j ≤ x j ^ 2)
    (hx : 0 < ∑ j, x j) (hy : 0 < ∑ j, y j) {q : ℝ} (q1 : q ≤ 1) (hq : 2 * log (∑ j, x j) - log (∑ j, y j) ≤ q) :
    ∑ j ∈ Finset.univ.erase o, y j ≤ 3 * q ^ 2 * ∑ j, y j := by
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ j, x j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ j, y j := ⟨_, rfl⟩
  rw [← hX, ← hY] at hq
  rw [← hX] at hx
  rw [← hY] at hy ⊢
  have sq : X ^ 2 ≤ exp q * Y := by
    have : log (X ^ 2) ≤ q + log Y := by rw [log_pow]; push_cast; linarith
    rwa [log_le_iff_le_exp (by positivity), exp_add, exp_log hy] at this
  have Y1 : Y ≤ x o * X := by
    rw [hY, hX, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (yx j).trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (top j) (x0 j))
  have X1 : X ≤ exp q * x o := by
    have : X * X ≤ exp q * x o * X := by nlinarith [mul_le_mul_of_nonneg_left Y1 (exp_pos q).le]
    exact le_of_mul_le_mul_right this hx
  have sp : x o + ∑ j ∈ Finset.univ.erase o, x j = X := by rw [hX]; exact Finset.add_sum_erase _ _ (Finset.mem_univ o)
  obtain ⟨r, hr⟩ : ∃ r, r = ∑ j ∈ Finset.univ.erase o, x j := ⟨_, rfl⟩
  rw [← hr] at sp
  have r0 : 0 ≤ r := by rw [hr]; exact Finset.sum_nonneg fun j _ => x0 j
  have r1 : r ≤ q * X := by
    have e : 1 - q ≤ exp (-q) := by linarith [add_one_le_exp (-q)]
    have : exp (-q) * X ≤ x o := by
      have := mul_le_mul_of_nonneg_left X1 (exp_pos (-q)).le
      rwa [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at this
    nlinarith [mul_le_mul_of_nonneg_right e hx.le]
  have r2 : ∑ j ∈ Finset.univ.erase o, y j ≤ r ^ 2 := by
    refine (Finset.sum_le_sum fun j _ => yx j).trans ?_
    rw [hr, pow_two, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => x0 i) hj) (x0 j)
  have e3 : exp q ≤ 3 := (exp_le_exp.2 q1).trans (by linarith [exp_one_lt_d9])
  calc _ ≤ r ^ 2 := r2
    _ ≤ (q * X) ^ 2 := pow_le_pow_left₀ r0 r1 2
    _ = q ^ 2 * X ^ 2 := by ring
    _ ≤ q ^ 2 * (3 * Y) := mul_le_mul_of_nonneg_left (sq.trans (mul_le_mul_of_nonneg_right e3 hy.le)) (by positivity)
    _ = _ := by ring

/-- One direction: the fluxes in the planes without `a` are heavy. -/
theorem magnetic_small (h : Twisted Z 0 lo hi) (l2 : 2 ≤ lo) (a : Axis) {s : Axis → ℕ} (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) {n : ℕ} (ln : lo ≤ n) (sa : s a = 2 * n)
    {q : ℝ} (q1 : q ≤ 1) (hq : 2 * log (total Z (update s a n)) - log (total Z s) ≤ q) : open Classical in
    ∑ φ ∈ Finset.univ.filter (fun φ => offPart a φ ≠ 0), Z φ s ≤ 3 * q ^ 2 * total Z s := by
  classical
  have w0 := wgt_pos (A := A)
  have hn : n ≤ hi := by have := (hs a).2; omega
  have hs' : ∀ i, lo ≤ update s a n i ∧ update s a n i ≤ hi := fun i => by
    by_cases hi' : i = a
    · subst hi'; simpa using ⟨ln, hn⟩
    · simpa [update_of_ne hi'] using hs i
  let G : (Directions → A) → (Axis → ℕ) → ℝ := fun ψ s => ∑ φ ∈ Finset.univ.filter (fun φ => offPart a φ = ψ), Z φ s
  have G0 : ∀ ψ s, 0 ≤ G ψ s := fun ψ s => Finset.sum_nonneg fun φ _ => h.nonneg _ _
  have tot : ∀ s, ∑ ψ, G ψ s = total Z s := fun s => Finset.sum_fiberwise _ _ _
  have offoff : ∀ φ : Directions → A, offPart a (offPart a φ) = offPart a φ := fun φ => by funext p; by_cases hp : Through a p <;> simp [offPart, hp]
  have base : ∀ ψ : Directions → A, offPart a ψ = ψ → ∀ s, G ψ s = ∑ k : thr (⊤ : AddSubgroup A) a, Z (ψ + k) s := fun ψ hψ s => by
    symm
    refine Finset.sum_bij (fun k _ => ψ + k.1) (fun k _ => ?_) (fun k _ k' _ e => Subtype.ext (add_left_cancel e)) (fun φ hφ => ?_) fun _ _ => rfl
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, funext fun p => ?_⟩
      have := congrFun hψ p
      by_cases hp : Through a p
      · simp only [offPart, if_pos hp] at this ⊢; exact this
      · simp only [offPart, if_neg hp, Pi.add_apply, k.2.1 p hp, add_zero]
    · rw [Finset.mem_filter] at hφ
      exact ⟨⟨onPart a φ, onPart_mem ⊤ a fun _ => AddSubgroup.mem_top _⟩, Finset.mem_univ _, by rw [← hφ.2]; exact off_add_on a φ⟩
  have none : ∀ ψ : Directions → A, offPart a ψ ≠ ψ → ∀ s, G ψ s = 0 := fun ψ hψ s => by
    refine Finset.sum_eq_zero fun φ hφ => ?_
    rw [Finset.mem_filter] at hφ
    exact absurd (by rw [← hφ.2, offoff]) hψ
  have o0 : offPart a (0 : Directions → A) = 0 := by funext p; simp [offPart]
  have top : ∀ ψ, G ψ (update s a n) ≤ G 0 (update s a n) := fun ψ => by
    by_cases hψ : offPart a ψ = ψ
    · rw [base ψ hψ, base 0 o0]; simpa using drop_all' h l2 a ψ hs'
    · rw [none ψ hψ]; exact G0 _ _
  have sqr : ∀ ψ, G ψ s ≤ G ψ (update s a n) ^ 2 := fun ψ => by
    by_cases hψ : offPart a ψ = ψ
    swap
    · rw [none ψ hψ]; positivity
    obtain ⟨ι, μ, χ, m0, sm, e, -⟩ := exact_spec h l2 a ψ s (fun p hp => by rw [← hψ]; simp [offPart, hp]) hs
    have N : ∀ u, lo ≤ u → u ≤ hi → G ψ (update s a u) = ∑' i : {i | ∀ r ∈ thr (⊤ : AddSubgroup A) a, χ i r = 1}, μ i ^ u := fun u u1 u2 => by
      have := e (thr ⊤ a) le_rfl 0 (zero_mem _) u u1 u2
      simp only [card_thr_top, AddChar.map_zero_eq_one, Complex.one_re, one_mul, zero_add] at this
      rw [base ψ hψ]; exact mul_left_cancel₀ w0.ne' this
    have e2 := N (2 * n) (by omega) (by have := (hs a).2; omega)
    rw [← sa, update_eq_self] at e2
    rw [e2, N n ln hn, sa]
    have s1 := (sm n (l2.trans ln)).subtype {i | ∀ r ∈ thr (⊤ : AddSubgroup A) a, χ i r = 1}
    have s2 := (sm (2 * n) (by omega)).subtype {i | ∀ r ∈ thr (⊤ : AddSubgroup A) a, χ i r = 1}
    rw [pow_two, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i => ?_) s2 (s1.mul_left _)
    show μ i ^ (2 * n) ≤ _ * μ i ^ n
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (s1.le_tsum i fun j _ => pow_nonneg (m0 _) _) (pow_nonneg (m0 _) _)
  have pos : ∀ s : Axis → ℕ, (∀ i, lo ≤ s i ∧ s i ≤ hi) → 0 < total Z s := fun s hs => (h.pos s hs).trans_le (Finset.single_le_sum (f := fun φ => Z φ s) (fun φ _ => h.nonneg _ _) (Finset.mem_univ 0))
  have key := others_small (x := fun ψ => G ψ (update s a n)) (y := fun ψ => G ψ s) 0 (fun _ => G0 _ _) top sqr (by rw [tot]; exact pos _ hs') (by rw [tot]; exact pos _ hs) q1
    (by rw [tot, tot]; exact hq)
  rw [tot] at key
  refine (le_of_eq ?_).trans key
  have a1 : ∑ φ ∈ Finset.univ.filter (fun φ => offPart a φ ≠ 0), Z φ s + G 0 s = total Z s := by
    rw [add_comm]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  have a2 := Finset.add_sum_erase Finset.univ (fun ψ => G ψ s) (Finset.mem_univ 0)
  rw [tot] at a2
  linarith

/-- **All fluxes are heavy**, from the defects of the sum in the three directions other than time. -/
theorem fluxes_small (h : Twisted Z 0 lo hi) (l2 : 2 ≤ lo) {s : Axis → ℕ} (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) {n : ℕ} (ln : lo ≤ n) (sa : ∀ a, a ≠ 0 → s a = 2 * n)
    {q : ℝ} (q1 : q ≤ 1) (hq : ∀ a, a ≠ 0 → 2 * log (total Z (update s a n)) - log (total Z s) ≤ q) :
    total Z s - Z 0 s ≤ 9 * q ^ 2 * total Z s := by
  classical
  have e : total Z s - Z 0 s = ∑ φ ∈ Finset.univ.filter (fun φ : Directions → A => φ ≠ 0), Z φ s := by
    rw [sub_eq_iff_eq_add, total, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Directions → A))]
    congr 2; ext φ; simp
  have plane : ∀ p : Directions, ∃ a : Axis, a ≠ 0 ∧ ¬ Through a p := by unfold Through; decide
  have cover : ∀ φ : Directions → A, φ ≠ 0 → offPart 1 φ ≠ 0 ∨ offPart 2 φ ≠ 0 ∨ offPart 3 φ ≠ 0 := fun φ hφ => by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hφ
    obtain ⟨a, a0, ha⟩ := plane p
    have : offPart a φ ≠ 0 := fun h => hp (by have := congrFun h p; simpa [offPart, ha] using this)
    fin_cases a
    · exact absurd rfl a0
    · exact Or.inl this
    · exact Or.inr (Or.inl this)
    · exact Or.inr (Or.inr this)
  have m := fun (a : Axis) (ha : a ≠ 0) => magnetic_small h l2 a hs ln (sa a ha) q1 (hq a ha)
  have m1 := m 1 (by decide)
  have m2 := m 2 (by decide)
  have m3 := m 3 (by decide)
  rw [Finset.sum_filter] at m1 m2 m3
  rw [e, Finset.sum_filter]
  have : ∑ φ : Directions → A, (if φ ≠ 0 then Z φ s else 0) ≤ ∑ φ : Directions → A, ((if offPart 1 φ ≠ 0 then Z φ s else 0) + (if offPart 2 φ ≠ 0 then Z φ s else 0) + if offPart 3 φ ≠ 0 then Z φ s else 0) := by
    refine Finset.sum_le_sum fun φ _ => ?_
    have z := h.nonneg φ s
    have i : ∀ a, 0 ≤ if offPart a φ ≠ 0 then Z φ s else 0 := fun a => by split_ifs <;> linarith
    by_cases hφ : φ = 0
    · rw [if_neg (not_not.2 hφ)]; linarith [i 1, i 2, i 3]
    · rw [if_pos hφ]
      rcases cover φ hφ with h | h | h
      · have := i 2; have := i 3; rw [if_pos h]; linarith
      · have := i 1; have := i 3; rw [if_pos h]; linarith
      · have := i 1; have := i 2; rw [if_pos h]; linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
  linarith

/-! ## Each electric sector has one light state -/

/-- The states of the electric sector `ψ`. -/
def sector {ι : Type} (χ : ι → AddChar (Directions → A) ℂ) (ψ : AddChar (Directions → A) ℂ) : Set ι := {i | ∀ k ∈ thr (⊤ : AddSubgroup A) 0, χ i k = ψ k}

/-- The trace of one electric sector differs from `Z 0` by at most the other fluxes. -/
theorem sector_trace {ι : Type} {μ : ι → ℝ} {χ : ι → AddChar (Directions → A) ℂ} (nn : ∀ φ s, 0 ≤ Z φ s) {s : Axis → ℕ} {t : ℕ} (sm : Summable fun i => μ i ^ t)
    (hc : ∀ k ∈ thr (⊤ : AddSubgroup A) 0, HasSum (fun i => χ i k * ((μ i ^ t : ℝ) : ℂ)) ((wgt A * Z k s : ℝ) : ℂ)) (ψ : AddChar (Directions → A) ℂ) :
    |∑' i : sector χ ψ, μ i ^ t - Z 0 s| ≤ total Z s - Z 0 s := by
  classical
  have w0 := wgt_pos (A := A)
  have a1 := hasSum_sum fun (r : thr (⊤ : AddSubgroup A) 0) (_ : r ∈ Finset.univ) => (hc r r.2).mul_left (ψ (-r.1))
  have a3 : ∀ j, ∑ r : thr (⊤ : AddSubgroup A) 0, ψ (-r.1) * (χ j r * ((μ j ^ t : ℝ) : ℂ)) = (wgt A : ℂ) * (((sector χ ψ).indicator (fun j => μ j ^ t) j : ℝ) : ℂ) := fun j => by
    have := sum_char (thr (⊤ : AddSubgroup A) 0) (ψ⁻¹ * χ j) 0
    simp only [zero_add, AddChar.map_zero_eq_one, mul_one] at this
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, show ∑ r : thr (⊤ : AddSubgroup A) 0, ψ (-r.1) * χ j r = ∑ r : thr (⊤ : AddSubgroup A) 0, (ψ⁻¹ * χ j) r.1 from
      Finset.sum_congr rfl fun r _ => by rw [AddChar.mul_apply, AddChar.inv_apply], this]
    have iff : (∀ r ∈ thr (⊤ : AddSubgroup A) 0, (ψ⁻¹ * χ j) r = 1) ↔ j ∈ sector χ ψ := forall₂_congr fun r _ => by
      have inv : ψ (-r) * ψ r = 1 := by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      rw [AddChar.mul_apply, AddChar.inv_apply]
      exact ⟨fun h => mul_left_cancel₀ (left_ne_zero_of_mul_eq_one inv) (h.trans inv.symm), fun h => by rw [h, inv]⟩
    have c : (Fintype.card (thr (⊤ : AddSubgroup A) 0) : ℂ) = (wgt A : ℂ) := by rw [← Nat.card_eq_fintype_card, ← card_thr_top (A := A) 0]; push_cast; rfl
    by_cases hj : j ∈ sector χ ψ
    · rw [if_pos (iff.2 hj), Set.indicator_of_mem hj, c]
    · rw [if_neg (mt iff.1 hj), Set.indicator_of_notMem hj]; simp
  simp_rw [a3] at a1
  have a4 : HasSum (fun j => (wgt A : ℂ) * (((sector χ ψ).indicator (fun j => μ j ^ t) j : ℝ) : ℂ)) ((wgt A : ℂ) * ((∑' i : sector χ ψ, μ i ^ t : ℝ) : ℂ)) := by
    rw [tsum_subtype (sector χ ψ) fun i => μ i ^ t]
    exact (Complex.hasSum_ofReal.2 (sm.indicator _).hasSum).mul_left _
  have e := a4.unique a1
  have e' : ((∑' i : sector χ ψ, μ i ^ t : ℝ) : ℂ) = ∑ r : thr (⊤ : AddSubgroup A) 0, ψ (-r.1) * ((Z r s : ℝ) : ℂ) := by
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 w0.ne') (e.trans ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by push_cast; ring
  have split : ((∑' i : sector χ ψ, μ i ^ t - Z 0 s : ℝ) : ℂ) = ∑ r ∈ Finset.univ.erase (0 : thr (⊤ : AddSubgroup A) 0), ψ (-r.1) * ((Z r s : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, e', ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : thr (⊤ : AddSubgroup A) 0))]
    simp
  have b : ‖((∑' i : sector χ ψ, μ i ^ t - Z 0 s : ℝ) : ℂ)‖ ≤ ∑ r ∈ Finset.univ.erase (0 : thr (⊤ : AddSubgroup A) 0), Z r s := by
    rw [split]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_of_nonneg (nn _ _)]
  rw [Complex.norm_real, Real.norm_eq_abs] at b
  refine b.trans ?_
  have im : ∑ r ∈ Finset.univ.erase (0 : thr (⊤ : AddSubgroup A) 0), Z r s = ∑ φ ∈ (Finset.univ.erase (0 : thr (⊤ : AddSubgroup A) 0)).map (Embedding.subtype _), Z φ s := by
    rw [Finset.sum_map]; rfl
  rw [im, total, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Directions → A)), add_sub_cancel_left]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun φ hφ => ?_) fun φ _ _ => nn _ _
  obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hφ
  exact Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hr).1 (Subtype.ext h), Finset.mem_univ _⟩

/-- **One torus.** If the sum over all fluxes has defect at most `q` on `n × (2 n)³` and on `n × (n × (2 n)²)`, then every electric sector without magnetic flux has one light state on `(2 n)⁴`. -/
theorem electric_light (h : Twisted Z 0 lo hi) (l2 : 2 ≤ lo) {n : ℕ} (ln : lo ≤ n) (hn : 2 * n ≤ hi) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1 / 20)
    (big : ∀ a, 2 * log (total Z (update (fun _ => 2 * n) a n)) - log (total Z fun _ => 2 * n) ≤ q)
    (short : ∀ a, a ≠ 0 → 2 * log (total Z (update (update (fun _ => 2 * n) 0 n) a n)) - log (total Z (update (fun _ => 2 * n) 0 n)) ≤ q)
    {ι : Type} {μ : ι → ℝ} {χ : ι → AddChar (Directions → A) ℂ} (m0 : ∀ i, 0 ≤ μ i) (sm : ∀ t, 2 ≤ t → Summable fun i => μ i ^ t)
    (hc : ∀ t, t = n ∨ t = 2 * n → ∀ k ∈ thr (⊤ : AddSubgroup A) 0, HasSum (fun i => χ i k * ((μ i ^ t : ℝ) : ℂ)) ((wgt A * Z k (update (fun _ => 2 * n) 0 t) : ℝ) : ℂ))
    (ψ : AddChar (Directions → A) ℂ) :
    ∃ j ∈ sector χ ψ, (∀ i ∈ sector χ ψ, μ i ≤ μ j) ∧ 0 < μ j ∧ ∑' i : sector χ ψ, μ i ^ (2 * n) ≤ (1 + 4 * q) * μ j ^ (2 * n) := by
  classical
  have n2 : 2 ≤ n := l2.trans ln
  have r1 : ∀ i : Axis, lo ≤ (fun _ : Axis => 2 * n) i ∧ (fun _ : Axis => 2 * n) i ≤ hi := fun _ => ⟨by dsimp only; omega, hn⟩
  have r2 : ∀ i : Axis, lo ≤ update (fun _ : Axis => 2 * n) 0 n i ∧ update (fun _ : Axis => 2 * n) 0 n i ≤ hi := fun i => by
    by_cases hi' : i = 0
    · subst hi'; simpa using ⟨ln, by omega⟩
    · rw [update_of_ne hi']; exact r1 i
  have up : update (fun _ : Axis => 2 * n) 0 (2 * n) = fun _ => 2 * n := update_eq_self 0 _
  have f1 := fluxes_small h l2 r1 ln (fun _ _ => rfl) (by linarith) fun a _ => big a
  have f2 := fluxes_small h l2 r2 ln (fun a ha => update_of_ne ha _ _) (by linarith) short
  have t1 := sector_trace h.nonneg (sm n n2) (hc n (Or.inl rfl)) ψ
  have t2 := sector_trace h.nonneg (sm (2 * n) (by omega)) (hc (2 * n) (Or.inr rfl)) ψ
  rw [up] at t2
  have t1 := abs_le.1 t1
  have t2 := abs_le.1 t2
  have pos : ∀ s : Axis → ℕ, (∀ i, lo ≤ s i ∧ s i ≤ hi) → 0 < total Z s := fun s hs => (h.pos s hs).trans_le (Finset.single_le_sum (f := fun φ => Z φ s) (fun φ _ => h.nonneg _ _) (Finset.mem_univ 0))
  have p1 := pos _ r1
  have p2 := pos _ r2
  have d := big 0
  obtain ⟨X, hX⟩ : ∃ X, X = total Z (update (fun _ => 2 * n) 0 n) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = total Z fun _ => 2 * n := ⟨_, rfl⟩
  rw [← hX] at f2 t1 p2 d
  rw [← hY] at f1 t2 p1 d
  obtain ⟨x, hx⟩ : ∃ x, x = ∑' i : sector χ ψ, μ i ^ n := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ∑' i : sector χ ψ, μ i ^ (2 * n) := ⟨_, rfl⟩
  rw [← hx] at t1
  rw [← hy] at t2 ⊢
  have sq : (1 - q) * X ^ 2 ≤ Y := by
    have a : log (X ^ 2) ≤ q + log Y := by rw [log_pow]; push_cast; linarith
    rw [log_le_iff_le_exp (by positivity), exp_add, exp_log p1] at a
    have b := mul_le_mul_of_nonneg_left a (exp_pos (-q)).le
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at b
    exact (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-q)]) (by positivity)).trans b
  have qq : 18 * q ^ 2 ≤ 9 / 10 * q := by nlinarith
  have xX : x ≤ X := by linarith [t1.2]
  have x0 : 0 < x := by nlinarith [t1.1]
  have yY : (1 - 9 / 10 * q) * Y ≤ y := by nlinarith [t2.1]
  have xy : (1 - 2 * q) * x ^ 2 ≤ y := by
    have a : x ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ x0.le xX 2
    have b : (1 - 9 / 10 * q) * ((1 - q) * X ^ 2) ≤ (1 - 9 / 10 * q) * Y := mul_le_mul_of_nonneg_left sq (by linarith)
    have c : (1 - 2 * q) * X ^ 2 ≤ (1 - 9 / 10 * q) * ((1 - q) * X ^ 2) := by
      have : 0 ≤ X ^ 2 := by positivity
      nlinarith [mul_nonneg q0 this, mul_nonneg (mul_nonneg q0 q0) this]
    have e : (1 - 2 * q) * x ^ 2 ≤ (1 - 2 * q) * X ^ 2 := mul_le_mul_of_nonneg_left a (by linarith)
    linarith
  have s1 := (sm n n2).subtype (sector χ ψ)
  have s2 := (sm (2 * n) (by omega)).subtype (sector χ ψ)
  obtain ⟨⟨j, hj⟩, top, jp⟩ := exists_top (ι := sector χ ψ) (μ := fun i => μ i) (fun i => m0 i) (by omega : n ≠ 0) s1 (by rw [← hx]; exact x0)
  refine ⟨j, hj, fun i hi => top ⟨i, hi⟩, jp, ?_⟩
  have yx : y ≤ μ j ^ n * x := by
    rw [hy, hx, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i => ?_) s2 (s1.mul_left _)
    show μ i ^ (2 * n) ≤ _ * μ i ^ n
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (m0 _) (top i) _) (pow_nonneg (m0 _) _)
  have jn : 0 < μ j ^ n := pow_pos jp n
  have a1 : (1 - 2 * q) * x ≤ μ j ^ n := le_of_mul_le_mul_right (by nlinarith) x0
  have a2 : x ≤ (1 + 4 * q) * μ j ^ n := by
    have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 1 + 4 * q by linarith)
    have : 0 ≤ q * x := by positivity
    nlinarith
  calc y ≤ μ j ^ n * x := yx
    _ ≤ μ j ^ n * ((1 + 4 * q) * μ j ^ n) := mul_le_mul_of_nonneg_left a2 jn.le
    _ = _ := by rw [two_mul, pow_add]; ring

end Drop

/-- **From one box to all larger tori.** `Z` has the exact structure of twisted partition functions, at all sizes, and permutations of the axes permute the fluxes. If the sum over all fluxes passes on **one** box
`L × (2 L)³`, then on `(2 n)⁴` every electric sector has one light state, up to `8 exp(-n / (100 L))`. -/
theorem electric_light_of_box {Z : (Directions → A) → (Axis → ℕ) → ℝ} {lo : ℕ} (h : ∀ hi, Twisted Z 0 lo hi) (l2 : 2 ≤ lo) (cov : Covariant Z) {L : ℕ} (hL : 256 ≤ L) (lL : lo ≤ L)
    (seed : Syl.A4 (zeroClass (coarse (⊤ : AddSubgroup A) Z)) L (2 * L) (2 * L) (2 * L) ≤ 0.05) {n : ℕ} (hn : 2 * L ≤ n) (large : 2 * exp (-((n : ℝ) / (100 * L))) ≤ 1 / 20)
    {ι : Type} {μ : ι → ℝ} {χ : ι → AddChar (Directions → A) ℂ} (m0 : ∀ i, 0 ≤ μ i) (sm : ∀ t, 2 ≤ t → Summable fun i => μ i ^ t)
    (hc : ∀ t, t = n ∨ t = 2 * n → ∀ k ∈ thr (⊤ : AddSubgroup A) 0, HasSum (fun i => χ i k * ((μ i ^ t : ℝ) : ℂ)) ((wgt A * Z k (update (fun _ => 2 * n) 0 t) : ℝ) : ℂ))
    (ψ : AddChar (Directions → A) ℂ) :
    ∃ j ∈ sector χ ψ, (∀ i ∈ sector χ ψ, μ i ≤ μ j) ∧ 0 < μ j ∧ ∑' i : sector χ ψ, μ i ^ (2 * n) ≤ (1 + 8 * exp (-((n : ℝ) / (100 * L)))) * μ j ^ (2 * n) := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 2) (exp (-((0.01 / L) * ((2 * n : ℕ) : ℝ) + 8)) / (120 * ((2 * n : ℕ) : ℝ) ^ 2)) := ⟨_, rfl⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have q0 : (0 : ℝ) < 120 * ((2 * n : ℕ) : ℝ) ^ 2 := by push_cast; positivity
  have ε0 : 0 < ε := by rw [hε]; exact lt_min (by norm_num) (div_pos (exp_pos _) q0)
  have tw := Twisted.coarse (h (2 * n)) le_rfl l2 (⊤ : AddSubgroup A) (ε' := ε) (by rw [mul_zero]; exact ε0) (cov.symm ⊤)
  have small : FluxSeed.Small (2 * ε) L (2 * n) := by
    unfold FluxSeed.Small
    have := (le_div_iff₀ q0).1 (hε ▸ min_le_right _ _ : ε ≤ _)
    linarith
  have df : ∀ b c d, (b = n ∨ b = 2 * n) → (c = n ∨ c = 2 * n) → (d = n ∨ d = 2 * n) → Syl.A4 (zeroClass (coarse (⊤ : AddSubgroup A) Z)) n b c d ≤ 2 * exp (-((n : ℝ) / (100 * L))) := fun b c d hb hc hd =>
    FluxSeed.defect_le (tw.near ε0.le (hε ▸ min_le_left _ _)) (by linarith) hL lL small seed (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have tr : ∀ (s : Axis → ℕ), (∀ i, s i = n ∨ s i = 2 * n) → ∀ a, s a = 2 * n → 2 * log (total Z (update s a n)) - log (total Z s) ≤ 2 * exp (-((n : ℝ) / (100 * L))) := fun s hs a ha => by
    have e1 := tw.update_eq s a n
    have e2 := tw.update_eq s a (2 * n)
    rw [coarse_top] at e1 e2
    rw [← ha, update_eq_self, ha] at e2
    rw [e1, e2]
    exact df _ _ _ (hs _) (hs _) (hs _)
  obtain ⟨j, h1, h2, h3, h4⟩ := electric_light (h (2 * n)) l2 (lL.trans (by omega)) le_rfl (by positivity) large (fun a => tr _ (fun _ => Or.inr rfl) a rfl)
    (fun a ha => tr _ (fun i => by by_cases hi : i = 0 <;> [(subst hi; simp); simp [update_of_ne hi]]) a (update_of_ne ha _ _)) m0 sm hc ψ
  exact ⟨j, h1, h2, h3, h4.trans (le_of_eq (by ring))⟩

end YangMills.CoverSeed.LocalClause

#print axioms YangMills.CoverSeed.LocalClause.log_clause_massless
#print axioms YangMills.CoverSeed.LocalClause.free_integer
#print axioms YangMills.CoverSeed.LocalClause.diluted
#print axioms YangMills.CoverSeed.LocalClause.neutralSeed_flat
#print axioms YangMills.CoverSeed.LocalClause.flat_seed
#print axioms YangMills.CoverSeed.LocalClause.electric_light_of_box
