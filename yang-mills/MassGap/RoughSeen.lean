import MassGap.RoughCore
import MassGap.RefereeGraded

/-! # What the explicit roughness sees

* `rough_flat`: on flat fields it is bounded, uniformly in the spacing and the period, for every double cover of the group;
* `rough_line`: a straight line of `s` neighbouring plaquettes with a fixed defect, for instance `-1`, makes it at least of order `s ^ q`, if
  `s ≤ scales D`;
* `rough_wall`: for `SU(2)`, any `-1` pattern that contains one piece of a sheet of side `s`, however sparse it is elsewhere, makes it at least
  of order `s ^ (2 q)`. So on both it tends to infinity with `D`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox.Roughness
open MeasureTheory Finset
open YangMills.LocalBox YangMills.Transfer YangMills.FluxReach YangMills.FluxReach.RefereeGraded
open scoped Matrix.Norms.Frobenius Quaternion

local notation "qt" => YangMills.FluxReach.quat

variable {g : GaugeGroup}

/-! ## A double cover is Lipschitz at `1` -/

theorem mtx_mul (u v : g.image) : mtx (u * v) = mtx u * mtx v := rfl
theorem mtx_one : mtx (1 : g.image) = 1 := rfl

/-- If all powers up to `k` are within `1/2` of `1`, the element is within `1/k`. -/
theorem norm_le_of_powers (A : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (k : ℕ)
    (h : ∀ i ≤ k, ‖A ^ i - 1‖ ≤ 1 / 2) : (k : ℝ) * ‖A - 1‖ ≤ 1 := by
  have e : (k : ℕ) • (A - 1) = (A ^ k - 1) - ∑ i ∈ range k, (A ^ i - 1) * (A - 1) := by
    have h1 := geom_sum_mul A k
    simp only [sub_mul _ (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ), one_mul, sum_sub_distrib, sum_const, card_range]
    rw [← sum_mul, h1, smul_sub]; abel
  have h1 : ‖∑ i ∈ range k, (A ^ i - 1) * (A - 1)‖ ≤ k * (1 / 2 * ‖A - 1‖) := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (1 / 2 * ‖A - 1‖) fun i hi => ?_).trans (by simp))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h i (mem_range.1 hi).le) (norm_nonneg _))
  have h2 : (k : ℝ) * ‖A - 1‖ = ‖(k : ℕ) • (A - 1)‖ := by rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul]; simp
  have h3 := norm_sub_le (A ^ k - 1) (∑ i ∈ range k, (A ^ i - 1) * (A - 1))
  rw [← e, ← h2] at h3
  linarith [h k le_rfl]

theorem dist_pow (a : SU) (i : ℕ) : dist (qt (a ^ i)) 1 ≤ i * dist (qt a) 1 := by
  induction i with
  | zero => simp [quat_one]
  | succ i ih =>
    have e : qt (a ^ (i + 1)) - 1 = qt (a ^ i) * (qt a - 1) + (qt (a ^ i) - 1) := by
      rw [pow_succ, quat_mul]; noncomm_ring
    rw [dist_eq_norm] at ih ⊢
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_quat, one_mul, ← dist_eq_norm (qt a)]
    push_cast; linarith

/-- **A continuous homomorphism from `SU(2)` moves elements near `1` by at most a constant times their distance.** -/
theorem exists_far (κ : DoubleCover g) : ∃ L : ℝ, 0 < L ∧ ∀ (a : SU) (z : ZMod 2),
    far (κ.π a) ≤ L * dist (qt a) (qt (sg z)) ^ 2 := by
  haveI : CompactSpace SU := compactSpace_image Sanity.SU2
  haveI := compactSpace_image g
  -- a neighbourhood where the image is within `1/2`
  have hf : Continuous fun a : SU => ‖mtx (κ.π a) - 1‖ := ((continuous_mtx.comp κ.continuous).sub continuous_const).norm
  obtain ⟨η, hη, near⟩ : ∃ η : ℝ, 0 < η ∧ ∀ a : SU, dist (qt a) 1 < η → ‖mtx (κ.π a) - 1‖ ≤ 1 / 2 := by
    have hcl : IsClosed {a : SU | (1 / 2 : ℝ) ≤ ‖mtx (κ.π a) - 1‖} := isClosed_le continuous_const hf
    rcases Set.eq_empty_or_nonempty {a : SU | (1 / 2 : ℝ) ≤ ‖mtx (κ.π a) - 1‖} with h | h
    · refine ⟨1, one_pos, fun a _ => ?_⟩
      by_contra hn
      exact (h ▸ (not_le.1 hn).le : a ∈ (∅ : Set SU))
    · obtain ⟨a, ha, hmin⟩ := hcl.isCompact.exists_isMinOn h (continuous_quat.dist continuous_const).continuousOn
      refine ⟨dist (qt a) 1, dist_pos.2 fun h0 => ?_, fun b hb => ?_⟩
      · have : κ.π a = 1 := pi_eq_one κ (Or.inl h0)
        have h3 : (1 / 2 : ℝ) ≤ ‖mtx (κ.π a) - 1‖ := ha
        rw [this, mtx_one, sub_self, norm_zero] at h3
        norm_num at h3
      · by_contra hn
        exact absurd (hmin (a := b) (not_le.1 hn).le) (not_le.2 hb)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ u : g.image, far u ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_range (continuous_far (g := g))).bddAbove
    exact ⟨M, fun u => hM ⟨u, rfl⟩⟩
  have M0 : 0 ≤ M := (far_nonneg (1 : g.image)).trans (hM 1)
  -- the bound near `1`
  have main : ∀ a : SU, far (κ.π a) ≤ (4 + M) * 4 / η ^ 2 * dist (qt a) 1 ^ 2 := fun a => by
    set r := dist (qt a) 1 with hr
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist (qt a) 1) with h0 | h0
    · have : κ.π a = 1 := pi_eq_one κ (Or.inl (dist_eq_zero.1 h0.symm))
      rw [this, far, mtx_one, sub_self, norm_zero, zero_pow two_ne_zero]; positivity
    · rw [← hr] at h0
      rcases lt_or_ge r (η / 2) with small | big
      · -- `k` with `k r < η ≤ (k + 1) r`
        obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, (k : ℝ) * r < η ∧ η ≤ 2 * (k * r) := by
          refine ⟨⌈η / r⌉₊ - 1, ?_, ?_⟩
          all_goals
            have c1 : 0 < ⌈η / r⌉₊ := Nat.ceil_pos.2 (div_pos hη h0)
            have c2 : ((⌈η / r⌉₊ - 1 : ℕ) : ℝ) = (⌈η / r⌉₊ : ℝ) - 1 := by rw [Nat.cast_sub c1]; simp
            rw [c2]
          · have := Nat.ceil_lt_add_one (show 0 ≤ η / r by positivity)
            have : (⌈η / r⌉₊ : ℝ) - 1 < η / r := by linarith
            exact (lt_div_iff₀ h0).1 this
          · have := (div_le_iff₀ h0).1 (Nat.le_ceil (η / r))
            nlinarith
        have p := norm_le_of_powers (g := g) (mtx (κ.π a)) k fun i hi => by
          have e : mtx (κ.π a) ^ i = mtx (κ.π (a ^ i)) := by
            induction i with
            | zero => simp [mtx_one]
            | succ i ih => rw [pow_succ, ih (by omega), pow_succ, map_mul, mtx_mul]
          rw [e]
          refine near _ ((dist_pow a i).trans_lt (lt_of_le_of_lt ?_ hk1))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h0.le
        have p1 : η * ‖mtx (κ.π a) - 1‖ ≤ 2 * r := by
          calc η * ‖mtx (κ.π a) - 1‖ ≤ 2 * (k * r) * ‖mtx (κ.π a) - 1‖ := mul_le_mul_of_nonneg_right hk2 (norm_nonneg _)
            _ = 2 * r * (k * ‖mtx (κ.π a) - 1‖) := by ring
            _ ≤ 2 * r * 1 := mul_le_mul_of_nonneg_left p (by positivity)
            _ = _ := by ring
        have p2 : η ^ 2 * far (κ.π a) ≤ 4 * r ^ 2 := by
          unfold far; rw [norm_sub_rev, ← mul_pow]
          calc _ ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (by positivity) p1 2
            _ = _ := by ring
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg M0 (sq_nonneg r)]
      · refine (hM _).trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : η ^ 2 ≤ 4 * r ^ 2 := by nlinarith
        nlinarith [mul_nonneg M0 (sq_nonneg r), mul_le_mul_of_nonneg_left this M0]
  refine ⟨(4 + M) * 4 / η ^ 2, by positivity, fun a z => ?_⟩
  have h1 : κ.π (sg z * a) = κ.π a := by
    rw [map_mul, pi_eq_one κ (a := sg z) (by rw [quat_sg]; split_ifs <;> simp), one_mul]
  have h2 : dist (qt (sg z * a)) 1 = dist (qt a) (qt (sg z)) := by
    rw [quat_mul, quat_sg]
    split_ifs
    · rw [one_mul]
    · rw [neg_one_mul, dist_eq_norm, dist_eq_norm, ← norm_neg]; congr 1; abel
  rw [← h1, ← h2]
  exact main _

/-! ## Flat fields -/

theorem action_le {l : ℕ+} {S : Axis → ℕ} {x : Site l} {U : Configuration g l} {t : ℝ}
    (h : ∀ x (d : Directions), far (plaquette U x d.val.1 d.val.2) ≤ t) : action S x U ≤ ((∏ a, S a : ℕ) : ℝ) * (6 * t) := by
  have hd : Fintype.card Directions = 6 := by decide
  calc action S x U ≤ ∑ _v ∈ box S, ∑ _d : Directions, t := sum_le_sum fun v _ => sum_le_sum fun d _ => h _ d
    _ = _ := by
      rw [sum_const, sum_const, card_univ, hd, box, Fintype.card_piFinset]
      simp

/-- **Bounded on flat fields**, uniformly in the spacing and in the period. -/
theorem rough_flat (κ : DoubleCover g) (q : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (P D : ℕ+) (U : Configuration g (P * D)), Flat κ P D U →
    ∀ y, rough q y U ≤ L := by
  obtain ⟨L, hL, hfar⟩ := exists_far κ
  refine ⟨(6 * (L * Real.pi ^ 2)) ^ q, by positivity, fun P D U ⟨u, hu, flat⟩ y => pow_le_pow_left₀ (level_nonneg _ _) ?_ q⟩
  have hD : (0 : ℝ) < ((D : ℕ) : ℝ) := by exact_mod_cast D.pos
  refine level_le (by positivity) fun x j s _ hs hsD hj => ?_
  have h1 : ∀ x (d : Directions), far (plaquette U x d.val.1 d.val.2) ≤ L * (Real.pi / ((D : ℕ) : ℝ) ^ 2) ^ 2 := fun x d => by
    obtain ⟨z, hz⟩ := flat (x, d)
    have e : κ.π (coverPlaq u (x, d)) = plaquette U x d.val.1 d.val.2 := by
      simp only [coverPlaq, map_mul, map_inv, hu, plaquette]
    rw [← e]
    exact (hfar _ z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hz 2) hL.le)
  have h2 := (cost_le_action j s x U).trans (action_le (x := x) (S := fun a => s a * 2 ^ j) h1)
  set m : ℕ := scales D - j with hm
  set n : ℕ := ∏ a, s a with hn
  have s0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast prod_pos fun a _ => hs a
  have en : ((∏ a, s a * 2 ^ j : ℕ) : ℝ) = n * (2 ^ j) ^ 4 := by
    rw [prod_mul_distrib, ← hn, prod_const, card_univ, Fintype.card_fin, Nat.cast_mul]; push_cast; ring
  rw [en] at h2
  -- `2^(j+m) ≤ D`
  have b2 : (2 : ℝ) ^ j * 2 ^ m ≤ ((D : ℕ) : ℝ) := by
    rw [← pow_add, show j + m = scales D by omega]
    exact_mod_cast Nat.pow_log_le_self 2 D.ne_zero
  have b3 : (1 + (m : ℝ)) ≤ 2 ^ m := by
    have := Nat.lt_two_pow_self (n := m)
    have : m + 1 ≤ 2 ^ m := this
    rw [add_comm]; exact_mod_cast this
  have T : (0 : ℝ) < 2 ^ j := by positivity
  have T1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have b4 : (1 + (m : ℝ)) * (2 ^ j) ^ 4 ≤ ((D : ℕ) : ℝ) ^ 4 := by
    calc (1 + (m : ℝ)) * (2 ^ j) ^ 4 ≤ (2 ^ m) ^ 4 * (2 ^ j) ^ 4 := by
          refine mul_le_mul_of_nonneg_right (b3.trans (le_self_pow₀ T1 (by norm_num))) (by positivity)
      _ = (2 ^ j * 2 ^ m) ^ 4 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) b2 4
  refine (mul_le_mul_of_nonneg_left h2 (rate_nonneg _ _)).trans ?_
  unfold rate
  rw [← hm, div_mul_eq_mul_div, div_le_iff₀ (add_pos_of_pos_of_nonneg s0 (Nat.cast_nonneg _))]
  have e : (1 + (m : ℝ)) * ((n : ℝ) * (2 ^ j) ^ 4 * (6 * (L * (Real.pi / ((D : ℕ) : ℝ) ^ 2) ^ 2))) =
      6 * (L * Real.pi ^ 2) * ((n : ℝ) * ((1 + (m : ℝ)) * (2 ^ j) ^ 4 / ((D : ℕ) : ℝ) ^ 4)) := by
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have b5 : (1 + (m : ℝ)) * (2 ^ j) ^ 4 / ((D : ℕ) : ℝ) ^ 4 ≤ 1 := (div_le_one (by positivity)).2 b4
  have : (n : ℝ) * ((1 + (m : ℝ)) * (2 ^ j) ^ 4 / ((D : ℕ) : ℝ) ^ 4) ≤ (n : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left b5 s0.le
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-! ## Defect lines and walls -/

section Seen
variable {P D : ℕ+}

theorem half_le_rate {n : ℕ} (hn : 1 ≤ n) (h : n ≤ scales D) : 1 / 2 ≤ rate D 0 n := by
  have h0 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ (scales D : ℝ) := by exact_mod_cast h
  unfold rate
  rw [Nat.sub_zero, div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

theorem le_of_le_scales {n : ℕ} (h : n ≤ scales D) : n ≤ (D : ℕ) := h.trans (Nat.log_le_self 2 D)

/-- **A defect line.** If `s` plaquettes in a row are at squared distance at least `c` from `1`, the roughness is at least `(c s / 2) ^ q`. -/
theorem rough_line (q : ℕ) (U : Configuration g (P * D)) (x : Site (P * D)) (d : Directions) (a : Axis) {s : ℕ} (hs : 1 ≤ s)
    (h : s ≤ scales D) {c : ℝ} (hc : 0 ≤ c)
    (defect : ∀ k < s, c ≤ far (plaquette U (walk x (Pi.single a k)) d.val.1 d.val.2)) :
    (s * c / 2) ^ q ≤ rough q (cellOf P D x) U := by
  classical
  let S : Axis → ℕ := fun b => if b = a then s else 1
  have pS : ∏ b, S b = s := by simp [S]
  have S1 : ∀ b, 1 ≤ S b := fun b => by simp only [S]; split_ifs <;> omega
  have SD : ∀ b, S b ≤ (D : ℕ) := fun b => by
    have h1 := le_of_le_scales h
    have h2 := D.pos
    simp only [S]; split_ifs
    · exact h1
    · exact h2
  let A : Finset (Axis → ℕ) := (range s).image fun k => Pi.single a k
  have cA : #A = s := by
    rw [card_image_of_injective _ (Pi.single_injective a), card_range]
  have := (le_rough q U (x := x) (s := S) rfl S1 SD (A := A) (fun v hv b => ?_) d (c := c) fun v hv => ?_).2 hc
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ q) this
    rw [cA, pS]
    have := mul_le_mul_of_nonneg_right (half_le_rate hs h) (show 0 ≤ (s : ℝ) * c by positivity)
    linarith
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
    have := mem_range.1 hk
    by_cases hab : b = a
    · subst hab; simpa [S] using this
    · simp [S, hab]
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
    exact defect k (mem_range.1 hk)

/-- The `-1` pattern on a set `W` of sites: the links in direction 2 with odd coordinate 1. -/
def pattern (W : Set (Site (P * D))) (e : Site (P * D) × Axis) : SU := by
  classical exact if e.2 = 2 ∧ Odd (e.1 1).val ∧ e.1 ∈ W then sg 1 else 1

theorem far_neg_one : far (g := Sanity.SU2) (sg 1) = 8 := by
  have h : qt (sg 1) = -1 := by rw [quat_sg]; simp
  have h2 : SO3.mat (sg 1) 1 1 = star (SO3.mat (sg 1) 0 0) ∧ SO3.mat (sg 1) 1 0 = -star (SO3.mat (sg 1) 0 1) := (sg 1).2
  have a0 := congrArg QuaternionAlgebra.re h
  have a1 := congrArg QuaternionAlgebra.imI h
  have a2 := congrArg QuaternionAlgebra.imJ h
  have a3 := congrArg QuaternionAlgebra.imK h
  simp [FluxReach.quat] at a0 a1 a2 a3
  have e : mtx (g := Sanity.SU2) (sg 1) = (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change SO3.mat (sg 1) = -1
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [h2, a0, a1, a2, a3]
  have e2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) - -1 = !![2, 0; 0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have e3 : far (g := Sanity.SU2) (sg 1) = ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) - -1‖ ^ 2 := by rw [← e]; rfl
  rw [e3, e2, Matrix.frobenius_norm_def]
  simp [Fin.sum_univ_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- **A sheet of the `-1` pattern.** `W` may be any set, for instance a sparse network of walls: only a piece with sides `s + 1` and `s` in
the directions 1 and 2 has to lie in it. -/
theorem rough_wall (q : ℕ) (W : Set (Site (P * D))) (x : Site (P * D)) {s : ℕ} (hs : 1 ≤ s) (h : s ^ 2 ≤ scales D)
    (inside : (x 1).val + s < (P * D : ℕ+).val)
    (sheet : ∀ i ≤ s, ∀ k < s, walk x ![0, i, k, 0] ∈ W) :
    (4 * (s : ℝ) ^ 2) ^ q ≤ rough (g := Sanity.SU2) q (cellOf P D x) (pattern W) := by
  classical
  let d : Directions := ⟨(1, 2), by decide⟩
  have hsD : s ≤ (D : ℕ) := le_of_le_scales ((Nat.le_self_pow two_ne_zero s).trans h)
  have pS : ∏ b, (![1, s, s, 1] : Axis → ℕ) b = s ^ 2 := by simp [Fin.prod_univ_four]; ring
  let f : ℕ × ℕ → Axis → ℕ := fun t => ![0, t.1, t.2, 0]
  have fi : Function.Injective f := fun t t' e => Prod.ext (congrFun e 1) (congrFun e 2)
  let A : Finset (Axis → ℕ) := (range s ×ˢ range s).image f
  have cA : #A = s * s := by rw [card_image_of_injective _ fi, card_product, card_range]
  have := (le_rough q (pattern W : Configuration Sanity.SU2 (P * D)) (x := x) (s := ![1, s, s, 1]) rfl
    (fun b => by fin_cases b <;> simp [hs]) (fun b => by have := D.pos; fin_cases b <;> simp [hsD] <;> exact this) (A := A)
    (fun v hv b => ?_) d (c := 8) fun v hv => ?_).2 (by norm_num)
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ q) this
    rw [cA, pS]
    have := mul_le_mul_of_nonneg_right (half_le_rate (Nat.one_le_pow _ _ hs) h) (show 0 ≤ ((s * s : ℕ) : ℝ) * 8 by positivity)
    refine le_trans (le_of_eq ?_) this
    push_cast; ring
  · obtain ⟨⟨i, k⟩, hk, rfl⟩ := mem_image.1 hv
    have := mem_product.1 hk
    have h1 := mem_range.1 this.1
    have h2 := mem_range.1 this.2
    fin_cases b
    · exact Nat.zero_lt_one
    · exact h1
    · exact h2
    · exact Nat.zero_lt_one
  · obtain ⟨⟨i, k⟩, hk, rfl⟩ := mem_image.1 hv
    have := mem_product.1 hk
    have h1 : i < s := mem_range.1 this.1
    have h2 : k < s := mem_range.1 this.2
    set y : Site (P * D) := walk x ![0, i, k, 0] with hy
    have y1 : (y 1).val = (x 1).val + i := by
      have : y 1 = (((x 1).val + i : ℕ) : ZMod (P * D : ℕ+).val) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]; rfl
      rw [this, ZMod.val_cast_of_lt (by omega)]
    have yy : (y + Pi.single 1 1 : Site (P * D)) = walk x ![0, i + 1, k, 0] := by
      rw [hy, walk_step]; congr 1; funext a; fin_cases a <;> rfl
    have y2 : ((y + Pi.single 1 1 : Site (P * D)) 1).val = (x 1).val + i + 1 := by
      have : (y + Pi.single 1 1 : Site (P * D)) 1 = (((x 1).val + (i + 1) : ℕ) : ZMod (P * D : ℕ+).val) := by
        rw [yy, Nat.cast_add, ZMod.natCast_zmod_val]; rfl
      rw [this, ZMod.val_cast_of_lt (by omega)]; omega
    have w1 : y ∈ W := sheet i h1.le k h2
    have w2 : (y + Pi.single 1 1 : Site (P * D)) ∈ W := by
      rw [yy]; exact sheet (i + 1) h1 k h2
    have key : plaquette (g := Sanity.SU2) (pattern W) y 1 2 = sg 1 := by
      have s2 : (sg 1)⁻¹ = sg 1 := by
        rw [inv_eq_iff_mul_eq_one, ← sg_add]; simp [sg, show (1 : ZMod 2) + 1 = 0 from rfl]
      have p1 : ∀ z : Site (P * D), pattern W (z, 1) = 1 := fun z => by simp [pattern]
      have p2 : ∀ z ∈ W, pattern W (z, 2) = if Odd (z 1).val then sg 1 else 1 := fun z hz => by simp [pattern, hz]
      unfold plaquette
      rw [p1, p1, p2 _ w1, p2 _ w2, y1, y2]
      rcases Nat.even_or_odd ((x 1).val + i) with e | o
      · rw [if_pos e.add_one, if_neg (Nat.not_odd_iff_even.2 e)]; simp
      · rw [if_neg (Nat.not_odd_iff_even.2 o.add_one), if_pos o, s2]; simp
    show (8 : ℝ) ≤ far (plaquette (g := Sanity.SU2) (pattern W) y 1 2)
    rw [key, far_neg_one]

end Seen
end YangMills.LocalBox.Roughness
