import MassGap.FluxSeedGap

/-! # Second reading of the box test for the flux class zero

**The mass gap is not proved.** Test models for `Twisted` and the seed inequality of `FluxSeedGap.lean`. No refutation was found.

* `twisted_one`, `seed_one`: one light state. The structure holds with error `0` and the defect is `0`. So the two inputs do not exclude each other in
  the abstract, and the factor `8` is right;
* `twisted_free`, `seed_free`: eight electric states of the same energy, as for `ℤ₂` at large `β`. The structure holds, every spectrum is flat above its
  lowest level, and the defect is `log 8`. So the seed fails, as it must, and it asks for more than a gap in each electric sector;
* `no_seed_of_persistent`: if the defect does not tend to zero on large boxes, no box passes the test. This is the case without a gap, for example a photon;
* `one_mem_class`: the trivial configuration is in the class zero. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FluxSeed.Referee
open Real Function

/-! ## One light state -/

/-- All classes are equal: one state of energy zero, seen in all twists. -/
def Zone (_ : Directions → ZMod 2) (_ : Axis → ℕ) : ℝ := 1 / 8

theorem twisted_one (lo hi : ℕ) : Twisted Zone 0 lo hi where
  nonneg _ _ := by norm_num [Zone]
  pos _ _ := by norm_num [Zone]
  symm _ _ := rfl
  spec _ _ _ _ _ := ⟨Unit, fun _ => 1, (), fun _ _ => 1, fun _ => zero_le_one, fun _ => le_rfl, zero_lt_one, fun _ _ => Summable.of_finite,
    fun _ => rfl, fun _ _ => Or.inl rfl, fun _ _ _ _ _ => by simp [Zone]⟩

theorem seed_one (L b c d : ℕ) : Syl.A4 (zeroClass Zone) L b c d = 0 := by
  simp [Syl.A4, Syl.Af, zeroClass, Zone]

/-! ## Eight light states -/

/-- Only the class zero has weight. -/
def Zfree (φ : Directions → ZMod 2) (_ : Axis → ℕ) : ℝ := open Classical in if φ = 0 then 1 else 0

/-- A sign for each element of `ZMod 2`. -/
def sg (x y : ZMod 2) : ℝ := if x = 1 ∧ y = 1 then -1 else 1

theorem sg_sum (y : ZMod 2) : ∑ x, sg x y = if y = 0 then 2 else 0 := by
  have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [this, Finset.sum_pair (by decide)]
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) y with h | h
  · subst h; norm_num [sg]
  · subst h; norm_num [sg]

theorem sg_prod {κ : Type} [Fintype κ] [DecidableEq κ] (k : κ → ZMod 2) :
    ∑ e : κ → ZMod 2, ∏ p, sg (e p) (k p) = ∏ p, if k p = 0 then (2 : ℝ) else 0 := by
  simp_rw [← sg_sum]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem sign_prod {κ : Type*} (s : Finset κ) (f : κ → ℝ) (h : ∀ i, f i = 1 ∨ f i = -1) : ∏ i ∈ s, f i = 1 ∨ ∏ i ∈ s, f i = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha]; rcases h a with h | h <;> rcases ih with i | i <;> simp [h, i]

instance (a : Axis) : DecidablePred (Through a) := fun p => by unfold Through; infer_instance

theorem card_through (a : Axis) : Fintype.card {p : Directions // Through a p} = 3 := by revert a; decide

theorem twisted_free {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) {lo hi : ℕ} (l1 : 1 ≤ lo) : Twisted Zfree ε lo hi where
  nonneg φ _ := by unfold Zfree; split_ifs <;> norm_num
  pos _ _ := by simp [Zfree]
  symm _ _ := rfl
  spec a φ s hφ _ := by
    classical
    let χ : (Directions → ZMod 2) → ({p : Directions // Through a p} → ZMod 2) → ℝ := fun k e => ∏ p, sg (e p) (k p.1)
    have χ0 : ∀ e, χ 0 e = 1 := fun e => Finset.prod_eq_one fun p _ => by simp [sg]
    have χs : ∀ k e, χ k e = 1 ∨ χ k e = -1 := fun k e => sign_prod _ _ fun p => by unfold sg; split_ifs <;> simp
    have orth : ∀ k : Directions → ZMod 2, (∀ p, ¬ Through a p → k p = 0) → ∑ e, χ k e = if k = 0 then 8 else 0 := fun k hk => by
      rw [show ∑ e, χ k e = _ from sg_prod fun p : {p : Directions // Through a p} => k p.1]
      split_ifs with h
      · simp [h, card_through]; norm_num
      · obtain ⟨p, hp⟩ := Function.ne_iff.1 h
        have t : Through a p := by by_contra n; exact hp (hk p n)
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨p, t⟩) (if_neg hp)
    by_cases h : φ = 0
    · refine ⟨_, fun _ => 1, 0, χ, fun _ => zero_le_one, fun _ => le_rfl, zero_lt_one, fun _ _ => Summable.of_finite, χ0, χs, fun k hk t _ _ => ?_⟩
      have : 8 * Zfree (φ + k) (update s a t) - ∑' i, χ k i * 1 ^ t = 0 := by
        simp only [one_pow, mul_one, tsum_fintype, h, zero_add, orth k hk, Zfree]; split_ifs <;> norm_num
      rw [this, abs_zero]; simp [Zfree]; positivity
    · refine ⟨Unit, fun _ => ε, (), fun _ _ => 1, fun _ => ε0.le, fun _ => le_rfl, ε0, fun _ _ => Summable.of_finite, fun _ => rfl, fun _ _ => Or.inl rfl,
        fun k hk t t1 _ => ?_⟩
      have ne : φ + k ≠ 0 := fun e => h (by
        funext p
        by_cases hp : Through a p
        · exact hφ p hp
        · have := congrFun e p
          simpa [hk p hp] using this)
      have : ε ^ t ≤ ε := pow_le_of_le_one ε0.le ε1 (by omega)
      have p0 := pow_nonneg ε0.le t
      simp [Zfree, ne, abs_of_nonneg p0]; linarith

theorem defect_free (L b c d : ℕ) : Syl.A4 (zeroClass Zfree) L b c d = log 8 := by
  simp [Syl.A4, Syl.Af, zeroClass, Zfree]; ring

/-- **The seed fails for eight light states.** -/
theorem seed_free (L b c d : ℕ) : ¬ Syl.A4 (zeroClass Zfree) L b c d ≤ 0.05 := by
  rw [defect_free, not_le]
  have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 8 by norm_num)
  norm_num at this ⊢; linarith

/-! ## No gap -/

/-- **A defect that does not vanish on large boxes excludes every seed.** -/
theorem no_seed_of_persistent {W : ℕ → ℕ → ℕ → ℕ → ℝ} {lo : ℕ} (h : ∀ hi, Near W 0 lo hi) {c : ℝ} (c0 : 0 < c)
    (low : ∀ S₀ : ℕ, ∃ S, S₀ ≤ S ∧ c ≤ Syl.A4 W S (2 * S) (2 * S) (2 * S)) {L : ℕ} (hL : 256 ≤ L) (lL : lo ≤ L) :
    ¬ Syl.A4 W L (2 * L) (2 * L) (2 * L) ≤ 0.05 := by
  intro seed
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨n, hn⟩ := exists_nat_gt (100 * L * (2 / c))
  obtain ⟨S, hS, low⟩ := low (max n L)
  have b := defect_le (h (2 * S)) le_rfl hL lL (by unfold Small; simpa using (exp_pos _).le) seed (S := S) (b := 2 * S) (c := 2 * S) (d := 2 * S)
    ((le_max_right _ _).trans hS) le_rfl (by omega) le_rfl (by omega) le_rfl (by omega) le_rfl
  have nS : (n : ℝ) ≤ S := by exact_mod_cast (le_max_left _ _).trans hS
  have x : 2 / c < (S : ℝ) / (100 * L) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have x0 : 0 < (S : ℝ) / (100 * L) := lt_trans (by positivity) x
  have e : exp (-((S : ℝ) / (100 * L))) < c / 2 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by positivity), inv_div]
    linarith [add_one_le_exp ((S : ℝ) / (100 * L))]
  linarith

/-! ## The class zero -/

/-- The trivial configuration has flux zero, for every length of the lines. -/
theorem one_mem_class {g : GaugeGroup} (κ : LocalBox.DoubleCover g) (r : ℕ) (L : Axis → ℕ+) : (1 : BoxConfiguration g L) ∈ classSet κ r 0 := by
  refine ⟨fun _ => 1, fun e => map_one _, ?_⟩
  have none : ∀ p, p ∉ wrong (L := L) 0 fun _ => 1 := fun p hp => by
    simp [wrong, sheet, liftPlaq] at hp
    have : (0 : ℝ) ≤ (Sanity.SU2.n : ℝ) := Nat.cast_nonneg _
    linarith
  intro a b h i
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, ⟨h, -⟩, -⟩
  · simp [h]
  · exact absurd h (none a)

end YangMills.FluxSeed.Referee

#print axioms YangMills.FluxSeed.Referee.twisted_one
#print axioms YangMills.FluxSeed.Referee.twisted_free
#print axioms YangMills.FluxSeed.Referee.seed_free
#print axioms YangMills.FluxSeed.Referee.no_seed_of_persistent
#print axioms YangMills.FluxSeed.Referee.one_mem_class
