import MassGap.CoverSeedAll
import MassGap.FluxSeedReferee

/-! # Second reading of the box test for a general finite central cover

**The mass gap is not proved.** Tests of `Twisted`, `Seed` and `classSet` in `CoverSeedTwist.lean` and `CoverSeedGap.lean`, for a flux group `A` that need not be `ℤ₂` nor cyclic. No refutation was found.

* `flux_unique`: the classes are well defined where they should be. If one configuration has a lift without wrong plaquettes for `φ` and one for `φ'`, then `φ = φ'`. This tests the radius (a sixth of the
  separation), the signs of the plaquette and the sheet, for every cover;
* `cube_sum`: six plaquettes that are not wrong determine the sum around a cube;
* `one_mem_class`: the trivial configuration is in the class zero;
* `twisted_free`, `not_seed_free`: `|A|³` electric states of the same energy. The structure holds with characters, the defect is `3 log |A|`, and the seed fails for every nontrivial `A`;
* `seed_const`: one light state passes the seed for every `A`, so the number `0.05` does not become harder with `|A|`;
* `not_twisted_chiral`: weights that tell an electric flux from its opposite are excluded. A strip rule that is even and not odd gives such weights. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.CoverSeed.Referee
open Real Function Filter
open FluxSeed (Through Short)

/-! ## Models -/

section Models
variable {A : Type} [AddCommGroup A] [Fintype A]

/-- Only the class zero has weight. -/
def Zfree (φ : Directions → A) (_ : Axis → ℕ) : ℝ := open Classical in if φ = 0 then 1 else 0

/-- The part of a flux in the planes through `a`. -/
def restr (A : Type) [AddCommGroup A] (a : Axis) : (Directions → A) →+ ({p : Directions // Through a p} → A) where
  toFun k p := k p.1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem twisted_free {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) {lo hi : ℕ} (l1 : 1 ≤ lo) : Twisted (Zfree (A := A)) ε lo hi where
  nonneg φ _ := by unfold Zfree; split_ifs <;> norm_num
  pos _ _ := by simp [Zfree]
  symm _ _ := rfl
  spec a φ s hφ _ := by
    classical
    have orth : ∀ k : Directions → A, (∀ p, ¬ Through a p → k p = 0) →
        ∑ ψ : AddChar ({p : Directions // Through a p} → A) ℂ, ψ (restr A a k) = if k = 0 then ((wgt A : ℝ) : ℂ) else 0 := fun k hk => by
      rw [AddChar.sum_apply_eq_ite]
      have e : restr A a k = 0 ↔ k = 0 := ⟨fun h => funext fun p => by
        by_cases hp : Through a p
        · exact congrFun h ⟨p, hp⟩
        · exact hk p hp, fun h => by rw [h, map_zero]⟩
      simp only [e, Fintype.card_fun, FluxSeed.Referee.card_through, wgt]
      push_cast; rfl
    by_cases h : φ = 0
    · refine ⟨AddChar ({p : Directions // Through a p} → A) ℂ, fun _ => 1, 0, fun ψ => ψ.compAddMonoidHom (restr A a), fun _ => zero_le_one, fun _ => le_rfl,
        zero_lt_one, fun _ _ => Summable.of_finite, fun k hk t _ _ => ?_⟩
      have : ((wgt A * Zfree (φ + k) (update s a t) : ℝ) : ℂ) -
          ∑' ψ : AddChar ({p : Directions // Through a p} → A) ℂ, (ψ.compAddMonoidHom (restr A a)) k * (((1 : ℝ) ^ t : ℝ) : ℂ) = 0 := by
        simp only [one_pow, Complex.ofReal_one, mul_one, tsum_fintype, AddChar.compAddMonoidHom_apply, h, zero_add, orth k hk, Zfree]
        split_ifs <;> simp
      rw [this, norm_zero]
      have := wgt_pos (A := A)
      simp [Zfree]; positivity
    · have w1 : 1 ≤ wgt A := one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := A))
      refine ⟨Unit, fun _ => ε, (), fun _ => 1, fun _ => ε0.le, fun _ => le_rfl, ε0, fun _ _ => Summable.of_finite, fun k hk t t1 _ => ?_⟩
      have ne : φ + k ≠ 0 := fun e => h (by
        funext p
        by_cases hp : Through a p
        · exact hφ p hp
        · have := congrFun e p
          simpa [hk p hp] using this)
      have : ε ^ t ≤ ε := pow_le_of_le_one ε0.le ε1 (by omega)
      have p0 := pow_nonneg ε0.le t
      simp [Zfree, ne, abs_of_pos ε0]; nlinarith

theorem defect_free (L b c d : ℕ) : Syl.A4 (zeroClass (Zfree (A := A))) L b c d = 3 * log (Fintype.card A) := by
  simp [Syl.A4, Syl.Af, zeroClass, Zfree, wgt]; ring

/-- **Equal electric states never pass**, for any nontrivial group of fluxes, in any family. -/
theorem not_seed_free [Nontrivial A] {g : GaugeGroup} (C : WilsonFamily g) : ¬ Seed C fun _ _ => Zfree (A := A) := by
  rintro ⟨K, h⟩
  obtain ⟨p, hp⟩ := h.exists
  obtain ⟨N, L, -, -, -, h⟩ := hp.exists
  rw [defect_free] at h
  have c2 : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.one_lt_card (α := A)
  have := log_le_log (by norm_num) c2
  have := log_two_gt_d9
  linarith

/-- **One light state passes for every group of fluxes**, with `K = 1` and defect zero. -/
theorem seed_const {g : GaugeGroup} (C : WilsonFamily g) : Seed C fun _ _ (_ : Directions → A) _ => (wgt A)⁻¹ := by
  refine ⟨1, Eventually.of_forall fun p => Eventually.frequently ?_⟩
  filter_upwards [C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256] with N hN
  refine ⟨C.denominator N, hN, le_rfl, by simp, ?_⟩
  simp [Syl.A4, Syl.Af, zeroClass, mul_inv_cancel₀ (wgt_pos (A := A)).ne']
  norm_num

/-- **A flux and its opposite.** Weights that see the flux `k₀` and not `-k₀` do not have the structure. One slice with the strip value `c = c₀`, unchanged under reflection, gives such weights. -/
theorem not_twisted_chiral (a : Axis) {k₀ : Directions → A} (hk : ∀ p, ¬ Through a p → k₀ p = 0) (h0 : k₀ ≠ 0) (h2 : -k₀ ≠ k₀) {ε : ℝ} (hε : ε < 1 / 2) {lo hi : ℕ}
    (l2 : 2 ≤ lo) (lh : lo ≤ hi) : ¬ Twisted (fun (φ : Directions → A) _ => open Classical in if φ = 0 ∨ φ = k₀ then (1 : ℝ) else 0) ε lo hi := fun h => by
  have := h.flip a 0 k₀ l2 (fun _ _ => rfl) hk (s := fun _ => lo) fun _ => ⟨le_rfl, lh⟩
  simp [h0, h2] at this
  linarith

end Models

/-! ## The classes of a cover -/

section Classes
attribute [local instance] FluxCover.imageMetric
open FluxCover
variable {g : GaugeGroup} (κ : YangMills.FluxCover g) {L : Axis → ℕ+}

/-- The signed sum of a function on links around a plaquette. -/
def bd {A : Type} [AddCommGroup A] (l : BoxSite L × Axis → A) (p : BoxSite L × Directions) : A :=
  l (p.1, p.2.val.1) + (l (p.1 + Pi.single p.2.val.1 1, p.2.val.2) + (-l (p.1 + Pi.single p.2.val.2 1, p.2.val.1) + -l (p.1, p.2.val.2)))

/-- A change of the lift moves a plaquette by the signed sum. -/
theorem liftPlaq_twist (u : BoxSite L × Axis → κ.H.image) (l : BoxSite L × Axis → κ.Z) (p : BoxSite L × Directions) :
    liftPlaq κ (fun e => κ.ι (l e) * u e) p = κ.ι (bd l p) * liftPlaq κ u p := by
  have c : ∀ (v) (z : κ.Z), Commute v (κ.ι z) := fun v z => (κ.central z v).symm
  have i : ∀ z v, (κ.ι z * v)⁻¹ = κ.ι (-z) * v⁻¹ := fun z v => by rw [mul_inv_rev, ← ι_neg, (c _ _).eq]
  unfold liftPlaq bd
  simp only [i]
  rw [(c _ _).mul_mul_mul_comm, ← κ.ι_add, (c _ _).mul_mul_mul_comm, ← κ.ι_add, (c _ _).mul_mul_mul_comm, ← κ.ι_add]

/-- Two lifts differ by central elements. -/
theorem exists_twist {u v : BoxSite L × Axis → κ.H.image} (h : ∀ e, κ.π (u e) = κ.π (v e)) : ∃ l : BoxSite L × Axis → κ.Z, v = fun e => κ.ι (l e) * u e := by
  have : ∀ e, ∃ z, κ.ι z = v e * (u e)⁻¹ := fun e => (κ.kernel _).1 (by rw [map_mul, map_inv, h e, mul_inv_cancel])
  choose l hl using this
  exact ⟨l, funext fun e => by rw [hl, inv_mul_cancel_right]⟩

/-- The signed sums cancel over a plane of direction `q`. -/
theorem sum_bd {A : Type} [AddCommGroup A] (l : BoxSite L × Axis → A) (q : Directions) :
    open Classical in ∑ x : BoxSite L, (if ∀ k, k ≠ q.val.1 → k ≠ q.val.2 → x k = 0 then bd l (x, q) else 0) = 0 := by
  classical
  let S : BoxSite L → Prop := fun x => ∀ k, k ≠ q.val.1 → k ≠ q.val.2 → x k = 0
  have inv : ∀ i, (i = q.val.1 ∨ i = q.val.2) → ∀ x : BoxSite L, S (x + Pi.single i 1) ↔ S x := fun i hi x => by
    refine forall_congr' fun k => forall_congr' fun h1 => forall_congr' fun h2 => ?_
    have : k ≠ i := by rintro rfl; rcases hi with h | h; exacts [h1 h, h2 h]
    simp [this]
  have sh : ∀ i, (i = q.val.1 ∨ i = q.val.2) → ∀ f : BoxSite L → A, ∑ x, (if S x then f (x + Pi.single i 1) else 0) = ∑ x, if S x then f x else 0 := fun i hi f => by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : BoxSite L)) fun x => if S x then f x else 0]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, inv i hi]
  have e : ∀ x, (if S x then bd l (x, q) else 0) = (if S x then l (x, q.val.1) else 0) + ((if S x then l (x + Pi.single q.val.1 1, q.val.2) else 0) +
      (-(if S x then l (x + Pi.single q.val.2 1, q.val.1) else 0) + -(if S x then l (x, q.val.2) else 0))) := fun x => by
    split_ifs <;> simp [bd]
  change ∑ x, (if S x then bd l (x, q) else 0) = 0
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [sh _ (Or.inl rfl) fun x => l (x, q.val.2), sh _ (Or.inr rfl) fun x => l (x, q.val.1)]
  abel

/-- The sheet meets a plane of direction `q` in one plaquette. -/
theorem sum_sheet {A : Type} [AddCommGroup A] (φ : Directions → A) (q : Directions) :
    open Classical in ∑ x : BoxSite L, (if ∀ k, k ≠ q.val.1 → k ≠ q.val.2 → x k = 0 then sheet φ (x, q) else 0) = φ q := by
  classical
  rw [Finset.sum_eq_single (0 : BoxSite L)]
  · simp [sheet]
  · intro x _ hx
    split_ifs with h
    · unfold sheet
      rw [if_neg]
      rintro ⟨h1, h2⟩
      refine hx (funext fun k => ?_)
      by_cases k1 : k = q.val.1
      · rw [k1]; exact h1
      · by_cases k2 : k = q.val.2
        · rw [k2]; exact h2
        · exact h k k1 k2
    · rfl
  · simp

/-- **The flux is unique where no plaquette is wrong**, for every cover and every torus. -/
theorem flux_unique {φ φ' : Directions → κ.Z} {u v : BoxSite L × Axis → κ.H.image} (h : ∀ e, κ.π (u e) = κ.π (v e))
    (hu : wrong κ φ u = ∅) (hv : wrong κ φ' v = ∅) : φ = φ' := by
  classical
  obtain ⟨l, rfl⟩ := exists_twist κ h
  have near : ∀ {ψ : Directions → κ.Z} {w : BoxSite L × Axis → κ.H.image}, wrong κ ψ w = ∅ → ∀ p, dist (liftPlaq κ w p) (κ.ι (sheet ψ p)) < sep κ / 6 := fun hw p => by
    by_contra n
    exact (Set.eq_empty_iff_forall_notMem.1 hw p) (not_lt.1 n)
  have key : ∀ p, bd l p + sheet φ p = sheet φ' p := fun p => by
    refine sep_eq κ ?_
    have a := near hu p
    have b := near hv p
    rw [liftPlaq_twist] at b
    rw [← dist_ι_mul κ (bd l p), ← κ.ι_add] at a
    have := dist_triangle_left (κ.ι (bd l p + sheet φ p)) (κ.ι (sheet φ' p)) (κ.ι (bd l p) * liftPlaq κ u p)
    have := sep_pos κ
    linarith
  funext q
  have e := sum_sheet (L := L) φ' q
  have : ∀ x : BoxSite L, (if ∀ k, k ≠ q.val.1 → k ≠ q.val.2 → x k = 0 then sheet φ' (x, q) else 0) =
      (if ∀ k, k ≠ q.val.1 → k ≠ q.val.2 → x k = 0 then bd l (x, q) else 0) + if ∀ k, k ≠ q.val.1 → k ≠ q.val.2 → x k = 0 then sheet φ (x, q) else 0 := fun x => by
    rw [← key]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_add_distrib, sum_bd, sum_sheet, zero_add] at e
  exact e

/-- **Six plaquettes that are not wrong determine the sum around a cube.** -/
theorem cube_sum {x : Fin 6 → κ.H.image} {z : Fin 6 → κ.Z} (h : ∀ i, dist (x i) (κ.ι (z i)) < sep κ / 6) (one : x 0 * x 1 * x 2 * x 3 * x 4 * x 5 = 1) :
    z 0 + z 1 + z 2 + z 3 + z 4 + z 5 = 0 := by
  refine sep_eq κ ?_
  rw [ι_zero, ← one]
  simp only [κ.ι_add]
  have m : ∀ a b c d : κ.H.image, dist (a * b) (c * d) ≤ dist a c + dist b d := fun a b c d =>
    (dist_triangle _ (c * b) _).trans (by rw [dist_mul_right, dist_mul_left])
  have := m (κ.ι (z 0) * κ.ι (z 1) * κ.ι (z 2) * κ.ι (z 3) * κ.ι (z 4)) (κ.ι (z 5)) (x 0 * x 1 * x 2 * x 3 * x 4) (x 5)
  have := m (κ.ι (z 0) * κ.ι (z 1) * κ.ι (z 2) * κ.ι (z 3)) (κ.ι (z 4)) (x 0 * x 1 * x 2 * x 3) (x 4)
  have := m (κ.ι (z 0) * κ.ι (z 1) * κ.ι (z 2)) (κ.ι (z 3)) (x 0 * x 1 * x 2) (x 3)
  have := m (κ.ι (z 0) * κ.ι (z 1)) (κ.ι (z 2)) (x 0 * x 1) (x 2)
  have := m (κ.ι (z 0)) (κ.ι (z 1)) (x 0) (x 1)
  have k : ∀ i, dist (κ.ι (z i)) (x i) < sep κ / 6 := fun i => by rw [dist_comm]; exact h i
  linarith [k 0, k 1, k 2, k 3, k 4, k 5, sep_pos κ]

/-- The trivial configuration has flux zero, for every length of the lines. -/
theorem one_mem_class (r : ℕ) : (1 : BoxConfiguration g L) ∈ classSet κ r 0 := by
  refine ⟨fun _ => 1, fun e => map_one _, ?_⟩
  have none : ∀ p, p ∉ wrong (L := L) κ 0 fun _ => 1 := fun p hp => by
    have s0 := sep_pos κ
    simp [wrong, sheet, liftPlaq, ι_zero] at hp
    linarith
  intro a b h i
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, ⟨h, -⟩, -⟩
  · simp [h]
  · exact absurd h (none a)

end Classes

end YangMills.CoverSeed.Referee

#print axioms YangMills.CoverSeed.Referee.twisted_free
#print axioms YangMills.CoverSeed.Referee.not_seed_free
#print axioms YangMills.CoverSeed.Referee.seed_const
#print axioms YangMills.CoverSeed.Referee.not_twisted_chiral
#print axioms YangMills.CoverSeed.Referee.flux_unique
#print axioms YangMills.CoverSeed.Referee.cube_sum
#print axioms YangMills.CoverSeed.Referee.one_mem_class
