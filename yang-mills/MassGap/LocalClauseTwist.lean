import ChallengeSpec

/-! # Local fields do not see a twist by the centre

**The mass gap is not proved.** `twist i c z U` multiplies the links in direction `i` that start on the hyperplane `x i = c` by a central element `z`. These maps are the symmetries whose characters are the
electric fluxes of a periodic torus.

* `energy_twist`: the Wilson energy does not change;
* `insertion_twist`: an insertion of a regular family does not change, if the torus is longer than its stencil. Only `invariant` and `localSupport` of `WilsonRegularity` are used. So the insertions
  respect the electric sectors. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.LocalClause
open Function

variable {g : GaugeGroup}

/-- The links in direction `i` that start on the hyperplane `x i = c` get the factor `z`. -/
def twist {l : ℕ+} (i : Axis) (c : ZMod l.val) (z : g.image) (U : Configuration g l) : Configuration g l := fun e => (if e.2 = i ∧ e.1 i = c then z else 1) * U e

theorem cancel_first {G : Type*} [Group G] {z : G} (hz : ∀ a, z * a = a * z) (p q r s : G) : z * p * (q * ((z * r)⁻¹ * s⁻¹)) = p * (q * (r⁻¹ * s⁻¹)) := by
  have zi : ∀ y, z⁻¹ * y = y * z⁻¹ := fun y => by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hz, mul_inv_cancel_right]
  calc _ = z * (p * (q * (r⁻¹ * (z⁻¹ * s⁻¹)))) := by simp only [mul_inv_rev, mul_assoc]
    _ = z * (p * (q * (r⁻¹ * s⁻¹)) * z⁻¹) := by rw [zi]; simp only [mul_assoc]
    _ = _ := by rw [← mul_assoc, hz, mul_inv_cancel_right]

theorem cancel_second {G : Type*} [Group G] {z : G} (hz : ∀ a, z * a = a * z) (p q r s : G) : p * (z * q * (r⁻¹ * (z * s)⁻¹)) = p * (q * (r⁻¹ * s⁻¹)) := by
  calc _ = p * (z * (q * (r⁻¹ * s⁻¹)) * z⁻¹) := by simp only [mul_inv_rev, mul_assoc]
    _ = _ := by rw [hz, mul_inv_cancel_right]

/-- Casts of small integers determine them. -/
theorem small_cast {n : ℕ} [NeZero n] {R : ℕ} (hR : 2 * R + 2 < n) {k k' : ℤ} (hk : k.natAbs ≤ R + 1) (hk' : k'.natAbs ≤ R + 1) (h : (k : ZMod n) = k') : k = k' := by
  have cast : ∀ k : ℤ, k.natAbs ≤ R + 1 → (k : ZMod n).valMinAbs = k := fun k hk => by
    rw [ZMod.valMinAbs_spec]; exact ⟨rfl, by constructor <;> omega⟩
  rw [← cast k hk, h, cast k' hk']

theorem small_step {n : ℕ} [NeZero n] {R : ℕ} (hR : 2 * R + 2 < n) {k k' : ℤ} (hk : k.natAbs ≤ R) (hk' : k'.natAbs ≤ R) {x y : ZMod n} (h : y = k + x) (h' : y + 1 = k' + x) : k' = k + 1 := by
  refine small_cast hR (by omega) (by omega) ?_
  have : (k' : ZMod n) = y + 1 - x := by rw [h']; ring
  rw [this, h]; push_cast; ring

theorem plaquette_twist {l : ℕ+} (i : Axis) (c : ZMod l.val) {z : g.image} (hz : ∀ a, z * a = a * z) (U : Configuration g l) (x : Site l) {a b : Axis} (hab : a ≠ b) :
    plaquette (twist i c z U) x a b = plaquette U x a b := by
  unfold plaquette twist
  by_cases ha : a = i
  · subst ha
    have hb : b ≠ a := hab.symm
    have e : (x + Pi.single b 1 : Site l) a = x a := by simp [Pi.single_eq_of_ne hab]
    by_cases hc : x a = c
    · simpa [hb, hc, e] using cancel_first hz (U (x, a)) (U (x + Pi.single a 1, b)) (U (x + Pi.single b 1, a)) (U (x, b))
    · simp [hb, hc, e]
  · by_cases hb : b = i
    · subst hb
      have e : (x + Pi.single a 1 : Site l) b = x b := by simp [Pi.single_eq_of_ne hab.symm]
      by_cases hc : x b = c
      · simpa [ha, hc, e] using cancel_second hz (U (x, a)) (U (x + Pi.single a 1, b)) (U (x + Pi.single b 1, a)) (U (x, b))
      · simp [ha, hc, e]
    · simp [ha, hb]

theorem energy_twist {l : ℕ+} (i : Axis) (c : ZMod l.val) {z : g.image} (hz : ∀ a, z * a = a * z) (U : Configuration g l) : wilsonEnergy (twist i c z U) = wilsonEnergy U := by
  unfold wilsonEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [plaquette_twist i c hz U p.1 p.2.2.ne]

/-- **A local gauge invariant insertion does not see the twist.** -/
theorem insertion_twist {C : WilsonFamily g} (reg : WilsonRegularity C) (v : C.Token) : ∃ R : ℕ, ∀ N p, 2 * R + 2 < (C.period p * C.denominator N : ℕ+).val →
    ∀ (x : Site (C.period p * C.denominator N)) (i : Axis) (c : ZMod (C.period p * C.denominator N : ℕ+).val) (z : g.image), (∀ a, z * a = a * z) → ∀ U,
      C.insertion N p v x (twist i c z U) = C.insertion N p v x U := by
  classical
  obtain ⟨st, hst⟩ := reg.localSupport v
  refine ⟨st.sup fun z => Finset.univ.sup fun i => (z i).natAbs, fun N p hR x i c z hz U => ?_⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = st.sup fun z : Axis → ℤ => Finset.univ.sup fun i => (z i).natAbs := ⟨_, rfl⟩
  rw [← hR'] at hR
  haveI : NeZero (C.period p * C.denominator N : ℕ+).val := ⟨(C.period p * C.denominator N : ℕ+).ne_zero⟩
  -- the distance from `x` in direction `i`
  let d : ZMod (C.period p * C.denominator N : ℕ+).val → ℤ := fun y => (y - x i).valMinAbs
  let t : Site (C.period p * C.denominator N) → g.image := fun y => if d (y i) ≤ d c then z else 1
  have cast : ∀ k : ℤ, k.natAbs ≤ R + 1 → ((k : ZMod (C.period p * C.denominator N : ℕ+).val)).valMinAbs = k := fun k hk => by
    rw [ZMod.valMinAbs_spec]
    exact ⟨rfl, by constructor <;> omega⟩
  have near : ∀ y ∈ st.image (fun z => (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x), ∃ k : ℤ, k.natAbs ≤ R ∧ y i = k + x i := fun y hy => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨k i, ?_, rfl⟩
    rw [hR']
    exact (Finset.le_sup (f := fun i => (k i).natAbs) (Finset.mem_univ i)).trans (Finset.le_sup (f := fun z : Axis → ℤ => Finset.univ.sup fun i => (z i).natAbs) hk)
  rw [← reg.invariant N p v x t U]
  refine hst N p x _ _ fun e h1 h2 => ?_
  obtain ⟨k, hk, ek⟩ := near _ h1
  obtain ⟨k', hk', ek'⟩ := near _ h2
  have d1 : d (e.1 i) = k := by show (e.1 i - x i).valMinAbs = k; rw [ek, add_sub_cancel_right]; exact cast k (by omega)
  have d2 : d ((e.1 + Pi.single e.2 1 : Site _) i) = k' := by show ((e.1 + Pi.single e.2 1 : Site _) i - x i).valMinAbs = k'; rw [ek', add_sub_cancel_right]; exact cast k' (by omega)
  show (if e.2 = i ∧ e.1 i = c then z else 1) * U e = (if d (e.1 i) ≤ d c then z else 1) * U e * (if d ((e.1 + Pi.single e.2 1 : Site _) i) ≤ d c then z else 1)⁻¹
  rw [d1, d2]
  by_cases he : e.2 = i
  · have kk : k' = k + 1 := by
      have a : (e.1 + Pi.single e.2 1 : Site _) i = e.1 i + 1 := by rw [Pi.add_apply, he, Pi.single_eq_same]
      exact small_step hR hk hk' ek (a.symm.trans ek')
    have hc : e.1 i = c ↔ k = d c := by
      rw [← d1]
      exact ⟨fun h => by rw [h], fun h => sub_left_injective (ZMod.injective_valMinAbs h)⟩
    subst kk
    by_cases h : k = d c
    · rw [if_pos ⟨he, hc.2 h⟩, if_pos h.le, if_neg (by omega)]; simp
    · rw [if_neg (fun a => h (hc.1 a.2))]
      by_cases h' : k ≤ d c
      · rw [if_pos h', if_pos (by omega), one_mul, hz, mul_inv_cancel_right]
      · rw [if_neg h', if_neg (by omega)]; simp
  · have kk : k' = k := by
      have a : (e.1 + Pi.single e.2 1 : Site _) i = e.1 i := by rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm he), add_zero]
      rw [← d1, ← d2, a]
    subst kk
    rw [if_neg (fun a => he a.1), one_mul]
    split_ifs
    · rw [hz, mul_inv_cancel_right]
    · simp

end YangMills.LocalClause

#print axioms YangMills.LocalClause.energy_twist
#print axioms YangMills.LocalClause.insertion_twist
