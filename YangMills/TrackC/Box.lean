import YangMills.TrackC.GaugeFix
import DobSlab

/-!
# Track C: box around a plaquette in the torus, and the row sum `12 tanh β`

* `boxC`: coordinates on `RTorus (2L) S` in which the reference site sits at `(R, R, R, R)`.
* `sum_fixCoef_le`: after gauge fixing, a link inside the box has total influence `≤ 12 tanh β`
  (the vendor's `Dob.Geom.sum_coef_le` has `18 β`).
* `slab_invariant`: the slab copy of the short torus is invariant under the kernels inside the
  slab. Extracted from `Dob.Slab.plaq_compare` (vendor, MIT, José Cláudio da Silva Junior).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Function
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackC

open Dob Dob.Wilson Dob.Geom Dob.Slab

variable {d : ℕ} {G : UGroup d}

section Coordinates

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem val_add_one_wrap {m : ℕ} [NeZero m] (a : ZMod m) (h : ¬ a.val + 1 < m) :
    (a + 1).val = 0 := by
  have hv := ZMod.val_lt a
  have e : a.val + 1 = m := by omega
  rw [← ZMod.natCast_zmod_val a, ← Nat.cast_one, ← Nat.cast_add, e, ZMod.natCast_self,
    ZMod.val_zero]

/-- Coordinates centred so that `x₀` sits at `(R, R, R, R)`. -/
def boxC (x₀ : RTorus T S) (R : ℕ) : Coord (RTorus T S) where
  c := Fin.cases (fun x => (x.1 - x₀.1 + (R : ZMod T)).val)
    (fun k x => (x.2 k - x₀.2 k + (R : ZMod (S k))).val)
  sz := Fin.cases T S
  step := by
    intro μ x h
    induction μ using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero, rt_shift_zero] at h ⊢
      rw [show x.1 + 1 - x₀.1 + (R : ZMod T) = (x.1 - x₀.1 + R) + 1 by ring]
      exact val_add_one_eq _ h
    | succ k =>
      simp only [Fin.cases_succ, rt_shift_succ, sshift, if_true] at h ⊢
      rw [show x.2 k + 1 - x₀.2 k + (R : ZMod (S k)) = (x.2 k - x₀.2 k + R) + 1 by ring]
      exact val_add_one_eq _ h
  wrap := by
    intro μ x h
    induction μ using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero, rt_shift_zero] at h ⊢
      rw [show x.1 + 1 - x₀.1 + (R : ZMod T) = (x.1 - x₀.1 + R) + 1 by ring]
      exact val_add_one_wrap _ h
    | succ k =>
      simp only [Fin.cases_succ, rt_shift_succ, sshift, if_true] at h ⊢
      rw [show x.2 k + 1 - x₀.2 k + (R : ZMod (S k)) = (x.2 k - x₀.2 k + R) + 1 by ring]
      exact val_add_one_wrap _ h
  other := by
    intro μ ν x h
    induction μ using Fin.cases with
    | zero =>
      induction ν using Fin.cases with
      | zero => exact absurd rfl h
      | succ k => simp only [Fin.cases_zero, rt_shift_succ]
    | succ k =>
      induction ν using Fin.cases with
      | zero => simp only [Fin.cases_succ, rt_shift_zero]
      | succ l =>
        have hkl : k ≠ l := fun e => h (congrArg Fin.succ e)
        simp only [Fin.cases_succ, rt_shift_succ, sshift, if_neg hkl, add_zero]
  inj := rt_shift_inj
  surj := rt_shift_surj

theorem boxC_center (x₀ : RTorus T S) {R : ℕ} (hT : R < T) (hS : ∀ k, R < S k) (μ : Fin 4) :
    (boxC x₀ R).c μ x₀ = R := by
  induction μ using Fin.cases with
  | zero =>
    show (x₀.1 - x₀.1 + (R : ZMod T)).val = R
    rw [sub_self, zero_add]; exact ZMod.val_cast_of_lt hT
  | succ k =>
    show (x₀.2 k - x₀.2 k + (R : ZMod (S k))).val = R
    rw [sub_self, zero_add]; exact ZMod.val_cast_of_lt (hS k)

end Coordinates

section Generic

variable {Site : Type*} [Lattice4D Site] [DecidableEq Site] (C : Coord Site)

/-- A link of `p` has the coordinates of `p.site`, up to one unit step. -/
theorem coord_of_mem {p : Plaquette Site} {ℓ : Link Site} (h : ℓ ∈ plaqSupp p) (μ : Fin 4) :
    C.c μ ℓ.site = C.c μ p.site ∨
      (C.c μ p.site + 1 < C.sz μ ∧ C.c μ ℓ.site = C.c μ p.site + 1) ∨
      (¬ C.c μ p.site + 1 < C.sz μ ∧ C.c μ ℓ.site = 0) := by
  have key : ∀ ν, C.c μ (Lattice4D.shift p.site ν) = C.c μ p.site ∨
      (C.c μ p.site + 1 < C.sz μ ∧ C.c μ (Lattice4D.shift p.site ν) = C.c μ p.site + 1) ∨
      (¬ C.c μ p.site + 1 < C.sz μ ∧ C.c μ (Lattice4D.shift p.site ν) = 0) := by
    intro ν
    by_cases hν : μ = ν
    · subst hν
      by_cases h : C.c μ p.site + 1 < C.sz μ
      · exact Or.inr (Or.inl ⟨h, C.step _ _ h⟩)
      · exact Or.inr (Or.inr ⟨h, C.wrap _ _ h⟩)
    · exact Or.inl (C.other _ _ _ hν)
  rw [mem_plaqSupp] at h
  rcases h with h | h | h | h <;> subst h
  · exact Or.inl rfl
  · exact key _
  · exact key _
  · exact Or.inl rfl

/-- Links inside the box of radius `R`, off its boundary. -/
def Inside (R : ℕ) (ℓ : Link Site) : Prop := ∀ μ, 1 ≤ C.c μ ℓ.site ∧ C.c μ ℓ.site ≤ 2 * R - 1

theorem inside_plaq {R : ℕ} (hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ) {p : Plaquette Site}
    {i : Link Site} (hi : Inside C R i) (hp : i ∈ plaqSupp p) (μ : Fin 4) :
    C.c μ p.site + 1 < C.sz μ ∧ C.c μ p.site ≤ C.c μ i.site ∧
      C.c μ i.site ≤ C.c μ p.site + 1 := by
  have h1 := hi μ
  have h2 := hsz μ
  rcases coord_of_mem C hp μ with h | h | h <;> omega

/-- Two links of one plaquette, one of them inside the box: coordinates differ by at most 1. -/
theorem inside_neighbor {R : ℕ} (hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ) {p : Plaquette Site}
    {i j : Link Site} (hi : Inside C R i) (hp : i ∈ plaqSupp p) (hj : j ∈ plaqSupp p)
    (μ : Fin 4) :
    C.c μ j.site ≤ C.c μ i.site + 1 ∧ C.c μ i.site ≤ C.c μ j.site + 1 := by
  have h1 := inside_plaq C hsz hi hp μ
  rcases coord_of_mem C hj μ with h | h | h <;> omega

end Generic

section RowSum

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- **Row sum after gauge fixing**: `12 tanh β`. -/
theorem sum_fixCoef_le (C : Coord (RTorus T S)) {R : ℕ} (hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ)
    {β : ℝ} (hβ : 0 ≤ β) {i : Link (RTorus T S)} (hi : Inside C R i) (hF : ¬ C.Frozen i) :
    ∑ j, C.fixCoef β i j ≤ 12 * Real.tanh β := by
  classical
  have ht := tanh_nonneg' hβ
  have e : ∑ j, C.fixCoef β i j
      = Real.tanh β * ((∑ j ∈ Finset.univ.filter (fun j => ¬ (j = i ∨ C.Frozen j)),
          mult i j : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro j _
    unfold Coord.fixCoef; split_ifs <;> rfl
  have hN : ∑ j ∈ Finset.univ.filter (fun j => ¬ (j = i ∨ C.Frozen j)), mult i j ≤ 12 := by
    unfold mult
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ p : Plaquette (RTorus T S), (if i ∈ plaqSupp p then 2 else 0) := by
          apply Finset.sum_le_sum; intro p _
          by_cases hp : i ∈ plaqSupp p
          · simp only [hp, true_and, if_true]
            rw [← Finset.card_filter]
            obtain ⟨ℓ, hℓ, hℓF⟩ := C.exists_frozen p fun μ => (inside_plaq C hsz hi hp μ).1
            have hne : ℓ ≠ i := by rintro rfl; exact hF hℓF
            calc _ ≤ (((plaqSupp p).erase i).erase ℓ).card := by
                  apply Finset.card_le_card
                  intro j hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
                  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hj.1.1, hj.2⟩⟩
                  rintro rfl; exact hj.1.2 hℓF
              _ ≤ 2 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, hℓ⟩),
                    Finset.card_erase_of_mem hp]
                  have := card_plaqSupp_le p
                  omega
          · simp [hp]
      _ = 2 * (Finset.univ.filter fun p : Plaquette (RTorus T S) => i ∈ plaqSupp p).card := by
          rw [Finset.card_filter, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp
      _ ≤ 2 * 6 := Nat.mul_le_mul_left 2 (card_plaq_mem_le i)
  have hN' : ((∑ j ∈ Finset.univ.filter (fun j => ¬ (j = i ∨ C.Frozen j)), mult i j : ℕ) : ℝ)
      ≤ 12 := by exact_mod_cast hN
  rw [e]; nlinarith

theorem mem_of_fixCoef_ne {C : Coord (RTorus T S)} {β : ℝ} {i j : Link (RTorus T S)}
    (h : C.fixCoef β i j ≠ 0) : ∃ p, i ∈ plaqSupp p ∧ j ∈ plaqSupp p := by
  unfold Coord.fixCoef at h
  split_ifs at h with hji
  · exact absurd rfl h
  · have hm : mult i j ≠ 0 := by intro h0; apply h; simp [h0]
    obtain ⟨p, hp⟩ := Finset.card_ne_zero.mp hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨p, hp⟩

end RowSum

section Slab

variable {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- Extracted from `Dob.Slab.plaq_compare` (vendor). -/
theorem slab_invariant {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} (hRL : 2 * R + 1 ≤ L) (hL1 : 1 < L)
    (hS : ∀ k, 1 < S k) (t₀ : ZMod (2 * L)) {i : Link (RTorus (2 * L) S)}
    (h1 : 1 ≤ kk t₀ R i) (h2 : kk t₀ R i ≤ 2 * R - 1)
    {g : GaugeConfig G (RTorus (2 * L) S) → ℝ} (hg : Continuous g) :
    ∫ x, Kop (haarG G) (wilsonK β i) i g x
        ∂((ymMeasureG G (Site := RTorus L S) β).map (slabMap t₀ R))
      = ∫ x, g x ∂((ymMeasureG G (Site := RTorus L S) β).map (slabMap t₀ R)) := by
  have hRL' : 2 * R < L := by omega
  have hR2 : 2 * R < 2 * L := by omega
  have hi2 : kk t₀ R i ≤ 2 * R := by omega
  have hKc : Continuous (Kop (haarG G) (wilsonK β i) i g) :=
    continuous_Kop' _ ((wilson_kerDataTV (G := G) hβ {i}).cont i
      (Finset.mem_singleton_self i)) i hg
  rw [integral_map (continuous_slabMap _ _).measurable.aemeasurable hKc.aestronglyMeasurable,
    integral_map (continuous_slabMap _ _).measurable.aemeasurable hg.aestronglyMeasurable]
  have hpt : ∀ U, Kop (haarG G) (wilsonK β i) i g (slabMap t₀ R U)
      = Kop (haarG G) (wilsonK β (homL cov i)) (homL cov i)
          (fun U => g (slabMap t₀ R U)) U := by
    intro U
    have hk : wilsonK (G := G) β i (slabMap t₀ R U) = wilsonK β (homL cov i) U := by
      apply wilsonK_cover hL1 hS
      intro p hp ℓ' hℓ'
      have hn := kk_neighbor hR2 h1 h2 (time_diff_of_mem_supp hp hℓ')
      have : kk t₀ R ℓ' ≤ 2 * R := by omega
      simp only [slabMap, if_pos this]
    simp only [Kop, hk, slabMap_update hRL' U hi2]
  simp only [hpt]
  exact ym_invariant (homL cov i) (hg.comp (continuous_slabMap _ _))

end Slab

end YangMills.TrackC
