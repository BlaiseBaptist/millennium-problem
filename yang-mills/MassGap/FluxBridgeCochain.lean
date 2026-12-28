import Mathlib

/-! # Cochains mod 2 on a discrete torus with unequal sides

This is `FluxReachCochain.lean` with one side length for each axis, and with one change. The compact Poincaré lemma also covers the top degree, for a
cochain with sum zero. That case is needed because a slice can cut a monopole line, so a slice sees points with a charge.

A cell is a site `x` with a set `A` of axes. A cochain is a function of cells with values in `ZMod 2`, so no signs are needed.

* `exists_primitive_box`: a closed cochain supported in an open box of the active axes, of degree less than their number,
  is the coboundary of a cochain supported in the same box;
* `exists_primitive`: a closed cochain without periods is a coboundary;
* `period_d`: a coboundary has no periods. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxBridge.Cochain
open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} [∀ i, NeZero (n i)]

abbrev Pt {ι : Type} (n : ι → ℕ) := (i : ι) → ZMod (n i)
abbrev Co {ι : Type} (n : ι → ℕ) := Pt n → Finset ι → ZMod 2

/-- One step along the axis `a`. -/
def sh (x : Pt n) (a : ι) : Pt n := update x a (x a + 1)

/-- The coboundary. -/
def d (ω : Co n) : Co n := fun x A => ∑ a ∈ A, (ω x (A.erase a) + ω (sh x a) (A.erase a))

theorem two (z : ZMod 2) : z + z = 0 := CharTwo.add_self_eq_zero z

theorem d_add (ω η : Co n) : d (ω + η) = d ω + d η := by
  funext x A
  simp only [d, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

theorem d_zero : d (0 : Co n) = 0 := by funext x A; simp [d]

theorem d_sum {J : Type*} (s : Finset J) (f : J → Co n) : d (∑ j ∈ s, f j) = ∑ j ∈ s, d (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d_zero]
  | insert j s hj ih => rw [sum_insert hj, sum_insert hj, d_add, ih]

theorem sh_comm (x : Pt n) (a b : ι) : sh (sh x a) b = sh (sh x b) a := by
  by_cases h : a = b
  · rw [h]
  · have h' : b ≠ a := fun e => h e.symm
    simp only [sh, update_of_ne h, update_of_ne h']
    exact update_comm h _ _ _

theorem d_d (ω : Co n) : d (d ω) = 0 := by
  funext x A
  simp only [d, Pi.zero_apply]
  let f : ι → ι → ZMod 2 := fun a b => ω x ((A.erase a).erase b) + ω (sh x b) ((A.erase a).erase b) +
    (ω (sh x a) ((A.erase a).erase b) + ω (sh (sh x a) b) ((A.erase a).erase b))
  have e : ∑ a ∈ A, (∑ b ∈ A.erase a, (ω x ((A.erase a).erase b) + ω (sh x b) ((A.erase a).erase b)) +
      ∑ b ∈ A.erase a, (ω (sh x a) ((A.erase a).erase b) + ω (sh (sh x a) b) ((A.erase a).erase b))) =
      ∑ p ∈ A.offDiag, f p.1 p.2 := by
    rw [sum_congr rfl fun a _ => sum_add_distrib.symm]
    rw [show A.offDiag = (A ×ˢ A).filter fun p => p.1 ≠ p.2 from by ext p; simp [mem_offDiag, and_assoc]]
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun b _ => rfl
    ext b; simp [and_comm, eq_comm]
  rw [e]
  refine sum_involution (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p hp _ h => ?_) (fun p hp => ?_) fun p _ => rfl
  · simp only [f]
    rw [erase_right_comm, sh_comm x p.2 p.1]
    have : ∀ a b c e : ZMod 2, a + b + (c + e) + (a + c + (b + e)) = 0 := by decide
    exact this _ _ _ _
  · have h1 := congrArg Prod.fst h
    exact (mem_offDiag.1 hp).2.2 h1.symm
  · obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hp
    exact mem_offDiag.2 ⟨h2, h1, Ne.symm h3⟩

/-! ## Periods -/

/-- The sites of the coordinate plane through `0` along the axes in `B`. -/
def plane (B : Finset ι) : Finset (Pt n) := {x | ∀ a ∉ B, x a = 0}

/-- The sum over the coordinate plane. -/
def period (ω : Co n) (B : Finset ι) : ZMod 2 := ∑ x ∈ plane B, ω x B

theorem period_add (ω η : Co n) (B : Finset ι) : period (ω + η) B = period ω B + period η B := by
  simp [period, sum_add_distrib]

theorem sum_sh {B : Finset ι} {a : ι} (ha : a ∈ B) (f : Pt n → ZMod 2) :
    ∑ x ∈ plane B, f (sh x a) = ∑ x ∈ plane B, f x := by
  refine sum_bij' (fun x _ => sh x a) (fun x _ => update x a (x a - 1)) (fun x hx => ?_) (fun x hx => ?_)
    (fun x _ => ?_) (fun x _ => ?_) fun x _ => rfl
  · simp only [plane, mem_filter, mem_univ, true_and] at hx ⊢
    exact fun b hb => by rw [sh, update_of_ne (ne_of_mem_of_not_mem ha hb).symm, hx b hb]
  · simp only [plane, mem_filter, mem_univ, true_and] at hx ⊢
    exact fun b hb => by rw [update_of_ne (ne_of_mem_of_not_mem ha hb).symm, hx b hb]
  · simp [sh]
  · simp [sh]

theorem period_d (ω : Co n) (B : Finset ι) : period (d ω) B = 0 := by
  unfold period d
  rw [sum_comm]
  refine sum_eq_zero fun a ha => ?_
  rw [sum_add_distrib, sum_sh ha fun x => ω x (B.erase a), two]

/-! ## Primitives -/

/-- `ω` lives on the axes in `T`: other axes do not occur in cells, and the value does not depend on their coordinates. -/
structure On (T : Finset ι) (k : ℤ) (ω : Co n) : Prop where
  sub : ∀ x A, ω x A ≠ 0 → A ⊆ T ∧ (#A : ℤ) = k
  indep : ∀ x A b, b ∉ T → ∀ s, ω (update x b s) A = ω x A

/-- The sum along the axis `a` from `0` up to the site. -/
def part (a : ι) (ω : Co n) (m : ℕ) : Co n := fun x A =>
  if a ∈ A then 0 else ∑ j ∈ range m, ω (update x a (j : ZMod (n a))) (insert a A)

theorem part_succ (a : ι) (ω : Co n) (m : ℕ) (x : Pt n) {A : Finset ι} (ha : a ∉ A) :
    part a ω (m + 1) x A = part a ω m x A + ω (update x a (m : ZMod (n a))) (insert a A) := by
  simp [part, ha, sum_range_succ]

/-- Closed on the axes in `T`. -/
def ClosedOn (T : Finset ι) (ω : Co n) : Prop := ∀ x, ∀ A ⊆ T, d ω x A = 0

theorem sh_update_ne (x : Pt n) {a b : ι} (h : b ≠ a) (s : ZMod (n a)) :
    sh (update x a s) b = update (sh x b) a s := by
  simp only [sh, update_of_ne h]
  exact update_comm h.symm _ _ _

theorem sh_update_same (x : Pt n) (a : ι) (s : ZMod (n a)) : sh (update x a s) a = update x a (s + 1) := by
  simp [sh]

/-- The homotopy formula: the coboundary of a partial sum telescopes. -/
theorem d_part {T : Finset ι} {ω : Co n} (hc : ClosedOn T ω) {a : ι} (haT : a ∈ T) (m : ℕ) (x : Pt n)
    {A : Finset ι} (hA : A ⊆ T) (ha : a ∉ A) :
    d (part a ω m) x A = ω (update x a 0) A + ω (update x a (m : ZMod (n a))) A := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, two]
    refine sum_eq_zero fun b _ => ?_
    simp [part]
  | succ m ih =>
    have h1 := hc (update x a (m : ZMod (n a))) (insert a A) (insert_subset haT hA)
    rw [d, sum_insert ha, erase_insert ha, sh_update_same] at h1
    have h2 : d (part a ω (m + 1)) x A = d (part a ω m) x A + ∑ b ∈ A, (ω (update x a (m : ZMod (n a))) ((insert a A).erase b) +
        ω (sh (update x a (m : ZMod (n a))) b) ((insert a A).erase b)) := by
      unfold d
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      have hab : a ∉ A.erase b := fun h => ha (mem_of_mem_erase h)
      rw [part_succ a ω m x hab, part_succ a ω m _ hab, erase_insert_of_ne hba.symm, sh_update_ne x hba]
      ring
    rw [h2, ih]
    push_cast
    generalize ∑ b ∈ A, (ω (update x a (m : ZMod (n a))) ((insert a A).erase b) +
        ω (sh (update x a (m : ZMod (n a))) b) ((insert a A).erase b)) = s at h1 ⊢
    revert h1
    generalize ω (update x a 0) A = p
    generalize ω (update x a (m : ZMod (n a))) A = q
    generalize ω (update x a ((m : ZMod (n a)) + 1)) A = r
    revert p q r s; decide

theorem sh_ne (x : Pt n) {a b : ι} (h : b ≠ a) : sh x b a = x a := by simp [sh, h.symm]

theorem part_indep (a : ι) (ω : Co n) (m : ℕ) (x : Pt n) (s : ZMod (n a)) (A : Finset ι) :
    part a ω m (update x a s) A = part a ω m x A := by simp [part]

theorem part_on {T : Finset ι} {a : ι} (ha : a ∉ T) {k : ℤ} {ω : Co n} (h : On (insert a T) k ω) (m : ℕ) :
    On T (k - 1) (part a ω m) where
  sub x A hA := by
    unfold part at hA
    split_ifs at hA with h1
    · exact absurd rfl hA
    · obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hA
      obtain ⟨h2, h3⟩ := h.sub _ _ hj
      refine ⟨fun b hb => (mem_insert.1 (h2 (mem_insert_of_mem hb))).resolve_left fun e => h1 (e ▸ hb), ?_⟩
      rw [card_insert_of_notMem h1] at h3; push_cast at h3; omega
  indep x A b hb s := by
    by_cases hab : b = a
    · subst hab; exact part_indep _ _ _ _ _ _
    · unfold part
      split_ifs
      · rfl
      · refine sum_congr rfl fun j _ => ?_
        rw [update_comm hab, h.indep _ _ b (by simp [hab, hb])]

theorem val_sh (x : Pt n) (a : ι) :
    ((x a).val + 1 < n a ∧ (sh x a a).val = (x a).val + 1) ∨ ((x a).val + 1 = n a ∧ (sh x a a).val = 0) := by
  have h : sh x a a = (((x a).val + 1 : ℕ) : ZMod (n a)) := by simp [sh]
  have h1 := ZMod.val_lt (x a)
  rcases (Nat.succ_le_of_lt h1).lt_or_eq with h2 | h2
  · exact Or.inl ⟨h2, by rw [h, ZMod.val_natCast_of_lt h2]⟩
  · refine Or.inr ⟨h2, ?_⟩
    rw [h, show (x a).val + 1 = n a from h2]; simp

/-- Supported in the open box `0 … ℓ` of the axes in `T`. -/
def InBox (T : Finset ι) (ℓ : ℕ) (ω : Co n) : Prop :=
  ∀ x A, ω x A ≠ 0 → ∀ a ∈ T, (x a).val < ℓ ∧ (a ∉ A → 0 < (x a).val)

/-- The part of the coboundary along the axes of `B`, for a cochain that contains `a`. -/
theorem d_insert (η : Co n) (x : Pt n) {a : ι} {B : Finset ι} (ha : a ∉ B) :
    d η x (insert a B) = η x B + η (sh x a) B +
      ∑ b ∈ B, (η x (insert a (B.erase b)) + η (sh x b) (insert a (B.erase b))) := by
  rw [d, sum_insert ha, erase_insert ha]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  rw [erase_insert_of_ne (ne_of_mem_of_not_mem hb ha).symm]

theorem indep_all {ω : Co n} {k : ℤ} (h : On ∅ k ω) (x : Pt n) (A : Finset ι) : ω x A = ω 0 A := by
  have : ∀ S : Finset ι, ω (S.piecewise 0 x) A = ω x A := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [piecewise_insert, h.indep _ _ a (notMem_empty a), ih]
  rw [← this univ, piecewise_univ]

theorem period_part {a : ι} (ω : Co n) {B : Finset ι} (ha : a ∉ B) :
    period (part a ω (n a)) B = period ω (insert a B) := by
  unfold period
  have h1 : ∀ x : Pt n, part a ω (n a) x B = ∑ s : ZMod (n a), ω (update x a s) (insert a B) := fun x => by
    simp only [part, if_neg ha]
    refine sum_bij' (fun j _ => (j : ZMod (n a))) (fun s _ => s.val) (by simp) (fun s _ => mem_range.2 (ZMod.val_lt s))
      (fun j hj => ZMod.val_natCast_of_lt (mem_range.1 hj)) (by simp) (by simp)
  rw [sum_congr rfl fun x _ => h1 x, ← sum_product']
  refine sum_bij' (fun p _ => update p.1 a p.2) (fun x _ => (update x a 0, x a)) (fun p hp => ?_) (fun x hx => ?_)
    (fun p hp => ?_) (fun x _ => by simp) fun p _ => rfl
  · have h2 : ∀ b ∉ B, p.1 b = 0 := by simpa [plane] using hp
    simp only [plane, mem_filter, mem_univ, true_and, mem_insert, not_or]
    exact fun b hb => by rw [update_of_ne hb.1, h2 b hb.2]
  · have h2 : ∀ b, b ∉ insert a B → x b = 0 := by simpa [plane] using hx
    simp only [plane, mem_product, mem_filter, mem_univ, true_and, and_true]
    intro b hb
    by_cases hba : b = a
    · rw [hba, update_self]
    · rw [update_of_ne hba, h2 b (by simp [hba, hb])]
  · have h2 : ∀ b ∉ B, p.1 b = 0 := by simpa [plane] using hp
    refine Prod.ext ?_ (by simp)
    simp only [update_idem]
    rw [update_eq_iff]; exact ⟨(h2 a ha).symm, fun _ _ => rfl⟩

/-- **Compact Poincaré lemma.** -/
theorem exists_primitive_box {ℓ : ℕ} (hℓ : ∀ a, ℓ < n a) (T : Finset ι) : ∀ (k : ℤ) (ω : Co n), On T k ω → period ω T = 0 →
    ClosedOn T ω → InBox T ℓ ω → ∃ η : Co n, On T (k - 1) η ∧ InBox T ℓ η ∧ ∀ x, ∀ A ⊆ T, d η x A = ω x A := by
  induction T using Finset.induction_on with
  | empty =>
    intro k ω h h1 _ _
    refine ⟨0, ⟨fun x A h => absurd rfl h, fun _ _ _ _ _ => rfl⟩, fun x A h => absurd rfl h, fun x A hA => ?_⟩
    rw [d_zero, subset_empty.1 hA, indep_all h]
    have h2 : (plane ∅ : Finset (Pt n)) = {0} := by
      ext x; simp [plane, funext_iff]
    rw [period, h2, sum_singleton] at h1
    exact h1.symm
  | insert a T ha ih =>
    intro k ω h hk hc hb
    have haI := mem_insert_self a T
    have hℓa : ∀ x A, a ∉ A → ω (update x a (ℓ : ZMod (n a))) A = 0 := fun x A _ => by
      by_contra hn
      have := (hb _ _ hn a haI).1
      rw [update_self, ZMod.val_natCast_of_lt (hℓ a)] at this; omega
    have h0a : ∀ x A, a ∉ A → ω (update x a 0) A = 0 := fun x A hA => by
      by_contra hn
      have := (hb _ _ hn a haI).2 hA
      rw [update_self, ZMod.val_zero] at this; omega
    have pbox : ∀ m, InBox T ℓ (part a ω m) := fun m x A hA b hbT => by
      unfold part at hA
      split_ifs at hA with h1
      · exact absurd rfl hA
      · obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hA
        have hba : b ≠ a := ne_of_mem_of_not_mem hbT ha
        have := hb _ _ hj b (mem_insert_of_mem hbT)
        rw [update_of_ne hba] at this
        exact ⟨this.1, fun hbA => this.2 (by simp [hba, hbA])⟩
    obtain ⟨N, hN, hNb, hNd⟩ := ih (k - 1) (part a ω ℓ) (part_on ha h ℓ)
      (by
        rw [← hk, ← period_part ω ha]
        refine sum_congr rfl fun x _ => ?_
        unfold part; rw [if_neg ha, if_neg ha]
        refine sum_subset (range_mono (hℓ a).le) fun j hj hj' => ?_
        by_contra hn
        have := (hb _ _ hn a haI).1
        rw [update_self, ZMod.val_natCast_of_lt (mem_range.1 hj)] at this
        exact hj' (mem_range.2 this))
      (fun x A hA => by
        have hA' : a ∉ A := fun h => ha (hA h)
        rw [d_part hc haI ℓ x (hA.trans (subset_insert _ _)) hA', hℓa x A hA', h0a x A hA', add_zero]) (pbox ℓ)
    let η : Co n := fun x A => if a ∈ A then (if (x a).val + 1 = ℓ then N x (A.erase a) else 0) else
      (if (x a).val < ℓ then part a ω (x a).val x A else 0)
    have e1 : ∀ x A, a ∈ A → η x A = if (x a).val + 1 = ℓ then N x (A.erase a) else 0 := fun x A h => if_pos h
    have e2 : ∀ x A, a ∉ A → η x A = if (x a).val < ℓ then part a ω (x a).val x A else 0 := fun x A h => if_neg h
    refine ⟨η, ⟨fun x A hA => ?_, fun x A b hbT s => ?_⟩, fun x A hA b hbT => ?_, fun x A hA => ?_⟩
    · by_cases h1 : a ∈ A
      · rw [e1 x A h1] at hA; split_ifs at hA with h2
        · obtain ⟨h3, h4⟩ := hN.sub _ _ hA
          refine ⟨fun b hb => ?_, ?_⟩
          · by_cases hba : b = a
            · rw [hba]; exact haI
            · exact mem_insert_of_mem (h3 (mem_erase.2 ⟨hba, hb⟩))
          · have := card_erase_add_one h1; omega
        · exact absurd rfl hA
      · rw [e2 x A h1] at hA; split_ifs at hA with h2
        · obtain ⟨h3, h4⟩ := (part_on ha h _).sub _ _ hA
          exact ⟨h3.trans (subset_insert _ _), h4⟩
        · exact absurd rfl hA
    · have hba : a ≠ b := fun e => hbT (e ▸ haI)
      have hbT' : b ∉ T := fun e => hbT (mem_insert_of_mem e)
      by_cases h1 : a ∈ A
      · rw [e1 _ A h1, e1 _ A h1, update_of_ne hba, hN.indep _ _ b hbT']
      · rw [e2 _ A h1, e2 _ A h1, update_of_ne hba, (part_on ha h _).indep _ _ b hbT']
    · by_cases h1 : a ∈ A
      · rw [e1 x A h1] at hA; split_ifs at hA with h2
        · rcases mem_insert.1 hbT with rfl | hbT
          · exact ⟨by omega, fun h => absurd h1 h⟩
          · have := hNb _ _ hA b hbT
            exact ⟨this.1, fun h => this.2 fun h' => h (mem_of_mem_erase h')⟩
        · exact absurd rfl hA
      · rw [e2 x A h1] at hA; split_ifs at hA with h2
        · rcases mem_insert.1 hbT with rfl | hbT
          · refine ⟨h2, fun _ => Nat.pos_of_ne_zero fun h0 => hA ?_⟩
            rw [h0]; simp [part]
          · exact pbox _ _ _ hA b hbT
        · exact absurd rfl hA
    · by_cases h1 : a ∈ A
      · obtain ⟨B, hB, rfl⟩ : ∃ B, a ∉ B ∧ A = insert a B := ⟨A.erase a, notMem_erase _ _, (insert_erase h1).symm⟩
        have hBT : B ⊆ T := fun b hb => (mem_insert.1 (hA (mem_insert_of_mem hb))).resolve_left
          (ne_of_mem_of_not_mem hb hB)
        rw [d_insert η x hB]
        have hs : ∑ b ∈ B, (η x (insert a (B.erase b)) + η (sh x b) (insert a (B.erase b))) =
            if (x a).val + 1 = ℓ then part a ω ℓ x B else 0 := by
          have : ∀ b ∈ B, η x (insert a (B.erase b)) + η (sh x b) (insert a (B.erase b)) =
              if (x a).val + 1 = ℓ then N x (B.erase b) + N (sh x b) (B.erase b) else 0 := fun b hb => by
            have hba : b ≠ a := ne_of_mem_of_not_mem hb hB
            rw [e1 _ _ (mem_insert_self _ _), e1 _ _ (mem_insert_self _ _), sh_ne x hba,
              erase_insert (fun h => hB (mem_of_mem_erase h))]
            split_ifs <;> simp
          rw [sum_congr rfl this]
          split_ifs
          · exact hNd x B hBT
          · simp
        rw [hs, e2 x B hB, e2 _ B hB]
        have hpi : ∀ m, part a ω m (sh x a) B = part a ω m x B := fun m => part_indep _ _ _ _ _ _
        have hps := part_succ a ω (x a).val x hB
        rw [ZMod.natCast_zmod_val, update_eq_self] at hps
        have t3 : ∀ p q : ZMod 2, p + (p + q) = q := by decide
        have hz : ℓ ≤ (x a).val → ω x (insert a B) = 0 := fun h2 => by
          by_contra hn
          have := (hb _ _ hn a haI).1; have := hℓ a; omega
        have hℓa := hℓ a
        rcases val_sh x a with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h3, hpi]
        · rcases lt_trichotomy ((x a).val + 1) ℓ with h4 | h4 | h4
          · rw [if_pos (by omega), if_pos h4, if_neg (by omega), hps, add_zero, t3]
          · rw [if_pos (by omega), if_neg (by omega), if_pos h4, ← h4, hps, add_zero, t3]
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hz (by omega)]; simp
        · rw [if_neg (by omega), if_neg (by omega : ¬ (x a).val + 1 = ℓ), hz (by omega)]
          simp [part]
      · have : d η x A = if (x a).val < ℓ then d (part a ω (x a).val) x A else 0 := by
          unfold d
          have : ∀ b ∈ A, η x (A.erase b) + η (sh x b) (A.erase b) = if (x a).val < ℓ then
              part a ω (x a).val x (A.erase b) + part a ω (x a).val (sh x b) (A.erase b) else 0 := fun b hb => by
            have hba : b ≠ a := ne_of_mem_of_not_mem hb h1
            have h2 : a ∉ A.erase b := fun h => h1 (mem_of_mem_erase h)
            rw [e2 _ _ h2, e2 _ _ h2, sh_ne x hba]
            split_ifs <;> simp
          rw [sum_congr rfl this]
          split_ifs <;> simp
        rw [this]
        split_ifs with h2
        · rw [d_part hc haI _ x hA h1, h0a x A h1, ZMod.natCast_zmod_val, update_eq_self, zero_add]
        · by_contra hn
          exact h2 (hb _ _ (Ne.symm hn) a haI).1

/-- **A closed cochain on the torus without periods is a coboundary.** -/
theorem exists_primitive (T : Finset ι) : ∀ (k : ℤ) (ω : Co n), On T k ω → ClosedOn T ω →
    (∀ B ⊆ T, period ω B = 0) → ∃ η : Co n, On T (k - 1) η ∧ ∀ x, ∀ A ⊆ T, d η x A = ω x A := by
  induction T using Finset.induction_on with
  | empty =>
    intro k ω h _ hp
    refine ⟨0, ⟨fun x A h => absurd rfl h, fun _ _ _ _ _ => rfl⟩, fun x A hA => ?_⟩
    rw [d_zero, subset_empty.1 hA, indep_all h]
    have h1 := hp ∅ subset_rfl
    have h2 : (plane ∅ : Finset (Pt n)) = {0} := by
      ext x; simp [plane, funext_iff]
    rw [period, h2, sum_singleton] at h1
    exact h1.symm
  | insert a T ha ih =>
    intro k ω h hc hp
    have haI := mem_insert_self a T
    have hsub : ∀ {A : Finset ι}, A ⊆ T → A ⊆ insert a T := fun hA => hA.trans (subset_insert _ _)
    have hnot : ∀ {A : Finset ι}, A ⊆ T → a ∉ A := fun hA h => ha (hA h)
    obtain ⟨N, hN, hNd⟩ := ih (k - 1) (part a ω (n a)) (part_on ha h (n a))
      (fun x A hA => by rw [d_part hc haI (n a) x (hsub hA) (hnot hA), ZMod.natCast_self, two])
      (fun B hB => by rw [period_part ω (hnot hB)]; exact hp _ (insert_subset_insert a hB))
    let r : Co n := fun x A => if a ∈ A then 0 else ω (update x a 0) A
    have er : ∀ x A, a ∉ A → r x A = ω (update x a 0) A := fun x A h => if_neg h
    obtain ⟨R, hR, hRd⟩ := ih k r ⟨fun x A hA => by
        by_cases h1 : a ∈ A
        · exact absurd (if_pos h1) hA
        · rw [er x A h1] at hA
          obtain ⟨h2, h3⟩ := h.sub _ _ hA
          exact ⟨fun b hb => (mem_insert.1 (h2 hb)).resolve_left (ne_of_mem_of_not_mem hb h1), h3⟩,
      fun x A b hb s => by
        by_cases h1 : a ∈ A
        · simp [r, h1]
        · rw [er _ A h1, er _ A h1]
          by_cases hba : b = a
          · subst hba; rw [update_idem]
          · rw [update_comm hba, h.indep _ _ b (by simp [hba, hb])]⟩
      (fun x A hA => by
        rw [← hc (update x a 0) A (hsub hA)]
        refine sum_congr rfl fun b hb => ?_
        have h2 : a ∉ A.erase b := fun h => hnot hA (mem_of_mem_erase h)
        rw [er _ _ h2, er _ _ h2, sh_update_ne x (ne_of_mem_of_not_mem hb (hnot hA))])
      (fun B hB => by
        rw [← hp B (hsub hB)]
        refine sum_congr rfl fun x hx => ?_
        rw [er _ _ (hnot hB)]
        congr 1
        rw [update_eq_iff]
        exact ⟨((mem_filter.1 hx).2 a (hnot hB)).symm, fun _ _ => rfl⟩)
    have hRa : ∀ x A, a ∈ A → R x A = 0 := fun x A h1 => by
      by_contra hn; exact ha ((hR.sub _ _ hn).1 h1)
    let η : Co n := fun x A => if a ∈ A then (if (x a).val + 1 = n a then N x (A.erase a) else 0) else
      part a ω (x a).val x A + R x A
    have e1 : ∀ x A, a ∈ A → η x A = if (x a).val + 1 = n a then N x (A.erase a) else 0 := fun x A h => if_pos h
    have e2 : ∀ x A, a ∉ A → η x A = part a ω (x a).val x A + R x A := fun x A h => if_neg h
    refine ⟨η, ⟨fun x A hA => ?_, fun x A b hbT s => ?_⟩, fun x A hA => ?_⟩
    · by_cases h1 : a ∈ A
      · rw [e1 x A h1] at hA; split_ifs at hA with h2
        · obtain ⟨h3, h4⟩ := hN.sub _ _ hA
          refine ⟨fun b hb => ?_, ?_⟩
          · by_cases hba : b = a
            · rw [hba]; exact haI
            · exact mem_insert_of_mem (h3 (mem_erase.2 ⟨hba, hb⟩))
          · have := card_erase_add_one h1; omega
        · exact absurd rfl hA
      · rw [e2 x A h1] at hA
        by_cases h2 : R x A = 0
        · rw [h2, add_zero] at hA
          obtain ⟨h3, h4⟩ := (part_on ha h _).sub _ _ hA
          exact ⟨hsub h3, h4⟩
        · obtain ⟨h3, h4⟩ := hR.sub _ _ h2
          exact ⟨hsub h3, h4⟩
    · have hba : a ≠ b := fun e => hbT (e ▸ haI)
      have hbT' : b ∉ T := fun e => hbT (mem_insert_of_mem e)
      by_cases h1 : a ∈ A
      · rw [e1 _ A h1, e1 _ A h1, update_of_ne hba, hN.indep _ _ b hbT']
      · rw [e2 _ A h1, e2 _ A h1, update_of_ne hba, (part_on ha h _).indep _ _ b hbT', hR.indep _ _ b hbT']
    · by_cases h1 : a ∈ A
      · obtain ⟨B, hB, rfl⟩ : ∃ B, a ∉ B ∧ A = insert a B := ⟨A.erase a, notMem_erase _ _, (insert_erase h1).symm⟩
        have hBT : B ⊆ T := fun b hb => (mem_insert.1 (hA (mem_insert_of_mem hb))).resolve_left
          (ne_of_mem_of_not_mem hb hB)
        rw [d_insert η x hB]
        have hs : ∑ b ∈ B, (η x (insert a (B.erase b)) + η (sh x b) (insert a (B.erase b))) =
            if (x a).val + 1 = n a then part a ω (n a) x B else 0 := by
          have : ∀ b ∈ B, η x (insert a (B.erase b)) + η (sh x b) (insert a (B.erase b)) =
              if (x a).val + 1 = n a then N x (B.erase b) + N (sh x b) (B.erase b) else 0 := fun b hb => by
            have hba : b ≠ a := ne_of_mem_of_not_mem hb hB
            rw [e1 _ _ (mem_insert_self _ _), e1 _ _ (mem_insert_self _ _), sh_ne x hba,
              erase_insert (fun h => hB (mem_of_mem_erase h))]
            split_ifs <;> simp
          rw [sum_congr rfl this]
          split_ifs
          · exact hNd x B hBT
          · simp
        rw [hs, e2 x B hB, e2 _ B hB]
        have hpi : ∀ m, part a ω m (sh x a) B = part a ω m x B := fun m => part_indep _ _ _ _ _ _
        have hRi : R (sh x a) B = R x B := hR.indep _ _ a ha _
        have hps := part_succ a ω (x a).val x hB
        rw [ZMod.natCast_zmod_val, update_eq_self] at hps
        have t3 : ∀ p q r : ZMod 2, p + r + (p + q + r) = q := by decide
        have t4 : ∀ p q r : ZMod 2, p + r + (0 + r) + (p + q) = q := by decide
        rcases val_sh x a with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h3, hpi, hRi]
        · rw [if_neg (by omega), hps, add_zero, t3]
        · have h0 : part a ω 0 x B = 0 := by simp [part]
          rw [if_pos h2, h0, congrArg (fun m => part a ω m x B) h2.symm, hps, t4]
      · have : d η x A = d (part a ω (x a).val) x A + d R x A := by
          unfold d
          rw [← sum_add_distrib]
          refine sum_congr rfl fun b hb => ?_
          have h2 : a ∉ A.erase b := fun h => h1 (mem_of_mem_erase h)
          rw [e2 _ _ h2, e2 _ _ h2, sh_ne x (ne_of_mem_of_not_mem hb h1)]
          ring
        have hAT : A ⊆ T := fun b hb => (mem_insert.1 (hA hb)).resolve_left (ne_of_mem_of_not_mem hb h1)
        rw [this, d_part hc haI _ x hA h1, hRd x A hAT, er x A h1, ZMod.natCast_zmod_val, update_eq_self]
        have t : ∀ p q : ZMod 2, p + q + p = q := by decide
        exact t _ _

/-! ## On all axes -/

/-- Cochains of degree `k`. -/
def Deg (k : ℤ) (ω : Co n) : Prop := ∀ x A, ω x A ≠ 0 → (#A : ℤ) = k

theorem Deg.on {k : ℤ} {ω : Co n} (h : Deg k ω) : On univ k ω :=
  ⟨fun x A hA => ⟨subset_univ _, h x A hA⟩, fun _ _ b hb _ => absurd (mem_univ b) hb⟩

theorem Deg.add {k : ℤ} {ω η : Co n} (h : Deg k ω) (h' : Deg k η) : Deg k (ω + η) := fun x A hA => by
  by_cases h1 : ω x A = 0
  · exact h' x A fun h2 => hA (by simp [h1, h2])
  · exact h x A h1

/-- The open box of side `ℓ` with lowest corner `z` contains the cell. -/
def Inside (z : Pt n) (ℓ : ℕ) (x : Pt n) (A : Finset ι) : Prop :=
  ∀ a, (x a - z a).val < ℓ ∧ (a ∉ A → 0 < (x a - z a).val)

theorem box_exact {z : Pt n} {ℓ : ℕ} (hℓ : ∀ a, ℓ < n a) {k : ℤ} {ω : Co n} (hω : Deg k ω) (hk : ∑ x, ω x univ = 0)
    (hd : d ω = 0) (hs : ∀ x A, ω x A ≠ 0 → Inside z ℓ x A) :
    ∃ η : Co n, Deg (k - 1) η ∧ (∀ x A, η x A ≠ 0 → Inside z ℓ x A) ∧ d η = ω := by
  have hsh : ∀ (x : Pt n) a w, sh (x + w) a = sh x a + w := fun x a w => by
    funext c
    by_cases h : c = a
    · subst h; simp only [sh, update_self, Pi.add_apply]; ring
    · simp only [sh, update_of_ne h, Pi.add_apply]
  have hdt : ∀ (θ : Co n) w, d (fun x A => θ (x + w) A) = fun x A => d θ (x + w) A := fun θ w => by
    funext x A; simp only [d, hsh]
  obtain ⟨η, h1, h2, h3⟩ := exists_primitive_box hℓ univ k (fun x A => ω (x + z) A)
    (Deg.on fun x A h => hω _ A h) (by
      have : (plane univ : Finset (Pt n)) = univ := by ext x; simp [plane]
      rw [period, this, ← hk]
      exact Fintype.sum_equiv (Equiv.addRight z) _ _ fun x => rfl) (fun x A _ => by rw [hdt, hd]; rfl)
    (fun x A h a _ => by simpa using hs _ _ h a)
  refine ⟨fun x A => η (x + -z) A, fun x A h => (h1.sub _ _ h).2, fun x A h a => ?_, ?_⟩
  · simpa [sub_eq_add_neg] using h2 _ _ h a (mem_univ a)
  · rw [hdt]; funext x A
    rw [h3 _ A (subset_univ A)]; simp

theorem torus_exact {k : ℤ} {ω : Co n} (hω : Deg k ω) (hd : d ω = 0) (hp : ∀ B, period ω B = 0) :
    ∃ η : Co n, Deg (k - 1) η ∧ d η = ω := by
  obtain ⟨η, h1, h2⟩ := exists_primitive univ k ω hω.on (fun x A _ => by rw [hd]; rfl) fun B _ => hp B
  exact ⟨η, fun x A h => (h1.sub x A h).2, by funext x A; exact h2 x A (subset_univ A)⟩

end YangMills.FluxBridge.Cochain

#print axioms YangMills.FluxBridge.Cochain.box_exact
#print axioms YangMills.FluxBridge.Cochain.torus_exact
