import MassGap.FluxBridgeSlice

/-! # Cochains with signs on a torus with unequal sides

`FluxCoverCochain.lean` with one side length for each axis. The values are in any abelian group `Z`. The torus, its planes and its boxes are those of `FluxBridgeCochain.lean`.

* `d_d`, `period_d`: the coboundary has square zero, and a coboundary has no periods;
* `box_exact`: a closed cochain below the top degree with support in an open box is a coboundary in this box;
* `torus_exact`: a closed cochain without periods is a coboundary. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxRare.Cochain
open Finset Function
open YangMills.FluxBridge.Cochain (Pt sh sh_comm plane sh_update_ne sh_update_same sh_ne val_sh Inside)

variable {ι : Type} [Fintype ι] [LinearOrder ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {Z : Type} [AddCommGroup Z]

abbrev Co {ι : Type} (n : ι → ℕ) (Z : Type) := Pt n → Finset ι → Z

/-- The sign of the axis `a` in the cell `A`. -/
def sn (a : ι) (A : Finset ι) : ℤ := (-1) ^ #(A.filter (· < a))

/-- The coboundary. -/
def d (ω : Co n Z) : Co n Z := fun x A => ∑ a ∈ A, sn a A • (ω (sh x a) (A.erase a) - ω x (A.erase a))

theorem sn_erase {A : Finset ι} {a b : ι} (ha : a ∈ A) (hb : b ∈ A) (h : a ≠ b) :
    sn a A * sn b (A.erase a) + sn b A * sn a (A.erase b) = 0 := by
  have key : ∀ {a b : ι}, a ∈ A → a < b → sn b A = - sn b (A.erase a) ∧ sn a (A.erase b) = sn a A := fun {a b} ha h => by
    constructor
    · have : A.filter (· < b) = insert a ((A.erase a).filter (· < b)) := by
        ext c; simp only [mem_filter, mem_insert, mem_erase]
        by_cases hc : c = a
        · subst hc; simp [ha, h]
        · simp [hc]
      rw [sn, sn, this, card_insert_of_notMem (by simp), pow_succ]; ring
    · have : (A.erase b).filter (· < a) = A.filter (· < a) := by
        ext c; simp only [mem_filter, mem_erase]
        exact ⟨fun h' => ⟨h'.1.2, h'.2⟩, fun h' => ⟨⟨(h'.2.trans h).ne, h'.1⟩, h'.2⟩⟩
      rw [sn, sn, this]
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨h1, h2⟩ := key ha h; rw [h1, h2]; ring
  · obtain ⟨h1, h2⟩ := key hb h; rw [h1, h2]; ring

theorem sn_min {a : ι} {B : Finset ι} (h : ∀ b ∈ B, a < b) : sn a (insert a B) = 1 := by
  have : (insert a B).filter (· < a) = ∅ := by
    ext c; simp only [mem_filter, mem_insert, notMem_empty, iff_false, not_and, not_lt]
    rintro (rfl | hc); exacts [le_rfl, (h c hc).le]
  rw [sn, this, card_empty, pow_zero]

theorem sn_insert {a b : ι} {B : Finset ι} (ha : a ∉ B) (h : a < b) : sn b (insert a B) = - sn b B := by
  rw [sn, filter_insert, if_pos h, card_insert_of_notMem (by simp [ha]), pow_succ, sn]; ring

theorem d_add (ω η : Co n Z) : d (ω + η) = d ω + d η := by
  funext x A
  simp only [d, Pi.add_apply, ← sum_add_distrib, ← smul_add]
  exact sum_congr rfl fun a _ => by congr 1; abel

theorem d_zero : d (0 : Co n Z) = 0 := by funext x A; simp [d]

theorem d_neg (ω : Co n Z) : d (-ω) = - d ω := by
  rw [eq_neg_iff_add_eq_zero, ← d_add, neg_add_cancel, d_zero]

theorem d_sub (ω η : Co n Z) : d (ω - η) = d ω - d η := by rw [sub_eq_add_neg, d_add, d_neg, sub_eq_add_neg]

theorem d_sum {J : Type*} (s : Finset J) (f : J → Co n Z) : d (∑ j ∈ s, f j) = ∑ j ∈ s, d (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d_zero]
  | insert j s hj ih => rw [sum_insert hj, sum_insert hj, d_add, ih]

theorem d_d (ω : Co n Z) : d (d ω) = 0 := by
  funext x A
  simp only [d, Pi.zero_apply]
  let f : ι → ι → Z := fun a b => (sn a A * sn b (A.erase a)) • ((ω (sh (sh x a) b) ((A.erase a).erase b) - ω (sh x a) ((A.erase a).erase b)) -
    (ω (sh x b) ((A.erase a).erase b) - ω x ((A.erase a).erase b)))
  have e : ∑ a ∈ A, sn a A • (∑ b ∈ A.erase a, sn b (A.erase a) • (ω (sh (sh x a) b) ((A.erase a).erase b) - ω (sh x a) ((A.erase a).erase b)) -
      ∑ b ∈ A.erase a, sn b (A.erase a) • (ω (sh x b) ((A.erase a).erase b) - ω x ((A.erase a).erase b))) =
      ∑ p ∈ A.offDiag, f p.1 p.2 := by
    rw [show A.offDiag = (A ×ˢ A).filter fun p => p.1 ≠ p.2 from by ext p; simp [mem_offDiag, and_assoc]]
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_filter, ← sum_sub_distrib, smul_sum]
    refine sum_congr ?_ fun b _ => ?_
    · ext b; simp [and_comm, eq_comm]
    · simp only [f]; rw [← smul_sub, smul_smul]
  rw [e]
  refine sum_involution (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p hp _ h => ?_) (fun p hp => ?_) fun p _ => rfl
  · obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hp
    simp only [f]
    rw [erase_right_comm (a := p.2), sh_comm x p.2 p.1, eq_neg_of_add_eq_zero_right (sn_erase h1 h2 h3), neg_smul, ← sub_eq_add_neg, ← smul_sub]
    convert smul_zero _ using 2; abel
  · have h1 := congrArg Prod.fst h
    exact (mem_offDiag.1 hp).2.2 h1.symm
  · obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hp
    exact mem_offDiag.2 ⟨h2, h1, Ne.symm h3⟩

/-! ## Periods -/

/-- The sum over the coordinate plane. -/
def period (ω : Co n Z) (B : Finset ι) : Z := ∑ x ∈ plane B, ω x B

theorem period_add (ω η : Co n Z) (B : Finset ι) : period (ω + η) B = period ω B + period η B := by
  simp [period, sum_add_distrib]

theorem period_sub (ω η : Co n Z) (B : Finset ι) : period (ω - η) B = period ω B - period η B := by
  simp [period, sum_sub_distrib]

theorem sum_sh {B : Finset ι} {a : ι} (ha : a ∈ B) (f : Pt n → Z) :
    ∑ x ∈ plane B, f (sh x a) = ∑ x ∈ plane B, f x := by
  refine sum_bij' (fun x _ => sh x a) (fun x _ => update x a (x a - 1)) (fun x hx => ?_) (fun x hx => ?_)
    (fun x _ => ?_) (fun x _ => ?_) fun x _ => rfl
  · simp only [plane, mem_filter, mem_univ, true_and] at hx ⊢
    exact fun b hb => by rw [sh, update_of_ne (ne_of_mem_of_not_mem ha hb).symm, hx b hb]
  · simp only [plane, mem_filter, mem_univ, true_and] at hx ⊢
    exact fun b hb => by rw [update_of_ne (ne_of_mem_of_not_mem ha hb).symm, hx b hb]
  · simp [sh]
  · simp [sh]

theorem period_d (ω : Co n Z) (B : Finset ι) : period (d ω) B = 0 := by
  unfold period d
  rw [sum_comm]
  refine sum_eq_zero fun a ha => ?_
  rw [← smul_sum, sum_sub_distrib, sum_sh ha fun x => ω x (B.erase a), sub_self, smul_zero]

/-! ## Primitives -/

/-- `ω` lives on the axes in `T`: other axes do not occur in cells, and the value does not depend on their coordinates. -/
structure On (T : Finset ι) (k : ℤ) (ω : Co n Z) : Prop where
  sub : ∀ x A, ω x A ≠ 0 → A ⊆ T ∧ (#A : ℤ) = k
  indep : ∀ x A b, b ∉ T → ∀ s, ω (update x b s) A = ω x A

/-- The sum along the axis `a` from `0` up to the site. -/
def part (a : ι) (ω : Co n Z) (m : ℕ) : Co n Z := fun x A =>
  if a ∈ A then 0 else ∑ j ∈ range m, ω (update x a (j : ZMod (n a))) (insert a A)

theorem part_succ (a : ι) (ω : Co n Z) (m : ℕ) (x : Pt n) {A : Finset ι} (ha : a ∉ A) :
    part a ω (m + 1) x A = part a ω m x A + ω (update x a (m : ZMod (n a))) (insert a A) := by
  simp [part, ha, sum_range_succ]

/-- Closed on the axes in `T`. -/
def ClosedOn (T : Finset ι) (ω : Co n Z) : Prop := ∀ x, ∀ A ⊆ T, d ω x A = 0

/-- The part of the coboundary along the axes of `B`, for a cell that contains the lowest axis `a`. -/
theorem d_insert (η : Co n Z) (x : Pt n) {a : ι} {B : Finset ι} (ha : ∀ b ∈ B, a < b) :
    d η x (insert a B) = η (sh x a) B - η x B -
      ∑ b ∈ B, sn b B • (η (sh x b) (insert a (B.erase b)) - η x (insert a (B.erase b))) := by
  have ha' : a ∉ B := fun h => lt_irrefl _ (ha a h)
  rw [d, sum_insert ha', erase_insert ha', sn_min ha, one_smul, sub_eq_add_neg _ (∑ b ∈ B, _), ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  rw [erase_insert_of_ne (ha b hb).ne, sn_insert ha' (ha b hb), neg_smul]

/-- The homotopy formula: the coboundary of a partial sum telescopes. -/
theorem d_part {T : Finset ι} {a : ι} (haT : ∀ b ∈ T, a < b) {ω : Co n Z} (hc : ClosedOn (insert a T) ω) (m : ℕ) (x : Pt n)
    {A : Finset ι} (hA : A ⊆ T) : d (part a ω m) x A = ω (update x a (m : ZMod (n a))) A - ω (update x a 0) A := by
  have ha : a ∉ A := fun h => lt_irrefl _ (haT a (hA h))
  induction m with
  | zero =>
    rw [Nat.cast_zero, sub_self]
    refine sum_eq_zero fun b _ => ?_
    simp [part]
  | succ m ih =>
    have h1 := hc (update x a (m : ZMod (n a))) (insert a A) (insert_subset_insert _ hA)
    rw [d_insert _ _ fun b hb => haT b (hA hb), sh_update_same] at h1
    have h2 : d (part a ω (m + 1)) x A = d (part a ω m) x A + ∑ b ∈ A, sn b A • (ω (sh (update x a (m : ZMod (n a))) b) (insert a (A.erase b)) -
        ω (update x a (m : ZMod (n a))) (insert a (A.erase b))) := by
      unfold d
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      have hab : a ∉ A.erase b := fun h => ha (mem_of_mem_erase h)
      rw [part_succ a ω m x hab, part_succ a ω m _ hab, sh_update_ne x hba, ← smul_add]
      congr 1; abel
    rw [h2, ih, ← sub_eq_zero.1 h1]
    push_cast; abel

theorem part_indep (a : ι) (ω : Co n Z) (m : ℕ) (x : Pt n) (s : ZMod (n a)) (A : Finset ι) :
    part a ω m (update x a s) A = part a ω m x A := by simp [part]

theorem part_on {T : Finset ι} {a : ι} (ha : a ∉ T) {k : ℤ} {ω : Co n Z} (h : On (insert a T) k ω) (m : ℕ) :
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

/-- Supported in the open box `0 … ℓ` of the axes in `T`. -/
def InBox (T : Finset ι) (ℓ : ℕ) (ω : Co n Z) : Prop :=
  ∀ x A, ω x A ≠ 0 → ∀ a ∈ T, (x a).val < ℓ ∧ (a ∉ A → 0 < (x a).val)

/-- **Compact Poincaré lemma.** -/
theorem exists_primitive_box {ℓ : ℕ} (hℓ : ∀ a, ℓ < n a) (T : Finset ι) : ∀ (k : ℤ) (ω : Co n Z), On T k ω → k < #T →
    ClosedOn T ω → InBox T ℓ ω → ∃ η : Co n Z, On T (k - 1) η ∧ InBox T ℓ η ∧ ∀ x, ∀ A ⊆ T, d η x A = ω x A := by
  induction T using Finset.induction_on_min with
  | empty =>
    intro k ω h hk _ _
    refine ⟨0, ⟨fun x A h => absurd rfl h, fun _ _ _ _ _ => rfl⟩, fun x A h => absurd rfl h, fun x A _ => ?_⟩
    rw [d_zero]
    by_contra hn
    have := (h.sub x A (Ne.symm hn)).2
    rw [card_empty] at hk; omega
  | insert a T hlt ih =>
    have ha : a ∉ T := fun h => lt_irrefl _ (hlt a h)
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
      (by rw [card_insert_of_notMem ha] at hk; push_cast at hk; omega)
      (fun x A hA => by
        have hA' : a ∉ A := fun h => ha (hA h)
        rw [d_part hlt hc ℓ x hA, hℓa x A hA', h0a x A hA', sub_zero]) (pbox ℓ)
    let η : Co n Z := fun x A => if a ∈ A then (if (x a).val + 1 = ℓ then - N x (A.erase a) else 0) else
      (if (x a).val < ℓ then part a ω (x a).val x A else 0)
    have e1 : ∀ x A, a ∈ A → η x A = if (x a).val + 1 = ℓ then - N x (A.erase a) else 0 := fun x A h => if_pos h
    have e2 : ∀ x A, a ∉ A → η x A = if (x a).val < ℓ then part a ω (x a).val x A else 0 := fun x A h => if_neg h
    refine ⟨η, ⟨fun x A hA => ?_, fun x A b hbT s => ?_⟩, fun x A hA b hbT => ?_, fun x A hA => ?_⟩
    · by_cases h1 : a ∈ A
      · rw [e1 x A h1] at hA; split_ifs at hA with h2
        · obtain ⟨h3, h4⟩ := hN.sub _ _ (neg_ne_zero.1 hA)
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
          · have := hNb _ _ (neg_ne_zero.1 hA) b hbT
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
        rw [d_insert η x fun b hb => hlt b (hBT hb)]
        have hs : ∑ b ∈ B, sn b B • (η (sh x b) (insert a (B.erase b)) - η x (insert a (B.erase b))) =
            if (x a).val + 1 = ℓ then - part a ω ℓ x B else 0 := by
          have : ∀ b ∈ B, sn b B • (η (sh x b) (insert a (B.erase b)) - η x (insert a (B.erase b))) =
              if (x a).val + 1 = ℓ then - (sn b B • (N (sh x b) (B.erase b) - N x (B.erase b))) else 0 := fun b hb => by
            have hba : b ≠ a := ne_of_mem_of_not_mem hb hB
            rw [e1 _ _ (mem_insert_self _ _), e1 _ _ (mem_insert_self _ _), sh_ne x hba,
              erase_insert (fun h => hB (mem_of_mem_erase h))]
            split_ifs
            · rw [← smul_neg]; congr 1; abel
            · simp
          rw [sum_congr rfl this]
          split_ifs
          · rw [sum_neg_distrib]; exact congrArg Neg.neg (hNd x B hBT)
          · simp
        rw [hs, e2 x B hB, e2 _ B hB]
        have hpi : ∀ m, part a ω m (sh x a) B = part a ω m x B := fun m => part_indep _ _ _ _ _ _
        have hps := part_succ a ω (x a).val x hB
        rw [ZMod.natCast_zmod_val, update_eq_self] at hps
        have hz : ℓ ≤ (x a).val → ω x (insert a B) = 0 := fun h2 => by
          by_contra hn
          have := (hb _ _ hn a haI).1; have := hℓ a; omega
        have hℓa := hℓ a
        rcases val_sh x a with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h3, hpi]
        · rcases lt_trichotomy ((x a).val + 1) ℓ with h4 | h4 | h4
          · rw [if_pos h4, if_pos (by omega : (x a).val < ℓ), if_neg (by omega), hps]; abel
          · rw [if_neg (by omega : ¬ (x a).val + 1 < ℓ), if_pos (by omega : (x a).val < ℓ), if_pos h4, ← h4, hps]; abel
          · rw [if_neg (by omega : ¬ (x a).val + 1 < ℓ), if_neg (by omega : ¬ (x a).val < ℓ), if_neg (by omega), hz (by omega)]; simp
        · rw [if_neg (by omega : ¬ (x a).val < ℓ), if_neg (by omega : ¬ (x a).val + 1 = ℓ), hz (by omega)]
          simp [part]
      · have hAT : A ⊆ T := fun b hb => (mem_insert.1 (hA hb)).resolve_left (ne_of_mem_of_not_mem hb h1)
        have : d η x A = if (x a).val < ℓ then d (part a ω (x a).val) x A else 0 := by
          unfold d
          have : ∀ b ∈ A, sn b A • (η (sh x b) (A.erase b) - η x (A.erase b)) = if (x a).val < ℓ then
              sn b A • (part a ω (x a).val (sh x b) (A.erase b) - part a ω (x a).val x (A.erase b)) else 0 := fun b hb => by
            have hba : b ≠ a := ne_of_mem_of_not_mem hb h1
            have h2 : a ∉ A.erase b := fun h => h1 (mem_of_mem_erase h)
            rw [e2 _ _ h2, e2 _ _ h2, sh_ne x hba]
            split_ifs <;> simp
          rw [sum_congr rfl this]
          split_ifs <;> simp
        rw [this]
        split_ifs with h2
        · rw [d_part hlt hc _ x hAT, h0a x A h1, ZMod.natCast_zmod_val, update_eq_self, sub_zero]
        · by_contra hn
          exact h2 (hb _ _ (Ne.symm hn) a haI).1

theorem indep_all {ω : Co n Z} {k : ℤ} (h : On ∅ k ω) (x : Pt n) (A : Finset ι) : ω x A = ω 0 A := by
  have : ∀ S : Finset ι, ω (S.piecewise 0 x) A = ω x A := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [piecewise_insert, h.indep _ _ a (notMem_empty a), ih]
  rw [← this univ, piecewise_univ]

theorem period_part {a : ι} (ω : Co n Z) {B : Finset ι} (ha : a ∉ B) :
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

/-- **A closed cochain on the torus without periods is a coboundary.** -/
theorem exists_primitive (T : Finset ι) : ∀ (k : ℤ) (ω : Co n Z), On T k ω → ClosedOn T ω →
    (∀ B ⊆ T, period ω B = 0) → ∃ η : Co n Z, On T (k - 1) η ∧ ∀ x, ∀ A ⊆ T, d η x A = ω x A := by
  induction T using Finset.induction_on_min with
  | empty =>
    intro k ω h _ hp
    refine ⟨0, ⟨fun x A h => absurd rfl h, fun _ _ _ _ _ => rfl⟩, fun x A hA => ?_⟩
    rw [d_zero, subset_empty.1 hA, indep_all h]
    have h1 := hp ∅ subset_rfl
    have h2 : (plane ∅ : Finset (Pt n)) = {0} := by
      ext x; simp [plane, funext_iff]
    rw [period, h2, sum_singleton] at h1
    exact h1.symm
  | insert a T hlt ih =>
    have ha : a ∉ T := fun h => lt_irrefl _ (hlt a h)
    intro k ω h hc hp
    have haI := mem_insert_self a T
    have hsub : ∀ {A : Finset ι}, A ⊆ T → A ⊆ insert a T := fun hA => hA.trans (subset_insert _ _)
    have hnot : ∀ {A : Finset ι}, A ⊆ T → a ∉ A := fun hA h => ha (hA h)
    obtain ⟨N, hN, hNd⟩ := ih (k - 1) (part a ω (n a)) (part_on ha h (n a))
      (fun x A hA => by rw [d_part hlt hc (n a) x hA, ZMod.natCast_self, sub_self])
      (fun B hB => by rw [period_part ω (hnot hB)]; exact hp _ (insert_subset_insert a hB))
    let r : Co n Z := fun x A => if a ∈ A then 0 else ω (update x a 0) A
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
    let η : Co n Z := fun x A => if a ∈ A then (if (x a).val + 1 = n a then - N x (A.erase a) else 0) else
      part a ω (x a).val x A + R x A
    have e1 : ∀ x A, a ∈ A → η x A = if (x a).val + 1 = n a then - N x (A.erase a) else 0 := fun x A h => if_pos h
    have e2 : ∀ x A, a ∉ A → η x A = part a ω (x a).val x A + R x A := fun x A h => if_neg h
    refine ⟨η, ⟨fun x A hA => ?_, fun x A b hbT s => ?_⟩, fun x A hA => ?_⟩
    · by_cases h1 : a ∈ A
      · rw [e1 x A h1] at hA; split_ifs at hA with h2
        · obtain ⟨h3, h4⟩ := hN.sub _ _ (neg_ne_zero.1 hA)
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
        rw [d_insert η x fun b hb => hlt b (hBT hb)]
        have hs : ∑ b ∈ B, sn b B • (η (sh x b) (insert a (B.erase b)) - η x (insert a (B.erase b))) =
            if (x a).val + 1 = n a then - part a ω (n a) x B else 0 := by
          have : ∀ b ∈ B, sn b B • (η (sh x b) (insert a (B.erase b)) - η x (insert a (B.erase b))) =
              if (x a).val + 1 = n a then - (sn b B • (N (sh x b) (B.erase b) - N x (B.erase b))) else 0 := fun b hb => by
            have hba : b ≠ a := ne_of_mem_of_not_mem hb hB
            rw [e1 _ _ (mem_insert_self _ _), e1 _ _ (mem_insert_self _ _), sh_ne x hba,
              erase_insert (fun h => hB (mem_of_mem_erase h))]
            split_ifs
            · rw [← smul_neg]; congr 1; abel
            · simp
          rw [sum_congr rfl this]
          split_ifs
          · rw [sum_neg_distrib]; exact congrArg Neg.neg (hNd x B hBT)
          · simp
        rw [hs, e2 x B hB, e2 _ B hB]
        have hpi : ∀ m, part a ω m (sh x a) B = part a ω m x B := fun m => part_indep _ _ _ _ _ _
        have hRi : R (sh x a) B = R x B := hR.indep _ _ a ha _
        have hps := part_succ a ω (x a).val x hB
        rw [ZMod.natCast_zmod_val, update_eq_self] at hps
        rcases val_sh x a with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h3, hpi, hRi]
        · rw [if_neg (by omega), hps]; abel
        · have h0 : part a ω 0 x B = 0 := by simp [part]
          rw [if_pos h2, h0, congrArg (fun m => part a ω m x B) h2.symm, hps]; abel
      · have : d η x A = d (part a ω (x a).val) x A + d R x A := by
          unfold d
          rw [← sum_add_distrib]
          refine sum_congr rfl fun b hb => ?_
          rw [← smul_add]
          have h2 : a ∉ A.erase b := fun h => h1 (mem_of_mem_erase h)
          rw [e2 _ _ h2, e2 _ _ h2, sh_ne x (ne_of_mem_of_not_mem hb h1)]
          congr 1; abel
        have hAT : A ⊆ T := fun b hb => (mem_insert.1 (hA hb)).resolve_left (ne_of_mem_of_not_mem hb h1)
        rw [this, d_part hlt hc _ x hAT, hRd x A hAT, er x A h1, ZMod.natCast_zmod_val, update_eq_self]
        abel

/-! ## On all axes -/

/-- Cochains of degree `k`. -/
def Deg (k : ℤ) (ω : Co n Z) : Prop := ∀ x A, ω x A ≠ 0 → (#A : ℤ) = k

theorem Deg.on {k : ℤ} {ω : Co n Z} (h : Deg k ω) : On univ k ω :=
  ⟨fun x A hA => ⟨subset_univ _, h x A hA⟩, fun _ _ b hb _ => absurd (mem_univ b) hb⟩

theorem Deg.add {k : ℤ} {ω η : Co n Z} (h : Deg k ω) (h' : Deg k η) : Deg k (ω + η) := fun x A hA => by
  by_cases h1 : ω x A = 0
  · exact h' x A fun h2 => hA (by simp [h1, h2])
  · exact h x A h1

theorem box_exact {z : Pt n} {ℓ : ℕ} (hℓ : ∀ a, ℓ < n a) {k : ℤ} (hk : k < Fintype.card ι) {ω : Co n Z} (hω : Deg k ω)
    (hd : d ω = 0) (hs : ∀ x A, ω x A ≠ 0 → Inside z ℓ x A) :
    ∃ η : Co n Z, Deg (k - 1) η ∧ (∀ x A, η x A ≠ 0 → Inside z ℓ x A) ∧ d η = ω := by
  have hsh : ∀ (x : Pt n) a w, sh (x + w) a = sh x a + w := fun x a w => by
    funext c
    by_cases h : c = a
    · subst h; simp only [sh, update_self, Pi.add_apply]; ring
    · simp only [sh, update_of_ne h, Pi.add_apply]
  have hdt : ∀ (θ : Co n Z) w, d (fun x A => θ (x + w) A) = fun x A => d θ (x + w) A := fun θ w => by
    funext x A; simp only [d, hsh]
  obtain ⟨η, h1, h2, h3⟩ := exists_primitive_box hℓ univ k (fun x A => ω (x + z) A)
    (Deg.on fun x A h => hω _ A h) (by simpa using hk) (fun x A _ => by rw [hdt, hd]; rfl)
    (fun x A h a _ => by simpa using hs _ _ h a)
  refine ⟨fun x A => η (x + -z) A, fun x A h => (h1.sub _ _ h).2, fun x A h a => ?_, ?_⟩
  · simpa [sub_eq_add_neg] using h2 _ _ h a (mem_univ a)
  · rw [hdt]; funext x A
    rw [h3 _ A (subset_univ A)]; simp

theorem box_period {z : Pt n} {ℓ : ℕ} (hℓ : ∀ a, ℓ < n a) {k : ℤ} (hk : k < Fintype.card ι) {ω : Co n Z} (hω : Deg k ω)
    (hd : d ω = 0) (hs : ∀ x A, ω x A ≠ 0 → Inside z ℓ x A) (B : Finset ι) : period ω B = 0 := by
  obtain ⟨η, -, -, rfl⟩ := box_exact hℓ hk hω hd hs
  exact period_d η B

theorem torus_exact {k : ℤ} {ω : Co n Z} (hω : Deg k ω) (hd : d ω = 0) (hp : ∀ B, period ω B = 0) :
    ∃ η : Co n Z, Deg (k - 1) η ∧ d η = ω := by
  obtain ⟨η, h1, h2⟩ := exists_primitive univ k ω hω.on (fun x A _ => by rw [hd]; rfl) fun B _ => hp B
  exact ⟨η, fun x A h => (h1.sub x A h).2, by funext x A; exact h2 x A (subset_univ A)⟩

end YangMills.FluxRare.Cochain

#print axioms YangMills.FluxRare.Cochain.box_exact
#print axioms YangMills.FluxRare.Cochain.torus_exact
