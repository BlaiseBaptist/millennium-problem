import MassGap.FluxBridgeCochain

/-! # Cochains with tame support

A set of sites is `Tame ℓ ρ` if every chain in it with steps at most `ℓ` ends at distance at most `ρ`.

* `exists_fill`: a closed cochain below the top degree with tame support is a coboundary, near its support;
* `exists_drop`: a primitive with tame support can be cut down to the neighbourhood of the coboundary. This holds in every degree;
* `period_tame`: a closed cochain with tame support has no periods;
* `period_two`: the same for a sum of two parts, one with short pieces and one that is tame on a larger scale. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxBridge
open Function Finset Cochain

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} [∀ i, NeZero (n i)]

/-! ## Distances -/

/-- The distance on a circle. -/
def cd {m : ℕ} (a b : ZMod m) : ℕ := (a - b).valMinAbs.natAbs

theorem cd_self {m : ℕ} (a : ZMod m) : cd a a = 0 := by simp [cd]
theorem cd_comm {m : ℕ} (a b : ZMod m) : cd a b = cd b a := by
  unfold cd; rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
theorem cd_tri {m : ℕ} (a b c : ZMod m) : cd a c ≤ cd a b + cd b c := by
  unfold cd
  rw [← sub_add_sub_cancel a b c]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
theorem cd_of_eq {m : ℕ} [NeZero m] {a b : ZMod m} {z : ℤ} (h : a - b = (z : ZMod m)) : cd a b ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two _ _ _ (by rw [ZMod.coe_valMinAbs, h]) (ZMod.natAbs_valMinAbs_le _)

/-- At distance at most `r` along each axis. -/
def Nr (r : ℕ) (x y : Pt n) : Prop := ∀ i, cd (x i) (y i) ≤ r

theorem Nr.refl (r : ℕ) (x : Pt n) : Nr r x x := fun i => by rw [cd_self]; exact Nat.zero_le _
theorem Nr.symm {r : ℕ} {x y : Pt n} (h : Nr r x y) : Nr r y x := fun i => by rw [cd_comm]; exact h i
theorem Nr.trans {r s : ℕ} {x y z : Pt n} (h : Nr r x y) (h' : Nr s y z) : Nr (r + s) x z := fun i =>
  (cd_tri _ _ _).trans (add_le_add (h i) (h' i))
theorem Nr.mono {r s : ℕ} (hrs : r ≤ s) {x y : Pt n} (h : Nr r x y) : Nr s x y := fun i => (h i).trans hrs

theorem Nr.sh (x : Pt n) (a : ι) : Nr 1 (sh x a) x := fun i => by
  by_cases h : i = a
  · subst h; exact cd_of_eq (z := 1) (by simp [Cochain.sh])
  · rw [Cochain.sh, update_of_ne h, cd_self]; exact Nat.zero_le _

theorem Nr.sh_sh (x : Pt n) (a b : ι) : Nr 1 (Cochain.sh x a) (Cochain.sh x b) := fun i => by
  by_cases h : i = a <;> by_cases h' : i = b
  · subst h; subst h'; rw [cd_self]; exact Nat.zero_le _
  · rw [Cochain.sh, Cochain.sh, update_of_ne h']; exact Nr.sh x a i
  · rw [Cochain.sh, Cochain.sh, update_of_ne h]; exact (Nr.sh x b).symm i
  · rw [Cochain.sh, Cochain.sh, update_of_ne h, update_of_ne h', cd_self]; exact Nat.zero_le _

/-- One step of a chain. -/
def St (ℓ : ℕ) (S : Set (Pt n)) (a b : Pt n) : Prop := a ∈ S ∧ b ∈ S ∧ Nr ℓ a b

/-- Joined by a chain in `S` with steps at most `ℓ`. -/
abbrev Ch (ℓ : ℕ) (S : Set (Pt n)) : Pt n → Pt n → Prop := Relation.ReflTransGen (St ℓ S)

theorem Ch.symm {ℓ : ℕ} {S : Set (Pt n)} {a b : Pt n} (h : Ch ℓ S a b) : Ch ℓ S b a := by
  induction h with
  | refl => exact .refl
  | tail _ h' ih => exact Relation.ReflTransGen.head ⟨h'.2.1, h'.1, h'.2.2.symm⟩ ih

/-- Every chain with steps at most `ℓ` stays within distance `ρ`. -/
def Tame (ℓ ρ : ℕ) (S : Set (Pt n)) : Prop := ∀ a b, Ch ℓ S a b → Nr ρ a b

/-- The neighbourhood of radius `r`. -/
def Nb (r : ℕ) (S : Set (Pt n)) : Set (Pt n) := {x | ∃ y ∈ S, Nr r x y}

theorem subset_nb (r : ℕ) (S : Set (Pt n)) : S ⊆ Nb r S := fun x h => ⟨x, h, Nr.refl r x⟩
theorem nb_mono {r s : ℕ} (hrs : r ≤ s) {S T : Set (Pt n)} (h : S ⊆ T) : Nb r S ⊆ Nb s T :=
  fun _ ⟨y, hy, h'⟩ => ⟨y, h hy, h'.mono hrs⟩
theorem nb_nb (r s : ℕ) (S : Set (Pt n)) : Nb r (Nb s S) ⊆ Nb (r + s) S := fun _ ⟨_, ⟨z, hz, h1⟩, h2⟩ => ⟨z, hz, h2.trans h1⟩

theorem Tame.mono {ℓ ℓ' ρ ρ' : ℕ} {S S' : Set (Pt n)} (h : Tame ℓ ρ S) (hS : S' ⊆ S) (hℓ : ℓ' ≤ ℓ) (hρ : ρ ≤ ρ') : Tame ℓ' ρ' S' :=
  fun a b hab => (h a b (Relation.ReflTransGen.mono (p := St ℓ S) (fun _ _ ⟨h1, h2, h3⟩ => ⟨hS h1, hS h2, h3.mono hℓ⟩) a b hab)).mono hρ

theorem Tame.nb {ℓ ρ r : ℕ} {S : Set (Pt n)} (h : Tame (2 * r + ℓ) ρ S) : Tame ℓ (ρ + 2 * r) (Nb r S) := by
  intro a b hab
  by_cases hne : a = b
  · subst hne; exact Nr.refl _ _
  have key : a ∈ Nb r S → ∀ a' ∈ S, Nr r a a' → ∃ b' ∈ S, Nr r b b' ∧ Ch (2 * r + ℓ) S a' b' := by
    intro _ a' ha' haa'
    clear hne
    induction hab with
    | refl => exact ⟨a', ha', haa', .refl⟩
    | tail _ h' ih =>
      obtain ⟨b', hb', h1, h2⟩ := ih
      obtain ⟨c', hc', h3⟩ := h'.2.1
      refine ⟨c', hc', h3, h2.tail ⟨hb', hc', ?_⟩⟩
      exact ((h1.symm.trans h'.2.2).trans h3).mono (by omega)
  have ha : a ∈ Nb r S := by
    rcases Relation.ReflTransGen.cases_head hab with h1 | ⟨c, h1, -⟩
    · exact absurd h1 hne
    · exact h1.1
  obtain ⟨a', ha', haa'⟩ := ha
  obtain ⟨b', -, h1, h2⟩ := key ⟨a', ha', haa'⟩ a' ha' haa'
  exact ((haa'.trans (h _ _ h2)).trans h1.symm).mono (by omega)

/-! ## Supports and restriction -/

/-- The sites that carry a nonzero cell. -/
def Sp (ω : Co n) : Set (Pt n) := {x | ∃ A, ω x A ≠ 0}

theorem sp_add (ω η : Co n) : Sp (ω + η) ⊆ Sp ω ∪ Sp η := fun x ⟨A, h⟩ => by
  by_cases h1 : ω x A = 0
  · exact Or.inr ⟨A, fun h2 => h (by simp [h1, h2])⟩
  · exact Or.inl ⟨A, h1⟩

theorem not_sp {ω : Co n} {x : Pt n} (h : x ∉ Sp ω) (A : Finset ι) : ω x A = 0 := by
  by_contra hn; exact h ⟨A, hn⟩

open Classical in
/-- The part of a cochain on the sites in `K`. -/
def rs (K : Set (Pt n)) (ω : Co n) : Co n := fun x A => if x ∈ K then ω x A else 0

theorem rs_deg {K : Set (Pt n)} {ω : Co n} {k : ℤ} (h : Deg k ω) : Deg k (rs K ω) := fun x A hA => by
  unfold rs at hA; split_ifs at hA
  · exact h x A hA
  · exact absurd rfl hA

theorem sp_rs (K : Set (Pt n)) (ω : Co n) : Sp (rs K ω) ⊆ Sp ω ∩ K := fun x ⟨A, hA⟩ => by
  unfold rs at hA; split_ifs at hA with h
  · exact ⟨⟨A, hA⟩, h⟩
  · exact absurd rfl hA

/-- The sites of the cell `(x, A)` that matter for `d`. -/
def Cp (x : Pt n) (A : Finset ι) (y : Pt n) : Prop := y = x ∨ ∃ a ∈ A, y = sh x a

theorem Cp.near {x : Pt n} {A : Finset ι} {y z : Pt n} (h : Cp x A y) (h' : Cp x A z) : Nr 1 y z := by
  rcases h with rfl | ⟨a, -, rfl⟩ <;> rcases h' with rfl | ⟨b, -, rfl⟩
  · exact Nr.refl _ _
  · exact (Nr.sh _ b).symm
  · exact Nr.sh _ a
  · exact Nr.sh_sh _ a b

theorem d_congr_cp {ω η : Co n} {x : Pt n} {A : Finset ι} (h : ∀ y, Cp x A y → ∀ B, ω y B = η y B) : d ω x A = d η x A :=
  sum_congr rfl fun a ha => by rw [h x (Or.inl rfl), h _ (Or.inr ⟨a, ha, rfl⟩)]

theorem d_eq_zero_cp {ω : Co n} {x : Pt n} {A : Finset ι} (h : ∀ y, Cp x A y → y ∉ Sp ω) : d ω x A = 0 :=
  sum_eq_zero fun a ha => by rw [not_sp (h x (Or.inl rfl)), not_sp (h _ (Or.inr ⟨a, ha, rfl⟩)), add_zero]

theorem sp_d (ω : Co n) : Sp (d ω) ⊆ Nb 1 (Sp ω) := fun x ⟨A, hA⟩ => by
  by_contra hn
  refine hA (d_eq_zero_cp fun y hy h => hn ⟨y, h, ?_⟩)
  exact Cp.near (Or.inl rfl) hy

/-- `K` does not cut the pieces of `ω`. -/
def Sat (K : Set (Pt n)) (ω : Co n) : Prop := ∀ x y, x ∈ Sp ω → y ∈ Sp ω → Nr 1 x y → x ∈ K → y ∈ K

theorem d_rs {K : Set (Pt n)} {ω : Co n} (hK : Sat K ω) {x : Pt n} {A : Finset ι} {y : Pt n} (hy : Cp x A y) (h1 : y ∈ Sp ω) (h2 : y ∈ K) :
    d (rs K ω) x A = d ω x A := d_congr_cp fun z hz B => by
  unfold rs; split_ifs with h
  · rfl
  · exact (not_sp (fun h' => h (hK y z h1 h' (hy.near hz) h2)) B).symm

theorem d_rs_zero {K : Set (Pt n)} {ω : Co n} {x : Pt n} {A : Finset ι} (h : ∀ y, Cp x A y → y ∈ Sp ω → y ∉ K) : d (rs K ω) x A = 0 :=
  d_eq_zero_cp fun y hy h' => h y hy (sp_rs K ω h').1 (sp_rs K ω h').2

theorem d_rs_closed {K : Set (Pt n)} {ω : Co n} (hK : Sat K ω) (hd : d ω = 0) : d (rs K ω) = 0 := by
  funext x A
  by_cases h : ∃ y, Cp x A y ∧ y ∈ Sp ω ∧ y ∈ K
  · obtain ⟨y, h1, h2, h3⟩ := h
    rw [d_rs hK h1 h2 h3, hd]
  · push Not at h
    exact d_rs_zero h

/-! ## Filling -/

theorem inside_of_nr {ρ : ℕ} {x z : Pt n} (h : Nr ρ x z) (hn : ∀ i, 2 * ρ + 2 < n i) (A : Finset ι) :
    Inside (fun i => z i - ((ρ + 1 : ℕ) : ZMod (n i))) (2 * ρ + 2) x A := fun i => by
  obtain ⟨m, hm⟩ : ∃ m, m = (x i - z i).valMinAbs := ⟨_, rfl⟩
  have h1 : m.natAbs ≤ ρ := hm ▸ h i
  have hi := hn i
  have h2 : x i - (z i - (ρ + 1 : ℕ)) = ((m + (ρ + 1 : ℕ)).toNat : ℕ) := by
    have h3 : ((m + (ρ + 1 : ℕ)).toNat : ℤ) = m + (ρ + 1 : ℕ) := Int.toNat_of_nonneg (by omega)
    have h4 := congrArg (Int.cast (R := ZMod (n i))) h3
    rw [Int.cast_natCast] at h4
    rw [h4]; push_cast; rw [hm, ZMod.coe_valMinAbs]; ring
  dsimp only
  rw [h2, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem nr_of_inside {ρ : ℕ} {x z : Pt n} {A : Finset ι} (h : Inside (fun i => z i - ((ρ + 1 : ℕ) : ZMod (n i))) (2 * ρ + 2) x A) :
    Nr (ρ + 1) x z := fun i => by
  obtain ⟨m, hm⟩ : ∃ m, m = (x i - (z i - (ρ + 1 : ℕ))).val := ⟨_, rfl⟩
  have h0 : m < 2 * ρ + 2 := hm ▸ (h i).1
  refine (cd_of_eq (z := (m : ℤ) - (ρ + 1 : ℕ)) ?_).trans (by omega)
  have : ((m : ℕ) : ZMod (n i)) = x i - (z i - (ρ + 1 : ℕ)) := by rw [hm, ZMod.natCast_zmod_val]
  push_cast at this ⊢; rw [this]; ring

theorem deg_zero (k : ℤ) : Deg k (0 : Co n) := fun _ _ h => absurd rfl h

theorem deg_sum {J : Type*} (s : Finset J) {k : ℤ} {f : J → Co n} (h : ∀ j ∈ s, Deg k (f j)) : Deg k (∑ j ∈ s, f j) := by
  intro x A hA
  rw [Finset.sum_apply, Finset.sum_apply] at hA
  obtain ⟨j, hj, h1⟩ := exists_ne_zero_of_sum_ne_zero hA
  exact h j hj x A h1

theorem d_deg {ω : Co n} {k : ℤ} (h : Deg k ω) : Deg (k + 1) (d ω) := fun x A hA => by
  obtain ⟨a, ha, h1⟩ := exists_ne_zero_of_sum_ne_zero hA
  have h2 := card_erase_add_one ha
  by_cases h3 : ω x (A.erase a) = 0
  · have := h _ _ (fun h4 => h1 (by rw [h3, h4, add_zero]) : ω (sh x a) (A.erase a) ≠ 0)
    omega
  · have := h _ _ h3; omega

/-- **Filling below the top degree.** -/
theorem exists_fill {ω : Co n} {k : ℤ} (hω : Deg k ω) (hk : k < Fintype.card ι) (hd : d ω = 0) {S : Set (Pt n)} (hS : Sp ω ⊆ S) {ρ : ℕ}
    (ht : Tame 1 ρ S) (hn : ∀ i, 2 * ρ + 2 < n i) : ∃ η : Co n, Deg (k - 1) η ∧ d η = ω ∧ Sp η ⊆ Nb (ρ + 1) S := by
  classical
  let s : Setoid (Pt n) := ⟨Ch 1 S, fun _ => .refl, fun h => h.symm, fun h h' => h.trans h'⟩
  haveI : Fintype (Quotient s) := Fintype.ofFinite _
  let K : Quotient s → Set (Pt n) := fun q => {x | (⟦x⟧ : Quotient s) = q}
  have sat : ∀ q, Sat (K q) ω := fun q x y hx hy hxy hq => by
    have : (⟦y⟧ : Quotient s) = ⟦x⟧ := Quotient.sound (Ch.symm (.single ⟨hS hx, hS hy, hxy⟩))
    exact this.trans hq
  have piece : ∀ q, ∃ η : Co n, Deg (k - 1) η ∧ d η = rs (K q) ω ∧ Sp η ⊆ Nb (ρ + 1) S := fun q => by
    by_cases h0 : ∃ z, z ∈ Sp ω ∧ z ∈ K q
    · obtain ⟨z, hz, hzq⟩ := h0
      obtain ⟨η, h1, h2, h3⟩ := box_exact (z := fun i => z i - ((ρ + 1 : ℕ) : ZMod (n i))) hn (rs_deg (K := K q) hω)
        (sum_eq_zero fun x _ => by
          by_contra h
          have := rs_deg (K := K q) hω x univ h
          rw [card_univ] at this; omega) (d_rs_closed (sat q) hd) (fun x A hA => by
          have hx := sp_rs _ _ ⟨A, hA⟩
          exact inside_of_nr (ht x z (Quotient.exact (hx.2.trans hzq.symm))) hn A)
      exact ⟨η, h1, h3, fun x ⟨A, hA⟩ => ⟨z, hS hz, nr_of_inside (h2 x A hA)⟩⟩
    · push Not at h0
      refine ⟨0, deg_zero _, ?_, fun x ⟨A, h⟩ => absurd rfl h⟩
      rw [d_zero]; funext x A
      by_contra h
      have := sp_rs _ _ (⟨A, Ne.symm h⟩ : x ∈ Sp (rs (K q) ω))
      exact h0 x this.1 this.2
  choose η h1 h2 h3 using piece
  refine ⟨∑ q, η q, deg_sum _ fun q _ => h1 q, ?_, fun x ⟨A, hA⟩ => ?_⟩
  · rw [d_sum, sum_congr rfl fun q _ => h2 q]
    funext x A
    rw [Finset.sum_apply, Finset.sum_apply, sum_eq_single (⟦x⟧ : Quotient s)]
    · exact if_pos rfl
    · exact fun q _ hq => if_neg fun h => hq (Eq.symm h)
    · exact fun h => absurd (mem_univ _) h
  · rw [Finset.sum_apply, Finset.sum_apply] at hA
    obtain ⟨q, -, h⟩ := exists_ne_zero_of_sum_ne_zero hA
    exact h3 q ⟨A, h⟩

/-- **Cutting a primitive down** to the neighbourhood of its coboundary. -/
theorem exists_drop {ω η₀ : Co n} {k : ℤ} (hη : Deg k η₀) (hd : d η₀ = ω) {S S' : Set (Pt n)} (hS : Sp ω ⊆ S) (hSS : S ⊆ S') (hS' : Sp η₀ ⊆ S')
    {ρ : ℕ} (ht : Tame 1 ρ S') : ∃ η : Co n, Deg k η ∧ d η = ω ∧ Sp η ⊆ Nb ρ S := by
  let K : Set (Pt n) := {x | ∃ y ∈ S, Ch 1 S' y x}
  have sat : Sat K η₀ := fun x y hx hy hxy ⟨z, hz, h⟩ => ⟨z, hz, h.tail ⟨hS' hx, hS' hy, hxy⟩⟩
  refine ⟨rs K η₀, rs_deg hη, ?_, fun x h => ?_⟩
  · funext x A
    by_cases h : ∃ y, Cp x A y ∧ y ∈ Sp η₀ ∧ y ∈ K
    · obtain ⟨y, h1, h2, h3⟩ := h
      rw [d_rs sat h1 h2 h3, hd]
    · push Not at h
      rw [d_rs_zero h]
      by_contra hn
      have hx : x ∈ S := hS ⟨A, Ne.symm hn⟩
      refine hn ?_
      rw [← hd]
      exact (d_eq_zero_cp fun y hy h' => h y hy h' ⟨x, hx, .single ⟨hSS hx, hS' h', Cp.near (Or.inl rfl) hy⟩⟩).symm
  · obtain ⟨-, y, hy, h⟩ := sp_rs K η₀ h
    exact ⟨y, hy, (ht _ _ h).symm⟩

/-- A closed cochain with tame support has no periods. -/
theorem period_tame {ω : Co n} {k : ℤ} (hω : Deg k ω) (hk : k < Fintype.card ι) (hd : d ω = 0) {S : Set (Pt n)} (hS : Sp ω ⊆ S) {ρ : ℕ}
    (ht : Tame 1 ρ S) (hn : ∀ i, 2 * ρ + 2 < n i) (B : Finset ι) : period ω B = 0 := by
  obtain ⟨η, -, h, -⟩ := exists_fill hω hk hd hS ht hn
  rw [← h, period_d]

/-- **Two scales.** `v` has short pieces, which may be dense. `X` is tame on a larger scale. If the sum is closed it has no periods. -/
theorem period_two {v X : Co n} {k : ℤ} (hv : Deg k v) (hX : Deg k X) (hk : k < Fintype.card ι) (hd : d (v + X) = 0) {S T : Set (Pt n)}
    (hS : Sp v ⊆ S) (hT : Sp X ⊆ T) {r ρ : ℕ} (hr : Tame 1 r S) (hρ : Tame 1 ρ (Nb (r + 1) T)) (rn : ∀ i, 2 * r + 2 < n i)
    (hn : ∀ i, 2 * ρ + 2 < n i) (B : Finset ι) : period (v + X) B = 0 := by
  let K : Set (Pt n) := {x | ∃ y ∈ T, ∃ z, Nr 1 z y ∧ Ch 1 S z x}
  have sat : Sat K v := fun x y hx hy hxy ⟨t, ht, z, hz, h⟩ => ⟨t, ht, z, hz, h.tail ⟨hS hx, hS hy, hxy⟩⟩
  have satc : Sat Kᶜ v := fun x y hx hy hxy h h' => h (sat y x hy hx hxy.symm h')
  have split : v = rs K v + rs Kᶜ v := by
    funext x A
    by_cases h : x ∈ K <;> simp [rs, h]
  have dv : ∀ x A, d v x A = d X x A := fun x A => by
    have h := congrFun (congrFun hd x) A
    rw [d_add] at h
    exact CharTwo.add_eq_zero.1 h
  have c2 : d (rs Kᶜ v) = 0 := by
    funext x A
    by_cases h : ∃ y, Cp x A y ∧ y ∈ Sp v ∧ y ∈ Kᶜ
    · obtain ⟨y, h1, h2, h3⟩ := h
      rw [d_rs satc h1 h2 h3, dv]
      refine d_eq_zero_cp fun z hz h' => h3 ⟨z, hT h', y, h1.near hz, .refl⟩
    · push Not at h
      exact d_rs_zero h
  have p2 : period (rs Kᶜ v) B = 0 := period_tame (rs_deg hv) hk c2 ((sp_rs _ _).trans (Set.inter_subset_left.trans hS)) hr rn B
  have e : v + X = (rs K v + X) + rs Kᶜ v := by nth_rewrite 1 [split]; abel
  have c1 : d (rs K v + X) = 0 := by
    have := hd
    rw [e, d_add, c2, add_zero] at this; exact this
  rw [e, period_add, p2, add_zero]
  refine period_tame ((rs_deg hv).add hX) hk c1 ((sp_add _ _).trans (Set.union_subset (fun x hx => ?_) (hT.trans (subset_nb _ _)))) hρ hn B
  obtain ⟨-, t, ht, z, hz, h⟩ := sp_rs _ _ hx
  exact ⟨t, ht, (hr _ _ h).symm.trans hz⟩

end YangMills.FluxBridge

#print axioms YangMills.FluxBridge.exists_fill
#print axioms YangMills.FluxBridge.exists_drop
#print axioms YangMills.FluxBridge.period_two
