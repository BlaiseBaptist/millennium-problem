import MassGap.FluxBridgeTame

/-! # The flux of a 2-cochain, slice by slice

`ω` is a 2-cochain on a torus of dimension four, for example the signs of the traces of a lift. `a` is the time axis. The set `J` where `ω` is not closed
is a set of lines.

* `mag` is the magnetic flux of one slice. It depends on `ω` in this slice only;
* `ele` is the electric flux of one step. It depends on `ω` in the two slices and on the plaquettes between them only;
* `exists_flux`: if `J` is tame on three scales, then there is a closed 2-cochain that differs from `ω` near `J` only. Its periods are `mag` of any slice and
  the sum of `ele` over all steps.

A line may cross a slice. The slice then sees points with a charge. The two points where a short line crosses are near to each other, and `exists_drop` joins
them. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxBridge
open Function Finset Cochain

variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)]

/-- The sides without the axis `a`. -/
abbrev Sd (n : Fin 4 → ℕ) (a : Fin 4) : Fin 3 → ℕ := fun k => n (a.succAbove k)

/-- The site at time `t` and position `y`. -/
def ins (a : Fin 4) (t : ZMod (n a)) (y : Pt (Sd n a)) : Pt n := Fin.insertNth (α := fun i => ZMod (n i)) a t y

theorem ins_same (a : Fin 4) (t : ZMod (n a)) (y : Pt (Sd n a)) : ins a t y a = t := Fin.insertNth_apply_same _ _ _
theorem ins_succ (a : Fin 4) (t : ZMod (n a)) (y : Pt (Sd n a)) (k : Fin 3) : ins a t y (a.succAbove k) = y k :=
  Fin.insertNth_apply_succAbove (α := fun i => ZMod (n i)) _ _ _ _

theorem ins_eta (a : Fin 4) (x : Pt n) : ins a (x a) (fun k => x (a.succAbove k)) = x := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨k, rfl⟩
  · exact ins_same _ _ _
  · exact ins_succ _ _ _ _

/-- Cells of a slice as cells of the torus. -/
def up (a : Fin 4) (A : Finset (Fin 3)) : Finset (Fin 4) := A.map (Fin.succAboveEmb a)

theorem not_mem_up (a : Fin 4) (A : Finset (Fin 3)) : a ∉ up a A := by
  simp [up, Fin.succAbove_ne]

theorem mem_up (a : Fin 4) (A : Finset (Fin 3)) (k : Fin 3) : a.succAbove k ∈ up a A ↔ k ∈ A := by simp [up]

/-- The part of a cell in the slice. -/
def dn (a : Fin 4) (A : Finset (Fin 4)) : Finset (Fin 3) := {k | a.succAbove k ∈ A}

theorem dn_up (a : Fin 4) (A : Finset (Fin 3)) : dn a (up a A) = A := by ext k; simp [dn, mem_up]
theorem dn_insert (a : Fin 4) (A : Finset (Fin 3)) : dn a (insert a (up a A)) = A := by
  ext k; simp [dn, mem_up, Fin.succAbove_ne]

theorem cell_cases (a : Fin 4) (A : Finset (Fin 4)) : A = up a (dn a A) ∨ A = insert a (up a (dn a A)) := by
  by_cases h : a ∈ A
  · right; ext i
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨k, rfl⟩
    · simp [h]
    · simp [dn, mem_up, Fin.succAbove_ne]
  · left; ext i
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨k, rfl⟩
    · simp [h, not_mem_up]
    · simp [dn, mem_up]

theorem up_erase (a : Fin 4) (A : Finset (Fin 3)) (k : Fin 3) : (up a A).erase (a.succAbove k) = up a (A.erase k) :=
  (map_erase (Fin.succAboveEmb a) A k).symm

theorem sh_ins (a : Fin 4) (t : ZMod (n a)) (y : Pt (Sd n a)) (k : Fin 3) : sh (ins a t y) (a.succAbove k) = ins a t (sh y k) := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨j, rfl⟩
  · rw [sh, update_of_ne (Fin.ne_succAbove _ _), ins_same, ins_same]
  · rw [ins_succ]
    by_cases h : j = k
    · subst h; rw [sh, sh, update_self, update_self, ins_succ]
    · rw [sh, sh, update_of_ne h, update_of_ne (fun h' => h (Fin.succAbove_right_injective h')), ins_succ]

theorem sh_ins_time (a : Fin 4) (t : ZMod (n a)) (y : Pt (Sd n a)) : sh (ins a t y) a = ins a (t + 1) y := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨j, rfl⟩
  · rw [sh, update_self, ins_same, ins_same]
  · rw [sh, update_of_ne (Fin.succAbove_ne _ _), ins_succ, ins_succ]

/-- The cochain in the slice `t`. -/
def sl (a : Fin 4) (ω : Co n) (t : ZMod (n a)) : Co (Sd n a) := fun y A => ω (ins a t y) (up a A)
/-- The cochain on the step from `t` to `t + 1`. -/
def st (a : Fin 4) (ω : Co n) (t : ZMod (n a)) : Co (Sd n a) := fun y A => ω (ins a t y) (insert a (up a A))

theorem co_ext (a : Fin 4) {ω η : Co n} (h : ∀ t, sl a ω t = sl a η t) (h' : ∀ t, st a ω t = st a η t) : ω = η := by
  funext x A
  rw [← ins_eta a x]
  rcases cell_cases a A with hA | hA <;> rw [hA]
  · exact congrFun (congrFun (h (x a)) _) _
  · exact congrFun (congrFun (h' (x a)) _) _

theorem sl_add (a : Fin 4) (ω η : Co n) (t : ZMod (n a)) : sl a (ω + η) t = sl a ω t + sl a η t := rfl
theorem st_add (a : Fin 4) (ω η : Co n) (t : ZMod (n a)) : st a (ω + η) t = st a ω t + st a η t := rfl

theorem sl_d (a : Fin 4) (ω : Co n) (t : ZMod (n a)) : sl a (d ω) t = d (sl a ω t) := by
  funext y A
  show ∑ i ∈ up a A, _ = _
  rw [up, sum_map]
  refine sum_congr rfl fun k _ => ?_
  show ω _ ((up a A).erase (a.succAbove k)) + ω (sh _ (a.succAbove k)) ((up a A).erase (a.succAbove k)) = _
  rw [up_erase, sh_ins]; rfl

theorem st_d (a : Fin 4) (ω : Co n) (t : ZMod (n a)) : st a (d ω) t = d (st a ω t) + sl a ω t + sl a ω (t + 1) := by
  funext y A
  show ∑ i ∈ insert a (up a A), _ = _
  rw [sum_insert (not_mem_up a A), erase_insert (not_mem_up a A), sh_ins_time]
  have : ∑ i ∈ up a A, (ω (ins a t y) ((insert a (up a A)).erase i) + ω (sh (ins a t y) i) ((insert a (up a A)).erase i)) = d (st a ω t) y A := by
    rw [up, sum_map]
    refine sum_congr rfl fun k _ => ?_
    show ω _ ((insert a (up a A)).erase (a.succAbove k)) + ω (sh _ (a.succAbove k)) ((insert a (up a A)).erase (a.succAbove k)) = _
    rw [erase_insert_of_ne (Fin.succAbove_ne a k).symm, up_erase, sh_ins]; rfl
  rw [this]
  show _ = d (st a ω t) y A + ω _ _ + ω _ _
  abel

/-- The cochain with given slices and steps. -/
def asm (a : Fin 4) (w e : ZMod (n a) → Co (Sd n a)) : Co n := fun x A =>
  if a ∈ A then e (x a) (fun k => x (a.succAbove k)) (dn a A) else w (x a) (fun k => x (a.succAbove k)) (dn a A)

theorem rem_ins (a : Fin 4) (t : ZMod (n a)) (y : Pt (Sd n a)) : (fun k => ins a t y (a.succAbove k)) = y := funext fun k => ins_succ a t y k

theorem sl_asm (a : Fin 4) (w e : ZMod (n a) → Co (Sd n a)) (t : ZMod (n a)) : sl a (asm a w e) t = w t := by
  funext y A
  simp only [sl, asm, if_neg (not_mem_up a A), ins_same, rem_ins, dn_up]
theorem st_asm (a : Fin 4) (w e : ZMod (n a) → Co (Sd n a)) (t : ZMod (n a)) : st a (asm a w e) t = e t := by
  funext y A
  simp only [st, asm, if_pos (mem_insert_self a _), ins_same, rem_ins, dn_insert]

theorem card_up (a : Fin 4) (A : Finset (Fin 3)) : #(up a A) = #A := card_map _

theorem deg_asm {a : Fin 4} {w e : ZMod (n a) → Co (Sd n a)} {k : ℤ} (hw : ∀ t, Deg k (w t)) (he : ∀ t, Deg (k - 1) (e t)) : Deg k (asm a w e) := by
  intro x A hA
  unfold asm at hA
  split_ifs at hA with h
  · have h1 := he _ _ _ hA
    have h2 : #A = #(dn a A) + 1 := by
      rcases cell_cases a A with h3 | h3
      · rw [h3] at h; exact absurd h (not_mem_up a _)
      · conv_lhs => rw [h3]
        rw [card_insert_of_notMem (not_mem_up a _), card_up]
    omega
  · have h1 := hw _ _ _ hA
    have h2 : #A = #(dn a A) := by
      rcases cell_cases a A with h3 | h3
      · conv_lhs => rw [h3]
        rw [card_up]
      · exact absurd (h3 ▸ mem_insert_self a _) h
    omega

theorem sl_deg {a : Fin 4} {ω : Co n} {k : ℤ} (h : Deg k ω) (t : ZMod (n a)) : Deg k (sl a ω t) := fun y A hA => by
  rw [← card_up a A]; exact h _ _ hA
theorem st_deg {a : Fin 4} {ω : Co n} {k : ℤ} (h : Deg k ω) (t : ZMod (n a)) : Deg (k - 1) (st a ω t) := fun y A hA => by
  have := h _ _ hA
  rw [card_insert_of_notMem (not_mem_up a _), card_up] at this
  push_cast at this; omega

/-! ## Periods -/

theorem mem_plane {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {B : Finset ι} {x : Pt n} :
    x ∈ plane B ↔ ∀ b ∉ B, x b = 0 := by simp [plane]

theorem period_up (a : Fin 4) (ω : Co n) (B : Finset (Fin 3)) : period ω (up a B) = period (sl a ω 0) B := by
  symm
  refine sum_bij (fun y _ => ins a 0 y) (fun y hy => ?_) (fun y _ y' _ h => ?_) (fun x hx => ?_) fun y _ => rfl
  · rw [mem_plane] at hy ⊢
    intro i hi
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨k, rfl⟩
    · exact ins_same _ _ _
    · rw [ins_succ]; exact hy k fun h => hi ((mem_up a B k).2 h)
  · rw [← rem_ins a 0 y, h, rem_ins]
  · rw [mem_plane] at hx
    refine ⟨fun k => x (a.succAbove k), mem_plane.2 fun k hk => hx _ fun h => hk ((mem_up a B k).1 h), ?_⟩
    rw [← hx a (not_mem_up a B)]; exact ins_eta a x

theorem period_time (a : Fin 4) (ω : Co n) (B : Finset (Fin 3)) : period ω (insert a (up a B)) = ∑ t, period (st a ω t) B := by
  unfold period
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ => ins a p.1 p.2) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun x hx => ?_) fun y _ => rfl
  · have hy := (mem_product.1 hp).2
    rw [mem_plane] at hy ⊢
    intro i hi
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨k, rfl⟩
    · exact absurd (mem_insert_self _ _) hi
    · rw [ins_succ]; exact hy k fun h => hi (mem_insert_of_mem ((mem_up a B k).2 h))
  · refine Prod.ext ?_ ?_
    · rw [← ins_same a p.1 p.2, h, ins_same]
    · rw [← rem_ins a p.1 p.2, h, rem_ins]
  · rw [mem_plane] at hx
    refine ⟨(x a, fun k => x (a.succAbove k)), mem_product.2 ⟨mem_univ _, mem_plane.2 fun k hk => hx _ fun h => ?_⟩, ins_eta a x⟩
    rcases mem_insert.1 h with h | h
    · exact Fin.succAbove_ne a k h
    · exact hk ((mem_up a B k).1 h)

/-- The periods of the slices of a closed cochain do not depend on the time. -/
theorem period_const (a : Fin 4) {ω : Co n} (hd : d ω = 0) (B : Finset (Fin 3)) (t : ZMod (n a)) : period (sl a ω t) B = period (sl a ω 0) B := by
  have step : ∀ t, period (sl a ω (t + 1)) B = period (sl a ω t) B := fun t => by
    have h := congrArg (fun η => period η B) (st_d a ω t)
    have h0 : st a (d ω) t = 0 := by rw [hd]; rfl
    simp only [h0, period_add, period_d, zero_add] at h
    have h1 : period (0 : Co (Sd n a)) B = 0 := by simp [period]
    rw [h1] at h
    exact (CharTwo.add_eq_zero.1 h.symm).symm
  have key : ∀ j : ℕ, period (sl a ω (j : ZMod (n a))) B = period (sl a ω 0) B := fun j => by
    induction j with
    | zero => rw [Nat.cast_zero]
    | succ j ih => rw [Nat.cast_succ, step, ih]
  rw [← ZMod.natCast_zmod_val t]; exact key _

/-! ## The flux of a slice and of a step -/

variable {m : Fin 3 → ℕ} [∀ i, NeZero (m i)]

open Classical in
/-- A fixed way to join the charges of a slice. -/
def jn (r : ℕ) (θ : Co m) : Co m := if h : ∃ q, Deg 2 q ∧ d q = θ ∧ Sp q ⊆ Nb r (Sp θ) then h.choose else 0

theorem jn_deg (r : ℕ) (θ : Co m) : Deg 2 (jn r θ) := by
  unfold jn; split_ifs with h
  · exact h.choose_spec.1
  · exact deg_zero _

open Classical in
/-- A fixed way to fill the loops of a step. -/
def fl (r : ℕ) (θ : Co m) (S : Set (Pt m)) : Co m := if h : ∃ q, Deg 1 q ∧ d q = θ ∧ Sp q ⊆ Nb r S then h.choose else 0

theorem fl_deg (r : ℕ) (θ : Co m) (S : Set (Pt m)) : Deg 1 (fl r θ S) := by
  unfold fl; split_ifs with h
  · exact h.choose_spec.1
  · exact deg_zero _

/-- **The magnetic flux of a slice.** -/
def mag (r : ℕ) (w : Co m) : Finset (Fin 3) → ZMod 2 := fun B => period (w + jn r (d w)) B

/-- The lines that leave the slab between two slices. -/
def lk (w e w' : Co m) : Co m := d e + w + w'

/-- The loops of a step. -/
def lp (r : ℕ) (w e w' : Co m) : Co m := jn r (d w) + jn r (d w') + lk w e w'

/-- Where the lines of a step are. -/
def wh (w e w' : Co m) : Set (Pt m) := Sp (d w) ∪ Sp (d w') ∪ Sp (lk w e w')

/-- **The electric flux of a step.** -/
def ele (r s : ℕ) (w e w' : Co m) : Fin 3 → ZMod 2 := fun k => period (e + fl s (lp r w e w') (wh w e w')) {k}

theorem ele_symm (r s : ℕ) (w e w' : Co m) : ele r s w' e w = ele r s w e w' := by
  have h1 : lk w' e w = lk w e w' := by unfold lk; abel
  have h2 : lp r w' e w = lp r w e w' := by unfold lp; rw [h1]; abel
  have h3 : wh w' e w = wh w e w' := by unfold wh; rw [h1, Set.union_comm (Sp (d w'))]
  unfold ele; rw [h2, h3]

/-! ## The closed cochain -/

theorem nr_ins {a : Fin 4} {r : ℕ} {t t' : ZMod (n a)} {y y' : Pt (Sd n a)} (h : cd t t' ≤ r) (h' : Nr r y y') : Nr r (ins a t y) (ins a t' y') := fun i => by
  rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨k, rfl⟩
  · rw [ins_same, ins_same]; exact h
  · rw [ins_succ, ins_succ]; exact h' k

theorem nr_of_ins {a : Fin 4} {r : ℕ} {t t' : ZMod (n a)} {y y' : Pt (Sd n a)} (h : Nr r (ins a t y) (ins a t' y')) : Nr r y y' := fun k => by
  have := h (a.succAbove k); rwa [ins_succ, ins_succ] at this

/-- The positions of `S` at the times `t` and `t + 1`. -/
def sh2 (a : Fin 4) (S : Set (Pt n)) (t : ZMod (n a)) : Set (Pt (Sd n a)) := {y | ins a t y ∈ S ∨ ins a (t + 1) y ∈ S}

theorem cd_step {m : ℕ} [NeZero m] (t : ZMod m) : cd (t + 1) t ≤ 1 := cd_of_eq (z := 1) (by simp)

/-- A tame set has tame slices. -/
theorem Tame.sh2 {a : Fin 4} {ℓ ρ : ℕ} {S : Set (Pt n)} (h : Tame (ℓ + 1) ρ S) (t : ZMod (n a)) : Tame ℓ ρ (sh2 a S t) := by
  intro y y' hy
  by_cases hne : y = y'
  · subst hne; exact Nr.refl _ _
  have T : ∀ {s s' : ZMod (n a)}, (s = t ∨ s = t + 1) → (s' = t ∨ s' = t + 1) → cd s s' ≤ 1 := by
    rintro s s' (rfl | rfl) (rfl | rfl)
    · rw [cd_self]; exact Nat.zero_le _
    · rw [cd_comm]; exact cd_step _
    · exact cd_step _
    · rw [cd_self]; exact Nat.zero_le _
  have pick : ∀ {y}, y ∈ FluxBridge.sh2 a S t → ∃ s, (s = t ∨ s = t + 1) ∧ ins a s y ∈ S := by
    rintro y (h | h)
    exacts [⟨t, Or.inl rfl, h⟩, ⟨t + 1, Or.inr rfl, h⟩]
  have key : ∀ s, (s = t ∨ s = t + 1) → ins a s y ∈ S → ∃ s', (s' = t ∨ s' = t + 1) ∧ Ch (ℓ + 1) S (ins a s y) (ins a s' y') := by
    intro s hs hS
    clear hne
    induction hy with
    | refl => exact ⟨s, hs, .refl⟩
    | @tail b _ _ h' ih =>
      obtain ⟨s', hs', c⟩ := ih
      obtain ⟨u, hu, hu'⟩ := pick h'.2.1
      obtain ⟨v, hv, hv'⟩ := pick h'.1
      refine ⟨u, hu, ?_⟩
      have m1 : ins a s' b ∈ S := by
        rcases Relation.ReflTransGen.cases_tail c with h1 | ⟨_, -, h1⟩
        · rw [h1]; exact hS
        · exact h1.2.1
      exact c.tail ⟨m1, hu', nr_ins ((T hs' hu).trans (by omega)) (h'.2.2.mono (Nat.le_succ _))⟩
  obtain ⟨s, hs, hS⟩ := pick (by
    rcases Relation.ReflTransGen.cases_head hy with h1 | ⟨c, h1, -⟩
    · exact absurd h1 hne
    · exact h1.1)
  obtain ⟨s', -, c⟩ := key s hs hS
  exact nr_of_ins (h _ _ c)

/-- **The flux of a configuration with short lines.** -/
theorem exists_flux (a : Fin 4) {ω : Co n} (hω : Deg 2 ω) {J : Set (Pt n)} (hJ : Sp (d ω) ⊆ J) {ρ₁ ρ₂ ρ₃ : ℕ} (T1 : Tame 1 ρ₁ J)
    (T2 : Tame 2 ρ₂ (Nb (ρ₁ + 1) (Sp (d ω)))) (T3 : Tame 2 ρ₃ (Nb (ρ₂ + 1) J)) (hn : ∀ i, 2 * ρ₁ + 2 < n i) (hn3 : ∀ i, 2 * ρ₃ + 2 < n i) :
    ∃ Q : Co n, Deg 2 Q ∧ d (ω + Q) = 0 ∧ Sp Q ⊆ Nb (ρ₂ + ρ₃ + 2) J ∧
      (∀ t B, mag ρ₂ (sl a ω t) B = period (ω + Q) (up a B)) ∧
      ∀ k, ∑ t, ele ρ₂ (ρ₃ + 1 + ρ₂) (sl a ω t) (st a ω t) (sl a ω (t + 1)) k = period (ω + Q) {a, a.succAbove k} := by
  obtain ⟨η, e1, e2, e3⟩ := exists_fill (d_deg hω) (by simp) (d_d ω) (subset_refl (Sp (d ω))) (T1.mono hJ le_rfl le_rfl) hn
  have e1' : Deg 2 η := e1
  -- the slices
  have hq : ∀ t : ZMod (n a), ∃ q, Deg 2 q ∧ d q = d (sl a ω t) ∧ Sp q ⊆ Nb ρ₂ (Sp (d (sl a ω t))) := fun t => by
    refine exists_drop (S' := {y | ins a t y ∈ Nb (ρ₁ + 1) (Sp (d ω))}) (sl_deg e1' t) (by rw [← sl_d, e2, sl_d]) subset_rfl (fun y ⟨A, hA⟩ => ?_)
      (fun y ⟨A, hA⟩ => e3 ⟨up a A, hA⟩)
      ((T2.sh2 t).mono (fun y hy => Or.inl hy) le_rfl le_rfl)
    rw [← sl_d] at hA; exact subset_nb _ _ ⟨_, hA⟩
  have jq : ∀ t : ZMod (n a), d (jn ρ₂ (d (sl a ω t))) = d (sl a ω t) ∧ Sp (jn ρ₂ (d (sl a ω t))) ⊆ Nb ρ₂ (Sp (d (sl a ω t))) := fun t => by
    unfold jn; rw [dif_pos (hq t)]; exact (hq t).choose_spec.2
  -- the steps
  have lkd : ∀ t : ZMod (n a), lk (sl a ω t) (st a ω t) (sl a ω (t + 1)) = st a (d ω) t := fun t => (st_d a ω t).symm
  have wJ : ∀ t : ZMod (n a), wh (sl a ω t) (st a ω t) (sl a ω (t + 1)) ⊆ sh2 a J t := fun t => by
    unfold wh
    rw [lkd, ← sl_d, ← sl_d]
    rintro y ((⟨A, h⟩ | ⟨A, h⟩) | ⟨A, h⟩)
    exacts [Or.inl (hJ ⟨_, h⟩), Or.inr (hJ ⟨_, h⟩), Or.inl (hJ ⟨_, h⟩)]
  have shn : ∀ (t : ZMod (n a)) (r : ℕ), Nb r (sh2 a J t) ⊆ sh2 a (Nb r J) t := fun t r y ⟨z, hz, h⟩ => by
    rcases hz with hz | hz
    · exact Or.inl ⟨_, hz, nr_ins (by rw [cd_self]; exact Nat.zero_le _) h⟩
    · exact Or.inr ⟨_, hz, nr_ins (by rw [cd_self]; exact Nat.zero_le _) h⟩
  have hp : ∀ t : ZMod (n a), ∃ q, Deg 1 q ∧ d q = lp ρ₂ (sl a ω t) (st a ω t) (sl a ω (t + 1)) ∧
      Sp q ⊆ Nb (ρ₃ + 1) (Nb ρ₂ (wh (sl a ω t) (st a ω t) (sl a ω (t + 1)))) := fun t => by
    have dk : Deg 2 (lk (sl a ω t) (st a ω t) (sl a ω (t + 1))) := by rw [lkd]; exact st_deg (d_deg hω) t
    refine exists_fill (((jn_deg _ _).add (jn_deg _ _)).add dk) (by simp) ?_ ?_
      ((T3.sh2 t).mono (((nb_mono (Nat.le_succ _) (wJ t))).trans (shn t _)) le_rfl le_rfl) fun i => hn3 _
    · rw [d_add, d_add, (jq t).1, (jq (t + 1)).1, lk, d_add, d_add, d_d, zero_add, CharTwo.add_self_eq_zero]
    · refine (sp_add _ _).trans (Set.union_subset ((sp_add _ _).trans (Set.union_subset ?_ ?_)) ?_)
      · exact (jq t).2.trans (nb_mono le_rfl fun y h => Or.inl (Or.inl h))
      · exact (jq (t + 1)).2.trans (nb_mono le_rfl fun y h => Or.inl (Or.inr h))
      · exact fun y h => subset_nb _ _ (Or.inr h)
  have jp : ∀ t : ZMod (n a), d (fl (ρ₃ + 1 + ρ₂) (lp ρ₂ (sl a ω t) (st a ω t) (sl a ω (t + 1))) (wh (sl a ω t) (st a ω t) (sl a ω (t + 1)))) =
      lp ρ₂ (sl a ω t) (st a ω t) (sl a ω (t + 1)) ∧
      Sp (fl (ρ₃ + 1 + ρ₂) (lp ρ₂ (sl a ω t) (st a ω t) (sl a ω (t + 1))) (wh (sl a ω t) (st a ω t) (sl a ω (t + 1)))) ⊆
        Nb (ρ₃ + 1 + ρ₂) (wh (sl a ω t) (st a ω t) (sl a ω (t + 1))) := fun t => by
    have h : ∃ q, Deg 1 q ∧ d q = lp ρ₂ (sl a ω t) (st a ω t) (sl a ω (t + 1)) ∧ Sp q ⊆ Nb (ρ₃ + 1 + ρ₂) (wh (sl a ω t) (st a ω t) (sl a ω (t + 1))) := by
      obtain ⟨q, h1, h2, h3⟩ := hp t
      exact ⟨q, h1, h2, h3.trans (nb_nb _ _ _)⟩
    unfold fl; rw [dif_pos h]; exact h.choose_spec.2
  obtain ⟨j, hj⟩ : ∃ j : ZMod (n a) → Co (Sd n a), j = fun t => jn ρ₂ (d (sl a ω t)) := ⟨_, rfl⟩
  obtain ⟨p, hp'⟩ : ∃ p : ZMod (n a) → Co (Sd n a), p = fun t => fl (ρ₃ + 1 + ρ₂) (lp ρ₂ (sl a ω t) (st a ω t) (sl a ω (t + 1)))
    (wh (sl a ω t) (st a ω t) (sl a ω (t + 1))) := ⟨_, rfl⟩
  have jj : ∀ t, d (j t) = d (sl a ω t) ∧ Sp (j t) ⊆ Nb ρ₂ (Sp (d (sl a ω t))) := fun t => by rw [hj]; exact jq t
  have pp : ∀ t, d (p t) = j t + j (t + 1) + (d (st a ω t) + sl a ω t + sl a ω (t + 1)) ∧
      Sp (p t) ⊆ Nb (ρ₃ + 1 + ρ₂) (sh2 a J t) := fun t => by
    rw [hp', hj]; exact ⟨(jp t).1, (jp t).2.trans (nb_mono le_rfl (wJ t))⟩
  have hd : d (ω + asm a j p) = 0 := by
    refine co_ext a (fun t => ?_) fun t => ?_
    · rw [sl_d, sl_add, sl_asm, d_add, (jj t).1]
      funext y A; exact two _
    · rw [st_d, st_add, sl_add, sl_add, st_asm, sl_asm, sl_asm, d_add, (pp t).1]
      funext y A
      have : ∀ a b c e f : ZMod 2, a + (b + c + (a + e + f)) + (e + b) + (f + c) = 0 := by decide
      exact this _ _ _ _ _
  refine ⟨asm a j p, deg_asm (fun t => by rw [hj]; exact jn_deg _ _) (fun t => by rw [hp']; exact fl_deg _ _ _), hd, ?_, fun t B => ?_, fun k => ?_⟩
  · rintro x ⟨A, hA⟩
    rw [← ins_eta a x] at hA ⊢
    generalize x a = t at hA ⊢
    generalize (fun k => x (a.succAbove k)) = y at hA ⊢
    rcases cell_cases a A with h | h <;> rw [h] at hA
    · have h1 : y ∈ Sp (sl a (asm a j p) t) := ⟨_, hA⟩
      rw [sl_asm] at h1
      obtain ⟨z, ⟨B, hz⟩, h2⟩ := (jj t).2 h1
      rw [← sl_d] at hz
      exact ⟨_, hJ ⟨_, hz⟩, (nr_ins (by rw [cd_self]; exact Nat.zero_le _) h2).mono (by omega)⟩
    · have h1 : y ∈ Sp (st a (asm a j p) t) := ⟨_, hA⟩
      rw [st_asm] at h1
      obtain ⟨z, hz | hz, h2⟩ := (pp t).2 h1
      · exact ⟨_, hz, (nr_ins (by rw [cd_self]; exact Nat.zero_le _) h2).mono (by omega)⟩
      · exact ⟨_, hz, (nr_ins (r := ρ₃ + 1 + ρ₂) (by rw [cd_comm]; exact (cd_step t).trans (by omega)) h2).mono (by omega)⟩
  · rw [period_up, ← period_const a hd B t, sl_add, sl_asm, hj]; rfl
  · have : ({a, a.succAbove k} : Finset (Fin 4)) = insert a (up a {k}) := by rw [up, map_singleton]; rfl
    rw [this, period_time]
    refine sum_congr rfl fun t _ => ?_
    rw [st_add, st_asm, hp']; rfl

end YangMills.FluxBridge

#print axioms YangMills.FluxBridge.exists_flux
