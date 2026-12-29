import MassGap.FluxSectorsRare

/-! # Changing an allowed configuration in rounds

`linked_of_mix_clean`: let `Z` be a set of 3-cubes whose connected parts are all short. If every mixture of `U` and `V`,
link by link, is clean outside `Z`, then the cells can be changed one after the other, and no intermediate
configuration has a long monopole line. What happens inside `Z` does not matter.

Nothing here uses `CoreBox` or any measure. The plan of the proof is in `FluxReach.md`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxReach
open Filter Finset Function
open YangMills.LocalBox YangMills.Transfer

variable {g : GaugeGroup}

/-! ## Paths -/

section Paths
variable {T X Q : Type*} {cell : T → Q} {A : Set (T → X)}

theorem Linked.trans {M M' : ℕ} {U V W : T → X} (h : Linked cell A M U V) (h' : Linked cell A M' V W) :
    Linked cell A (M + M') U W := by
  obtain ⟨p, p0, pM, pA, ps⟩ := h
  obtain ⟨q, q0, qM, qA, qs⟩ := h'
  refine ⟨fun j => if j ≤ M then p j else q (j - M), by simp [p0], ?_, fun j => ?_, fun j => ?_⟩
  · by_cases hM : M' = 0
    · subst hM; simp [pM, ← q0, qM]
    · show (if M + M' ≤ M then p (M + M') else q (M + M' - M)) = W
      rw [if_neg (by omega), Nat.add_sub_cancel_left, qM]
  · dsimp only; split_ifs
    exacts [pA j, qA _]
  · rcases lt_trichotomy j M with hj | hj | hj
    · obtain ⟨y, hy⟩ := ps j
      exact ⟨y, fun e he => by simp only [if_pos hj.le, if_pos (Nat.succ_le_of_lt hj)]; exact hy e he⟩
    · obtain ⟨y, hy⟩ := qs 0
      refine ⟨y, fun e he => ?_⟩
      have := hy e he
      simp only [hj, le_refl, if_true, if_neg (Nat.not_succ_le_self M), Nat.add_sub_cancel_left, pM]
      rwa [q0] at this
    · obtain ⟨y, hy⟩ := qs (j - M)
      refine ⟨y, fun e he => ?_⟩
      have := hy e he
      simp only [if_neg (not_le.2 hj), if_neg (not_le.2 (Nat.lt_succ_of_lt hj))]
      rwa [show j + 1 - M = j - M + 1 by omega]

theorem Linked.mono [Nonempty Q] {M M' : ℕ} {U V : T → X} (hM : M ≤ M') (h : Linked cell A M U V) :
    Linked cell A M' U V := by
  have hV : V ∈ A := by obtain ⟨p, _, pM, pA, _⟩ := h; exact pM ▸ pA M
  have := Linked.trans h (⟨fun _ => V, rfl, rfl, fun _ => hV, fun _ => ⟨Classical.arbitrary Q, fun _ _ => rfl⟩⟩ :
    Linked cell A (M' - M) V V)
  rwa [Nat.add_sub_cancel' hM] at this

/-- Change the cells one after the other. -/
theorem linked_of_mix [Fintype Q] [Nonempty Q] {U V : T → X}
    (h : ∀ W : T → X, (∀ e, W e = U e ∨ W e = V e) → W ∈ A) : Linked cell A (Fintype.card Q) U V := by
  classical
  let n := Fintype.equivFin Q
  refine ⟨fun j e => if (n (cell e)).val < j then V e else U e, by simp, ?_, fun j => h _ fun e => ?_, fun j => ?_⟩
  · funext e; exact if_pos (n (cell e)).isLt
  · dsimp only; split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  · by_cases hj : j < Fintype.card Q
    · refine ⟨n.symm ⟨j, hj⟩, fun e he => ?_⟩
      have : (n (cell e)).val ≠ j := fun hn => he (by
        rw [Equiv.eq_symm_apply]; exact Fin.ext hn)
      have e1 : (n (cell e)).val < j ↔ (n (cell e)).val < j + 1 := by omega
      simp only [e1]
    · by_cases hT : Nonempty T
      · obtain ⟨e0⟩ := hT
        refine ⟨cell e0, fun e _ => ?_⟩
        have := (n (cell e)).isLt
        simp only [if_pos (show (n (cell e)).val < j by omega), if_pos (show (n (cell e)).val < j + 1 by omega)]
      · exact ⟨Classical.arbitrary Q, fun e _ => absurd ⟨e⟩ hT⟩

end Paths

/-! ## Short sets of cubes -/

section Short
variable {P D : ℕ+}

/-- Joined by steps between touching cubes inside `A`. -/
def Conn {l : ℕ+} (A : Set (Site l × Axis)) (c c' : Site l × Axis) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ Touch x y) c c'

/-- All connected parts of `Z` extend over less than `d` steps. -/
def Short {l : ℕ+} (d : ℕ) (Z : Set (Site l × Axis)) : Prop :=
  ∀ c c', Conn Z c c' → ∀ a, cdist (c.1 a) (c'.1 a) < d

theorem Conn.mono {l : ℕ+} {A B : Set (Site l × Axis)} (h : A ⊆ B) {c c' : Site l × Axis} (hc : Conn A c c') :
    Conn B c c' := by
  induction hc with
  | refl => exact .refl
  | tail _ h' ih => exact ih.tail ⟨h h'.1, h h'.2.1, h'.2.2⟩

theorem good_of_short {κ : Cover g} {d : ℕ} {Z : Set (Site (P * D) × Axis)} (hZ : Short d Z)
    {U : Configuration g (P * D)} (hU : ∀ c, c ∉ Z → U ∈ clean κ c) : U ∈ (lineRule κ P D d).good := by
  intro b A hA
  by_contra hn
  push Not at hn
  obtain ⟨-, h2, c, hc, c', hc', a, ha⟩ := hA
  have hAZ : (A : Set (Site (P * D) × Axis)) ⊆ Z := fun x hx => by
    by_contra h; exact hn x hx (hU x h)
  exact absurd ha (not_le.2 (hZ c c' (Conn.mono hAZ (h2 c hc c' hc')) a))

/-- **One round of changes.** -/
theorem linked_of_mix_clean {κ : Cover g} {d : ℕ} {Z : Set (Site (P * D) × Axis)} (hZ : Short d Z)
    {U V : Configuration g (P * D)}
    (h : ∀ W : Configuration g (P * D), (∀ e, W e = U e ∨ W e = V e) → ∀ c, c ∉ Z → W ∈ clean κ c) :
    Linked (linkCell P D) (lineRule κ P D d).good (Fintype.card (Site P)) U V :=
  linked_of_mix fun W hW => good_of_short hZ (h W hW)

end Short
end YangMills.FluxReach
