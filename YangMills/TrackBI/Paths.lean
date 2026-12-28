import YangMills.TrackBI.Peel

/-!
# Track BI, part 10: parallel transport along lattice words

A word is a list of signed steps. `tr U x w` is the ordered product of links along `w` from `x`, and
`en x w` its end point. Transport is gauge covariant (`tr_gauge`), equivariant under lattice
isomorphisms (`tr_iso`) and reflections (`tr_refl`), and inverted by the reversed word (`tr_inv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMillsMassGap.LSymm

noncomputable section

namespace YangMills.TrackBI

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- A signed step; `true` is forward. -/
abbrev Step := Fin 4 × Bool

/-- One step. -/
def stepTo (x : QTorus N) (s : Step) : QTorus N :=
  if s.2 then Lattice4D.shift x s.1 else bk x s.1

/-- Transport along one step. -/
def tr1 (U : GaugeConfig G (QTorus N)) (x : QTorus N) (s : Step) : G.carrier :=
  if s.2 then U ⟨x, s.1⟩ else (U ⟨bk x s.1, s.1⟩)⁻¹

/-- End point of a word. -/
def en : QTorus N → List Step → QTorus N
  | x, [] => x
  | x, s :: w => en (stepTo x s) w

/-- Parallel transport along a word. -/
def tr (U : GaugeConfig G (QTorus N)) : QTorus N → List Step → G.carrier
  | _, [] => 1
  | x, s :: w => tr1 U x s * tr U (stepTo x s) w

theorem en_append (w w' : List Step) : ∀ x : QTorus N, en x (w ++ w') = en (en x w) w' := by
  induction w with
  | nil => intro x; rfl
  | cons s w ih => intro x; exact ih _

theorem tr_append (U : GaugeConfig G (QTorus N)) (w w' : List Step) :
    ∀ x, tr U x (w ++ w') = tr U x w * tr U (en x w) w' := by
  induction w with
  | nil => intro x; simp [tr, en]
  | cons s w ih => intro x; simp only [List.cons_append, tr, en, ih, mul_assoc]

theorem continuous_tr (w : List Step) : ∀ x : QTorus N,
    Continuous fun U : GaugeConfig G (QTorus N) => tr U x w := by
  induction w with
  | nil => intro x; exact continuous_const
  | cons s w ih =>
    intro x
    refine Continuous.mul ?_ (ih _)
    unfold tr1
    split_ifs
    · exact continuous_apply _
    · exact (continuous_apply _).inv

/-- **Gauge covariance of transport.** -/
theorem tr_gauge (g : GaugeTransformation G (QTorus N)) (U : GaugeConfig G (QTorus N))
    (w : List Step) : ∀ x, tr (gaugeAction g U) x w = g x * tr U x w * (g (en x w))⁻¹ := by
  induction w with
  | nil => intro x; simp [tr, en]
  | cons s w ih =>
    intro x
    obtain ⟨μ, b⟩ := s
    cases b
    · simp only [tr, en, ih, tr1, stepTo, gaugeAction, shift_bk, Bool.false_eq_true, if_false]
      group
    · simp only [tr, en, ih, tr1, stepTo, gaugeAction, if_true]
      group

/-! ## Displacement -/

/-- Displacement of a step. -/
def dsp1 (N : Fin 4 → ℕ) (s : Step) : QTorus N :=
  fun ν => if ν = s.1 then (if s.2 then 1 else -1) else 0

/-- Displacement of a word. -/
def dsp (N : Fin 4 → ℕ) (w : List Step) : QTorus N := (w.map (dsp1 N)).sum

theorem stepTo_eq (x : QTorus N) (s : Step) : stepTo x s = x + dsp1 N s := by
  obtain ⟨μ, b⟩ := s
  funext ν
  cases b <;> by_cases h : ν = μ <;>
    simp [stepTo, dsp1, bk, shift_qtorus, qshift, h, sub_eq_add_neg]

theorem en_eq (w : List Step) : ∀ x : QTorus N, en x w = x + dsp N w := by
  induction w with
  | nil => intro x; simp [en, dsp]
  | cons s w ih => intro x; simp only [en, ih, stepTo_eq, dsp, List.map_cons, List.sum_cons]; abel

/-- The reversed word. -/
def rev (w : List Step) : List Step := (w.map fun s => (s.1, !s.2)).reverse

theorem dsp_append (w w' : List Step) : dsp N (w ++ w') = dsp N w + dsp N w' := by simp [dsp]

theorem dsp1_neg (s : Step) : dsp1 N (s.1, !s.2) = -dsp1 N s := by
  obtain ⟨μ, b⟩ := s
  funext ν
  cases b <;> by_cases h : ν = μ <;> simp [dsp1, h]

theorem dsp_rev (w : List Step) : dsp N (rev w) = -dsp N w := by
  induction w with
  | nil => simp [dsp, rev]
  | cons s w ih =>
    have e : rev (s :: w) = rev w ++ [(s.1, !s.2)] := by simp [rev]
    rw [e, dsp_append, ih]
    simp only [dsp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dsp1_neg]
    abel

theorem en_rev (x : QTorus N) (w : List Step) : en (en x w) (rev w) = x := by
  rw [en_eq, en_eq, dsp_rev]; abel

/-- **The reversed word inverts the transport.** -/
theorem tr_inv (U : GaugeConfig G (QTorus N)) (w : List Step) :
    ∀ x, tr U (en x w) (rev w) = (tr U x w)⁻¹ := by
  induction w with
  | nil => intro x; simp [tr, en, rev]
  | cons s w ih =>
    intro x
    have e : rev (s :: w) = rev w ++ [(s.1, !s.2)] := by simp [rev]
    rw [e, tr_append]
    simp only [en, tr, ih, en_rev, mul_inv_rev, mul_one]
    congr 1
    obtain ⟨μ, b⟩ := s
    cases b
    · simp [tr1, stepTo]
    · have : bk (Lattice4D.shift x μ) μ = x := by
        funext ν; simp [bk, shift_qtorus, qshift]
      simp [tr1, stepTo, this]

/-! ## Symmetries -/

variable {N' : Fin 4 → ℕ} [∀ μ, NeZero (N' μ)]

theorem bk_iso (φ : QTorus N ≃ QTorus N') (π : Equiv.Perm (Fin 4))
    (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) (π μ)) (x : QTorus N) (μ : Fin 4) :
    φ (bk x μ) = bk (φ x) (π μ) := by
  have h := hφ (bk x μ) μ
  rw [shift_bk] at h
  rw [h]
  funext ν; simp [bk, shift_qtorus, qshift]

/-- **Equivariance under lattice isomorphisms.** -/
theorem tr_iso (φ : QTorus N ≃ QTorus N') (π : Equiv.Perm (Fin 4))
    (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) (π μ))
    (U : GaugeConfig G (QTorus N')) (w : List Step) :
    ∀ x, tr (fun ℓ => U (linkMap φ π ℓ)) x w = tr U (φ x) (w.map fun s => (π s.1, s.2)) := by
  induction w with
  | nil => intro x; rfl
  | cons s w ih =>
    intro x
    obtain ⟨μ, b⟩ := s
    cases b
    · simp only [tr, List.map_cons, ih]
      simp only [tr1, stepTo, linkMap, Equiv.coe_fn_mk,
        Bool.false_eq_true, if_false, bk_iso φ π hφ]
    · simp only [tr, List.map_cons, ih]
      simp only [tr1, stepTo, linkMap, Equiv.coe_fn_mk, if_true, hφ]

/-- Flip the steps in direction `μ`. -/
def flp (μ : Fin 4) (s : Step) : Step := (s.1, if s.1 = μ then !s.2 else s.2)

/-- **Equivariance under reflections.** -/
theorem tr_refl (μ : Fin 4) (m : ZMod (N μ)) (U : GaugeConfig G (QTorus N)) (w : List Step) :
    ∀ x, tr (Th μ m U) x w = tr U (rF μ m x) (w.map (flp μ)) := by
  have b1 : ∀ x : QTorus N, bk (rF μ m x) μ = rT μ m x := fun x => by
    rw [← shift_rT_self]; funext ν; simp [bk, shift_qtorus, qshift]
  have b2 : ∀ x : QTorus N, rF μ m (bk x μ) = Lattice4D.shift (rF μ m x) μ := fun x => by
    rw [← shift_rT_self, ← rF_shift_self, shift_bk]
  have b3 : ∀ (x : QTorus N) {ν : Fin 4}, ν ≠ μ → rF μ m (bk x ν) = bk (rF μ m x) ν := by
    intro x ν hν
    have := rF_shift μ m (bk x ν) hν
    rw [shift_bk] at this
    rw [this]; funext κ; simp [bk, shift_qtorus, qshift]
  have b4 : ∀ x : QTorus N, rT μ m (bk x μ) = rF μ m x := fun x => by
    rw [← rF_shift_self, shift_bk]
  induction w with
  | nil => intro x; rfl
  | cons s w ih =>
    intro x
    obtain ⟨ν, b⟩ := s
    by_cases hν : ν = μ
    · subst hν
      cases b
      · simp only [tr, List.map_cons, ih, tr1, stepTo, flp, Bool.false_eq_true, if_false, if_true,
          Bool.not_false, Th_self, b2, b4, inv_inv]
      · simp only [tr, List.map_cons, ih, tr1, stepTo, flp, Bool.false_eq_true, if_false, if_true,
          Bool.not_true, Th_self, b1, rF_shift_self]
    · cases b
      · simp only [tr, List.map_cons, ih, tr1, stepTo, flp, Bool.false_eq_true, if_false, if_neg hν,
          Th_ne μ m U _ hν, b3 x hν]
      · simp only [tr, List.map_cons, ih, tr1, stepTo, flp, if_true, if_neg hν,
          Th_ne μ m U _ hν, rF_shift μ m x hν]

end YangMills.TrackBI
