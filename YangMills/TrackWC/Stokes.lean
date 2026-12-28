import YangMills.TrackBI.Tree

/-!
# Track WC, part 1: the full axial gauge and a lattice Stokes estimate

`Tree`: the links fixed to `1` by the full axial gauge. `Spec`: the four links that close the loops
through the origin. Every other link is controlled by the plaquettes: `stokes`. It is stated for a
nonnegative function `D` on links that is subadditive around every plaquette except the corner ones,
so that it applies both to the group (distance to the reference configuration) and to its linearization.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 YangMills.TrackE

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Links of the full axial gauge. -/
def Tree (ℓ : Link (QTorus N)) : Prop := (∀ ν, ν < ℓ.dir → ℓ.site ν = 0) ∧ ℓ.site ℓ.dir ≠ -1

/-- The four links closing the loops through the origin. -/
def Spec (ℓ : Link (QTorus N)) : Prop := (∀ ν, ν ≠ ℓ.dir → ℓ.site ν = 0) ∧ ℓ.site ℓ.dir = -1

/-- Plaquettes at which two wrapping links meet. -/
def Corner (p : Plaquette (QTorus N)) : Prop := p.site p.dir1 = -1 ∧ p.site p.dir2 = -1

instance (ℓ : Link (QTorus N)) : Decidable (Tree ℓ) := by unfold Tree; infer_instance
instance (ℓ : Link (QTorus N)) : Decidable (Spec ℓ) := by unfold Spec; infer_instance
instance (p : Plaquette (QTorus N)) : Decidable (Corner p) := by unfold Corner; infer_instance

theorem Tree.not_spec {ℓ : Link (QTorus N)} (h : Tree ℓ) : ¬ Spec ℓ := fun h' => h.2 h'.2

/-- The four links of a plaquette, in the order of the holonomy. -/
def la (p : Plaquette (QTorus N)) : Link (QTorus N) := ⟨p.site, p.dir1⟩
@[inherit_doc la] def lb (p : Plaquette (QTorus N)) : Link (QTorus N) := ⟨qshift p.site p.dir1, p.dir2⟩
@[inherit_doc la] def lc (p : Plaquette (QTorus N)) : Link (QTorus N) := ⟨qshift p.site p.dir2, p.dir1⟩
@[inherit_doc la] def ld (p : Plaquette (QTorus N)) : Link (QTorus N) := ⟨p.site, p.dir2⟩

/-- `D` is subadditive around the plaquettes that are not corners, up to `δ`. -/
def SubAdd (D : Link (QTorus N) → ℝ) (δ : ℝ) : Prop := ∀ p : Plaquette (QTorus N), ¬ Corner p →
  D (lb p) ≤ δ + D (la p) + D (lc p) + D (ld p) ∧ D (lc p) ≤ δ + D (la p) + D (lb p) + D (ld p)

theorem back_shift (x : QTorus N) (μ ν : Fin 4) : qshift (back x ν) μ = back (qshift x μ) ν := by
  funext κ; simp only [qshift, back]; ring

theorem sub_one_ne {n : ℕ} {a : ZMod n} (h : a ≠ 0) : a - 1 ≠ -1 := fun e =>
  h (by linear_combination e)

/-- Lower coordinates set to `0`. -/
def low (μ : Fin 4) (x : QTorus N) : QTorus N := fun ν => if ν < μ then 0 else x ν

/-- Sum of the coordinates satisfying `P`. -/
def ht (P : Fin 4 → Prop) [DecidablePred P] (x : QTorus N) : ℕ := ∑ ν, if P ν then (x ν).val else 0

theorem ht_back_lt {P : Fin 4 → Prop} [DecidablePred P] {x : QTorus N} {ν : Fin 4} (hP : P ν)
    (h : x ν ≠ 0) : ht P (back x ν) < ht P x := by
  refine Finset.sum_lt_sum (fun κ _ => ?_) ⟨ν, Finset.mem_univ _, ?_⟩
  · by_cases hκ : κ = ν
    · subst hκ; rw [back_same]; split_ifs; exact (val_sub_one_lt h).le
    · rw [back_ne x hκ]
  · rw [back_same, if_pos hP, if_pos hP]; exact val_sub_one_lt h

theorem ht_le (P : Fin 4 → Prop) [DecidablePred P] (x : QTorus N) : ht P x ≤ ∑ μ, N μ :=
  Finset.sum_le_sum fun ν _ => by split_ifs; exact (ZMod.val_lt _).le; exact Nat.zero_le _

/-- The least coordinate satisfying `P` that does not vanish. -/
theorem exists_least {P : Fin 4 → Prop} {x : QTorus N} (h : ∃ ν, P ν ∧ x ν ≠ 0) :
    ∃ ν, P ν ∧ x ν ≠ 0 ∧ ∀ κ, κ < ν → P κ → x κ = 0 := by
  classical
  let A : Finset (Fin 4) := Finset.univ.filter fun ν => P ν ∧ x ν ≠ 0
  have hA : A.Nonempty := by obtain ⟨ν, hν⟩ := h; exact ⟨ν, by simpa [A] using hν⟩
  have hm := A.min'_mem hA
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  refine ⟨A.min' hA, hm.1, hm.2, fun κ hκ hP => ?_⟩
  by_contra hne
  exact absurd (A.min'_le κ (by simp [A, hP, hne])) (not_le.2 hκ)

section
variable {D : Link (QTorus N) → ℝ} {δ : ℝ}

/-- Move the lower coordinates to `0`. -/
theorem stokes_low (hδ : 0 ≤ δ) (h0 : ∀ ℓ, Tree ℓ → D ℓ = 0) (h : SubAdd D δ) (μ : Fin 4) :
    ∀ (k : ℕ) (x : QTorus N), ht (· < μ) x ≤ k → D ⟨x, μ⟩ ≤ k * δ + D ⟨low μ x, μ⟩ := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have : low μ x = x := by
      funext ν
      unfold low
      split_ifs with hν
      · by_contra hne
        exact absurd (ht_back_lt (P := (· < μ)) hν (Ne.symm hne)) (by omega)
      · rfl
    rw [this]; simp
  | succ k ih =>
    intro x hx
    by_cases hex : ∃ ν, ν < μ ∧ x ν ≠ 0
    · obtain ⟨ν, hν, hne, hmin⟩ := exists_least hex
      have hc : ¬ Corner (⟨back x ν, ν, μ, hν⟩ : Plaquette (QTorus N)) := fun hc =>
        sub_one_ne hne (by rw [← back_same]; exact hc.1)
      have t1 : D ⟨back x ν, ν⟩ = 0 := h0 _ ⟨fun κ hκ => by
        dsimp only at hκ ⊢; rw [back_ne x hκ.ne]; exact hmin κ hκ (hκ.trans hν), by
        dsimp only; rw [back_same]; exact sub_one_ne hne⟩
      have t2 : D ⟨qshift (back x ν) μ, ν⟩ = 0 := h0 _ ⟨fun κ hκ => by
        dsimp only at hκ ⊢
        rw [qshift_ne _ (hκ.trans hν).ne, back_ne x hκ.ne]; exact hmin κ hκ (hκ.trans hν), by
        dsimp only; rw [qshift_ne _ hν.ne, back_same]; exact sub_one_ne hne⟩
      have h1 := (h _ hc).1
      simp only [la, lb, lc, ld, qshift_back, t1, t2] at h1
      have h2 := ih (back x ν) (by have := ht_back_lt (P := (· < μ)) hν hne; omega)
      have h3 : low μ (back x ν) = low μ x := by
        funext κ
        unfold low
        split_ifs with hκ
        · rfl
        · exact back_ne x fun e => hκ (e ▸ hν)
      rw [h3] at h2
      push_cast
      linarith
    · have : low μ x = x := by
        funext ν
        unfold low
        split_ifs with hν
        · by_contra hne; exact hex ⟨ν, hν, Ne.symm hne⟩
        · rfl
      rw [this]
      have : 0 ≤ ((k + 1 : ℕ) : ℝ) * δ := by positivity
      linarith

/-- Links that do not wrap. -/
theorem stokes_nonwrap (hδ : 0 ≤ δ) (h0 : ∀ ℓ, Tree ℓ → D ℓ = 0) (h : SubAdd D δ) (x : QTorus N)
    (μ : Fin 4) (hx : x μ ≠ -1) : D ⟨x, μ⟩ ≤ (∑ μ, N μ : ℕ) * δ := by
  have h1 := stokes_low hδ h0 h μ _ x (ht_le _ x)
  have h2 : D ⟨low μ x, μ⟩ = 0 := h0 _ ⟨fun ν hν => by
    dsimp only at hν ⊢; simp [low, hν], by dsimp only; simpa [low] using hx⟩
  linarith

/-- Wrapping links with vanishing lower coordinates. -/
theorem stokes_wrap (hδ : 0 ≤ δ) (h0 : ∀ ℓ, Tree ℓ → D ℓ = 0) (hs : ∀ ℓ, Spec ℓ → D ℓ = 0)
    (h : SubAdd D δ) (μ : Fin 4) :
    ∀ (k : ℕ) (x : QTorus N), ht (μ < ·) x ≤ k → (∀ ν, ν < μ → x ν = 0) → x μ = -1 →
      D ⟨x, μ⟩ ≤ k * ((1 + (∑ μ, N μ : ℕ)) * δ) := by
  intro k
  induction k with
  | zero =>
    intro x hx hl hw
    rw [hs _ ⟨fun ν hν => ?_, hw⟩]; · simp
    dsimp only at hν ⊢
    rcases lt_or_gt_of_ne hν with h1 | h1
    · exact hl ν h1
    · by_contra hne
      exact absurd (ht_back_lt (P := (μ < ·)) h1 hne) (by omega)
  | succ k ih =>
    intro x hx hl hw
    by_cases hex : ∃ ν, μ < ν ∧ x ν ≠ 0
    · obtain ⟨ν, hν, hne, hmin⟩ := exists_least hex
      have hc : ¬ Corner (⟨back x ν, μ, ν, hν⟩ : Plaquette (QTorus N)) := fun hc =>
        sub_one_ne hne (by rw [← back_same]; exact hc.2)
      have hbμ : back x ν μ = -1 := by rw [back_ne x hν.ne, hw]
      have t1 : D ⟨qshift (back x ν) μ, ν⟩ = 0 := h0 _ ⟨fun κ hκ => by
        dsimp only at hκ ⊢
        rcases lt_trichotomy κ μ with h1 | h1 | h1
        · rw [qshift_ne _ h1.ne, back_ne x hκ.ne]; exact hl κ h1
        · subst h1; rw [qshift_same, hbμ]; ring
        · rw [qshift_ne _ h1.ne', back_ne x hκ.ne]; exact hmin κ hκ h1, by
        dsimp only; rw [qshift_ne _ hν.ne', back_same]; exact sub_one_ne hne⟩
      have t2 := stokes_nonwrap hδ h0 h (back x ν) ν (by rw [back_same]; exact sub_one_ne hne)
      have h1 := (h _ hc).2
      simp only [la, lb, lc, ld, qshift_back, t1] at h1
      have h2 := ih (back x ν) (by have := ht_back_lt (P := (μ < ·)) hν hne; omega)
        (fun κ hκ => by rw [back_ne x (hκ.trans hν).ne]; exact hl κ hκ) hbμ
      push_cast at h2 t2 ⊢
      linarith
    · rw [hs _ ⟨fun ν hν => ?_, hw⟩]; · positivity
      dsimp only at hν ⊢
      rcases lt_or_gt_of_ne hν with h1 | h1
      · exact hl ν h1
      · by_contra hne; exact hex ⟨ν, h1, hne⟩

/-- The constant of the Stokes estimate. -/
def KS (N : Fin 4 → ℕ) : ℝ := (1 + (∑ μ, N μ : ℕ)) ^ 2

theorem KS_ge_one (N : Fin 4 → ℕ) : 1 ≤ KS N :=
  one_le_pow₀ (by have : (0 : ℝ) ≤ (∑ μ, N μ : ℕ) := Nat.cast_nonneg _; linarith)

/-- **Lattice Stokes estimate in the full axial gauge.** -/
theorem stokes (hδ : 0 ≤ δ) (h0 : ∀ ℓ, Tree ℓ → D ℓ = 0) (hs : ∀ ℓ, Spec ℓ → D ℓ = 0)
    (h : SubAdd D δ) (ℓ : Link (QTorus N)) : D ℓ ≤ KS N * δ := by
  obtain ⟨x, μ⟩ := ℓ
  have hS : (0 : ℝ) ≤ (∑ μ, N μ : ℕ) := Nat.cast_nonneg _
  have hSδ := mul_nonneg hS hδ
  unfold KS
  by_cases hx : x μ = -1
  · have h1 := stokes_low hδ h0 h μ _ x (ht_le _ x)
    have h2 := stokes_wrap hδ h0 hs h μ _ (low μ x) (ht_le _ _) (fun ν hν => by simp [low, hν])
      (by simpa [low] using hx)
    nlinarith [mul_nonneg hS hSδ]
  · have := stokes_nonwrap hδ h0 h x μ hx
    nlinarith [mul_nonneg hS hSδ]

end

end YangMills.TrackWC
