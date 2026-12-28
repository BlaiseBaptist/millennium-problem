import YangMills.TrackWC.Lap
import YangMills.TrackWC.Comm

/-!
# Track WC, part 19: the Hodge identity

`Sz z = |dz|² + |δz|² + Σ_μ (Σ_x z_μ)²/V`. `Sz_diag`: it is the form of `Am` on each component.
`Sz_gauge`: its value at a link function in the axial gauge plus a gradient plus a constant.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Matrix YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.R5 YangMills.TrackE

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Component of a link function. -/
def cmp (z : Link (QTorus N) → ℝ) (μ : Fin 4) (x : QTorus N) : ℝ := z ⟨x, μ⟩

/-- Codifferential. -/
def dv (z : Link (QTorus N) → ℝ) (x : QTorus N) : ℝ := ∑ μ, (cmp z μ (back x μ) - cmp z μ x)

/-- The gauge fixed form. -/
def Sz (z : Link (QTorus N) → ℝ) : ℝ :=
  ∑ p, dY z p ^ 2 + ∑ x, dv z x ^ 2 + ∑ μ, (∑ x, cmp z μ x) ^ 2 / nV N

/-- Gradient. -/
def gr (φ : QTorus N → ℝ) (ℓ : Link (QTorus N)) : ℝ := φ (qshift ℓ.site ℓ.dir) - φ ℓ.site

theorem qshift_comm' (x : QTorus N) (μ ν : Fin 4) : qshift (qshift x μ) ν = qshift (qshift x ν) μ := by
  funext κ; simp only [qshift]; ring

/-- Summation by parts for two components. -/
theorem parts (f g : QTorus N → ℝ) (μ ν : Fin 4) :
    ∑ x, (f (back x μ) - f x) * (g (back x ν) - g x) =
      ∑ x, (g (qshift x μ) - g x) * (f (qshift x ν) - f x) := by
  have e1 : ∑ x, f (back x μ) * g (back x ν) = ∑ x, g (qshift x μ) * f (qshift x ν) := by
    rw [← sum_shift (fun x => f (back x μ) * g (back x ν)) μ, ← sum_shift _ ν]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [qshift_comm' x ν μ, back_qshift, qshift_comm' x μ ν, back_qshift]; ring
  have e2 : ∑ x, f (back x μ) * g x = ∑ x, g (qshift x μ) * f x := by
    rw [← sum_shift (fun x => f (back x μ) * g x) μ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [back_qshift]; ring
  have e3 : ∑ x, f x * g (back x ν) = ∑ x, g x * f (qshift x ν) := by
    rw [← sum_shift (fun x => f x * g (back x ν)) ν]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [back_qshift]; ring
  have a1 : ∀ x, (f (back x μ) - f x) * (g (back x ν) - g x) =
      f (back x μ) * g (back x ν) - f (back x μ) * g x - f x * g (back x ν) + f x * g x := fun x => by ring
  have a2 : ∀ x, (g (qshift x μ) - g x) * (f (qshift x ν) - f x) =
      g (qshift x μ) * f (qshift x ν) - g (qshift x μ) * f x - g x * f (qshift x ν) + f x * g x := fun x => by ring
  simp only [a1, a2, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2, e3]

theorem Sz_diag (z : Link (QTorus N) → ℝ) : Sz z = ∑ μ, cmp z μ ⬝ᵥ Am N *ᵥ cmp z μ := by
  let a : Fin 4 → Fin 4 → QTorus N → ℝ := fun ν μ x => cmp z μ (qshift x ν) - cmp z μ x
  let c : Fin 4 → Fin 4 → ℝ := fun μ ν => ∑ x, a μ ν x * a ν μ x
  have hc : ∀ μ ν, c μ ν = c ν μ := fun μ ν => Finset.sum_congr rfl fun x _ => mul_comm _ _
  have h1 : ∑ p, dY z p ^ 2 = ∑ q : {q : Fin 4 × Fin 4 // q.1 < q.2},
      (fun μ ν => ∑ x, a μ ν x ^ 2 + ∑ x, a ν μ x ^ 2 - 2 * c μ ν) q.1.1 q.1.2 := by
    rw [sum_plaq]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [dY, la, lb, lc, ld, a, cmp]; ring
  have h2 : ∑ x, dv z x ^ 2 = ∑ μ, ∑ ν, c μ ν := by
    have e : ∀ x, dv z x ^ 2 = ∑ μ, ∑ ν, (cmp z μ (back x μ) - cmp z μ x) * (cmp z ν (back x ν) - cmp z ν x) :=
      fun x => by rw [dv, sq, Finset.sum_mul_sum]
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => parts _ _ _ _
  have h3 : ∀ μ, c μ μ = ∑ x, a μ μ x ^ 2 := fun μ => Finset.sum_congr rfl fun x _ => (sq _).symm
  simp only [form_Am, Finset.sum_add_distrib]
  have h1' := h1.trans (sum_pairs fun μ ν => ∑ x, a μ ν x ^ 2 + ∑ x, a ν μ x ^ 2 - 2 * c μ ν)
  rw [Sz, h1', h2]
  congr 1
  simp only [Fin.sum_univ_four, h3]
  rw [hc 1 0, hc 2 0, hc 3 0, hc 2 1, hc 3 1, hc 3 2]
  simp only [a]
  ring

theorem dY_gr (φ : QTorus N → ℝ) (p : Plaquette (QTorus N)) : dY (gr φ) p = 0 := by
  simp only [dY, gr, la, lb, lc, ld, qshift_comm' p.site p.dir2 p.dir1]; ring

theorem dv_gr (φ : QTorus N → ℝ) (x : QTorus N) : dv (gr φ) x = lap φ x := by
  unfold dv lap
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [cmp, gr, qshift_back]; ring

theorem sum_cmp_gr (φ : QTorus N → ℝ) (μ : Fin 4) : ∑ x, cmp (gr φ) μ x = 0 := by
  simp only [cmp, gr, Finset.sum_sub_distrib]
  rw [sum_shift φ]; ring

theorem sum_dv (z : Link (QTorus N) → ℝ) : ∑ x, dv z x = 0 := by
  unfold dv
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [Finset.sum_sub_distrib, sum_back (cmp z μ), sub_self]

/-- The form at `Y + dφ + a`. -/
theorem Sz_gauge (Y : Link (QTorus N) → ℝ) (φ : QTorus N → ℝ) (a : Fin 4 → ℝ) :
    Sz (fun ℓ => Y ℓ + gr φ ℓ + a ℓ.dir) = ∑ p, dY Y p ^ 2 + ∑ x, (dv Y x + lap φ x) ^ 2 +
      ∑ μ, nV N * (a μ + (∑ x, cmp Y μ x) / nV N) ^ 2 := by
  have hV := (nV_pos (N := N)).ne'
  unfold Sz
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      have := dY_gr φ p
      simp only [dY] at this ⊢
      have e : ∀ s : ℝ, (Y (la p) + gr φ (la p) + a (la p).dir) + (Y (lb p) + gr φ (lb p) + a (lb p).dir) -
          (Y (lc p) + gr φ (lc p) + a (lc p).dir) - (Y (ld p) + gr φ (ld p) + a (ld p).dir) =
          (Y (la p) + Y (lb p) - Y (lc p) - Y (ld p)) + (gr φ (la p) + gr φ (lb p) - gr φ (lc p) - gr φ (ld p)) +
            ((a (la p).dir - a (lc p).dir) + (a (lb p).dir - a (ld p).dir)) := fun _ => by ring
      rw [e 0, this]
      have e1 : a (la p).dir - a (lc p).dir = 0 := sub_self _
      have e2 : a (lb p).dir - a (ld p).dir = 0 := sub_self _
      rw [e1, e2]; ring
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [← dv_gr, dv, dv, dv, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [cmp]; ring
  · refine Finset.sum_congr rfl fun μ _ => ?_
    have e : ∑ x, cmp (fun ℓ => Y ℓ + gr φ ℓ + a ℓ.dir) μ x = ∑ x, cmp Y μ x + nV N * a μ := by
      have h1 := sum_cmp_gr φ μ
      simp only [cmp] at h1 ⊢
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        add_zero]
      rfl
    rw [e]; field_simp; ring

/-- Solvability of the Poisson equation. -/
theorem poisson (g : QTorus N → ℝ) (hg : ∑ x, g x = 0) : ∃ φ : QTorus N → ℝ, φ 0 = 0 ∧ ∀ x, lap φ x = g x := by
  have hu : IsUnit (Am N) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 det_Am_pos.ne')
  obtain ⟨φ, hφ⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 hu) g
  have hV := (nV_pos (N := N)).ne'
  have h1 : ∀ x, lap φ x + (∑ y, φ y) / nV N = g x := fun x => by rw [← Am_mulVec, hφ]
  have h2 : ∑ y, φ y = 0 := by
    have h3 := Finset.sum_congr rfl fun x (_ : x ∈ (Finset.univ : Finset (QTorus N))) => h1 x
    rw [Finset.sum_add_distrib, sum_lap, hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zero_add] at h3
    have h4 : (nV N : ℝ) * ((∑ y, φ y) / nV N) = 0 := h3
    rwa [mul_div_cancel₀ _ hV] at h4
  refine ⟨fun x => φ x - φ 0, sub_self _, fun x => ?_⟩
  rw [← h1 x, h2]
  simp only [lap, zero_div, add_zero]
  exact Finset.sum_congr rfl fun _ _ => by ring

end YangMills.TrackWC
