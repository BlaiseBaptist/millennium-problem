import YangMills.TrackRM.Contact
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Track RM, part 2: colour frames that follow the field cost at least the curvature

A colour frame is a vector `v x` at every site, and `R ℓ` is parallel transport along the link `ℓ`.
The frame may depend on the whole configuration in any way: tree gauge, lowest mode of the covariant
Laplacian, smearing. If transport around the plaquette `p` is `H p`, then

`∑_p ‖v - H_p v‖² ≤ 24 ∑_ℓ ‖v x - R_ℓ v (x + ℓ)‖²`   (`curvature_le_cost`),

so wherever the plaquettes at each site leave no direction fixed (constant `m`), every frame costs at
least `m/24` per site (`frame_cost_ge`). For U(1) the `H_p` are trivial and the bound is empty.
-/

set_option autoImplicit false

open YangMillsMassGap.G5A YangMillsMassGap.G5B

noncomputable section

namespace YangMills.TrackRM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Going around one plaquette. -/
theorem around (R₁ R₂ R₃ R₄ : E ≃ₗᵢ[ℝ] E) (v₀ v₁ v₂ v₃ : E) :
    ‖v₀ - R₁ (R₂ (R₃.symm (R₄.symm v₀)))‖ ^ 2 ≤
      4 * (‖v₀ - R₁ v₁‖ ^ 2 + ‖v₁ - R₂ v₂‖ ^ 2 + ‖v₃ - R₃ v₂‖ ^ 2 + ‖v₀ - R₄ v₃‖ ^ 2) := by
  have h3 : ‖v₂ - R₃.symm v₃‖ = ‖v₃ - R₃ v₂‖ := by
    rw [← R₃.norm_map, map_sub, R₃.apply_symm_apply, norm_sub_rev]
  have h4 : ‖v₃ - R₄.symm v₀‖ = ‖v₀ - R₄ v₃‖ := by
    rw [← R₄.norm_map, map_sub, R₄.apply_symm_apply, norm_sub_rev]
  have e : v₀ - R₁ (R₂ (R₃.symm (R₄.symm v₀))) = (v₀ - R₁ v₁) + (R₁ (v₁ - R₂ v₂) +
      (R₁ (R₂ (v₂ - R₃.symm v₃)) + R₁ (R₂ (R₃.symm (v₃ - R₄.symm v₀))))) := by
    simp only [map_sub]; abel
  have h : ‖v₀ - R₁ (R₂ (R₃.symm (R₄.symm v₀)))‖ ≤
      ‖v₀ - R₁ v₁‖ + (‖v₁ - R₂ v₂‖ + (‖v₃ - R₃ v₂‖ + ‖v₀ - R₄ v₃‖)) := by
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    refine (norm_add_le _ _).trans (add_le_add (R₁.norm_map _).le ?_)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [R₁.norm_map, R₂.norm_map, h3]
    · rw [R₁.norm_map, R₂.norm_map, R₃.symm.norm_map, h4]
  have h0 := norm_nonneg (v₀ - R₁ (R₂ (R₃.symm (R₄.symm v₀))))
  nlinarith [sq_nonneg (‖v₀ - R₁ v₁‖ - ‖v₁ - R₂ v₂‖), sq_nonneg (‖v₀ - R₁ v₁‖ - ‖v₃ - R₃ v₂‖),
    sq_nonneg (‖v₀ - R₁ v₁‖ - ‖v₀ - R₄ v₃‖), sq_nonneg (‖v₁ - R₂ v₂‖ - ‖v₃ - R₃ v₂‖),
    sq_nonneg (‖v₁ - R₂ v₂‖ - ‖v₀ - R₄ v₃‖), sq_nonneg (‖v₃ - R₃ v₂‖ - ‖v₀ - R₄ v₃‖),
    mul_self_le_mul_self h0 h]

variable {Site : Type*} [Lattice4DInv Site] [Fintype Site]

/-- Each link is link 1 or link 4 of exactly three plaquettes. -/
theorem near_links (f : Link Site → ℝ) :
    ∑ p : Plaquette Site, (f (l1 p) + f (l4 p)) = 3 * ∑ ℓ : Link Site, f ℓ := by
  rw [← far_links]
  have hs : ∀ (μ ν : Fin 4), ∑ x : Site, f ⟨Lattice4D.shift x μ, ν⟩ = ∑ x : Site, f ⟨x, ν⟩ :=
    fun μ ν => Equiv.sum_comp (shiftEquiv μ) fun x => f ⟨x, ν⟩
  rw [← Equiv.sum_comp (plaqEquiv Site).symm, ← Equiv.sum_comp (plaqEquiv Site).symm,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 := hs q.1.1 q.1.2
  have h2 := hs q.1.2 q.1.1
  simp only [plaqEquiv, Equiv.coe_fn_symm_mk, l1, l2, l3, l4]
  rw [h1, h2, add_comm]

/-- The squared covariant derivative of a frame along a link. -/
def stepCost (R : Link Site → E ≃ₗᵢ[ℝ] E) (v : Site → E) (ℓ : Link Site) : ℝ :=
  ‖v ℓ.site - R ℓ (v (Lattice4D.shift ℓ.site ℓ.dir))‖ ^ 2

/-- Transport around a plaquette. -/
def around4 (R : Link Site → E ≃ₗᵢ[ℝ] E) (p : Plaquette Site) (w : E) : E :=
  R (l1 p) (R (l2 p) ((R (l3 p)).symm ((R (l4 p)).symm w)))

/-- **Curvature bounds the cost of every frame from below.** -/
theorem curvature_le_cost (R : Link Site → E ≃ₗᵢ[ℝ] E) (v : Site → E) :
    ∑ p : Plaquette Site, ‖v p.site - around4 R p (v p.site)‖ ^ 2 ≤
      24 * ∑ ℓ, stepCost R v ℓ := by
  have h : ∀ p : Plaquette Site, ‖v p.site - around4 R p (v p.site)‖ ^ 2 ≤
      4 * ((stepCost R v (l1 p) + stepCost R v (l4 p)) +
        (stepCost R v (l2 p) + stepCost R v (l3 p))) := fun p => by
    have h := around (R (l1 p)) (R (l2 p)) (R (l3 p)) (R (l4 p)) (v p.site)
      (v (Lattice4D.shift p.site p.dir1)) (v (Lattice4D.shift (Lattice4D.shift p.site p.dir1) p.dir2))
      (v (Lattice4D.shift p.site p.dir2))
    have e3 : stepCost R v (l3 p) = ‖v (Lattice4D.shift p.site p.dir2) -
        R (l3 p) (v (Lattice4D.shift (Lattice4D.shift p.site p.dir1) p.dir2))‖ ^ 2 := by
      rw [Lattice4D.shift_comm p.site p.dir1 p.dir2]; rfl
    rw [e3]
    refine h.trans (le_of_eq ?_)
    simp only [stepCost, l1, l2, l4]
    ring
  refine (Finset.sum_le_sum fun p _ => h p).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, near_links, far_links]
  ring

/-- **No cheap frame on rough links.** If at every site the plaquettes based there move every vector
by a total of at least `m`, then every frame has covariant gradient at least `m/24`. -/
theorem frame_cost_ge (R : Link Site → E ≃ₗᵢ[ℝ] E) {m : ℝ}
    (hm : ∀ (x : Site) (w : E), m * ‖w‖ ^ 2 ≤
      ∑ q : {d : Fin 4 × Fin 4 // d.1 < d.2}, ‖w - around4 R ⟨x, q.1.1, q.1.2, q.2⟩ w‖ ^ 2)
    (v : Site → E) : m / 24 * ∑ x, ‖v x‖ ^ 2 ≤ ∑ ℓ, stepCost R v ℓ := by
  have h := curvature_le_cost R v
  have h2 : m * ∑ x, ‖v x‖ ^ 2 ≤ ∑ p : Plaquette Site, ‖v p.site - around4 R p (v p.site)‖ ^ 2 := by
    rw [← Equiv.sum_comp (plaqEquiv Site).symm, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hm x (v x)
  linarith

end YangMills.TrackRM

#print axioms YangMills.TrackRM.frame_cost_ge
