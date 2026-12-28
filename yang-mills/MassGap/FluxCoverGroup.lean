import MassGap.FluxCoverFill
import MassGap.FluxCoverCochain
import MassGap.FluxReachFlux

/-! # The covering group of a compact connected simple group

`FluxCover g` collects what is assumed about the simply connected cover of `g`. Every field is a classical fact, and none of them is
an axiom: a theorem that uses them takes a `FluxCover g`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FluxCover
open Function Set
open scoped Topology NNReal

attribute [local instance] imageMetric

/-- **Assumed data of a finite central cover** `H → g` by a simply connected compact group. For a compact connected group with simple
Lie algebra all of it exists:

* `H`, `π`, `Z`, `ι`: the universal cover of a compact connected semisimple Lie group is compact, and `π₁(g)` is a finite subgroup of
  its centre (Weyl; Bröcker and tom Dieck, *Representations of Compact Lie Groups*, V.7). A compact Lie group is a closed group of unitary matrices
  (Peter and Weyl; same book, III.4);
* `torus`: in a compact connected Lie group the centre lies in every maximal torus (same book, IV.2);
* `ext`: `π₀(H) = π₁(H) = 0` because `H` is the universal cover, and `π₂(H) = 0` for every Lie group (É. Cartan; Milnor, *Morse Theory*, §21).
  The field asks for Lipschitz extensions of Lipschitz maps. That is the same condition, because a continuous extension into a compact
  manifold can be smoothed without changing a Lipschitz map on the boundary. No uniform constant is asked for. -/
structure _root_.YangMills.FluxCover (g : GaugeGroup) where
  /-- The covering group. Assumed. -/
  H : GaugeGroup
  /-- The covering map. Assumed. -/
  π : H.image →* g.image
  continuous : Continuous π
  surj : Surjective π
  /-- The fundamental group of `g`. Assumed finite. -/
  Z : Type
  [addCommGroup : AddCommGroup Z]
  [fintype : Fintype Z]
  /-- Its embedding in the centre of `H`. Assumed. -/
  ι : Z → H.image
  ι_add : ∀ z w, ι (z + w) = ι z * ι w
  ι_inj : Injective ι
  central : ∀ z u, ι z * u = u * ι z
  kernel : ∀ u, π u = 1 ↔ ∃ z, ι z = u
  /-- A torus that contains the kernel. Assumed. -/
  rank : ℕ
  torus : (Fin rank → ℝ) → H.image
  torus_add : ∀ s t, torus (s + t) = torus s * torus t
  torus_continuous : Continuous torus
  torus_mem : ∀ z, ∃ t, torus t = ι z
  /-- `π₀(H) = π₁(H) = π₂(H) = 0`. Assumed. -/
  ext : CubeExt H.image

attribute [instance] FluxCover.addCommGroup FluxCover.fintype

/-! ## The distance -/

theorem frobenius_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2 = (Matrix.trace (star A * A)).re := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  norm_num

variable {h : GaugeGroup}

open scoped Matrix.Norms.Frobenius in
theorem norm_mul_left (u : h.image) (A : Matrix (Fin (h.n + 1)) (Fin (h.n + 1)) ℂ) : ‖u.1.val * A‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_sq, frobenius_sq, star_mul, mul_assoc, ← mul_assoc (star u.1.val),
    Matrix.UnitaryGroup.star_mul_self, one_mul]

open scoped Matrix.Norms.Frobenius in
theorem norm_mul_right (u : h.image) (A : Matrix (Fin (h.n + 1)) (Fin (h.n + 1)) ℂ) : ‖A * u.1.val‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_sq, frobenius_sq, star_mul, mul_assoc, Matrix.trace_mul_comm, mul_assoc,
    mul_assoc, (Matrix.mem_unitaryGroup_iff.1 u.1.2 : u.1.val * star u.1.val = 1), mul_one]

instance : IsIsometricSMul h.image h.image := ⟨fun w => Isometry.of_dist_eq fun u v => by
  rw [dist_image, dist_image, ← norm_mul_left w (u.1.val - v.1.val), mul_sub]; rfl⟩

instance : IsIsometricSMul h.imageᵐᵒᵖ h.image := ⟨fun w => Isometry.of_dist_eq fun u v => by
  rw [dist_image, dist_image, ← norm_mul_right w.unop (u.1.val - v.1.val), sub_mul]; rfl⟩

theorem compact_image (h : GaugeGroup) : CompactSpace h.image := compactSpace_image h

variable {g : GaugeGroup} (κ : YangMills.FluxCover g)

theorem ι_zero : κ.ι 0 = 1 := by
  have h1 := κ.ι_add 0 0
  rw [add_zero] at h1
  exact (mul_eq_left.1 h1.symm)

theorem ι_neg (z : κ.Z) : κ.ι (-z) = (κ.ι z)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← κ.ι_add, neg_add_cancel, ι_zero]

theorem dist_ι_mul (z : κ.Z) (u v : κ.H.image) : dist (κ.ι z * u) (κ.ι z * v) = dist u v := dist_mul_left _ _ _

/-- The central elements over `1` are separated. -/
theorem exists_sep : ∃ r : ℝ, 0 < r ∧ ∀ z w : κ.Z, dist (κ.ι z) (κ.ι w) < 2 * r → z = w := by
  classical
  let s : Finset (κ.Z × κ.Z) := Finset.univ.filter fun p => p.1 ≠ p.2
  obtain ⟨r, hr, h1⟩ : ∃ r : ℝ, 0 < r ∧ ∀ p ∈ s, r ≤ dist (κ.ι p.1) (κ.ι p.2) := by
    by_cases hs : s.Nonempty
    · obtain ⟨p, hp, h1⟩ := s.exists_min_image (fun p => dist (κ.ι p.1) (κ.ι p.2)) hs
      exact ⟨_, _root_.dist_pos.2 fun h => (Finset.mem_filter.1 hp).2 (κ.ι_inj h), h1⟩
    · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hs⟩
  refine ⟨r / 2, by positivity, fun z w h => ?_⟩
  by_contra hne
  have := h1 (z, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
  simp only at this; linarith

/-- The radius inside which an element belongs to one central element. -/
def sep : ℝ := (exists_sep κ).choose
theorem sep_pos : 0 < sep κ := (exists_sep κ).choose_spec.1
theorem sep_eq {z w : κ.Z} (h : dist (κ.ι z) (κ.ι w) < 2 * sep κ) : z = w := (exists_sep κ).choose_spec.2 z w h

/-- The central element near `x`; `0` if there is none. -/
def cls (x : κ.H.image) : κ.Z := by
  classical exact if h : ∃ z, dist x (κ.ι z) < sep κ then h.choose else 0

theorem cls_eq {x : κ.H.image} {z : κ.Z} (h : dist x (κ.ι z) < sep κ) : cls κ x = z := by
  have h1 : ∃ z, dist x (κ.ι z) < sep κ := ⟨z, h⟩
  unfold cls; rw [dif_pos h1]
  refine sep_eq κ ((dist_triangle_left _ _ x).trans_lt ?_)
  linarith [h1.choose_spec]

/-- The cover, where near `1` means at distance less than `δ`. -/
def coverAt (δ : ℝ) : LocalBox.Cover g where
  G := κ.H.image
  π := κ.π
  surj := κ.surj
  isOpenMap := by
    haveI := YangMills.compactSpace_image κ.H
    have hq : IsOpenQuotientMap κ.π := MonoidHom.isOpenQuotientMap_of_isQuotientMap
      (κ.continuous.isClosedMap.isQuotientMap κ.continuous κ.surj)
    exact hq.isOpenMap
  near := {x | dist x 1 < δ}
  near_open := by
    have h1 : IsOpen (Metric.ball (1 : κ.H.image) δ) := Metric.isOpen_ball
    exact h1

theorem round {δ : ℝ} (hδ : 0 < δ) : (coverAt κ δ).Round where
  compact := YangMills.compactSpace_image κ.H
  one := by show dist (1 : κ.H.image) 1 < δ; rwa [dist_self]
  conj := fun (a x : κ.H.image) hx => by
    show dist (a * x * a⁻¹ : κ.H.image) 1 < δ
    rw [dist_mul_inv']
    have : dist (a * x : κ.H.image) (a * 1) < δ := by rw [dist_mul_left]; exact hx
    rwa [mul_one] at this

end YangMills.FluxCover

#print axioms YangMills.FluxCover.round
