import Mathlib

/-!
# Track LA: exact facts about three rungs between the 2D O(n) proof and 4D gauge theory

* Rung A, four-derivative spins: `contact_axes`, `contact_sum`. The contact term of a slow rotation, summed
  over the axes, is a two-derivative energy of the spins. It is not a second difference of the rotation angle.
* Rung C, no charge left: `twist_free`, `average_eq`, `neutral_blind`. A rotation-invariant annulus kernel
  equals its rotation average, and says nothing about a factor on which the group acts trivially.
* Rung D, flat planes: `bond_rot`, `bond_far`, `loop_rot`, `line_rot`. In a gauge theory whose 1-2 planes are
  flat, one transverse site carries an exact global rotation, which touches only the links at that site.
-/

set_option autoImplicit false

open MeasureTheory

namespace YangMills.TrackLA

/-! ## Rung A -/

section Contact

/-- Rotation generator about axis `k` in `ℝ³`. -/
def gen (k : Fin 3) (v : Fin 3 → ℝ) : Fin 3 → ℝ := crossProduct (Pi.single k 1) v

/-- Second variation of `½|∑ y, R_y s_y - s_x|²` for rotation angles `f y` about one axis, summed over the axes.
`V` is the Laplacian at the site. -/
theorem contact_axes {ι : Type*} (N : Finset ι) (f : ι → ℝ) (s : ι → Fin 3 → ℝ) (V : Fin 3 → ℝ) :
    ∑ k, ((∑ y ∈ N, f y • gen k (s y)) ⬝ᵥ (∑ y ∈ N, f y • gen k (s y)) +
        V ⬝ᵥ ∑ y ∈ N, f y ^ 2 • gen k (gen k (s y))) =
      2 * ((∑ y ∈ N, f y • s y) ⬝ᵥ (∑ y ∈ N, f y • s y)) - 2 * (V ⬝ᵥ ∑ y ∈ N, f y ^ 2 • s y) := by
  have lin : ∀ (k : Fin 3) (c : ι → ℝ) (w : ι → Fin 3 → ℝ),
      ∑ y ∈ N, c y • gen k (w y) = gen k (∑ y ∈ N, c y • w y) := by
    intro k c w
    simp only [gen, map_sum, map_smul]
  simp only [lin]
  generalize (∑ y ∈ N, f y • s y) = a
  generalize (∑ y ∈ N, f y ^ 2 • s y) = b
  simp [gen, crossProduct, dotProduct, Fin.sum_univ_three, Pi.single_apply]
  ring

/-- For a uniform twist, summed over the four directions: with unit spins `p μ, m μ` around the unit spin `c`,
the contact term is `2 ∑ |p - m|² + 8 ∑ (|p - c|² + |m - c|²) - 2 |Δ|²`. -/
theorem contact_sum (p m : Fin 4 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (hc : c ⬝ᵥ c = 1)
    (hp : ∀ μ, p μ ⬝ᵥ p μ = 1) (hm : ∀ μ, m μ ⬝ᵥ m μ = 1) (V : Fin 3 → ℝ)
    (hV : V = ∑ μ, (p μ + m μ) - (8 : ℝ) • c) :
    ∑ μ, (2 * ((p μ - m μ) ⬝ᵥ (p μ - m μ)) - 2 * (V ⬝ᵥ (p μ + m μ))) =
      2 * ∑ μ, (p μ - m μ) ⬝ᵥ (p μ - m μ) +
        8 * ∑ μ, ((p μ - c) ⬝ᵥ (p μ - c) + (m μ - c) ⬝ᵥ (m μ - c)) - 2 * (V ⬝ᵥ V) := by
  have hS : ∑ μ, (p μ + m μ) = V + (8 : ℝ) • c := by rw [hV]; abel
  have h1 : ∑ μ, V ⬝ᵥ (p μ + m μ) = V ⬝ᵥ V + 8 * (V ⬝ᵥ c) := by
    rw [← dotProduct_sum, hS, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have e : ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 → (v - c) ⬝ᵥ (v - c) = 2 - 2 * (v ⬝ᵥ c) := by
    intro v hv
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hv, hc, dotProduct_comm c v]; ring
  have h2 : ∑ μ, ((p μ - c) ⬝ᵥ (p μ - c) + (m μ - c) ⬝ᵥ (m μ - c)) = -2 * (V ⬝ᵥ c) := by
    have h3 : ∑ μ, (p μ + m μ) ⬝ᵥ c = V ⬝ᵥ c + 8 := by
      rw [← sum_dotProduct, hS, add_dotProduct, smul_dotProduct, hc]; simp
    simp only [e _ (hp _), e _ (hm _)]
    have h4 : ∀ μ, (2 - 2 * (p μ ⬝ᵥ c)) + (2 - 2 * (m μ ⬝ᵥ c)) = 4 - 2 * ((p μ + m μ) ⬝ᵥ c) := by
      intro μ; rw [add_dotProduct]; ring
    simp only [h4, Finset.sum_sub_distrib, ← Finset.mul_sum, h3]
    simp; ring
  rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
  ring

end Contact

/-! ## Rung C -/

section Neutral

variable {K X Y : Type*} [Group K] [MeasurableSpace K]

omit [MeasurableSpace K] in
/-- If a rotation of the inner boundary can be undone by a change of variables, the twist has no price. -/
theorem twist_free [MulAction K X] (Z : X → X → ℝ) (h : ∀ (u : K) ξ η, Z (u • ξ) η = Z ξ η)
    (u v : K) (ξ η : X) : Z (u • ξ) η = Z (v • ξ) η := by rw [h, h]

/-- Then the kernel is its own rotation average: the comparison of kernels holds with error 0. -/
theorem average_eq [MulAction K X] (ν : Measure K) [IsProbabilityMeasure ν] (Z : X → X → ℝ)
    (h : ∀ (u : K) ξ η, Z (u • ξ) η = Z ξ η) (ξ η : X) : ∫ u, Z (u • ξ) η ∂ν = Z ξ η := by
  simp [h]

omit [Group K] in
/-- Let the group act on a first factor only. A charged observable averages to zero against everything in the
second factor. Neutral observables keep the correlations of the second factor, whatever they are. -/
theorem neutral_blind [MeasurableSpace Y] (ν : Measure K) [IsProbabilityMeasure ν] (ρ : Measure Y)
    [IsProbabilityMeasure ρ] :
    (∀ (F : K → ℝ) (H : Y → ℝ), ∫ k, F k ∂ν = 0 → ∫ z, F z.1 * H z.2 ∂(ν.prod ρ) = 0) ∧
      ∀ f g : Y → ℝ, ∫ z, f z.2 * g z.2 ∂(ν.prod ρ) = ∫ y, f y * g y ∂ρ := by
  refine ⟨fun F H hF => by rw [integral_prod_mul, hF, zero_mul], fun f g => ?_⟩
  have h := integral_prod_mul (μ := ν) (ν := ρ) (fun _ => (1 : ℝ)) fun y => f y * g y
  simpa using h

end Neutral

/-! ## Rung D

`S` is the set of transverse sites, `E` the set of transverse links, from `src l` to `tgt l`. `U x l` is the link
`l` over the point `x` of the flat plane. A plaquette between `x` and `y` has holonomy `U x l * (U y l)⁻¹`. -/

section Flat

variable {G S E P A : Type*} [Group G] [DecidableEq S] (src tgt : E → S)

/-- Rotate by `u x` at the transverse site `o` only. -/
def rot (o : S) (u : P → G) (U : P → E → G) (x : P) (l : E) : G :=
  (if src l = o then u x else 1) * U x l * (if tgt l = o then u x else 1)⁻¹

/-- A rotation that is constant in the plane does not change any plaquette between two points of the plane. -/
theorem bond_rot (χ : G → A) (hχ : ∀ g h, χ (g * h * g⁻¹) = χ h) (o : S) (u : G) (U : P → E → G)
    (x y : P) (l : E) :
    χ (rot src tgt o (fun _ => u) U x l * (rot src tgt o (fun _ => u) U y l)⁻¹) =
      χ (U x l * (U y l)⁻¹) := by
  have h : rot src tgt o (fun _ => u) U x l * (rot src tgt o (fun _ => u) U y l)⁻¹ =
      (if src l = o then u else 1) * (U x l * (U y l)⁻¹) * (if src l = o then u else 1)⁻¹ := by
    simp only [rot]; group
  rw [h, hχ]

/-- Links that do not touch `o` do not change, also if the rotation varies in the plane. So the derivatives of
the action do not grow with the number of transverse sites. -/
theorem bond_far (o : S) (u : P → G) (U : P → E → G) (x : P) (l : E) (h1 : src l ≠ o) (h2 : tgt l ≠ o) :
    rot src tgt o u U x l = U x l := by simp [rot, h1, h2]

/-- Ordered product along a transverse path. -/
def hol (U : E → G) : List E → G
  | [] => 1
  | l :: p => U l * hol U p

/-- `p` is a path of links from `a` to `b`. -/
def IsPath : S → S → List E → Prop
  | a, b, [] => a = b
  | a, b, l :: p => src l = a ∧ IsPath (tgt l) b p

/-- A transverse line is rotated at its two ends only. -/
theorem line_rot (o : S) (u : P → G) (U : P → E → G) (x : P) (p : List E) :
    ∀ a b, IsPath src tgt a b p →
      hol (rot src tgt o u U x) p =
        (if a = o then u x else 1) * hol (U x) p * (if b = o then u x else 1)⁻¹ := by
  induction p with
  | nil => rintro a b h; simp only [IsPath] at h; subst h; simp [hol]
  | cons l p ih =>
    rintro a b ⟨h1, h2⟩
    simp only [hol, ih _ _ h2, rot, h1]
    group

/-- Closed transverse loops, in particular transverse plaquettes, do not change, for any `u`. -/
theorem loop_rot (χ : G → A) (hχ : ∀ g h, χ (g * h * g⁻¹) = χ h) (o : S) (u : P → G) (U : P → E → G)
    (x : P) (a : S) (p : List E) (hp : IsPath src tgt a a p) :
    χ (hol (rot src tgt o u U x) p) = χ (hol (U x) p) := by
  rw [line_rot src tgt o u U x p a a hp, hχ]

end Flat

end YangMills.TrackLA

#print axioms YangMills.TrackLA.contact_axes
#print axioms YangMills.TrackLA.contact_sum
#print axioms YangMills.TrackLA.average_eq
#print axioms YangMills.TrackLA.neutral_blind
#print axioms YangMills.TrackLA.bond_rot
#print axioms YangMills.TrackLA.line_rot
#print axioms YangMills.TrackLA.loop_rot
