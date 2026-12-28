import Mathlib

/-!
# Track BJ, part 1: SU(2) lattice gauge theory written from Mathlib alone

Nothing in this file imports or copies the vendored corridor. Every statement in
`TrackBJ/Match.lean` is phrased with these definitions, so a reader who wants to know what has been
proved needs to read only this file, Mathlib, and the statements there.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace YangMills.TrackBJ

/-- Mathlib's special unitary group of `2 × 2` complex matrices, with the subspace topology. -/
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

instance su2TopGroup : IsTopologicalGroup SU2 where
  continuous_mul := continuous_induced_rng.2
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  continuous_inv := continuous_induced_rng.2 (continuous_star.comp continuous_subtype_val)

instance su2Compact : CompactSpace SU2 := by
  refine isCompact_iff_compactSpace.mp ?_
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 2 =>
      Set.pi Set.univ fun _ : Fin 2 => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hcl : IsClosed (SU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    have : (SU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) = {A | star A * A = 1} ∩ {A | A.det = 1} := by
      ext A; simp [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    rw [this]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const)
  refine hbox.of_isClosed_subset hcl fun A hA i _ j _ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary (Matrix.mem_specialUnitaryGroup_iff.1 hA).1 i j

/-- Borel sets. -/
instance su2Meas : MeasurableSpace SU2 := borel SU2
instance su2Borel : BorelSpace SU2 := ⟨rfl⟩

/-- Mathlib's Haar measure on SU(2), normalized to total mass one. -/
def haar : Measure SU2 := Measure.haarMeasure ⊤

/-! ## The four-dimensional periodic box -/

/-- Sites of the periodic `a × b × c × d` box. -/
abbrev Site (a b c d : ℕ) := ZMod a × ZMod b × ZMod c × ZMod d

/-- The unit vector in direction `i`. -/
def unit {a b c d : ℕ} (i : Fin 4) : Site a b c d :=
  (if i = 0 then 1 else 0, if i = 1 then 1 else 0, if i = 2 then 1 else 0, if i = 3 then 1 else 0)

/-- One SU(2) matrix on each link; the link `(x, i)` goes from `x` to `x + unit i`. -/
abbrev Field (a b c d : ℕ) := Site a b c d × Fin 4 → SU2

/-- The ordered product round the plaquette at `x` in the plane `(i, j)`. -/
def plaq {a b c d : ℕ} (U : Field a b c d) (x : Site a b c d) (i j : Fin 4) : SU2 :=
  U (x, i) * U (x + unit i, j) * (U (x + unit j, i))⁻¹ * (U (x, j))⁻¹

/-- `S(U) = β Σ_p (1 - ½ Re tr U_p)`, over sites and planes `i < j`. -/
def action {a b c d : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero d] (β : ℝ)
    (U : Field a b c d) : ℝ :=
  β * ∑ x : Site a b c d, ∑ q : {q : Fin 4 × Fin 4 // q.1 < q.2},
    (1 - 1 / 2 * (plaq U x q.1.1 q.1.2 : Matrix (Fin 2) (Fin 2) ℂ).trace.re)

/-- `Z(a, b, c, d) = ∫ exp(-S)` over independent Haar links. -/
def Z (β : ℝ) (a b c d : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero d] : ℝ :=
  ∫ U : Field a b c d, Real.exp (-action β U) ∂Measure.pi fun _ => haar

/-- `2 log Z(L, 2L, 2L, 2L) - log Z(2L, 2L, 2L, 2L)`. -/
def boxDefect (β : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  2 * Real.log (Z β L (2 * L) (2 * L) (2 * L)) - Real.log (Z β (2 * L) (2 * L) (2 * L) (2 * L))

/-! ## The transfer operator of the cubic slice -/

/-- One SU(2) matrix on each link of the periodic `n × n × n` slice. -/
abbrev Slice (n : ℕ) := (Fin 3 → ZMod n) × Fin 3 → SU2

/-- Neighbour of `y` in the spatial direction `k`. -/
def next {n : ℕ} (y : Fin 3 → ZMod n) (k : Fin 3) : Fin 3 → ZMod n :=
  fun j => y j + if j = k then 1 else 0

/-- Independent Haar links on a slice. -/
def sliceHaar (n : ℕ) [NeZero n] : Measure (Slice n) := Measure.pi fun _ => haar

/-- `Σ (1 - ½ Re tr)` over the plaquettes inside a slice. -/
def spatial {n : ℕ} [NeZero n] (V : Slice n) : ℝ :=
  ∑ y : Fin 3 → ZMod n, ∑ q : {q : Fin 3 × Fin 3 // q.1 < q.2},
    (1 - 1 / 2 * ((V (y, q.1.1) * V (next y q.1.1, q.1.2) * (V (next y q.1.2, q.1.1))⁻¹ *
      (V (y, q.1.2))⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ).trace.re)

/-- `Σ (1 - ½ Re tr)` over the plaquettes joining the slice `V` to the next slice `V'` through the
time links `W`. -/
def temporal {n : ℕ} [NeZero n] (V V' : Slice n) (W : (Fin 3 → ZMod n) → SU2) : ℝ :=
  ∑ y : Fin 3 → ZMod n, ∑ k : Fin 3,
    (1 - 1 / 2 * ((W y * V' (y, k) * (W (next y k))⁻¹ * (V (y, k))⁻¹ : SU2) :
      Matrix (Fin 2) (Fin 2) ℂ).trace.re)

/-- The transfer kernel: half of each slice's own action, and the time links integrated out. -/
def K {n : ℕ} [NeZero n] (β : ℝ) (V V' : Slice n) : ℝ :=
  Real.exp (-(β / 2) * spatial V) * Real.exp (-(β / 2) * spatial V') *
    ∫ W, Real.exp (-β * temporal V V' W) ∂Measure.pi fun _ => haar

/-- Iterated kernel: `Kpow β m` is the kernel of the `(m+1)`-st power of the transfer operator. -/
def Kpow {n : ℕ} [NeZero n] (β : ℝ) : ℕ → Slice n → Slice n → ℝ
  | 0 => K β
  | m + 1 => fun V V' => ∫ U, K β V U * Kpow β m U V' ∂sliceHaar n

/-- **A spectral gap of size `m` (in lattice units) on the slice `(ℤ/n)³`.** There is a top
eigenvalue `lam > 0` with a normalized, almost everywhere positive eigenfunction `e`, and on every
square-integrable `f` orthogonal to `e` the operator with kernel `K` has norm at most
`exp(-m) lam`. -/
def TransferGap (β : ℝ) (n : ℕ) [NeZero n] (m : ℝ) : Prop :=
  ∃ (lam : ℝ) (e : Slice n → ℂ), 0 < lam ∧ MemLp e 2 (sliceHaar n) ∧
    eLpNorm e 2 (sliceHaar n) = 1 ∧ (∀ᵐ V ∂sliceHaar n, 0 < (e V).re ∧ (e V).im = 0) ∧
    (∀ᵐ V ∂sliceHaar n, ∫ V', (K β V V' : ℂ) * e V' ∂sliceHaar n = lam * e V) ∧
    ∀ f : Slice n → ℂ, MemLp f 2 (sliceHaar n) →
      ∫ V, (starRingEnd ℂ) (e V) * f V ∂sliceHaar n = 0 →
      eLpNorm (fun V => ∫ V', (K β V V' : ℂ) * f V' ∂sliceHaar n) 2 (sliceHaar n) ≤
        ENNReal.ofReal (Real.exp (-m) * lam) * eLpNorm f 2 (sliceHaar n)

/-! ## The two-loop length -/

/-- One-loop coefficient of `μ dg/dμ = -b₀ g³ - b₁ g⁵ - …` for SU(N) without matter. -/
def b0 (N : ℝ) : ℝ := 11 / 3 * N / (16 * Real.pi ^ 2)

/-- Two-loop coefficient. -/
def b1 (N : ℝ) : ℝ := 34 / 3 * N ^ 2 / (16 * Real.pi ^ 2) ^ 2

/-- Inverse lattice spacing in units of the lattice `Λ` parameter, to two loops:
`(b₀ g²)^(b₁/(2b₀²)) exp(1/(2 b₀ g²))`. -/
def invSpacing (N gsq : ℝ) : ℝ :=
  (b0 N * gsq) ^ (b1 N / (2 * b0 N ^ 2)) * Real.exp (1 / (2 * b0 N * gsq))

end YangMills.TrackBJ
