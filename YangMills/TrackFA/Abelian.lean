import YangMills.TrackFA.Eater

/-!
# Track FA, part 2: in an abelian gauge group a centre twist costs classical energy

`G` is a gauge group whose elements commute, with `-1 ∈ G` (ℤ₂, U(1)). `m` is a temporal twist with
`m 0 = 1`, so the plaquettes `(x; 0, 1)` of one stack carry the sign `-1`.

* `comm_core`: in a commutative group the plaquette holonomies of a closed plane multiply to `1`.
* `abelian_action`: `2 N₂N₃ ≤ N₀N₁ · Σ_p twTerm`: the twisted action is at least `2 N₂N₃ / (N₀N₁)`
  at **every** configuration. On `L × (2L)³` this is `4`.
* `Ztw_abelian_le`: `Z_twist(m) ≤ exp(-2β N₂N₃/(N₀N₁))`.
* `ratio_upper_abelian`: `log Z_twist(m) - log Z ≤ -2β N₂N₃/(N₀N₁) + 48 V/d - (3V + N₂N₃) log m(1/√β)`.

This is where the non-abelian group enters in `Eater.lean`: there the same action has a zero.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackE YangMills.TrackH YangMills.TrackBI

noncomputable section

namespace YangMills.TrackFA

/-- In a commutative group: the holonomies `A x · B (e₀ x) · A (e₁ x)⁻¹ · B x⁻¹` over a set invariant
under `e₀`, `e₁` multiply to `1`. Hence the signs `ζ (σ x)` cannot be removed for free. -/
theorem comm_core {Γ ι : Type*} [CommGroup Γ] (F : Finset ι) (A B : ι → Γ)
    (e0 e1 : ι ≃ ι) (h0 : ∀ x, x ∈ F ↔ e0 x ∈ F) (h1 : ∀ x, x ∈ F ↔ e1 x ∈ F)
    (ζ : ZMod 2 → Γ) (ζ0 : ζ 0 = 1) (ζadd : ∀ a b, ζ (a + b) = ζ a * ζ b) (σ : ι → ZMod 2)
    (δ : Γ → ℝ) (δ1 : δ 1 = 0) (δmul : ∀ a b, δ (a * b) ≤ δ a + δ b) :
    δ (ζ (∑ x ∈ F, σ x)) ≤
      ∑ x ∈ F, δ (ζ (σ x) * (A x * B (e0 x) * (A (e1 x))⁻¹ * (B x)⁻¹)) := by
  classical
  have hζ : ∀ S : Finset ι, ζ (∑ x ∈ S, σ x) = ∏ x ∈ S, ζ (σ x) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp [ζ0]
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ζadd, ih]
  have hδ : ∀ (S : Finset ι) (f : ι → Γ), δ (∏ x ∈ S, f x) ≤ ∑ x ∈ S, δ (f x) := fun S f => by
    induction S using Finset.induction_on with
    | empty => simp [δ1]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (δmul _ _).trans (by linarith)
  have hol : ∏ x ∈ F, (A x * B (e0 x) * (A (e1 x))⁻¹ * (B x)⁻¹) = 1 := by
    simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have a0 : ∏ x ∈ F, B (e0 x) = ∏ x ∈ F, B x :=
      Finset.prod_equiv e0 (fun x => h0 x) (fun x _ => rfl)
    have a1 : ∏ x ∈ F, A (e1 x) = ∏ x ∈ F, A x :=
      Finset.prod_equiv e1 (fun x => h1 x) (fun x _ => rfl)
    rw [a0, a1, mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]
  calc δ (ζ (∑ x ∈ F, σ x))
      = δ (∏ x ∈ F, (ζ (σ x) * (A x * B (e0 x) * (A (e1 x))⁻¹ * (B x)⁻¹))) := by
        rw [Finset.prod_mul_distrib, hol, mul_one, hζ]
    _ ≤ _ := hδ F _

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ}

/-- The commutative group structure, when the elements commute. -/
@[reducible] def commInst (hcomm : ∀ a b : G.carrier, a * b = b * a) : CommGroup G.carrier :=
  { (inferInstance : Group G.carrier) with mul_comm := hcomm }

/-- The plaquette `(x; 0, 1)`. -/
def p01 (x : QTorus N) : Plaquette (QTorus N) := ⟨x, 0, 1, by decide⟩

theorem p01_injective : Function.Injective (p01 (N := N)) := fun x y h => by
  have := congrArg Plaquette.site h
  exact this

/-- The unit shift as a bijection. -/
def sh (μ : Fin 4) : QTorus N ≃ QTorus N := Equiv.addRight (fun ν => if ν = μ then 1 else 0)

theorem sh_apply (μ : Fin 4) (x : QTorus N) : sh μ x = Lattice4D.shift x μ := rfl

/-- `-1` is at distance `2√d` from `1`. -/
theorem dG_neg_one [NeZero d] (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) :
    dG (zc h 1) 1 = 2 * √(d : ℝ) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1 := one_sub_reTr (G := G) (zc h 1)
  have h2 : reTrG G (zc h 1) = -(d : ℝ) := by
    unfold reTrG
    rw [coe_zc]
    simp [Matrix.trace_one]
  rw [h2] at h1
  have h3 : dG (zc h 1) 1 ^ 2 = (2 * √(d : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hd.le]
    field_simp at h1
    linarith
  exact eq_of_sq (dG_nonneg _ _) (by positivity) h3

variable [∀ μ, NeZero (N μ)]

/-- The plane through the point `y` of the last two coordinates. -/
def fib (y : ZMod (N 2) × ZMod (N 3)) : Finset (QTorus N) :=
  Finset.univ.filter fun x => (x 2, x 3) = y

theorem sh_mem (μ : Fin 4) (h2 : μ ≠ 2) (h3 : μ ≠ 3) (y : ZMod (N 2) × ZMod (N 3))
    (x : QTorus N) : x ∈ fib y ↔ sh μ x ∈ fib y := by
  have e2 : (sh μ x) 2 = x 2 := by
    rw [sh_apply]; exact shift_other x (Ne.symm h2)
  have e3 : (sh μ x) 3 = x 3 := by
    rw [sh_apply]; exact shift_other x (Ne.symm h3)
  simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, e2, e3]

/-- Each plane contains exactly one plaquette of the stack. -/
theorem fib_stack (m : K3) (y : ZMod (N 2) × ZMod (N 3)) :
    ∑ x ∈ fib y, stack m (corner (N := N)) (p01 x) = m 0 := by
  have e : ∀ x : QTorus N, stack m (corner (N := N)) (p01 x) =
      if x 0 = -1 ∧ x 1 = -1 then m 0 else 0 := fun x => by
    exact (stack_corner m x 0 0 (by decide)).trans (if_congr ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨rfl, h.1, h.2⟩⟩ rfl rfl)
  simp only [e]
  let x₀ : QTorus N := Function.update (Function.update (fun _ => -1) 2 y.1) 3 y.2
  have x0 : x₀ 0 = -1 := by simp [x₀]
  have x1 : x₀ 1 = -1 := by simp [x₀]
  have x2 : x₀ 2 = y.1 := by simp [x₀]
  have x3 : x₀ 3 = y.2 := by simp [x₀]
  rw [Finset.sum_eq_single x₀]
  · rw [if_pos ⟨x0, x1⟩]
  · intro x hx hne
    rw [if_neg]
    rintro ⟨a, b⟩
    apply hne
    have hy : (x 2, x 3) = y := by simpa [fib] using hx
    funext μ
    obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by
      fin_cases μ <;> decide
    · rw [a, x0]
    · rw [b, x1]
    · rw [x2, ← hy]
    · rw [x3, ← hy]
  · intro hx
    exact absurd (by simp [fib, x2, x3]) hx

/-- In an abelian group the twisted holonomies of a plane are at total distance `≥ 2√d` from the
centre elements that would give zero action. -/
theorem fib_dist [NeZero d] (hcomm : ∀ a b : G.carrier, a * b = b * a)
    (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {m : K3} (hm : m 0 = 1)
    (U : GaugeConfig G (QTorus N)) (y : ZMod (N 2) × ZMod (N 3)) :
    2 * √(d : ℝ) ≤ ∑ x ∈ fib y, dG (plaquetteHolonomy U (p01 x))
      (zc h (stack m (corner (N := N)) (p01 x))) := by
  have key := @comm_core G.carrier (QTorus N) (commInst hcomm) (fib y)
    (fun x => U ⟨x, 0⟩) (fun x => U ⟨x, 1⟩) (sh 0) (sh 1)
    (sh_mem 0 (by decide) (by decide) y) (sh_mem 1 (by decide) (by decide) y)
    (zc h) zc_zero zc_add (fun x => stack m (corner (N := N)) (p01 x))
    (fun u => dG u 1) (dG_self 1)
    (fun a b => (by have := dG_mul a b 1 1; rwa [mul_one] at this :
      dG (a * b) 1 ≤ dG a 1 + dG b 1))
  rw [fib_stack, hm] at key
  have key' : dG (zc h 1) 1 ≤ ∑ x ∈ fib y,
      dG (zc h (stack m (corner (N := N)) (p01 x)) * plaquetteHolonomy U (p01 x)) 1 := key
  rw [dG_neg_one] at key'
  refine key'.trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [← dG_mul_left (zc h (stack m (corner (N := N)) (p01 x)))⁻¹, inv_mul_cancel_left, mul_one,
    zc_inv]

/-- **The twisted action of an abelian gauge group is bounded below**, at every configuration. -/
theorem abelian_action [NeZero d] (hcomm : ∀ a b : G.carrier, a * b = b * a)
    (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {m : K3} (hm : m 0 = 1)
    (U : GaugeConfig G (QTorus N)) :
    2 * ((N 2 * N 3 : ℕ) : ℝ) ≤
      ((N 0 * N 1 : ℕ) : ℝ) * ∑ p, twTerm (stack m (corner (N := N))) U p := by
  classical
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  set s := stack m (corner (N := N)) with hs
  set g : QTorus N → ℝ := fun x => dG (plaquetteHolonomy U (p01 x)) (zc h (s (p01 x))) with hg
  set W : ℝ := ((N 2 * N 3 : ℕ) : ℝ) with hW
  set n : ℝ := ((N 0 * N 1 : ℕ) : ℝ) with hn
  have hW0 : 0 < W := by
    rw [hW]; exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _))
      (Nat.pos_of_ne_zero (NeZero.ne _))
  have hn0 : 0 < n := by
    rw [hn]; exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _))
      (Nat.pos_of_ne_zero (NeZero.ne _))
  -- sum over the planes
  have h1 : W * (2 * √(d : ℝ)) ≤ ∑ x, g x := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x : QTorus N => (x 2, x 3)) g]
    have : W * (2 * √(d : ℝ)) = ∑ _y : ZMod (N 2) × ZMod (N 3), 2 * √(d : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card,
        nsmul_eq_mul, hW]
    rw [this]
    exact Finset.sum_le_sum fun y _ => fib_dist hcomm h hm U y
  -- Cauchy–Schwarz
  have h2 : (∑ x, g x) ^ 2 ≤ (n * W) * ∑ x, g x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (QTorus N))) (f := g)
    rw [Finset.card_univ, card_site] at this
    have e : ((N 0 * N 1 * (N 2 * N 3) : ℕ) : ℝ) = n * W := by rw [hn, hW]; push_cast; ring
    rwa [e] at this
  -- the plaquettes `(x; 0, 1)` are among all plaquettes
  have h3 : ∑ x, g x ^ 2 ≤ 2 * d * ∑ p, twTerm s U p := by
    have e : ∀ x, g x ^ 2 = 2 * d * twTerm s U (p01 x) := fun x => by
      rw [twTerm_eq_dist h, hg]; field_simp
    simp only [e]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_image (f := fun p => twTerm s U p) (s := Finset.univ) (g := p01)
      (fun x _ y _ hxy => p01_injective hxy)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun p _ _ => twTerm_nonneg s U p
  have h4 : (W * (2 * √(d : ℝ))) ^ 2 ≤ (∑ x, g x) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h5 : (W * (2 * √(d : ℝ))) ^ 2 = 4 * d * W ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hd.le]; ring
  set S := ∑ p, twTerm s U p with hS
  have h6 : 4 * d * W ^ 2 ≤ n * W * (2 * d * S) := by
    rw [← h5]
    exact h4.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
  have h7 : (2 * d * W) * (2 * W) ≤ (2 * d * W) * (n * S) := by nlinarith
  exact le_of_mul_le_mul_left h7 (by positivity)

/-- **A twisted partition function of an abelian gauge group is exponentially small in `β`.** -/
theorem Ztw_abelian_le [NeZero d] (hcomm : ∀ a b : G.carrier, a * b = b * a)
    (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {m : K3} (hm : m 0 = 1) {β : ℝ}
    (hβ : 0 ≤ β) :
    Ztw G β N m ≤ Real.exp (-(β * (2 * ((N 2 * N 3 : ℕ) : ℝ) / ((N 0 * N 1 : ℕ) : ℝ)))) := by
  rw [Ztw_eq h β N m corner]
  have hn0 : (0 : ℝ) < ((N 0 * N 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _))
      (Nat.pos_of_ne_zero (NeZero.ne _))
  have hpt : ∀ U : GaugeConfig G (QTorus N), twBoltz β (stack m (corner (N := N))) U ≤
      Real.exp (-(β * (2 * ((N 2 * N 3 : ℕ) : ℝ) / ((N 0 * N 1 : ℕ) : ℝ)))) := fun U => by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ))
    rw [div_le_iff₀ hn0, mul_comm (∑ p, _)]
    exact abelian_action hcomm h hm U
  unfold twPartition
  calc ∫ U, twBoltz β (stack m (corner (N := N))) U ∂haarConfigG G (Site := QTorus N)
      ≤ ∫ _U, Real.exp (-(β * (2 * ((N 2 * N 3 : ℕ) : ℝ) / ((N 0 * N 1 : ℕ) : ℝ))))
          ∂haarConfigG G (Site := QTorus N) :=
        integral_mono (integrable_twBoltz hβ _) (integrable_const _) hpt
    _ = _ := by simp

/-- **The twisted free energy of an abelian gauge group**: linear in `β`. -/
theorem ratio_upper_abelian [NeZero d] (hcomm : ∀ a b : G.carrier, a * b = b * a)
    (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {m : K3} (hm : m 0 = 1) {β : ℝ}
    (hβ : 0 < β) (hball : 0 < TrackE.m G (1 / √β)) :
    Real.log (Ztw G β N m) - Real.log (ZqG G β N) ≤
      -(β * (2 * ((N 2 * N 3 : ℕ) : ℝ) / ((N 0 * N 1 : ℕ) : ℝ))) +
        48 / d * Fintype.card (QTorus N) -
          (3 * Fintype.card (QTorus N) + (N 2 * N 3 : ℕ)) * Real.log (TrackE.m G (1 / √β)) := by
  have h1 := Real.log_le_log (Ztw_pos hβ.le N m) (Ztw_abelian_le (N := N) hcomm h hm hβ.le)
  rw [Real.log_exp] at h1
  have hrβ : β * (1 / √β) ^ 2 = 1 := by rw [div_pow, one_pow, Real.sq_sqrt hβ.le]; field_simp
  have h2 := partition_lower_tree (G := G) (N := N) (r := 1 / √β) (β := β) (by positivity) hβ.le
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
    ← Zq_eq] at h3
  have e : β * (6 * (Fintype.card (QTorus N) : ℝ) * ((4 * (1 / √β)) ^ 2 / (2 * d))) =
      48 / d * Fintype.card (QTorus N) := by
    have : (4 * (1 / √β)) ^ 2 = 16 * (1 / √β) ^ 2 := by ring
    rw [this, show β * (6 * (Fintype.card (QTorus N) : ℝ) * (16 * (1 / √β) ^ 2 / (2 * d))) =
      48 / d * Fintype.card (QTorus N) * (β * (1 / √β) ^ 2) by ring, hrβ, mul_one]
  rw [e] at h3
  push_cast at h1 h3 ⊢
  linarith

end YangMills.TrackFA

#print axioms YangMills.TrackFA.abelian_action
#print axioms YangMills.TrackFA.Ztw_abelian_le
#print axioms YangMills.TrackFA.ratio_upper_abelian
