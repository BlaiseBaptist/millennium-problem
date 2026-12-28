import YangMills.TrackE.FlatCount
import YangMills.TrackE.FiniteGroup

/-!
# Track E: the seed fails for ℤ₂ at fixed `L`, and holds for the trivial group

* `tendsto_defect_z2`: for every `L ≥ 1`, `defect z2 β L → 3 log 2` as `β → ∞`.
* `z2_no_bounded_seed`: for every `M` there is `β₀` such that at every `β ≥ β₀` no `L ≤ M` is a
  seed for ℤ₂.
* `trivial_seed`: the trivial group in dimension `d ≥ 1` has defect `0`, hence the seed at every
  coupling and every `L ≥ 256`.

`z2_no_bounded_seed` does **not** refute `∀ β, ∃ L, SeedAt z2 β L`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackE

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5

/-! ## The groups -/

/-- `ℤ₂ = {1, -1}` as `1 × 1` matrices. -/
def z2 : UGroup 1 where
  carrier :=
    { carrier := {1, -1}
      one_mem' := Or.inl rfl
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp }
  le_unitary := by
    rintro A (rfl | rfl)
    · exact one_mem _
    · rw [Matrix.mem_unitaryGroup_iff]; simp
  star_mem' := by
    rintro A (rfl | rfl)
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  isClosed' := (Set.toFinite ({1, -1} : Set (Matrix (Fin 1) (Fin 1) ℂ))).isClosed

theorem mem_z2 (u : z2.carrier) :
    (u : Matrix (Fin 1) (Fin 1) ℂ) = 1 ∨ (u : Matrix (Fin 1) (Fin 1) ℂ) = -1 := u.2

theorem one_ne_neg_one_mat : (1 : Matrix (Fin 1) (Fin 1) ℂ) ≠ -1 := fun h => by
  have := congrFun (congrFun h 0) 0
  norm_num at this

instance : Finite z2.carrier :=
  (Set.toFinite ({1, -1} : Set (Matrix (Fin 1) (Fin 1) ℂ))).to_subtype

theorem card_z2 : Nat.card z2.carrier = 2 :=
  (Nat.card_coe_set_eq ({1, -1} : Set (Matrix (Fin 1) (Fin 1) ℂ))).trans
    (Set.ncard_pair one_ne_neg_one_mat)

instance : CommGroup z2.carrier :=
  { (inferInstance : Group z2.carrier) with
    mul_comm := fun a b => Subtype.ext (by
      show (a : Matrix (Fin 1) (Fin 1) ℂ) * b = b * a
      rcases mem_z2 a with h | h <;> rw [h] <;> simp) }

theorem reTr_z2 (u : z2.carrier) :
    1 - (Matrix.trace (u : Matrix (Fin 1) (Fin 1) ℂ)).re / ((1 : ℕ) : ℝ) = 0 ↔ u = 1 := by
  rcases mem_z2 u with h | h
  · simp [h, Subtype.ext_iff]
  · have : ¬ u = 1 := fun e => one_ne_neg_one_mat (by rw [← h, e]; rfl)
    simp [h, this]

/-! ## The defect of ℤ₂ -/

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [∀ μ, NeZero (N μ)] in
theorem z2_ground_iff (U : GaugeConfig z2 (QTorus N)) :
    (∀ p, plaqTerm U p = 0) ↔ Flat U := by
  have key : ∀ p : Plaquette (QTorus N), plaqTerm U p = 0 ↔
      U ⟨p.site, p.dir1⟩ * U ⟨qshift p.site p.dir1, p.dir2⟩ =
        U ⟨p.site, p.dir2⟩ * U ⟨qshift p.site p.dir2, p.dir1⟩ := fun p => by
    refine (reTr_z2 _).trans ?_
    unfold plaquetteHolonomy
    exact mul_inv_eq_one.trans mul_inv_eq_iff_eq_mul
  constructor
  · intro h x μ ν
    rcases lt_trichotomy μ ν with hl | rfl | hl
    · exact (key ⟨x, μ, ν, hl⟩).1 (h _)
    · rfl
    · exact ((key ⟨x, ν, μ, hl⟩).1 (h _)).symm
  · exact fun h p => (key p).2 (h _ _ _)

/-- `log Z_β → (3 - 3X) log 2` for ℤ₂ on a torus with `X` sites. -/
theorem tendsto_log_z2 :
    Tendsto (fun β => Real.log (ZqG z2 β N)) atTop
      (𝓝 ((3 - 3 * (Fintype.card (QTorus N) : ℝ)) * Real.log 2)) := by
  have hX : 1 ≤ Fintype.card (QTorus N) := Fintype.card_pos
  have hcard : (Nat.card {U : GaugeConfig z2 (QTorus N) // ∀ p, plaqTerm U p = 0} : ℝ) =
      2 ^ (Fintype.card (QTorus N) - 1) * 2 ^ 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight z2_ground_iff), card_flat, card_z2]
    push_cast; ring
  have h := tendsto_partition (G := z2) (Site := QTorus N)
  rw [hcard, card_z2] at h
  simp_rw [Zq_eq]
  have h2 := h.log (by positivity)
  convert h2 using 2
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_ofNat]
  push_cast [Nat.cast_sub hX]
  ring

/-- **The ℤ₂ defect at fixed `L` tends to `3 log 2`.** -/
theorem tendsto_defect_z2 {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (fun β => defect z2 β L) atTop (𝓝 (3 * Real.log 2)) := by
  haveI : NeZero L := ⟨by omega⟩
  haveI i1 : ∀ μ, NeZero ((![L, 2 * L, 2 * L, 2 * L] : Fin 4 → ℕ) μ) := fun μ => by
    fin_cases μ <;> exact ⟨by simp; omega⟩
  haveI i2 : ∀ μ, NeZero ((![2 * L, 2 * L, 2 * L, 2 * L] : Fin 4 → ℕ) μ) := fun μ => by
    fin_cases μ <;> exact ⟨by simp; omega⟩
  have h := ((tendsto_log_z2 (N := ![L, 2 * L, 2 * L, 2 * L])).const_mul 2).sub
    (tendsto_log_z2 (N := ![2 * L, 2 * L, 2 * L, 2 * L]))
  have hc : (Fintype.card (QTorus ![2 * L, 2 * L, 2 * L, 2 * L]) : ℝ) =
      2 * Fintype.card (QTorus ![L, 2 * L, 2 * L, 2 * L]) := by
    simp only [Fintype.card_pi, ZMod.card, Fin.prod_univ_four]
    simp
    ring
  rw [hc] at h
  have e : 3 * Real.log 2 = 2 * ((3 - 3 * (Fintype.card (QTorus ![L, 2 * L, 2 * L, 2 * L]) : ℝ)) *
      Real.log 2) - (3 - 3 * (2 * (Fintype.card (QTorus ![L, 2 * L, 2 * L, 2 * L]) : ℝ))) *
        Real.log 2 := by ring
  rw [e]
  exact h

theorem seed_const_lt : (0.058 : ℝ) < 3 * Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num at this ⊢; linarith

/-- At each fixed `L`, the ℤ₂ seed fails at all large `β`. -/
theorem z2_seed_fails_eventually (L : ℕ) : ∀ᶠ β in atTop, ¬ SeedAt z2 β L := by
  rcases Nat.lt_or_ge L 256 with h | h
  · exact Eventually.of_forall fun β hs => by have := hs.1; omega
  · filter_upwards [(tendsto_defect_z2 (by omega : 1 ≤ L)).eventually_const_lt seed_const_lt]
      with β hβ hs
    exact absurd hs.2 (not_le.2 hβ)

/-- **No bounded set of scales gives the ℤ₂ seed at all couplings**: for every `M`, at every
sufficiently large `β` no `L ≤ M` is a seed. (This does not refute `∀ β, ∃ L, SeedAt z2 β L`.) -/
theorem z2_no_bounded_seed (M : ℕ) : ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β, β₀ ≤ β → ∀ L ≤ M, ¬ SeedAt z2 β L := by
  have h : ∀ᶠ β in atTop, ∀ L ∈ Finset.range (M + 1), ¬ SeedAt z2 β L :=
    (Finset.eventually_all _).2 fun L _ => z2_seed_fails_eventually L
  obtain ⟨b, hb⟩ := eventually_atTop.1 h
  exact ⟨max b 0, le_max_right _ _, fun β hβ L hL =>
    hb β ((le_max_left _ _).trans hβ) L (Finset.mem_range.2 (by omega))⟩

/-- In particular no single `L` works for all `β ≥ 0`. -/
theorem z2_no_single_L : ¬ ∃ L, ∀ β, 0 ≤ β → SeedAt z2 β L := fun ⟨L, h⟩ => by
  obtain ⟨b, hb0, hb⟩ := z2_no_bounded_seed L
  exact hb b le_rfl L le_rfl (h b hb0)

/-! ## The trivial group -/

/-- The trivial gauge group in dimension `d`. -/
def trivialGroup (d : ℕ) : UGroup d where
  carrier := ⊥
  le_unitary := bot_le
  star_mem' := fun {A} h => by
    rw [Submonoid.mem_bot] at h ⊢; rw [h, star_one]
  isClosed' := by rw [Submonoid.coe_bot]; exact isClosed_singleton

theorem trivial_partition (d : ℕ) [NeZero d] {Site : Type*} [Lattice4D Site] [Fintype Site]
    (β : ℝ) : partitionG (trivialGroup d) (Site := Site) β = 1 := by
  have h : ∀ U : GaugeConfig (trivialGroup d) Site, boltz β U = 1 := fun U => by
    have hp : ∀ p, plaqTerm U p = 0 := fun p => by
      have h1 : ((plaquetteHolonomy U p : (trivialGroup d).carrier) :
          Matrix (Fin d) (Fin d) ℂ) = 1 := Submonoid.mem_bot.1 (plaquetteHolonomy U p).2
      have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
      simp [plaqTerm, h1, Matrix.trace_one, hd]
    simp [boltz, wilsonAction, hp]
  simp [partitionG, h]

theorem trivial_defect (d : ℕ) [NeZero d] (β : ℝ) (L : ℕ) : defect (trivialGroup d) β L = 0 := by
  have h : ∀ N, ZqG (trivialGroup d) β N = 1 := fun N => by
    unfold ZqG; split_ifs with h
    · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
      exact trivial_partition d β
    · rfl
  simp [defect, E8.seed0, FwG, h]

/-- **The trivial group has the seed** at every coupling and every `L ≥ 256`. -/
theorem trivial_seed (d : ℕ) [NeZero d] (β : ℝ) {L : ℕ} (hL : 256 ≤ L) :
    SeedAt (trivialGroup d) β L := ⟨hL, by rw [trivial_defect]; norm_num⟩

#print axioms tendsto_defect_z2
#print axioms z2_no_bounded_seed
#print axioms z2_no_single_L
#print axioms trivial_seed

end YangMills.TrackE
