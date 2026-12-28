import YangMills.TrackWC.Pin

/-!
# Track WC, part 27: the trivial constant modes dominate

On a box with even sides, `G0 N β h ≤ G0 N β 1` for all constant modes `h` (`G0_le_one`). Reflection through the
lattice planes `x_μ = 0` and `x_μ = N μ / 2` replaces `h μ` by `1`. No expansion is used, so there is no
constant that depends on the box.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackE YangMills.TrackD YangMills.TrackBI
open scoped ENNReal

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **Reflection of the fixed axes.** -/
theorem Th_pin (μ : Fin 4) (p q : S2) (h : Fin 4 → S2) (h2 : 2 ≤ N μ) (U : Cf N) :
    Th (G := UGroup.su2) μ 0 (pin μ p q h U) = pin μ q⁻¹ p⁻¹ h (Th (G := UGroup.su2) μ 0 U) := by
  have h01 : (0 : ZMod (N μ)) ≠ -1 := by
    intro e
    have := val_neg_one' h2
    rw [← e, ZMod.val_zero] at this; omega
  funext ℓ
  obtain ⟨x, ν⟩ := ℓ
  by_cases hν : ν = μ
  · subst hν
    have ha : Ax (⟨rT ν 0 x, ν⟩ : Link (QTorus N)) ↔ Ax (⟨x, ν⟩ : Link (QTorus N)) := by
      refine forall_congr' fun κ => forall_congr' fun hκ => ?_
      show Function.update x ν _ κ = 0 ↔ x κ = 0
      rw [Function.update_of_ne hκ]
    have hx : rT ν 0 x ν = -1 - x ν := by simp [rT]
    rw [Th_self]
    unfold pin
    by_cases hA : Ax (⟨x, ν⟩ : Link (QTorus N))
    · rw [if_pos (ha.2 hA), if_pos hA]
      simp only [pv, if_true, hx]
      by_cases h0 : x ν = 0
      · have : (-1 : ZMod (N ν)) - x ν = -1 := by rw [h0]; ring
        rw [this, if_neg h01.symm, if_pos rfl, if_pos h0]
      · have e1 : (-1 : ZMod (N ν)) - x ν ≠ -1 := fun e => h0 (by linear_combination -e)
        by_cases h1 : x ν = -1
        · have : (-1 : ZMod (N ν)) - x ν = 0 := by rw [h1]; ring
          rw [this, if_pos rfl, if_neg h0, if_pos h1]
        · have e2 : (-1 : ZMod (N ν)) - x ν ≠ 0 := fun e => h1 (by linear_combination -e)
          rw [if_neg e1, if_neg e2, if_neg h0, if_neg h1, inv_one]
    · rw [if_neg fun h => hA (ha.1 h), if_neg hA, Th_self]
  · have ha : Ax (⟨rF μ 0 x, ν⟩ : Link (QTorus N)) ↔ Ax (⟨x, ν⟩ : Link (QTorus N)) := by
      refine forall_congr' fun κ => forall_congr' fun hκ => ?_
      show Function.update x μ _ κ = 0 ↔ x κ = 0
      by_cases hk : κ = μ
      · subst hk; simp
      · rw [Function.update_of_ne hk]
    have hx : rF μ 0 x ν = x ν := by simp [rF, hν]
    rw [Th_ne _ _ _ _ hν]
    unfold pin
    by_cases hA : Ax (⟨x, ν⟩ : Link (QTorus N))
    · rw [if_pos (ha.2 hA), if_pos hA]
      simp only [pv, if_neg hν, hx]
    · rw [if_neg fun h => hA (ha.1 h), if_neg hA, Th_ne _ _ _ _ hν]

section
variable (μ : Fin 4) (h : ℕ) (β : ℝ) (k : Fin 4 → S2)

/-- The factor of the plaquettes on side `i`. -/
def Fs (i : Fin 3) (p q : S2) (U : Cf N) : ℝ :=
  Real.exp (-(β * ∑ P : Plaquette (QTorus N), if sP μ 0 h P = i then plaqTerm (G := UGroup.su2) (pin μ p q k U) P else 0))

theorem continuous_plaq (P : Plaquette (QTorus N)) : Continuous fun U : Cf N => plaqTerm (G := UGroup.su2) U P := by
  have e : (fun U : Cf N => plaqTerm (G := UGroup.su2) U P) = fun U => ‖Fp U P‖ ^ 2 / 2 := funext fun U => plaqTerm_eq U P
  rw [e]
  have h := fun ℓ : Link (QTorus N) => continuous_qt.comp (continuous_apply (A := fun _ => S2) ℓ)
  unfold Fp
  exact ((((h _).mul (h _)).sub ((h _).mul (h _))).norm.pow 2).div_const 2

theorem continuous_Fs (i : Fin 3) (p q : S2) : Continuous (Fs (N := N) μ h β k i p q) := by
  have h0 : ∀ P : Plaquette (QTorus N), Continuous fun U : Cf N => plaqTerm (G := UGroup.su2) (pin μ p q k U) P :=
    fun P => (continuous_plaq P).comp (continuous_pin μ p q k)
  have h3 : ∀ P : Plaquette (QTorus N), Continuous fun U : Cf N =>
      if sP μ 0 h P = i then plaqTerm (G := UGroup.su2) (pin μ p q k U) P else 0 := fun P => by
    by_cases hP : sP μ 0 h P = i
    · simp only [if_pos hP]; exact h0 P
    · simp only [if_neg hP]; exact continuous_const
  have h1 : Continuous fun U : Cf N => ∑ P : Plaquette (QTorus N),
      if sP μ 0 h P = i then plaqTerm (G := UGroup.su2) (pin μ p q k U) P else 0 := by
    generalize (fun (P : Plaquette (QTorus N)) (U : Cf N) =>
      if sP μ 0 h P = i then plaqTerm (G := UGroup.su2) (pin μ p q k U) P else 0) = f at h3
    exact continuous_finsetSum _ fun P _ => h3 P
  have h2 : Continuous fun U : Cf N => -(β * ∑ P : Plaquette (QTorus N),
      if sP μ 0 h P = i then plaqTerm (G := UGroup.su2) (pin μ p q k U) P else 0) := (h1.const_smul β).neg
  exact h2.rexp

theorem Fs_pos (i : Fin 3) (p q : S2) (U : Cf N) : 0 < Fs μ h β k i p q U := Real.exp_pos _

/-- Dependence on the links and on the constants. -/
theorem Fs_congr (hN : N μ = 2 * h) (i : Fin 3) {p q p' q' : S2} {U U' : Cf N}
    (hU : ∀ ℓ, sL μ 0 h ℓ = 0 ∨ sL μ 0 h ℓ = i → pin μ p q k U ℓ = pin μ p' q' k U' ℓ) :
    Fs μ h β k i p q U = Fs μ h β k i p' q' U' := by
  have key : ∀ P : Plaquette (QTorus N), sP μ 0 h P = i →
      plaqTerm (G := UGroup.su2) (pin μ p q k U) P = plaqTerm (G := UGroup.su2) (pin μ p' q' k U') P := fun P hP => by
    refine plaqTerm_congr (G := UGroup.su2) P fun ℓ hℓ => hU ℓ ?_
    have := link_side μ 0 hN P hℓ
    rwa [hP] at this
  have h2 : (∑ P : Plaquette (QTorus N), if sP μ 0 h P = i then plaqTerm (G := UGroup.su2) (pin μ p q k U) P else 0) =
      ∑ P : Plaquette (QTorus N), if sP μ 0 h P = i then plaqTerm (G := UGroup.su2) (pin μ p' q' k U') P else 0 :=
    Finset.sum_congr rfl fun P _ => ite_congr rfl (fun hP => key P hP) fun _ => rfl
  unfold Fs
  rw [h2]

theorem pin_eq {p q p' q' : S2} {U U' : Cf N} {ℓ : Link (QTorus N)} (hU : U ℓ = U' ℓ)
    (hv : ℓ.dir = μ → (ℓ.site ℓ.dir = 0 → p = p') ∧ (ℓ.site ℓ.dir = -1 → ℓ.site ℓ.dir ≠ 0 → q = q')) :
    pin μ p q k U ℓ = pin μ p' q' k U' ℓ := by
  unfold pin
  split_ifs with hA
  · unfold pv
    split_ifs with h1 h2 h3 h3
    · exact (hv h1).1 h2
    · exact (hv h1).2 h3 h2
    all_goals rfl
  · exact hU

theorem side_first (hN : N μ = 2 * h) (hh : 1 ≤ h) {ℓ : Link (QTorus N)} (hd : ℓ.dir = μ) (h0 : ℓ.site ℓ.dir = 0) :
    sL μ 0 h ℓ = 1 := by
  subst hd
  simp only [sL, side, TrackBI.dist, h0, sub_zero, ZMod.val_zero, if_true]
  rw [if_pos (by omega)]

theorem side_last (hN : N μ = 2 * h) (hh : 1 ≤ h) {ℓ : Link (QTorus N)} (hd : ℓ.dir = μ)
    (h0 : ℓ.site ℓ.dir = -1) : sL μ 0 h ℓ = 2 := by
  subst hd
  have := val_neg_one' (n := N ℓ.dir) (by omega)
  simp only [sL, side, TrackBI.dist, h0, sub_zero, if_true]
  rw [if_neg (by omega)]

theorem Fs_zero (hN : N μ = 2 * h) (p q p' q' : S2) (U : Cf N) :
    Fs μ h β k 0 p q U = Fs μ h β k 0 p' q' U :=
  Fs_congr μ h β k hN 0 fun _ hℓ => pin_eq μ k rfl fun hd =>
    absurd hd (rl_plane μ 0 hN (hℓ.elim id id)).1

theorem Fs_one (hN : N μ = 2 * h) (hh : 1 ≤ h) (p q q' : S2) (U : Cf N) :
    Fs μ h β k 1 p q U = Fs μ h β k 1 p q' U :=
  Fs_congr μ h β k hN 1 fun ℓ hℓ => pin_eq μ k rfl fun hd => ⟨fun _ => rfl, fun h1 _ => by
    rw [side_last μ h hN hh hd h1] at hℓ; exact absurd hℓ (by decide)⟩

theorem Fs_two (hN : N μ = 2 * h) (hh : 1 ≤ h) (p p' q : S2) (U : Cf N) :
    Fs μ h β k 2 p q U = Fs μ h β k 2 p' q U :=
  Fs_congr μ h β k hN 2 fun ℓ hℓ => pin_eq μ k rfl fun hd => ⟨fun h1 => by
    rw [side_first μ h hN hh hd h1] at hℓ; exact absurd hℓ (by decide), fun _ _ => rfl⟩

theorem Fs_Th (hN : N μ = 2 * h) (hh : 1 ≤ h) (i : Fin 3) (p q : S2) (U : Cf N) :
    Fs μ h β k i p q (Th (G := UGroup.su2) μ 0 U) = Fs μ h β k (sw i) q⁻¹ p⁻¹ U := by
  unfold Fs
  congr 3
  have e : ∀ P : Plaquette (QTorus N), plaqTerm (G := UGroup.su2) (pin μ p q k (Th (G := UGroup.su2) μ 0 U)) P =
      plaqTerm (G := UGroup.su2) (pin μ q⁻¹ p⁻¹ k U) (rp μ 0 P) := fun P => by
    have := Th_pin μ q⁻¹ p⁻¹ k (by omega) U
    rw [inv_inv, inv_inv] at this
    rw [← this, plaqTerm_Th]
  simp only [e]
  refine Fintype.sum_equiv ⟨rp μ 0, rp μ 0, rp_rp μ 0, rp_rp μ 0⟩ _ _ fun P => ?_
  show _ = if sP μ 0 h (rp μ 0 P) = sw i then plaqTerm (G := UGroup.su2) (pin μ q⁻¹ p⁻¹ k U) (rp μ 0 P) else 0
  rw [sP_rp μ 0 hN]
  have : sw (sP μ 0 h P) = sw i ↔ sP μ 0 h P = i := by
    generalize sP μ 0 h P = a; revert a i; decide
  simp only [this]

/-- The three factors together. -/
theorem Fs_mul (p q : S2) (U : Cf N) : Fs μ h β k 0 p q U * (Fs μ h β k 1 p q U * Fs μ h β k 2 p q U) =
    boltz (G := UGroup.su2) β (pin μ p q k U) := by
  unfold Fs boltz wilsonAction
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [← neg_add, ← neg_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun P _ => ?_
  generalize sP μ 0 h P = a
  fin_cases a <;> simp

attribute [local irreducible] Fs

/-- The integral with fixed axes. -/
def Mi (p q : S2) : ℝ := ∫ U : Cf N, boltz (G := UGroup.su2) β (pin μ p q k U) ∂(Measure.pi fun _ : Link (QTorus N) => sig)

/-- **Reflection inequality.** -/
theorem Mi_cs (hN : N μ = 2 * h) (hh : 1 ≤ h) (p q : S2) :
    Mi (N := N) μ β k p q ^ 2 ≤ Mi (N := N) μ β k p p⁻¹ * Mi (N := N) μ β k q⁻¹ q := by
  have off : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ p q, TrackBI.Off (sL (N := N) μ 0 h) j (Fs μ h β k i p q) :=
    fun i j hi hj hij p q U U' hU => Fs_congr μ h β k hN i fun ℓ hℓ => pin_eq μ k (hU ℓ (by
      rcases hℓ with e | e <;> rw [e]
      · exact hj.symm
      · exact hij)) fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩
  have t1 : sw 1 = 2 := rfl
  have t2 : sw 2 = 1 := rfl
  have key := reflect_cs (haarG UGroup.su2) (sL (N := N) μ 0 h) (continuous_Fs μ h β k 0 p q)
    (continuous_Fs μ h β k 1 p q) (continuous_Fs μ h β k 2 p q)
    (fun U => Fs_pos _ _ _ _ _ _ _ U) (fun U => Fs_pos _ _ _ _ _ _ _ U)
    (fun U U' hU => Fs_congr μ h β k hN 0 fun ℓ hℓ => pin_eq μ k (hU ℓ (hℓ.elim id id))
      fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩)
    (off 1 2 (by decide) (by decide) (by decide) p q) (off 2 1 (by decide) (by decide) (by decide) p q)
    (continuous_Th μ 0) (measurePreserving_Th μ 0) (Th_ow μ 0 hN)
    (by
      have e : Fs μ h β k 1 p q ∘ Th (G := UGroup.su2) μ 0 = Fs (N := N) μ h β k 2 q⁻¹ p⁻¹ :=
        funext fun U => Fs_Th μ h β k hN hh 1 p q U
      rw [e]; exact off 2 1 (by decide) (by decide) (by decide) _ _)
    (by
      have e : Fs μ h β k 2 p q ∘ Th (G := UGroup.su2) μ 0 = Fs (N := N) μ h β k 1 q⁻¹ p⁻¹ :=
        funext fun U => Fs_Th μ h β k hN hh 2 p q U
      rw [e]; exact off 1 2 (by decide) (by decide) (by decide) _ _)
  unfold Mi
  simp only [← Fs_mul μ h β k]
  refine key.trans (le_of_eq ?_)
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [Fs_Th μ h β k hN hh, t1, Fs_two μ h β k hN hh _ p, Fs_one μ h β k hN hh p q p⁻¹,
      Fs_zero μ h β k hN p q p p⁻¹]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [Fs_Th μ h β k hN hh, t2, Fs_two μ h β k hN hh p q⁻¹, Fs_one μ h β k hN hh q⁻¹ p⁻¹ q,
      Fs_zero μ h β k hN p q q⁻¹ q]
end

theorem ofReal_Mi (hN : ∀ μ, 2 ≤ N μ) (μ : Fin 4) (β : ℝ) (k : Fin 4 → S2) (p q : S2) :
    ENNReal.ofReal (Mi (N := N) μ β k p q) = G0 N β (Function.update k μ (p * q)) := by
  have hc : Continuous fun U : Cf N => boltz (G := UGroup.su2) β (pin μ p q k U) :=
    (continuous_boltz β).comp (continuous_pin μ p q k)
  rw [Mi, ofReal_integral_eq_lintegral_ofReal (TrackBI.intC hc)
    (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le)]
  refine (lintegral_pin (F := fun U => ENNReal.ofReal (boltz (G := UGroup.su2) β U)) hN
    (ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable)
    (fun g U => congrArg ENNReal.ofReal (boltz_gauge β g U)) μ p q k).trans ?_
  exact lintegral_congr fun v => congrArg ENNReal.ofReal (boltz_eq β _)

theorem Mi_nonneg (μ : Fin 4) (β : ℝ) (k : Fin 4 → S2) (p q : S2) : 0 ≤ Mi (N := N) μ β k p q :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- One direction. -/
theorem G0_update_le (hN : ∀ μ, ∃ h, 1 ≤ h ∧ N μ = 2 * h) (β : ℝ) (k : Fin 4 → S2) (μ : Fin 4) :
    G0 N β k ≤ G0 N β (Function.update k μ 1) := by
  have h2 : ∀ μ, 2 ≤ N μ := fun μ => by obtain ⟨h, h1, h2⟩ := hN μ; omega
  obtain ⟨h, hh, he⟩ := hN μ
  have key := Mi_cs (N := N) μ h β k he hh 1 (k μ)
  have e1 := ofReal_Mi h2 μ β k 1 (k μ)
  have e2 := ofReal_Mi h2 μ β k 1 1⁻¹
  have e3 := ofReal_Mi h2 μ β k (k μ)⁻¹ (k μ)
  rw [one_mul, Function.update_eq_self] at e1
  rw [mul_inv_cancel] at e2
  rw [inv_mul_cancel] at e3
  have e4 : Mi (N := N) μ β k 1 1⁻¹ = Mi (N := N) μ β k (k μ)⁻¹ (k μ) := by
    have := e2.trans e3.symm
    exact (ENNReal.ofReal_eq_ofReal_iff (Mi_nonneg _ _ _ _ _) (Mi_nonneg _ _ _ _ _)).1 this
  rw [← e4, ← sq] at key
  rw [← e1, ← e2]
  exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (Mi_nonneg _ _ _ _ _) (Mi_nonneg _ _ _ _ _)).1 key)

/-- **The trivial constant modes dominate**, on boxes with even sides. -/
theorem G0_le_one (hN : ∀ μ, ∃ h, 1 ≤ h ∧ N μ = 2 * h) (β : ℝ) (k : Fin 4 → S2) : G0 N β k ≤ G0 N β 1 := by
  refine ((G0_update_le hN β k 0).trans ((G0_update_le hN β _ 1).trans ((G0_update_le hN β _ 2).trans
    (G0_update_le hN β _ 3)))).trans (le_of_eq ?_)
  congr 1
  funext ν
  fin_cases ν <;> simp [Function.update]

end YangMills.TrackWC
