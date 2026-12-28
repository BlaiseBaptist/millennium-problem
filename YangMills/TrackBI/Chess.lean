import YangMills.TrackBI.Halves

/-!
# Track BI, part 3: the chessboard inequality for lowered plaquettes

`ZA β s A` is the partition function with the coupling on the plaquettes of `A` lowered to
`(1 - s) β`; for `s = 1` these plaquettes are removed.
Reflecting through sites gives `ZA(A)² ≤ ZA(A₁) ZA(A₂)` (`ZA_cs`), where `A₁`, `A₂` are the two
symmetrizations of `A`, and `|A₁| + |A₂| = 2 |A|` (`card_sym`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

noncomputable section

namespace YangMills.TrackBI

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Weighted sum of `plaqTerm`. -/
def pS (c : Plaquette (QTorus N) → ℝ) (U : GaugeConfig G (QTorus N)) : ℝ :=
  ∑ p, c p * plaqTerm U p

theorem continuous_pS (c : Plaquette (QTorus N) → ℝ) : Continuous (pS (G := G) c) :=
  continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_plaqTerm p)

theorem pS_nonneg {c : Plaquette (QTorus N) → ℝ} (hc : ∀ p, 0 ≤ c p)
    (U : GaugeConfig G (QTorus N)) : 0 ≤ pS c U :=
  Finset.sum_nonneg fun p _ => mul_nonneg (hc p) (plaqTerm_nonneg U p)

/-- Weight `1 - s` on `A`, weight `1` elsewhere. -/
def cA (s : ℝ) (A : Finset (Plaquette (QTorus N))) (p : Plaquette (QTorus N)) : ℝ :=
  if p ∈ A then 1 - s else 1

variable (G) in
/-- Partition function with the coupling of the plaquettes in `A` lowered from `β` to `(1-s) β`. -/
def ZA (β s : ℝ) (A : Finset (Plaquette (QTorus N))) : ℝ :=
  ∫ U, Real.exp (-β * pS (cA s A) U) ∂haarConfigG G (Site := QTorus N)

theorem continuous_eS (β : ℝ) (c : Plaquette (QTorus N) → ℝ) :
    Continuous fun U : GaugeConfig G (QTorus N) => Real.exp (-β * pS c U) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_pS c))

theorem ZA_empty (β s : ℝ) : ZA G (N := N) β s ∅ = partitionG G (Site := QTorus N) β := by
  unfold ZA partitionG boltz wilsonAction pS cA
  simp

theorem ZA_pos (β s : ℝ) (A : Finset (Plaquette (QTorus N))) : 0 < ZA G β s A := by
  unfold ZA
  rw [integral_pos_iff_support_of_nonneg (fun U => (Real.exp_pos _).le)
    (intC (continuous_eS β _))]
  have hs : Function.support (fun U : GaugeConfig G (QTorus N) =>
      Real.exp (-β * pS (cA s A) U)) = Set.univ := by
    ext U; exact iff_of_true (Real.exp_pos _).ne' trivial
  rw [hs, measure_univ]
  exact one_pos

theorem ZA_le {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (A : Finset (Plaquette (QTorus N))) :
    ZA G β s A ≤ partitionG G (Site := QTorus N) ((1 - s) * β) := by
  refine integral_mono (intC (continuous_eS β _)) (intC (continuous_boltz _)) fun U => ?_
  refine Real.exp_le_exp.2 ?_
  have : (1 - s) * ∑ p, plaqTerm U p ≤ pS (cA s A) U := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (plaqTerm_nonneg U p)
    unfold cA; split_ifs <;> linarith
  unfold wilsonAction
  nlinarith

/-- Symmetrization of `A`: keep side `k` and the planes, and copy side `k` to side `sw k`. -/
def sym (μ : Fin 4) (m : ZMod (N μ)) (h : ℕ) (k : Fin 3) (A : Finset (Plaquette (QTorus N))) :
    Finset (Plaquette (QTorus N)) :=
  Finset.univ.filter fun p => if sP μ m h p = sw k then rp μ m p ∈ A else p ∈ A

theorem mem_sym {μ : Fin 4} {m : ZMod (N μ)} {h : ℕ} {k : Fin 3}
    {A : Finset (Plaquette (QTorus N))} {p : Plaquette (QTorus N)} :
    p ∈ sym μ m h k A ↔ if sP μ m h p = sw k then rp μ m p ∈ A else p ∈ A := by
  simp [sym]

variable (μ : Fin 4) (m : ZMod (N μ)) {h : ℕ}

def rpE : Plaquette (QTorus N) ≃ Plaquette (QTorus N) := ⟨rp μ m, rp μ m, rp_rp μ m, rp_rp μ m⟩

theorem sw_sw (k : Fin 3) : sw (sw k) = k := by fin_cases k <;> rfl

theorem sw_inj {k l : Fin 3} : sw k = l ↔ k = sw l := by
  constructor
  · rintro rfl; rw [sw_sw]
  · rintro rfl; rw [sw_sw]

theorem pS_Th (c : Plaquette (QTorus N) → ℝ) (U : GaugeConfig G (QTorus N)) :
    pS c (Th μ m U) = pS (fun p => c (rp μ m p)) U := by
  unfold pS
  rw [← (rpE μ m).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : rpE μ m p = rp μ m p := rfl
  simp only [e, plaqTerm_Th, rp_rp]

theorem off_pS (hN : N μ = 2 * h) (c : Plaquette (QTorus N) → ℝ)
    {k l : Fin 3} (hl : l ≠ 0) (hkl : k ≠ l) (hc : ∀ p, sP μ m h p ≠ k → c p = 0) (β : ℝ) :
    Off (sL μ m h) l fun U : GaugeConfig G (QTorus N) => Real.exp (-β * pS c U) := by
  intro U U' hU
  have : pS c U = pS c U' := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : sP μ m h p = k
    · congr 1
      refine plaqTerm_congr p fun ℓ hℓ => hU ℓ ?_
      rcases link_side μ m hN p hℓ with h0 | h0
      · rw [h0]; exact hl.symm
      · rw [h0, hp]; exact hkl
    · rw [hc p hp, zero_mul, zero_mul]
  simp only [this]

theorem Th_ow (hN : N μ = 2 * h) (V : {ℓ // sL μ m h ℓ = 0} → G.carrier)
    (U : GaugeConfig G (QTorus N)) : Th μ m (ow (sL μ m h) V U) = ow (sL μ m h) V (Th μ m U) := by
  funext ℓ
  by_cases h0 : sL μ m h ℓ = 0
  · obtain ⟨h1, h2⟩ := rl_plane μ m hN h0
    rw [ow_plane _ _ _ h0, Th, if_neg h1, h2, ow_plane _ _ _ h0]
  · have h1 : sL μ m h (rl μ m ℓ) ≠ 0 := by
      rw [sL_rl μ m hN]; intro e; rw [sw_inj] at e; exact h0 e
    rw [ow_off _ _ _ h0]
    unfold Th
    rw [ow_off _ _ _ h1]

/-- **Reflection inequality for lowered couplings.** -/
theorem ZA_cs (hN : N μ = 2 * h) (β s : ℝ) (A : Finset (Plaquette (QTorus N))) :
    ZA G β s A ^ 2 ≤ ZA G β s (sym μ m h 1 A) * ZA G β s (sym μ m h 2 A) := by
  let c : Fin 3 → Plaquette (QTorus N) → ℝ := fun k p => if sP μ m h p = k then cA s A p else 0
  let F : Fin 3 → GaugeConfig G (QTorus N) → ℝ := fun k U => Real.exp (-β * pS (c k) U)
  have hF : ∀ k, Continuous (F k) := fun k => continuous_eS β _
  have hc : ∀ k p, sP μ m h p ≠ k → c k p = 0 := fun k p hp => if_neg hp
  have hc' : ∀ k p, sP μ m h p ≠ sw k → c k (rp μ m p) = 0 := fun k p hp => if_neg (by
    rw [sP_rp μ m hN, sw_inj]; exact hp)
  have hFT : ∀ k U, F k (Th μ m U) = Real.exp (-β * pS (fun p => c k (rp μ m p)) U) :=
    fun k U => by simp only [F]; rw [pS_Th]
  have l0 : ∀ U U' : GaugeConfig G (QTorus N), (∀ ℓ, sL μ m h ℓ = 0 → U ℓ = U' ℓ) →
      F 0 U = F 0 U' := by
    intro U U' hU
    have : pS (c 0) U = pS (c 0) U' := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : sP μ m h p = 0
      · congr 1
        refine plaqTerm_congr p fun ℓ hℓ => hU ℓ ?_
        rcases link_side μ m hN p hℓ with h0 | h0
        · exact h0
        · rw [h0]; exact hp
      · rw [hc 0 p hp, zero_mul, zero_mul]
    simp only [F, this]
  have key := reflect_cs (haarG G) (sL μ m h) (hF 0) (hF 1) (hF 2)
    (fun U => Real.exp_pos _) (fun U => Real.exp_pos _) l0
    (off_pS μ m hN (c 1) (by decide) (by decide) (hc 1) β)
    (off_pS μ m hN (c 2) (by decide) (by decide) (hc 2) β)
    (continuous_Th μ m) (measurePreserving_Th μ m) (Th_ow μ m hN)
    (by
      have := off_pS (G := G) μ m hN (fun p => c 1 (rp μ m p)) (k := 2) (l := 1)
        (by decide) (by decide) (hc' 1) β
      intro U U' hU
      simp only [Function.comp_apply, hFT]
      exact this U U' hU)
    (by
      have := off_pS (G := G) μ m hN (fun p => c 2 (rp μ m p)) (k := 1) (l := 2)
        (by decide) (by decide) (hc' 2) β
      intro U U' hU
      simp only [Function.comp_apply, hFT]
      exact this U U' hU)
  have three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have s0 : sw 0 = 0 := rfl
  have s01 : sw 1 = 2 := rfl
  have s02 : sw 2 = 1 := rfl
  have join : ∀ (a b c' e : Plaquette (QTorus N) → ℝ), (∀ p, a p + (b p + c' p) = e p) →
      ∀ U : GaugeConfig G (QTorus N), Real.exp (-β * pS a U) * (Real.exp (-β * pS b U) *
        Real.exp (-β * pS c' U)) = Real.exp (-β * pS e U) := fun a b c' e he U => by
    rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add]
    congr 2
    unfold pS
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← he p]; ring
  have e0 : ∀ U, F 0 U * (F 1 U * F 2 U) = Real.exp (-β * pS (cA s A) U) :=
    join _ _ _ _ fun p => by
      rcases three (sP μ m h p) with e | e | e <;> simp [c, e]
  have e1 : ∀ U, F 0 U * (F 1 U * F 1 (Th μ m U)) =
      Real.exp (-β * pS (cA s (sym μ m h 1 A)) U) := fun U => by
    rw [hFT]
    refine join _ _ _ _ (fun p => ?_) U
    rcases three (sP μ m h p) with e | e | e <;>
      simp [c, e, cA, mem_sym, sP_rp μ m hN, s0, s01, s02]
  have e2 : ∀ U, F 0 U * (F 2 (Th μ m U) * F 2 U) =
      Real.exp (-β * pS (cA s (sym μ m h 2 A)) U) := fun U => by
    rw [hFT]
    refine join _ _ _ _ (fun p => ?_) U
    rcases three (sP μ m h p) with e | e | e <;>
      simp [c, e, cA, mem_sym, sP_rp μ m hN, s0, s01, s02]
  have key' := key
  simp only [e0, e1, e2] at key'
  exact key'

theorem card_sym (hN : N μ = 2 * h) (A : Finset (Plaquette (QTorus N))) :
    (sym μ m h 1 A).card + (sym μ m h 2 A).card = 2 * A.card := by
  have three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have s01 : sw 1 = 2 := rfl
  have s02 : sw 2 = 1 := rfl
  have c : ∀ B : Finset (Plaquette (QTorus N)), B.card = ∑ p, if p ∈ B then 1 else 0 := fun B => by
    simp
  have r : ∀ k : Fin 3, (∑ p, if sP μ m h p = sw k ∧ rp μ m p ∈ A then 1 else 0) =
      ∑ p, if sP μ m h p = k ∧ p ∈ A then 1 else 0 := fun k => by
    rw [← (rpE μ m).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : rpE μ m p = rp μ m p := rfl
    simp only [e, rp_rp, sP_rp μ m hN, sw_inj, sw_sw]
  have e1 : (sym μ m h 1 A).card = (∑ p, if sP μ m h p ≠ 2 ∧ p ∈ A then 1 else 0) +
      ∑ p, if sP μ m h p = sw 1 ∧ rp μ m p ∈ A then 1 else 0 := by
    rw [c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hA : p ∈ A <;> by_cases hB : rp μ m p ∈ A <;>
      rcases three (sP μ m h p) with e | e | e <;> simp [hA, hB, e, mem_sym, s01]
  have e2 : (sym μ m h 2 A).card = (∑ p, if sP μ m h p ≠ 1 ∧ p ∈ A then 1 else 0) +
      ∑ p, if sP μ m h p = sw 2 ∧ rp μ m p ∈ A then 1 else 0 := by
    rw [c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hA : p ∈ A <;> by_cases hB : rp μ m p ∈ A <;>
      rcases three (sP μ m h p) with e | e | e <;> simp [hA, hB, e, mem_sym, s02]
  rw [e1, e2, r, r, c A, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hA : p ∈ A <;> rcases three (sP μ m h p) with e | e | e <;> simp [hA, e]

end YangMills.TrackBI
