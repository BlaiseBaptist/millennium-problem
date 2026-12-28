import YangMills.TrackD.Sens
import DobGeom

/-!
# Track D (i): staples, and the single-link law as a von Mises–Fisher law

For a plaquette `p` through the link `i`, `plaqTerm = 1 − ⟨q, U_i⟩` with `q` a unit quaternion (the
staple). Summing over the at most six plaquettes gives a parameter `a`, `|a| ≤ 6β`, that moves by
at most `β · mult i j · |ΔU_j|` when `U_j` changes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackD

open Dob Dob.Wilson Dob.Geom

/-- Unit-norm maps that contract the chordal distance: `qt` and its conjugate. -/
def UC (f : S2 → ℍ[ℝ]) : Prop := (∀ s, ‖f s‖ = 1) ∧ ∀ s t, ‖f s - f t‖ ≤ dq s t

theorem uc_qt : UC qt := ⟨norm_qt, fun _ _ => le_rfl⟩

theorem uc_star : UC fun s => star (qt s) :=
  ⟨fun s => by rw [Quaternion.norm_star, norm_qt], fun s t => by
    rw [← star_sub, Quaternion.norm_star]; exact le_rfl⟩

section

variable {X : Type*} [Lattice4D X] [DecidableEq X]

theorem prod3 {f g h : S2 → ℍ[ℝ]} (hf : UC f) (hg : UC g) (hh : UC h) {a b c : Link X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (U : GaugeConfig UGroup.su2 X) (j : Link X)
    (t : S2) :
    ‖f (update U j t a) * g (update U j t b) * h (update U j t c) - f (U a) * g (U b) * h (U c)‖
      ≤ if j = a ∨ j = b ∨ j = c then dq t (U j) else 0 := by
  by_cases h1 : j = a
  · subst h1
    rw [if_pos (Or.inl rfl), update_self, update_of_ne hab.symm, update_of_ne hac.symm,
      ← sub_mul, ← sub_mul, norm_mul, norm_mul, hg.1, hh.1, mul_one, mul_one]
    exact hf.2 _ _
  by_cases h2 : j = b
  · subst h2
    rw [if_pos (Or.inr (Or.inl rfl)), update_self, update_of_ne hab, update_of_ne hbc.symm,
      ← sub_mul, ← mul_sub, norm_mul, norm_mul, hf.1, hh.1, mul_one, one_mul]
    exact hg.2 _ _
  by_cases h3 : j = c
  · subst h3
    rw [if_pos (Or.inr (Or.inr rfl)), update_self, update_of_ne hac, update_of_ne hbc,
      ← mul_sub, norm_mul, norm_mul, hf.1, hg.1, one_mul, one_mul]
    exact hh.2 _ _
  · rw [if_neg (by tauto), update_of_ne (Ne.symm h1), update_of_ne (Ne.symm h2),
      update_of_ne (Ne.symm h3), sub_self, norm_zero]

theorem plaqTerm_qt (U : GaugeConfig UGroup.su2 X) (p : Plaquette X) :
    plaqTerm U p = 1 - (qt (U ⟨p.site, p.dir1⟩) * qt (U ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩)
      * star (qt (U ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩))
      * star (qt (U ⟨p.site, p.dir2⟩))).re := by
  unfold plaqTerm plaquetteHolonomy
  rw [trace_eq, qt_mul, qt_mul, qt_mul, qt_inv, qt_inv]
  push_cast; ring

/-- **The staple.** -/
theorem staple (hne : ∀ (x : X) μ, Lattice4D.shift x μ ≠ x) (p : Plaquette X) (i : Link X)
    (hi : i ∈ plaqSupp p) :
    ∃ q : GaugeConfig UGroup.su2 X → ℍ[ℝ], (∀ U, ‖q U‖ = 1) ∧
      (∀ U s, plaqTerm (update U i s) p = 1 - ⟪q U, qt s⟫_ℝ) ∧
      ∀ U j t, j ≠ i → ‖q (update U j t) - q U‖
        ≤ if j ∈ plaqSupp p then dq t (U j) else 0 := by
  have hd : p.dir1 ≠ p.dir2 := p.h_lt.ne
  set l1 : Link X := ⟨p.site, p.dir1⟩ with e1
  set l2 : Link X := ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ with e2
  set l3 : Link X := ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ with e3
  set l4 : Link X := ⟨p.site, p.dir2⟩ with e4
  have h12 : l1 ≠ l2 := fun h => hd (congrArg Link.dir h)
  have h13 : l1 ≠ l3 := fun h => hne _ _ (congrArg Link.site h).symm
  have h14 : l1 ≠ l4 := fun h => hd (congrArg Link.dir h)
  have h23 : l2 ≠ l3 := fun h => hd (congrArg Link.dir h).symm
  have h24 : l2 ≠ l4 := fun h => hne _ _ (congrArg Link.site h)
  have h34 : l3 ≠ l4 := fun h => hd (congrArg Link.dir h)
  have n1 := norm_qt
  have n2 : ∀ s, ‖star (qt s)‖ = 1 := uc_star.1
  have mono : ∀ (j : Link X) (P : Prop) [Decidable P] (D : ℝ), 0 ≤ D → (P → j ∈ plaqSupp p) →
      (if P then D else 0) ≤ if j ∈ plaqSupp p then D else 0 := by
    intro j P _ D hD hP
    split_ifs with h h' h'
    · exact le_rfl
    · exact absurd (hP h) h'
    · exact hD
    · exact le_rfl
  have m1 : l1 ∈ plaqSupp p := by simp [plaqSupp, e1]
  have m2 : l2 ∈ plaqSupp p := by simp [plaqSupp, e2]
  have m3 : l3 ∈ plaqSupp p := by simp [plaqSupp, e3]
  have m4 : l4 ∈ plaqSupp p := by simp [plaqSupp, e4]
  rw [mem_plaqSupp] at hi
  simp only [plaqTerm_qt, ← e1, ← e2, ← e3, ← e4] at hi ⊢
  rcases hi with rfl | rfl | rfl | rfl
  · refine ⟨fun U => qt (U l4) * qt (U l3) * star (qt (U l2)), fun U => by simp [n1],
      fun U s => ?_, fun U j t _ => ?_⟩
    · rw [update_self, update_of_ne h12.symm, update_of_ne h13.symm, update_of_ne h14.symm,
        inner_eq]
      simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star]
      ring
    · refine (prod3 uc_qt uc_qt uc_star h34.symm h24.symm h23.symm U j t).trans
        (mono j _ _ (dq_nonneg _ _) ?_)
      rintro (rfl | rfl | rfl) <;> assumption
  · refine ⟨fun U => star (qt (U l1)) * qt (U l4) * qt (U l3), fun U => by simp [n1],
      fun U s => ?_, fun U j t _ => ?_⟩
    · rw [update_self, update_of_ne h12, update_of_ne h23.symm, update_of_ne h24.symm,
        inner_eq]
      simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star]
      ring
    · refine (prod3 uc_star uc_qt uc_qt h14 h13 h34.symm U j t).trans
        (mono j _ _ (dq_nonneg _ _) ?_)
      rintro (rfl | rfl | rfl) <;> assumption
  · refine ⟨fun U => star (qt (U l4)) * qt (U l1) * qt (U l2), fun U => by simp [n1],
      fun U s => ?_, fun U j t _ => ?_⟩
    · rw [update_self, update_of_ne h13, update_of_ne h23, update_of_ne h34.symm,
        inner_eq]
      simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star]
      ring
    · refine (prod3 uc_star uc_qt uc_qt h14.symm h24.symm h12 U j t).trans
        (mono j _ _ (dq_nonneg _ _) ?_)
      rintro (rfl | rfl | rfl) <;> assumption
  · refine ⟨fun U => qt (U l1) * qt (U l2) * star (qt (U l3)), fun U => by simp [n1],
      fun U s => ?_, fun U j t _ => ?_⟩
    · rw [update_self, update_of_ne h14, update_of_ne h24, update_of_ne h34,
        inner_eq]
      simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star]
      ring
    · refine (prod3 uc_qt uc_qt uc_star h12 h13 h23 U j t).trans
        (mono j _ _ (dq_nonneg _ _) ?_)
      rintro (rfl | rfl | rfl) <;> assumption

end

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- **The single-link law is von Mises–Fisher** with parameter `a U`, `|a U| ≤ 6β`. -/
theorem link_vmf (hT : 1 < T) (hS : ∀ k, 1 < S k) {β : ℝ} (hβ : 0 ≤ β) (i : Link (RTorus T S)) :
    ∃ a : GaugeConfig UGroup.su2 (RTorus T S) → ℍ[ℝ], (∀ U, ‖a U‖ ≤ 6 * β) ∧
      (∀ U s, wilsonK (G := UGroup.su2) β i U s
        = Real.exp ⟪a U, qt s⟫_ℝ / vN (a U) fun _ => 1) ∧
      ∀ U j t, j ≠ i → ‖a (update U j t) - a U‖ ≤ β * (mult i j : ℝ) * dq t (U j) := by
  classical
  let Q : Finset (Plaquette (RTorus T S)) := Finset.univ.filter fun p => i ∈ plaqSupp p
  have hQ : ∀ p : Plaquette (RTorus T S), p ∈ Q → i ∈ plaqSupp p := fun p hp =>
    (Finset.mem_filter.mp hp).2
  have hs := fun (p : Plaquette (RTorus T S)) (hp : i ∈ plaqSupp p) =>
    staple (rt_shift_ne hT hS) p i hp
  let q : Plaquette (RTorus T S) → GaugeConfig UGroup.su2 (RTorus T S) → ℍ[ℝ] := fun p =>
    if hp : i ∈ plaqSupp p then (hs p hp).choose else fun _ => 0
  have q1 : ∀ p ∈ Q, ∀ U, ‖q p U‖ = 1 := fun p hp => by
    simp only [q, dif_pos (hQ p hp)]; exact (hs p (hQ p hp)).choose_spec.1
  have q2 : ∀ p ∈ Q, ∀ U s, plaqTerm (update U i s) p = 1 - ⟪q p U, qt s⟫_ℝ := fun p hp => by
    simp only [q, dif_pos (hQ p hp)]; exact (hs p (hQ p hp)).choose_spec.2.1
  have q3 : ∀ p ∈ Q, ∀ U j t, j ≠ i → ‖q p (update U j t) - q p U‖
      ≤ if j ∈ plaqSupp p then dq t (U j) else 0 := fun p hp => by
    simp only [q, dif_pos (hQ p hp)]; exact (hs p (hQ p hp)).choose_spec.2.2
  refine ⟨fun U => β • ∑ p ∈ Q, q p U, fun U => ?_, fun U s => ?_, fun U j t hj => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hβ, mul_comm]
    apply mul_le_mul_of_nonneg_right _ hβ
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun p hp => q1 p hp U, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_plaq_mem_le i
  · have hV : ∀ s, -locV β i (update U i s)
        = -(β * Q.card) + ⟪β • ∑ p ∈ Q, q p U, qt s⟫_ℝ := by
      intro s
      unfold locV
      rw [Finset.sum_congr rfl fun p hp => q2 p hp U s, Finset.sum_sub_distrib,
        real_inner_smul_left, sum_inner]
      simp; ring
    rw [wilsonK_eq_local]
    unfold condK condZ vN
    simp only [hV, Real.exp_add, one_mul]
    rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  · rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg hβ, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hβ
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp => q3 p hp U j t hj).trans ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
    exact le_rfl

/-- Influence of a link on Lipschitz observables of another: `(√3/6) β` per shared plaquette. -/
theorem link_infl (hT : 1 < T) (hS : ∀ k, 1 < S k) {β : ℝ} (hβ : 0 ≤ β) (hβ2 : 12 * β ^ 2 ≤ 1)
    {i j : Link (RTorus T S)} (hj : j ≠ i) (U : GaugeConfig UGroup.su2 (RTorus T S)) (t : S2)
    {f : S2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ s s', |f s - f s'| ≤ M * dq s s') :
    |∫ s, f s * wilsonK (G := UGroup.su2) β i (update U j t) s ∂sig
        - ∫ s, f s * wilsonK (G := UGroup.su2) β i U s ∂sig|
      ≤ Real.sqrt 3 / 6 * β * (mult i j : ℝ) * M * dq t (U j) := by
  obtain ⟨a, h1, h2, h3⟩ := link_vmf hT hS hβ i
  have hn : ∀ V, ‖a V‖ ^ 2 ≤ 3 := fun V => by
    have := pow_le_pow_left₀ (norm_nonneg _) (h1 V) 2
    nlinarith
  have e : ∀ V, ∫ s, f s * wilsonK (G := UGroup.su2) β i V s ∂sig
      = vN (a V) f / vN (a V) fun _ => 1 := fun V => by
    simp only [h2, ← mul_div_assoc]
    rw [integral_div]; rfl
  rw [e, e]
  rcases hM.eq_or_lt with rfl | hM
  · have hc : ∀ s, f s = f 1 := fun s => by
      have := hf s 1
      rw [zero_mul] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    have hc' : f = fun _ => f 1 := funext hc
    have : ∀ b, vN b f / vN b (fun _ => 1) = f 1 := fun b => by
      rw [hc', vN_const, mul_div_assoc, div_self (Z_pos b).ne', mul_one]
    simp [this]
  · have hL : Lip1 fun s => M⁻¹ * f s := fun s s' => by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM]; exact hf s s'
    have h := sens hL (hn U) (hn (update U j t))
    have e2 : ∀ b, vN b f = M * vN b fun s => M⁻¹ * f s := fun b => by
      rw [← vN_smul]; congr 1; funext s; field_simp
    rw [e2, e2 (a U), mul_div_assoc, mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos hM]
    calc _ ≤ M * (Real.sqrt 3 / 6 * (β * (mult i j : ℝ) * dq t (U j))) :=
          mul_le_mul_of_nonneg_left (h.trans
            (mul_le_mul_of_nonneg_left (h3 U j t hj) (by positivity))) hM.le
      _ = _ := by ring

end YangMills.TrackD
