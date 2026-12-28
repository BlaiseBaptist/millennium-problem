import YangMills.Target
import SylInd

/-!
# Track A, part 1: purity for the Wilson partition function

The seed at one scale `L` gives exponential decay of the rectangular defect at every larger scale,
for every gauge group and every `β ≥ 0`.

Credit: the purity theorem is due to SYLforge (one-box.tex, section 4); the abstract Lean proof
`Syl.purity_abstract` and the Wilson instantiation adapted here (`Purity/SylWilson.lean`) are by
José Cláudio da Silva Junior (MIT).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackA

open YangMillsMassGap

variable {d : ℕ} (G : G5A.UGroup d)


lemma Zw_perm (β : ℝ) (N N' : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) (h : N' = N ∘ π) :
    R5.ZqG G β N' = R5.ZqG G β N := by
  rw [h, R5.Zq_perm]

/-- Axis symmetry and the spectral representation hold for the Wilson partition function. -/
theorem symSpec {β : ℝ} (hβ : 0 ≤ β) :
    Syl.SymSpec (fun a b c d => R5.ZqG G β ![a, b, c, d]) where
  s01 a b c d := (Zw_perm G β _ _ (Equiv.swap 0 1) (by funext μ; fin_cases μ <;> rfl)).symm
  s12 a b c d := (Zw_perm G β _ _ (Equiv.swap 1 2) (by funext μ; fin_cases μ <;> rfl)).symm
  s23 a b c d := (Zw_perm G β _ _ (Equiv.swap 2 3) (by funext μ; fin_cases μ <;> rfl)).symm
  spec b c d hb hc hd := by
    obtain ⟨ι, μ, j0, h0, hmax, hpos, key⟩ := R5.eigen_family (G := G) hβ hb hc hd
    exact ⟨ι, μ, j0, h0, hmax, hpos, key⟩

lemma defect_eq (β : ℝ) (L : ℕ) :
    defect G β L = Syl.A4 (fun a b c d => R5.ZqG G β ![a, b, c, d]) L (2 * L) (2 * L) (2 * L) := rfl

theorem seed1_eq (β : ℝ) (L : ℕ) :
    E8.seed1 (R5.FwG G β) L = E8.seed0 (R5.FwG G β) L := by
  simp only [E8.seed1, E8.seed0, R5.Fw_swap1 (G := G) β (2 * L) L]

theorem seed2_eq (β : ℝ) (L : ℕ) :
    E8.seed2 (R5.FwG G β) L = E8.seed0 (R5.FwG G β) L := by
  simp only [E8.seed2, E8.seed0, R5.Fw_swap2 (G := G) β (2 * L) (2 * L) L]

theorem seed3_eq (β : ℝ) (L : ℕ) :
    E8.seed3 (R5.FwG G β) L = E8.seed0 (R5.FwG G β) L := by
  simp only [E8.seed3, E8.seed0, R5.Fw_swap3 (G := G) β (2 * L) (2 * L) (2 * L) L]

variable {G}

/-- **Purity.** The seed at `L` gives `defect ≤ 2 exp(-S/(100 L))` at every `S ≥ L`. -/
theorem defect_decay {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (h : SeedAt G β L) {S : ℕ} (hS : L ≤ S) :
    defect G β S ≤ 2 * Real.exp (-((S : ℝ) / (100 * L))) :=
  Syl.purity_abstract (symSpec G hβ) h.1 h.2 S hS

end YangMills.TrackA

#print axioms YangMills.TrackA.symSpec
#print axioms YangMills.TrackA.seed1_eq
#print axioms YangMills.TrackA.seed2_eq
#print axioms YangMills.TrackA.seed3_eq
#print axioms YangMills.TrackA.defect_decay
