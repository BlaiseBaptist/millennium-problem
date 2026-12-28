import MassGap.TransferPlan
import MassGap.LatticeGapWilson

/-! # Interfaces N and O are theorems

`spectralRepresentation` proves `SpectralRepresentation` and `boxToLatticeGap` proves
`BoxToLatticeGap`, with the constants `c = 1/100`, `K = 2`, `n₀ = 256`. So a passing box gives a
physical gap with no interface hypothesis (`physicalGap_of_box_proved`). The analysis is in
`BoxSpectral.lean` and `LatticeGap.lean`; this file matches definitions. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open MeasureTheory Filter

/-- **Interface N.** The side `w = 1` is included. -/
theorem spectralRepresentation : SpectralRepresentation := by
  intro g haar hp hh β hβ w
  haveI := hp
  haveI := hh
  haveI : ∀ k, NeZero ((![w.val, w.val, w.val] : Fin 3 → ℕ) k) := fun k => by
    fin_cases k <;> exact ⟨w.ne_zero⟩
  obtain ⟨ι, μ, j, h0, hmax, -, hpos, hs⟩ :=
    YangMillsMassGap.R5.partition_eq_eigen_sum (G := BoxBridge.toUGroup g)
      (S := ![w.val, w.val, w.val]) hβ
  refine ⟨⟨ι, μ, j, h0, hmax, hpos, fun n hn => ?_⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, (n : ℕ) = m + 2 := ⟨n - 2, by omega⟩
  have e : partitionFunction g haar β (slab n w) =
      YangMillsMassGap.R5.ZqG (BoxBridge.toUGroup g) β ![m + 2, w.val, w.val, w.val] := by
    rw [BoxBridge.partitionFunction_eq_ZqG, ← YangMillsMassGap.R5.Zq_perm β _ (Equiv.swap 0 3)]
    congr 1
    funext i
    fin_cases i
    · exact hm
    all_goals rfl
  rw [e, YangMillsMassGap.R5.vec_cons_eq, ← YangMillsMassGap.R5.partition_rtorus_eq_Zq, hm]
  exact hs m

/-- **Interface O**, in fact without using the hypothesis N. -/
theorem boxToLatticeGap : BoxToLatticeGap := by
  intro _
  refine ⟨1 / 100, by norm_num, 2, 256, fun g haar hp hh β hβ n hn hbox w hw => ?_⟩
  haveI := hp
  haveI := hh
  have hZ := (wilsonTransferFacts g haar hβ.le).transferFacts
  have hbox' := (boxTest_iff g haar β n).1 hbox
  obtain ⟨ι, μ, j, h⟩ := hZ.exists_spectrum (b := w) (c := w) (d := w) (by omega) (by omega)
    (by omega)
  have hn0 : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  refine ⟨⟨ι, μ, j, h.nonneg, h.le_top, h.top_pos, fun t ht => ?_⟩, fun i hi => ?_, fun t ht => ?_⟩
  · have := h.hasSum t ht
    simp only [boxZ_slab] at this
    exact this
  · have := Lattice.gap_of_box hZ hn hbox' hw h i hi
    exact (div_le_iff₀ h.top_pos).1 this
  · have h1 := (Lattice.trace_tail_of_box hZ hn hbox' (s := w) (S := t) hw (by omega) (by omega)
      h).1
    rw [boxZ_slab] at h1
    have h2 : Real.exp (-(1 / 100 / ((n : ℕ) : ℝ))) ^ (t : ℕ) =
        Real.exp (-(((t : ℕ) : ℝ) / (100 * (n : ℕ)))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    show _ ≤ (1 + _) * μ j ^ (t : ℕ)
    rw [h2, ← div_le_iff₀ (pow_pos h.top_pos _)]
    linarith

/-- `physicalGap_of_box` with no interface hypothesis. -/
theorem physicalGap_of_box_proved {g : GaugeGroup} {C : WilsonFamily g}
    (reg : WilsonRegularity C) (pass : C.BoxPasses) : ∃ m : ℝ, 0 < m ∧ PhysicalGap C m :=
  physicalGap_of_box spectralRepresentation boxToLatticeGap reg pass

end YangMills

#print axioms YangMills.spectralRepresentation
#print axioms YangMills.boxToLatticeGap
#print axioms YangMills.physicalGap_of_box_proved
