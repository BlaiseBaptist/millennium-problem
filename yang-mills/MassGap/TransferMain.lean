import MassGap.TransferClustering
import MassGap.TransferGlue
import MassGap.SpectrumR
import MassGap.SpectrumL

/-! # The transfer, with one interface left

Interfaces N, O (`TransferGlue`), P (`TransferClustering`), R (`SpectrumR`) and L (`SpectrumL`)
are theorems. What remains of `TransferPieces` is `EuclideanToHamiltonian`. -/

set_option autoImplicit false
namespace YangMills

theorem transferPieces_of_hamiltonian (M : EuclideanToHamiltonian) : TransferPieces :=
  ⟨spectralRepresentation, boxToLatticeGap, Transfer.gapToClustering, M,
    Spectrum.mixtureToSelected, decayToGap⟩

/-- A passing box gives a gap in the limit theory, for constructions with `ConstructionLaws`, if
smeared Euclidean correlations are matrix elements of the heat semigroup. -/
theorem boxTransferWithLaws_of_hamiltonian (M : EuclideanToHamiltonian) : BoxTransferWithLaws :=
  boxTransferWithLaws_of_pieces (transferPieces_of_hamiltonian M)

/-- With no interface hypothesis: the lattice limit clusters at a uniform physical rate. -/
theorem clusters_of_box {g : GaugeGroup} {C : WilsonFamily g} (reg : WilsonRegularity C)
    (pass : C.BoxPasses) : ∃ m : ℝ, 0 < m ∧ ∀ (star' : C.Token → C.Token), TokenLaws C star' →
      ∀ (order : ℕ → ℕ) (T : Hierarchy C), StrictMono order →
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) → T.Clusters star' m := by
  obtain ⟨m, hm, gap⟩ := physicalGap_of_box_proved reg pass
  exact ⟨m, hm, fun star' tok order T ho conv =>
    clusteringLimit Transfer.gapToClustering reg tok hm gap ho T conv⟩

end YangMills

#print axioms YangMills.transferPieces_of_hamiltonian
#print axioms YangMills.boxTransferWithLaws_of_hamiltonian
#print axioms YangMills.clusters_of_box
