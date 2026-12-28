import MassGap.SpectrumL
import MassGap.SpectrumR
import MassGap.SpectrumM

/-! # The field-theory half of the transfer

Interfaces L, R and M of `TransferPlan.lean` are proved, so `BoxTransferWithLaws` needs only the
lattice interfaces N, O and P. -/

namespace YangMills

/-- Interfaces L, R and M together. -/
theorem fieldTheoryPieces : EuclideanToHamiltonian ∧ MixtureToSelected ∧ DecayToGap :=
  ⟨Spectrum.euclideanToHamiltonian, Spectrum.mixtureToSelected, decayToGap⟩

theorem transferPieces_of_lattice (N : SpectralRepresentation) (O : BoxToLatticeGap)
    (P : GapToClustering) : TransferPieces :=
  ⟨N, O, P, Spectrum.euclideanToHamiltonian, Spectrum.mixtureToSelected, decayToGap⟩

/-- **The transfer from the lattice interfaces alone.** -/
theorem boxTransferWithLaws_of_lattice (N : SpectralRepresentation) (O : BoxToLatticeGap)
    (P : GapToClustering) : BoxTransferWithLaws :=
  boxTransferWithLaws_of_pieces (transferPieces_of_lattice N O P)

/-- The goal from the strengthened construction input, the lattice interfaces and an excited
state. -/
theorem existenceAndMassGap_of_lattice (box : ConstructionPassingBoxWithLaws)
    (N : SpectralRepresentation) (O : BoxToLatticeGap) (P : GapToClustering)
    (excited : ExcitedState) : ExistenceAndMassGap :=
  existenceAndMassGap_of_plan box (transferPieces_of_lattice N O P) excited

end YangMills

#print axioms YangMills.decayToGap
#print axioms YangMills.Spectrum.mixtureToSelected
#print axioms YangMills.Spectrum.euclideanToHamiltonian
#print axioms YangMills.boxTransferWithLaws_of_lattice
#print axioms YangMills.existenceAndMassGap_of_lattice
