import @PUBLISHED_THEOREM@
import Translation.Full
import Translation.SU2

/-! The results applied to the published theorem itself. `translate.sh` fills in the import:
`Comparators.Existence.Challenge` (the statement with `sorry`) or, given a finished build,
`Comparators.Existence.Solution` (the proof). With the first, `sorryAx` below is the published
theorem's own `sorry`. -/

set_option autoImplicit false
namespace YangMills

/-- `PublishedStatement` is the statement of the published theorem. -/
theorem publishedStatement : PublishedStatement := jointExistence

theorem upstreamExistence : UpstreamExistence := upstreamExistence_of_published publishedStatement

theorem upstreamFullExistence : UpstreamFullExistence :=
  upstreamFullExistence_of_published publishedStatement

/-- One hypothesis is left: the open lattice problem. -/
theorem su2_massGap_of_openSeed
    (openSeed : ∀ C : WilsonFamily Sanity.SU2, Upstream.Realizes C → C.SeedAlongCouplings) :
    YangMillsMassGapFor Sanity.SU2 := su2_massGap upstreamExistence openSeed

end YangMills

#print axioms YangMills.jointExistence
#print axioms YangMills.upstreamExistence
#print axioms YangMills.upstreamFullExistence
#print axioms YangMills.su2_massGap_of_openSeed
