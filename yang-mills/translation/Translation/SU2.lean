import Translation.Basic
import MassGap.AssemblySU2

/-! `su2_massGap` with the published statement in place of `UpstreamExistence`. The second
hypothesis, `openSeed`, is the open lattice problem and is not touched here. -/

set_option autoImplicit false
namespace YangMills

theorem su2_massGap_of_publishedStatement (published : PublishedStatement)
    (openSeed : ∀ C : WilsonFamily Sanity.SU2, Upstream.Realizes C → C.SeedAlongCouplings) :
    YangMillsMassGapFor Sanity.SU2 :=
  su2_massGap (upstreamExistence_of_published published) openSeed

end YangMills
