import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder2
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalKernelCorner
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Bounded original terminal corners from actual finite tuples -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A convergent ORIGINAL ambient tuple supplies every used-call limit and
its actual analytic transfer extension on one common old-word corner.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789. -/
theorem terminal_bounded_corner_of_original_convergence
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (hzero : ∀ q, sequence q ∈ G.zeros)
    (limit : Space (a + n + extra)) (converges : Tendsto sequence atTop (𝓝 limit)) :
    Nonempty (BoundedTerminalJetCorner E G sequence) := by
  have hargs (j : Fin E.callCount) : Continuous
      (fun z : Space (a + n + extra) => (E.call j).arguments (S.original extra z)) := by
    apply continuous_pi
    intro k
    exact continuous_apply (((E.call j).slot k).castAdd extra)
  refine ⟨{ subsequence := id
            strictMono := strictMono_id
            originalLimit := limit
            original_converges := converges
            domain := fun q => (hzero q).1
            rewriting := fun j _ => originalKernelJetRewriting (E.call j).primitive
              (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder))
            admitted := ?_
            bounded := ?_ }⟩
  · intro j hj q
    exact Hilbert16.TerminalRecords.kernelArgumentRegular_proof E G sequence hzero j hj q
  · intro j hj
    exact original_kernel_bounded_corner (E.call j).primitive
      (wordsThrough (E.call j).argumentCount (E.primitiveOrder + G.demandOrder))
      (fun q => (E.call j).arguments (S.original extra (sequence q)))
      (Hilbert16.TerminalRecords.kernelArgumentRegular_proof E G sequence hzero j hj)
      ((E.call j).arguments (S.original extra limit)) ((hargs j).tendsto limit |>.comp converges)

end Hilbert16.RawPackets
