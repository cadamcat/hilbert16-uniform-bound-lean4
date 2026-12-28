import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeOrdinaryRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Independent source copies beside the actual normalized auxiliary graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

namespace MixedBoundaryLargeSource

def middleCall : PrimitiveCall ((a+1)+(1+(1+(D.spec.left.count+(D.spec.right.count+(1+D.spec.ordinaryDimension)))))) where
  argumentCount := 1+(1+(D.spec.left.count+(D.spec.right.count+(1+D.spec.ordinaryDimension))))
  primitive := F.source.primitive
  slot := Fin.natAddEmb (a+1)

def middleAnchor (x : Space a) :
    Space ((a+1)+(1+(1+(D.spec.left.count+(D.spec.right.count+(1+D.spec.ordinaryDimension)))))) :=
  Fin.append (Fin.append x (D.largeAuxiliaryGraph.branch x)) (F.arguments x)

theorem middleCall_arguments (x : Space a) : F.middleCall.arguments (F.middleAnchor x) = F.arguments x := by
  ext j; exact Fin.append_right _ _ j

theorem arguments_clocks (x : Space a) :
    F.source.primitive.model.clock 0 (F.arguments x) =
      mixedReciprocalMiddleLength F.cut (D.arguments x).1 (D.arguments x).2.1 ∧
    F.source.primitive.model.clock 1 (F.arguments x) =
      mixedReciprocalMiddleDamping F.cut (D.arguments x).1 (D.arguments x).2.1 := by
  change ((mixedEquiv _ _ _) ((mixedEquiv _ _ _).symm _)).1 = _ ∧
    ((mixedEquiv _ _ _) ((mixedEquiv _ _ _).symm _)).2.1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

theorem middleCall_clocks (x : Space a) :
    F.middleCall.primitive.model.clock 0 (F.middleCall.arguments (F.middleAnchor x)) =
      mixedReciprocalMiddleLength F.cut (D.arguments x).1 (D.arguments x).2.1 ∧
    F.middleCall.primitive.model.clock 1 (F.middleCall.arguments (F.middleAnchor x)) =
      mixedReciprocalMiddleDamping F.cut (D.arguments x).1 (D.arguments x).2.1 := by
  rw [F.middleCall_arguments]; exact F.arguments_clocks x

theorem middleAnchor_auxiliary (x : Space a) : F.middleAnchor x
    (((0 : Fin 1).natAdd a).castAdd (1+(1+(D.spec.left.count+(D.spec.right.count+(1+D.spec.ordinaryDimension)))))) =
      D.largeAuxiliaryGraph.branch x 0 := by
  rw [middleAnchor,Fin.append_left,Fin.append_right]

/-- The original independent domain and literal graph equation survive
beside the source's independent copies. Source: 11-counting.tex:724–778. -/
theorem middleAnchor_old_graph_tied {x : Space a} (hx : x ∈ K.domain) :
    let old := firstBlockCLM (a+1) (1+(1+(D.spec.left.count+(D.spec.right.count+(1+D.spec.ordinaryDimension)))))
      (F.middleAnchor x)
    old ∈ D.largeAuxiliaryGraph.ambient ∧ D.largeAuxiliaryGraph.equation old = 0 := by
  have hold : firstBlockCLM (a+1) (1+(1+(D.spec.left.count+(D.spec.right.count+(1+D.spec.ordinaryDimension)))))
      (F.middleAnchor x) = Fin.append x (D.largeAuxiliaryGraph.branch x) := by
    ext j; exact Fin.append_left _ _ j
  dsimp only
  rw [hold]
  exact D.largeAuxiliaryGraph.tied x hx

end MixedBoundaryLargeSource
end Hilbert16.RawPackets
