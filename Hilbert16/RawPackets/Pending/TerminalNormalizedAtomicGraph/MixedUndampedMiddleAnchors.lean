import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualOrdinaryRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Actual undamped middle calls beside their auxiliary graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

def MixedUndampedPreparedSource.middleCall (U : MixedUndampedPreparedSource C V limit r rates) :
    PrimitiveCall ((a+1)+(1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) where
  argumentCount := 1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))
  primitive := U.source.primitive
  slot := Fin.natAddEmb (a+1)

def mixedUndampedMiddleAnchor (C : MixedCertificate K S) (A : ℝ) (swapped : Bool) (x : Space a) :
    Space ((a+1)+(1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) :=
  Fin.append (Fin.append x ((mixedAuxiliaryGraph C swapped).branch x))
    (mixedUndampedMiddleArguments (S := S) C A x)

theorem MixedUndampedPreparedSource.middleCall_arguments
    (U : MixedUndampedPreparedSource C V limit r rates) (swapped : Bool) (x : Space a) :
    U.middleCall.arguments (mixedUndampedMiddleAnchor C U.cut swapped x) =
      mixedUndampedMiddleArguments (S := S) C U.cut x := by
  ext j
  exact Fin.append_right _ _ j

theorem MixedUndampedPreparedSource.middleCall_clocks
    (U : MixedUndampedPreparedSource C V limit r rates) (swapped : Bool) (x : Space a) :
    U.middleCall.primitive.model.clock 0
      (U.middleCall.arguments (mixedUndampedMiddleAnchor C U.cut swapped x)) =
        mixedReciprocalMiddleLength U.cut (C.layout x).1 (C.layout x).2.1 ∧
    U.middleCall.primitive.model.clock 1
      (U.middleCall.arguments (mixedUndampedMiddleAnchor C U.cut swapped x)) =
        mixedReciprocalMiddleDamping U.cut (C.layout x).1 (C.layout x).2.1 := by
  rw [U.middleCall_arguments]
  change ((mixedEquiv S.left.count S.right.count S.ordinaryDimension)
      ((mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm _)).1 = _ ∧
    ((mixedEquiv S.left.count S.right.count S.ordinaryDimension)
      ((mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm _)).2.1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

theorem mixedUndampedMiddleAnchor_auxiliary (C : MixedCertificate K S) (A : ℝ)
    (swapped : Bool) (x : Space a) :
    mixedUndampedMiddleAnchor C A swapped x
      (((0 : Fin 1).natAdd a).castAdd (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) =
        (mixedAuxiliaryGraph C swapped).branch x 0 := by
  rw [mixedUndampedMiddleAnchor,Fin.append_left,Fin.append_right]

theorem mixedUndampedMiddleAnchor_old_graph_tied (C : MixedCertificate K S) (A : ℝ)
    (swapped : Bool) (x : Space a) (hx : x ∈ K.domain) :
    let old := firstBlockCLM (a+1) (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))
      (mixedUndampedMiddleAnchor C A swapped x)
    old ∈ (mixedAuxiliaryGraph C swapped).ambient ∧
      (mixedAuxiliaryGraph C swapped).equation old = 0 := by
  have hold : firstBlockCLM (a+1) (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))
      (mixedUndampedMiddleAnchor C A swapped x) =
        Fin.append x ((mixedAuxiliaryGraph C swapped).branch x) := by
    ext j
    exact Fin.append_left _ _ j
  dsimp only
  rw [hold]
  exact (mixedAuxiliaryGraph C swapped).tied x hx

end Hilbert16.RawPackets
