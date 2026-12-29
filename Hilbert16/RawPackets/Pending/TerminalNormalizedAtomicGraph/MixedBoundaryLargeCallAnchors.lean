import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeOrdinaryRoom
/-! # Independent source copies beside the actual normalized auxiliary graph -/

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

end MixedBoundaryLargeSource
end Hilbert16.RawPackets
