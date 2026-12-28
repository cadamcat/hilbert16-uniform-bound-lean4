import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliarySequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedReindex
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Actual mixed middle arguments beside their regular auxiliary graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.Graphs
open scoped Topology

theorem mixedReciprocalMiddle_max_min (A L W : ℝ)
    (hcut : mixedReciprocalCut A L W < 1/2) :
    max (mixedReciprocalMiddleLength A L W) (mixedReciprocalMiddleDamping A L W) /
      min (mixedReciprocalMiddleLength A L W) (mixedReciprocalMiddleDamping A L W) =
        max L W / min L W := by
  have hk : 0 < 1-2*mixedReciprocalCut A L W := by linarith
  dsimp only [mixedReciprocalMiddleLength,mixedReciprocalMiddleDamping]
  rcases le_total L W with h | h
  · rw [max_eq_right h,min_eq_left h,max_eq_right (mul_le_mul_of_nonneg_right h hk.le),
      min_eq_left (mul_le_mul_of_nonneg_right h hk.le)]
    exact mul_div_mul_right W L hk.ne'
  · rw [max_eq_left h,min_eq_right h,max_eq_left (mul_le_mul_of_nonneg_right h hk.le),
      min_eq_right (mul_le_mul_of_nonneg_right h hk.le)]
    exact mul_div_mul_right L W hk.ne'

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

def MixedDampedPreparedSource.middleCall (V : MixedDampedPreparedSource C sequence limit) :
    PrimitiveCall ((a+1)+(1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) where
  argumentCount := 1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))
  primitive := V.source.primitive
  slot := Fin.natAddEmb (a+1)

def mixedDampedMiddleAnchor (C : MixedCertificate K S) (A : ℝ) (swapped : Bool) (x : Space a) :
    Space ((a+1)+(1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) :=
  Fin.append (Fin.append x ((mixedAuxiliaryGraph C swapped).branch x))
    (mixedDampedMiddleArguments (S := S) C A x)

theorem MixedDampedPreparedSource.middleCall_arguments
    (V : MixedDampedPreparedSource C sequence limit) (swapped : Bool) (x : Space a) :
    V.middleCall.arguments (mixedDampedMiddleAnchor C V.cut swapped x) =
      mixedDampedMiddleArguments (S := S) C V.cut x := by
  ext j
  exact Fin.append_right _ _ j

theorem MixedDampedPreparedSource.middleCall_clocks
    (V : MixedDampedPreparedSource C sequence limit) (swapped : Bool) (x : Space a) :
    V.middleCall.primitive.model.clock 0
      (V.middleCall.arguments (mixedDampedMiddleAnchor C V.cut swapped x)) =
        mixedReciprocalMiddleLength V.cut (C.layout x).1 (C.layout x).2.1 ∧
    V.middleCall.primitive.model.clock 1
      (V.middleCall.arguments (mixedDampedMiddleAnchor C V.cut swapped x)) =
        mixedReciprocalMiddleDamping V.cut (C.layout x).1 (C.layout x).2.1 := by
  rw [V.middleCall_arguments]
  change ((mixedEquiv S.left.count S.right.count S.ordinaryDimension)
      ((mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm _)).1 = _ ∧
    ((mixedEquiv S.left.count S.right.count S.ordinaryDimension)
      ((mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm _)).2.1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

theorem mixedDampedMiddleAnchor_auxiliary (C : MixedCertificate K S) (A : ℝ)
    (swapped : Bool) (x : Space a) :
    mixedDampedMiddleAnchor C A swapped x
      (((0 : Fin 1).natAdd a).castAdd (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) =
        (mixedAuxiliaryGraph C swapped).branch x 0 := by
  rw [mixedDampedMiddleAnchor,Fin.append_left,Fin.append_right]

end Hilbert16.RawPackets
