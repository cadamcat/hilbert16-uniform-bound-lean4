import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerEndpointOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOriginal
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Full mixed transfer composition through the same middle source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (N : MixedChargeNormalization S)

def mixedStripStateArguments (A : ℝ) (left : Bool) (x : Space a) (z : ℝ) : MixedStripPoint S :=
  (mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm
    (A*(N.scale : ℝ), (A/N.clock (C.layout x).1)*(C.layout x).2.1,
      if left then (C.layout x).2.2.1 else
        mixedProfiles S.left (C.layout x).1 (C.layout x).2.1
          (1-A/N.clock (C.layout x).1) (C.layout x).2.2.1,
      if left then mixedProfiles S.right (C.layout x).1 (C.layout x).2.1
        (1-A/N.clock (C.layout x).1) (C.layout x).2.2.2.1 else (C.layout x).2.2.2.1,
      z, (C.layout x).2.2.2.2.2)

def mixedLeftOperationArguments (A : ℝ) (x : Space a) : MixedStripPoint S :=
  mixedStripStateArguments C N A true x (C.layout x).2.2.2.2.1

theorem mixedLeftOperationArguments_original (A : ℝ) (x : Space a) (hx : x ∈ K.domain) :
    mixedLeftOperationArguments C N A x = mixedStripOrdinaryArguments C N A true x := by
  have hi : K.solution x 0 = (C.layout x).2.2.2.2.1 :=
    (K.solution_initial x hx).trans (C.input_identity x hx)
  simp only [mixedLeftOperationArguments,mixedStripStateArguments,mixedStripOrdinaryArguments,
    mixedStripParameters,layerStripTime,ite_true,mul_zero,hi]

theorem mixedRightOperationArguments_original (A : ℝ) (x : Space a) :
    mixedStripStateArguments C N A false x (K.solution x (1-A/N.clock (C.layout x).1)) =
      mixedStripOrdinaryArguments C N A false x := by
  simp only [mixedStripStateArguments,mixedStripOrdinaryArguments,mixedStripParameters,
    layerStripTime,Bool.false_eq_true,ite_false,sub_zero,mul_one,div_eq_mul_inv]

variable {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)}
  (R : MixedBoundedWFieldRoom S v ξ) (Q : MixedIntegerSource R N)

def mixedIntegerCompositeArguments (A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) (x : Space a) :
    LayerPoint (R.integerSpec N) :=
  (layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S)).symm
    (N.clock (C.layout x).1-2*A,
      layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout x).2.2.1),
      layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1),
      (if S.damped then Real.exp ((C.layout x).2.1*(A/N.clock (C.layout x).1)) else 1)*
        L.value (mixedLeftOperationArguments C N A x)-v,
      mixedIntegerParameter (A/N.clock (C.layout x).1) (mixedBoundedWParameters C x))

def mixedIntegerCompositeMiddle (A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) (x : Space a) : ℝ :=
  mixedIntegerGaugeInverse S (C.layout x).2.1 v (1-A/N.clock (C.layout x).1)
    (Q.room.kernel.transfer (mixedIntegerCompositeArguments C N R A L x))

def mixedRightOperationArguments (A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) (x : Space a) : MixedStripPoint S :=
  mixedStripStateArguments C N A false x (mixedIntegerCompositeMiddle C N R Q A L x)

def mixedIntegerCompositeTransfer (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) (x : Space a) : ℝ :=
  (op false).value (mixedRightOperationArguments C N R Q A (op true) x)

/-- The first ordinary output supplies the actual input of the SAME
middle source, including the bounded damping gauge and center shift.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedIntegerCompositeArguments_original (A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))))
    (x : Space a) (hx : x ∈ K.domain)
    (hleft : L.value (mixedStripOrdinaryArguments C N A true x) =
      K.solution x (layerStripTime A true (N.clock (C.layout x).1)⁻¹ 1)) :
    mixedIntegerCompositeArguments C N R A L x = mixedIntegerArguments C R N A x := by
  have hL : L.value (mixedLeftOperationArguments C N A x) = K.solution x (A/N.clock (C.layout x).1) := by
    rw [mixedLeftOperationArguments_original C N A x hx,hleft]
    simp only [layerStripTime,ite_true,mul_one,div_eq_mul_inv]
  unfold mixedIntegerCompositeArguments mixedIntegerArguments mixedIntegerGaugeTrajectory
  rw [hL]

/-- The middle output is inserted into the forward last strip. These
identities hold on the original independent argument domain, before any
graph substitution or differentiation.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixed_integer_endpoint_composition (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))))
    (x : Space a) (hx : x ∈ K.domain)
    (hleft : (op true).value (mixedStripOrdinaryArguments C N A true x) =
      K.solution x (layerStripTime A true (N.clock (C.layout x).1)⁻¹ 1))
    (hright : (op false).value (mixedStripOrdinaryArguments C N A false x) =
      K.solution x (layerStripTime A false (N.clock (C.layout x).1)⁻¹ 1))
    (hmiddle : mixedIntegerGaugeInverse S (C.layout x).2.1 v (1-A/N.clock (C.layout x).1)
      (Q.room.kernel.transfer (mixedIntegerArguments C R N A x)) =
        K.solution x (1-A/N.clock (C.layout x).1)) :
    mixedIntegerCompositeArguments C N R A (op true) x = mixedIntegerArguments C R N A x ∧
    mixedRightOperationArguments C N R Q A (op true) x = mixedStripOrdinaryArguments C N A false x ∧
    K.transfer x = mixedIntegerCompositeTransfer C N R Q A op x := by
  have hargs := mixedIntegerCompositeArguments_original C N R A (op true) x hx hleft
  have hm : mixedIntegerCompositeMiddle C N R Q A (op true) x =
      K.solution x (1-A/N.clock (C.layout x).1) := by
    unfold mixedIntegerCompositeMiddle
    rw [hargs]
    exact hmiddle
  have hR : mixedRightOperationArguments C N R Q A (op true) x =
      mixedStripOrdinaryArguments C N A false x := by
    unfold mixedRightOperationArguments
    rw [hm]
    exact mixedRightOperationArguments_original C N A x
  refine ⟨hargs,hR,?_⟩
  rw [K.transfer_identity x hx]
  unfold mixedIntegerCompositeTransfer
  rw [hR,hright]
  simp only [layerStripTime,Bool.false_eq_true,ite_false,sub_self,mul_zero,sub_zero]

end Hilbert16.RawPackets
