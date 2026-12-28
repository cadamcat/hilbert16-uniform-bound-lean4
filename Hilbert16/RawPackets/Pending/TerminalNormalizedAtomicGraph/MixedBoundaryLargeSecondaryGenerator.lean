import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerBroadMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOriginalField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Nested original normalized paths solve the actual secondary equations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

theorem MixedBoundaryLargeEndpointData.secondaryArguments_layerArgs (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (n : ℕ) (left : Bool) (s z : ℝ) :
    layerArgs ((T.fieldRoom left).integerSpec T.normalization) (T.secondaryArguments A n left) s z =
      mixedIntegerMiddleArguments D.referenceCertificate T.normalization A (T.endpointPoint n left) s z := by
  have h := T.secondaryArguments_layout A n left
  have hq := congrArg Prod.fst h
  have he := congrArg (fun u => u.2.1) h
  have hh := congrArg (fun u => u.2.2.1) h
  have hp := congrArg (fun u => u.2.2.2.2) h
  change layerRate T.normalization.left.count T.normalization.right.count (mixedIntegerOrdinaryCount D.spec) (T.secondaryArguments A n left) = _ at hq
  change layerLeft T.normalization.left.count T.normalization.right.count (mixedIntegerOrdinaryCount D.spec) (T.secondaryArguments A n left) = _ at he
  change layerRight T.normalization.left.count T.normalization.right.count (mixedIntegerOrdinaryCount D.spec) (T.secondaryArguments A n left) = _ at hh
  change layerParam T.normalization.left.count T.normalization.right.count (mixedIntegerOrdinaryCount D.spec) (T.secondaryArguments A n left) = _ at hp
  change mixedIntegerPack D.spec s
    (layerProfiles T.normalization.left (layerRate T.normalization.left.count T.normalization.right.count (mixedIntegerOrdinaryCount D.spec) (T.secondaryArguments A n left)) s
      (layerLeft T.normalization.left.count T.normalization.right.count (mixedIntegerOrdinaryCount D.spec) (T.secondaryArguments A n left)))
    (layerProfiles T.normalization.right (layerRate T.normalization.left.count T.normalization.right.count (mixedIntegerOrdinaryCount D.spec) (T.secondaryArguments A n left)) (1-s)
      (layerRight T.normalization.left.count T.normalization.right.count (mixedIntegerOrdinaryCount D.spec) (T.secondaryArguments A n left))) z
    (layerParam T.normalization.left.count T.normalization.right.count (mixedIntegerOrdinaryCount D.spec) (T.secondaryArguments A n left)) = _
  rw [hq,he,hh,hp]
  rfl

/-- The derivative is taken along the original admitted path, including
the last endpoint whose reanchored input may be outside the old input box.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem MixedBoundaryLargeEndpointData.secondary_derivative (T : MixedBoundaryLargeEndpointData F)
    (A : ℝ) (hA : 0 ≤ A) (n : ℕ) (left : Bool)
    (hcut : 2*A ≤ T.endpointClock n left) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (T.secondaryState A n left)
      (mixedIntegerMiddleODEField D.referenceCertificate T.normalization A F.interior.center (T.endpointPoint n left)
        (s,T.secondaryState A n left s)) s := by
  have hq := T.endpointClock_positive n left
  have ht := layerMiddleTime_mem (layerMiddleShift_mem hA hq hcut) hs
  have hL : (D.referenceCertificate.layout (T.endpointPoint n left)).1 ≠ 0 := by
    rw [← T.normalization.scale_mul_clock (D.referenceCertificate.layout (T.endpointPoint n left)).1]
    exact (mul_pos (Nat.cast_pos.mpr T.normalization.scale_positive) hq).ne'
  let t := layerMiddleTime (A/T.endpointClock n left) s
  let z := K.solution (T.originalPoint n)
    (mixedEndpointTime (F.shift (T.originalPoint n)) left t)
  have hf : ((T.fieldRoom left).integerSpec T.normalization).field.realValue
      (mixedIntegerOriginalArguments D.referenceCertificate T.normalization F.interior.center (T.endpointPoint n left) t z) =
      ((T.fieldRoom left).integerSpec T.normalization).field.realValue
        (mixedIntegerMiddleArguments D.referenceCertificate T.normalization A (T.endpointPoint n left) s
          (T.secondaryState A n left s)) := by
    change ((T.fieldRoom left).integerField T.normalization).realValue _ =
      ((T.fieldRoom left).integerField T.normalization).realValue _
    rw [(T.fieldRoom left).integerField_realValue,(T.fieldRoom left).integerField_realValue,
      mixedIntegerOriginalArguments_gauge,
      mixedIntegerMiddleArguments_gauge D.referenceCertificate T.normalization A (T.endpointPoint n left) s _ hL]
    simp only [mixedBoundedWActualArguments,show D.spec.damped = false from rfl,Bool.false_eq_true,ite_false,one_mul]
    rfl
  have hd := (T.integer_derivative n left t ht).comp s
    (layerMiddleTime_derivative (A/T.endpointClock n left) s)
  change HasDerivAt _ ((T.endpointClock n left *
    ((T.fieldRoom left).integerSpec T.normalization).field.realValue
      (mixedIntegerOriginalArguments D.referenceCertificate T.normalization F.interior.center (T.endpointPoint n left) t z)) *
        (1-2*(A/T.endpointClock n left))) s at hd
  rw [hf] at hd
  have hid (f : ℝ) : (T.endpointClock n left*f)*(1-2*(A/T.endpointClock n left)) =
      (T.endpointClock n left-2*A)*f := by
    have he := div_mul_cancel₀ A hq.ne'
    have hc : T.endpointClock n left*(1-2*(A/T.endpointClock n left)) =
        T.endpointClock n left-2*A := by nlinarith only [he]
    calc _ = (T.endpointClock n left*(1-2*(A/T.endpointClock n left)))*f := by ring
      _ = _ := by rw [hc]
  rw [hid] at hd
  change HasDerivAt _ ((T.normalization.clock (D.referenceCertificate.layout (T.endpointPoint n left)).1-2*A)*
    ((T.fieldRoom left).integerSpec T.normalization).field.realValue _) s at hd
  rw [(T.fieldRoom left).middle_broad_field] at hd
  exact hd

end Hilbert16.RawPackets
