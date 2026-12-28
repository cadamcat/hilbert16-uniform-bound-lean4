import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # The original nested endpoint paths solve the secondary equations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

theorem MixedZeroSlopeEndpointData.secondaryArguments_layerArgs (D : MixedZeroSlopeEndpointData U)
    (A : ℝ) (n : ℕ) (left : Bool) (s z : ℝ) :
    layerArgs ((D.fieldRoom left).integerSpec D.normalization) (D.secondaryArguments A n left) s z =
      mixedIntegerMiddleArguments C D.normalization A (D.endpointPoint n left) s z := by
  have h := D.secondaryArguments_layout A n left
  have hq := congrArg Prod.fst h
  have he := congrArg (fun u => u.2.1) h
  have hh := congrArg (fun u => u.2.2.1) h
  have hp := congrArg (fun u => u.2.2.2.2) h
  change layerRate D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S) (D.secondaryArguments A n left) = _ at hq
  change layerLeft D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S) (D.secondaryArguments A n left) = _ at he
  change layerRight D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S) (D.secondaryArguments A n left) = _ at hh
  change layerParam D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S) (D.secondaryArguments A n left) = _ at hp
  change mixedIntegerPack S s
    (layerProfiles D.normalization.left (layerRate D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S) (D.secondaryArguments A n left)) s
      (layerLeft D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S) (D.secondaryArguments A n left)))
    (layerProfiles D.normalization.right (layerRate D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S) (D.secondaryArguments A n left)) (1-s)
      (layerRight D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S) (D.secondaryArguments A n left))) z
    (layerParam D.normalization.left.count D.normalization.right.count (mixedIntegerOrdinaryCount S) (D.secondaryArguments A n left)) = _
  rw [hq,he,hh,hp]
  rfl

/-- The derivative is taken along the original admitted path, including
the last endpoint whose reanchored input may be outside the old input box.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem MixedZeroSlopeEndpointData.secondary_derivative (D : MixedZeroSlopeEndpointData U)
    (hdamp : S.damped = false) (A : ℝ) (hA : 0 ≤ A) (n : ℕ) (left : Bool)
    (hcut : 2*A ≤ D.endpointClock n left) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (D.secondaryState A n left)
      (mixedIntegerMiddleODEField C D.normalization A V.center (D.endpointPoint n left)
        (s,D.secondaryState A n left s)) s := by
  have hq := D.endpointClock_positive n left
  have ht := layerMiddleTime_mem (layerMiddleShift_mem hA hq hcut) hs
  have hL : (C.layout (D.endpointPoint n left)).1 ≠ 0 := by
    rw [← D.normalization.scale_mul_clock (C.layout (D.endpointPoint n left)).1]
    exact (mul_pos (Nat.cast_pos.mpr D.normalization.scale_positive) hq).ne'
  let t := layerMiddleTime (A/D.endpointClock n left) s
  let z := K.solution (D.originalPoint n)
    (mixedEndpointTime (mixedReciprocalCut U.cut (C.layout (D.originalPoint n)).1
      (C.layout (D.originalPoint n)).2.1) left t)
  have hf : ((D.fieldRoom left).integerSpec D.normalization).field.realValue
      (mixedIntegerOriginalArguments C D.normalization V.center (D.endpointPoint n left) t z) =
      ((D.fieldRoom left).integerSpec D.normalization).field.realValue
        (mixedIntegerMiddleArguments C D.normalization A (D.endpointPoint n left) s
          (D.secondaryState A n left s)) := by
    change ((D.fieldRoom left).integerField D.normalization).realValue _ =
      ((D.fieldRoom left).integerField D.normalization).realValue _
    rw [(D.fieldRoom left).integerField_realValue,(D.fieldRoom left).integerField_realValue,
      mixedIntegerOriginalArguments_gauge,
      mixedIntegerMiddleArguments_gauge C D.normalization A (D.endpointPoint n left) s _ hL]
    simp only [mixedBoundedWActualArguments,hdamp,Bool.false_eq_true,ite_false,one_mul]
    rfl
  have hd := (D.integer_derivative hdamp n left t ht).comp s
    (layerMiddleTime_derivative (A/D.endpointClock n left) s)
  change HasDerivAt _ ((D.endpointClock n left *
    ((D.fieldRoom left).integerSpec D.normalization).field.realValue
      (mixedIntegerOriginalArguments C D.normalization V.center (D.endpointPoint n left) t z)) *
        (1-2*(A/D.endpointClock n left))) s at hd
  rw [hf] at hd
  have hid (f : ℝ) : (D.endpointClock n left*f)*(1-2*(A/D.endpointClock n left)) =
      (D.endpointClock n left-2*A)*f := by
    have he := div_mul_cancel₀ A hq.ne'
    have hc : D.endpointClock n left*(1-2*(A/D.endpointClock n left)) =
        D.endpointClock n left-2*A := by nlinarith only [he]
    calc _ = (D.endpointClock n left*(1-2*(A/D.endpointClock n left)))*f := by ring
      _ = _ := by rw [hc]
  rw [hid] at hd
  change HasDerivAt _ ((D.normalization.clock (C.layout (D.endpointPoint n left)).1-2*A)*
    ((D.fieldRoom left).integerSpec D.normalization).field.realValue _) s at hd
  rw [(D.fieldRoom left).middle_broad_field] at hd
  exact hd

end Hilbert16.RawPackets
