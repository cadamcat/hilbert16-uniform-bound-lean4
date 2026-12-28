import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FlagSequences.Extensions
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.AdditiveInputs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ArgumentRoomReaders
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.MixedInputProducer
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.NonmixedCallInputs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.NormalizedChambers
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.OrdinaryLimits
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.StableLayerInputs
import Hilbert16.RawPackets.TerminalMixedRatioRegimes
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # All actual normalized call inputs on the retained chart -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Assemble the original ordinary extensions and all five actual large
call inputs, retaining their independent arguments on the same chart.
Source: 11-counting.tex:724–750,838–871. -/
theorem normalized_call_flag_input
    {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (hlogs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ t ∈ C.ordinaryDomain, ‖t‖ ≤ M)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) = input (φ q))
    (P : PrimitiveCall d) (R : TerminalCallSequenceRegime P input)
    (hargs : CallOrdinaryArguments D E C R C.ordinaryDomain)
    (hchamber : ∀ x ∈ C.domain, ∀ i : Fin (callChamberCount R),
      callChamberLower R i < callChamberLinear R i (retainedAffineMap D E C x))
    (hregime : match R with
      | .ordinary .. => True
      | .large _ => TerminalLargeClockRegime P (fun q => retainedAffineMap D E C (C.reference q))) :
    Nonempty (TerminalCallFlagInput P C (retainedAffineMap D E C)) := by
  cases R with
  | ordinary limit radius hpositive hconverges extension hanalytic hidentity =>
    exact ⟨ordinaryNormalizedCallInput limit radius hpositive hconverges extension
      hanalytic hidentity hargs⟩
  | large room =>
    cases hmodel : P.primitive.model with
    | additiveA S certificate =>
      exact normalized_additive_a_flag_input D E C hdependent hlogs M hM hbound
        φ hφ hhit P room hargs hchamber S certificate hmodel
    | additiveB S certificate =>
      exact normalized_additive_b_flag_input D E C hdependent hlogs M hM hbound
        φ hφ hhit P room hargs hchamber S certificate hmodel
    | layer S certificate =>
      exact normalized_layer_flag_input D E C hdependent hlogs M hM hbound
        φ hφ hhit P room hargs hchamber S certificate hmodel
    | stable S certificate =>
      exact normalized_stable_flag_input D E C hdependent hlogs M hM hbound
        φ hφ hhit P room hargs hchamber S certificate hmodel
    | mixed S certificate =>
      exact normalized_mixed_flag_input D E C hdependent hlogs M hM hbound
        P room hargs hchamber S certificate hmodel hregime

/-- The original selected regime and exact hits supply all call inputs on
this chart, including the same mixed auxiliary coordinate after reindexing.
Source: 11-counting.tex:724–750,838–871. -/
theorem normalized_call_flag_input_of_original_regime
    {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (hlogs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ t ∈ C.ordinaryDomain, ‖t‖ ≤ M)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) = input (φ q))
    (P : PrimitiveCall d) (R : TerminalCallSequenceRegime P input)
    (hargs : CallOrdinaryArguments D E C R C.ordinaryDomain)
    (hchamber : ∀ x ∈ C.domain, ∀ i : Fin (callChamberCount R),
      callChamberLower R i < callChamberLinear R i (retainedAffineMap D E C x)) :
    Nonempty (TerminalCallFlagInput P C (retainedAffineMap D E C)) := by
  cases R with
  | ordinary limit radius hpositive hconverges extension hanalytic hidentity =>
    exact ⟨ordinaryNormalizedCallInput limit radius hpositive hconverges extension
      hanalytic hidentity hargs⟩
  | large room =>
    apply normalized_call_flag_input D E C hdependent hlogs M hM hbound
      φ hφ hhit P (.large room) hargs hchamber
    have hseq : (fun q => retainedAffineMap D E C (C.reference q)) = input ∘ φ := funext hhit
    rw [hseq]
    exact room.regime.reindex φ hφ

end Hilbert16.RawPackets
