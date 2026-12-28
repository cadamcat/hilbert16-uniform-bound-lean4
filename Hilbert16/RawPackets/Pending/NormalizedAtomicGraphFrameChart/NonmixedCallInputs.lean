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
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.NormalizedChambers
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.OrdinaryLimits
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.StableLayerInputs
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The four nonmixed normalized call inputs on one chart -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- An actual flag input for each of the four nonmixed certificates. -/
def NonmixedCallInput {d m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : PrimitiveCall d) (C : RealFlagCoordinates F n b)
    (map : Space (n + k) → Space d) : Prop :=
  match P.primitive.model with
  | .mixed .. => True
  | _ => Nonempty (TerminalCallFlagInput P C map)

/-- Every original ordinary or large nonmixed call supplies an actual input
on the same retained chart, using its actual finite arguments, clock regime
and common independent room. Source: 11-counting.tex:838–871. -/
theorem normalized_nonmixed_call_input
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
    NonmixedCallInput P C (retainedAffineMap D E C) := by
  cases R with
  | ordinary limit radius hpositive hconverges extension hanalytic hidentity =>
    let I := ordinaryNormalizedCallInput limit radius hpositive hconverges extension
      hanalytic hidentity hargs
    unfold NonmixedCallInput
    cases P.primitive.model <;> first | exact True.intro | exact ⟨I⟩
  | large room =>
    cases hmodel : P.primitive.model with
    | additiveA S certificate =>
      simpa only [NonmixedCallInput, hmodel] using normalized_additive_a_flag_input
        D E C hdependent hlogs M hM hbound φ hφ hhit P room hargs hchamber S certificate hmodel
    | additiveB S certificate =>
      simpa only [NonmixedCallInput, hmodel] using normalized_additive_b_flag_input
        D E C hdependent hlogs M hM hbound φ hφ hhit P room hargs hchamber S certificate hmodel
    | layer S certificate =>
      simpa only [NonmixedCallInput, hmodel] using normalized_layer_flag_input
        D E C hdependent hlogs M hM hbound φ hφ hhit P room hargs hchamber S certificate hmodel
    | stable S certificate =>
      simpa only [NonmixedCallInput, hmodel] using normalized_stable_flag_input
        D E C hdependent hlogs M hM hbound φ hφ hhit P room hargs hchamber S certificate hmodel
    | mixed => simpa only [NonmixedCallInput, hmodel] using True.intro

end Hilbert16.RawPackets
