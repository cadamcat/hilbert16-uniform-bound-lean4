import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FlagSequences.Extensions
import Hilbert16.RawPacketCovers.LayerFlag
import Hilbert16.RawPacketCovers.StableFlag
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ArgumentRoomReaders
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.CallArgumentAnalysis
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.NormalizedChambers
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.OrdinaryLimits
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual layer and stable call inputs on the common chart -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- The original normalized layer call produces an actual admitted flag
input on the same chart. Source: 11-counting.tex:838–854. -/
theorem normalized_layer_flag_input
    {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (hlogs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ t ∈ C.ordinaryDomain, ‖t‖ ≤ M)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) = input (φ q))
    (P : PrimitiveCall d) (room : LargeTerminalCallRoom P input)
    (hargs : CallOrdinaryArguments D E C (.large room) C.ordinaryDomain)
    (hchamber : ∀ x ∈ C.domain, ∀ i : Fin (callChamberCount (.large room)),
      callChamberLower (.large room) i <
        callChamberLinear (.large room) i (retainedAffineMap D E C x))
    (S : LayerSpec) (certificate : LayerCertificate P.primitive.kernel S)
    (hmodel : P.primitive.model = .layer S certificate) :
    Nonempty (TerminalCallFlagInput P C (retainedAffineMap D E C)) := by
  have hreg : Tendsto (fun q => P.primitive.model.clock 0 (P.arguments (input q))) atTop atTop := by
    simpa only [TerminalLargeClockRegime, hmodel] using room.regime
  obtain ⟨primary, hprimary⟩ := retained_call_primary D E C hdependent hlogs
    M hM hbound φ hφ hhit P 0 hreg
  have hdiv : Tendsto (fun q => primary.eval (C.reference q)) atTop atTop := by
    simpa only [hprimary, hhit, Function.comp_def] using hreg.comp hφ.tendsto_atTop
  obtain ⟨args, hidentity⟩ := retained_call_withoutClocks hargs
  refine ⟨RawPacketCovers.layer_large_clock_call_input P C (retainedAffineMap D E C)
    S certificate hmodel primary (retained_call_arguments_analytic D E C P)
    (large_call_admitted_on_argument_room room hargs hchamber) ?_ hdiv args
    (fun t _ => args.analyticAt t) ?_⟩
  · intro x _
    simpa only [hmodel] using (hprimary x).symm
  · intro x _
    simpa only [hmodel] using hidentity x

/-- The original normalized stable call produces an actual admitted flag
input on the same chart. Source: 11-counting.tex:838–854. -/
theorem normalized_stable_flag_input
    {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (hlogs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ t ∈ C.ordinaryDomain, ‖t‖ ≤ M)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) = input (φ q))
    (P : PrimitiveCall d) (room : LargeTerminalCallRoom P input)
    (hargs : CallOrdinaryArguments D E C (.large room) C.ordinaryDomain)
    (hchamber : ∀ x ∈ C.domain, ∀ i : Fin (callChamberCount (.large room)),
      callChamberLower (.large room) i <
        callChamberLinear (.large room) i (retainedAffineMap D E C x))
    (S : StableSpec) (certificate : StableCertificate P.primitive.kernel S)
    (hmodel : P.primitive.model = .stable S certificate) :
    Nonempty (TerminalCallFlagInput P C (retainedAffineMap D E C)) := by
  have hreg : Tendsto (fun q => P.primitive.model.clock 0 (P.arguments (input q))) atTop atTop := by
    simpa only [TerminalLargeClockRegime, hmodel] using room.regime
  obtain ⟨primary, hprimary⟩ := retained_call_primary D E C hdependent hlogs
    M hM hbound φ hφ hhit P 0 hreg
  have hdiv : Tendsto (fun q => primary.eval (C.reference q)) atTop atTop := by
    simpa only [hprimary, hhit, Function.comp_def] using hreg.comp hφ.tendsto_atTop
  obtain ⟨args, hidentity⟩ := retained_call_withoutClocks hargs
  refine ⟨RawPacketCovers.stable_large_clock_call_input P C (retainedAffineMap D E C)
    S certificate hmodel primary (retained_call_arguments_analytic D E C P)
    (large_call_admitted_on_argument_room room hargs hchamber) ?_ hdiv args
    (fun t _ => args.analyticAt t) ?_⟩
  · intro x _
    simpa only [hmodel] using (hprimary x).symm
  · intro x _
    simpa only [hmodel] using hidentity x

end Hilbert16.RawPackets
