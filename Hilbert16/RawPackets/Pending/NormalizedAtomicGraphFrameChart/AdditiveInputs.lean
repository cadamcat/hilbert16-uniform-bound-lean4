import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FlagSequences.Extensions
import Hilbert16.RawPacketCovers.AdditiveAFlag
import Hilbert16.RawPacketCovers.AdditiveBFlag
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.AdditiveClockLimits
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ArgumentRoomReaders
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.CallArgumentAnalysis
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.NormalizedChambers
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.OrdinaryLimits
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Actual additive call inputs on the common chart -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- The actual additive regime supplies its outer primary and either an
inner primary or its original finite ordinary clock, on the same admitted
independent room. Source: 11-counting.tex:838–862. -/
theorem normalized_additive_a_flag_input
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
    (S : AdditiveASpec) (certificate : AdditiveACertificate P.primitive.kernel S)
    (hmodel : P.primitive.model = .additiveA S certificate) :
    Nonempty (TerminalCallFlagInput P C (retainedAffineMap D E C)) := by
  have hreg : Tendsto
      (fun q => P.primitive.model.clock 1 (P.arguments (input q)) /
        P.primitive.model.clock 0 (P.arguments (input q))) atTop atTop ∧
      (Tendsto (fun q => P.primitive.model.clock 0 (P.arguments (input q))) atTop atTop ∨
        ∃ v : ℝ, 1 < v ∧ Tendsto
          (fun q => P.primitive.model.clock 0 (P.arguments (input q))) atTop (𝓝 v)) := by
    simpa only [TerminalLargeClockRegime, hmodel] using room.regime
  have houter := additive_outer_clock_diverges _ _ hreg.1 hreg.2
  obtain ⟨outer, houterIdentity⟩ := retained_call_primary D E C hdependent hlogs
    M hM hbound φ hφ hhit P 1 houter
  obtain ⟨args, hidentity⟩ := retained_call_withoutClocks hargs
  have hratio : Tendsto
      (fun q => P.primitive.model.clock 1 (P.arguments (retainedAffineMap D E C (C.reference q))) /
        P.primitive.model.clock 0 (P.arguments (retainedAffineMap D E C (C.reference q))))
      atTop atTop := by
    simpa only [hhit, Function.comp_def] using hreg.1.comp hφ.tendsto_atTop
  rcases hreg.2 with hdiv | ⟨v, hv, hlim⟩
  · obtain ⟨inner, hinnerIdentity⟩ := retained_call_primary D E C hdependent hlogs
      M hM hbound φ hφ hhit P 0 hdiv
    refine ⟨RawPacketCovers.additive_a_large_clock_call_input P C (retainedAffineMap D E C)
      S certificate hmodel inner outer (retained_call_arguments_analytic D E C P)
      (large_call_admitted_on_argument_room room hargs hchamber) ?_ ?_ ?_ ?_ args
      (fun t _ => args.analyticAt t) ?_⟩
    · intro x _
      simpa only [hmodel] using (hinnerIdentity x).symm
    · intro x _
      simpa only [hmodel] using (houterIdentity x).symm
    · simpa only [hinnerIdentity, hhit, Function.comp_def] using hdiv.comp hφ.tendsto_atTop
    · simpa only [hinnerIdentity, houterIdentity] using hratio
    · intro x _
      simpa only [hmodel] using hidentity x
  · obtain ⟨inner, hinnerIdentity⟩ := retained_call_ordinary_clock D E C M hM hbound P 0 v hlim
    refine ⟨RawPacketCovers.additive_a_finite_clock_call_input P C (retainedAffineMap D E C)
      S certificate hmodel inner outer (retained_call_arguments_analytic D E C P)
      (large_call_admitted_on_argument_room room hargs hchamber) ?_ ?_ v hv ?_ ?_ args
      (fun t _ => args.analyticAt t) ?_⟩
    · intro x _
      simpa only [hmodel] using hinnerIdentity x
    · intro x _
      simpa only [hmodel] using (houterIdentity x).symm
    · simpa only [← hinnerIdentity, hhit, Function.comp_def] using hlim.comp hφ.tendsto_atTop
    · simpa only [hinnerIdentity, houterIdentity] using hratio
    · intro x _
      simpa only [hmodel] using hidentity x

/-- The actual additive regime supplies its outer primary and either an
inner primary or its original finite ordinary clock, on the same admitted
independent room. Source: 11-counting.tex:838–862. -/
theorem normalized_additive_b_flag_input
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
    (S : AdditiveBSpec) (certificate : AdditiveBCertificate P.primitive.kernel S)
    (hmodel : P.primitive.model = .additiveB S certificate) :
    Nonempty (TerminalCallFlagInput P C (retainedAffineMap D E C)) := by
  have hreg : Tendsto
      (fun q => P.primitive.model.clock 1 (P.arguments (input q)) /
        P.primitive.model.clock 0 (P.arguments (input q))) atTop atTop ∧
      (Tendsto (fun q => P.primitive.model.clock 0 (P.arguments (input q))) atTop atTop ∨
        ∃ v : ℝ, 1 < v ∧ Tendsto
          (fun q => P.primitive.model.clock 0 (P.arguments (input q))) atTop (𝓝 v)) := by
    simpa only [TerminalLargeClockRegime, hmodel] using room.regime
  have houter := additive_outer_clock_diverges _ _ hreg.1 hreg.2
  obtain ⟨outer, houterIdentity⟩ := retained_call_primary D E C hdependent hlogs
    M hM hbound φ hφ hhit P 1 houter
  obtain ⟨args, hidentity⟩ := retained_call_withoutClocks hargs
  have hratio : Tendsto
      (fun q => P.primitive.model.clock 1 (P.arguments (retainedAffineMap D E C (C.reference q))) /
        P.primitive.model.clock 0 (P.arguments (retainedAffineMap D E C (C.reference q))))
      atTop atTop := by
    simpa only [hhit, Function.comp_def] using hreg.1.comp hφ.tendsto_atTop
  rcases hreg.2 with hdiv | ⟨v, hv, hlim⟩
  · obtain ⟨inner, hinnerIdentity⟩ := retained_call_primary D E C hdependent hlogs
      M hM hbound φ hφ hhit P 0 hdiv
    refine ⟨RawPacketCovers.additive_b_large_clock_call_input P C (retainedAffineMap D E C)
      S certificate hmodel inner outer (retained_call_arguments_analytic D E C P)
      (large_call_admitted_on_argument_room room hargs hchamber) ?_ ?_ ?_ ?_ args
      (fun t _ => args.analyticAt t) ?_⟩
    · intro x _
      simpa only [hmodel] using (hinnerIdentity x).symm
    · intro x _
      simpa only [hmodel] using (houterIdentity x).symm
    · simpa only [hinnerIdentity, hhit, Function.comp_def] using hdiv.comp hφ.tendsto_atTop
    · simpa only [hinnerIdentity, houterIdentity] using hratio
    · intro x _
      simpa only [hmodel] using hidentity x
  · obtain ⟨inner, hinnerIdentity⟩ := retained_call_ordinary_clock D E C M hM hbound P 0 v hlim
    refine ⟨RawPacketCovers.additive_b_finite_clock_call_input P C (retainedAffineMap D E C)
      S certificate hmodel inner outer (retained_call_arguments_analytic D E C P)
      (large_call_admitted_on_argument_room room hargs hchamber) ?_ ?_ v hv ?_ ?_ args
      (fun t _ => args.analyticAt t) ?_⟩
    · intro x _
      simpa only [hmodel] using hinnerIdentity x
    · intro x _
      simpa only [hmodel] using (houterIdentity x).symm
    · simpa only [← hinnerIdentity, hhit, Function.comp_def] using hlim.comp hφ.tendsto_atTop
    · simpa only [hinnerIdentity, houterIdentity] using hratio
    · intro x _
      simpa only [hmodel] using hidentity x

end Hilbert16.RawPackets
