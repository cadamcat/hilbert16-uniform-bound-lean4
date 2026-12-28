import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FlagSequences.Extensions
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ArgumentRoomReaders
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.CallArgumentAnalysis
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearPrimaryInputs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.MixedAuxiliaryLimits
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.MixedFlagAssembly
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ModelLinearReadings
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.NormalizedChambers
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.OrdinaryLimits
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The mixed flag input from its retained chart-side regime -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- The actual clock readings and retained auxiliary slot produce the
mixed flag input without changing any independent kernel arguments.
Source: 11-counting.tex:742–747,838–871; 02-flags.tex:109–133. -/
theorem normalized_mixed_flag_input
    {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (hlogs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ t ∈ C.ordinaryDomain, ‖t‖ ≤ M)
    (P : PrimitiveCall d) (room : LargeTerminalCallRoom P input)
    (hargs : CallOrdinaryArguments D E C (.large room) C.ordinaryDomain)
    (hchamber : ∀ x ∈ C.domain, ∀ i : Fin (callChamberCount (.large room)),
      callChamberLower (.large room) i <
        callChamberLinear (.large room) i (retainedAffineMap D E C x))
    (S : MixedSpec) (certificate : MixedCertificate P.primitive.kernel S)
    (hmodel : P.primitive.model = .mixed S certificate)
    (hregime : TerminalLargeClockRegime P (fun q => retainedAffineMap D E C (C.reference q))) :
    Nonempty (TerminalCallFlagInput P C (retainedAffineMap D E C)) := by
  classical
  let c₀ := fun q => P.primitive.model.clock 0 (P.arguments (retainedAffineMap D E C (C.reference q)))
  let c₁ := fun q => P.primitive.model.clock 1 (P.arguments (retainedAffineMap D E C (C.reference q)))
  have hreg : Tendsto c₀ atTop atTop ∧ Tendsto c₁ atTop atTop ∧
      (S.damped = false → Tendsto (fun q => c₁ q / c₀ q) atTop (𝓝 S.slopeLimit)) ∧
      ((Tendsto (fun q => c₁ q / c₀ q) atTop (𝓝 0) ∨
          Tendsto (fun q => c₁ q / c₀ q) atTop atTop) →
        ∃ i : Fin d, ∀ q, retainedAffineMap D E C (C.reference q) i =
          max (c₀ q) (c₁ q) / min (c₀ q) (c₁ q)) := by
    have hfull := hregime
    simp only [TerminalLargeClockRegime, c₀, c₁, hmodel] at hfull ⊢
    exact ⟨hfull.1, hfull.2.1, hfull.2.2.1, hfull.2.2.2.2⟩
  obtain ⟨p₀, hp₀⟩ := retainedAffineMap_primary D E C hdependent hlogs M hM hbound
    ((primitiveClockLinear P.primitive.model 0).comp (primitiveArgumentLinear P)) hreg.1
  obtain ⟨p₁, hp₁⟩ := retainedAffineMap_primary D E C hdependent hlogs M hM hbound
    ((primitiveClockLinear P.primitive.model 1).comp (primitiveArgumentLinear P)) hreg.2.1
  obtain ⟨auxiliary, hauxiliary⟩ : ∃ auxiliary : PrimaryCombination C,
      (Tendsto (fun q => c₁ q / c₀ q) atTop (𝓝 0) ∨
        Tendsto (fun q => c₁ q / c₀ q) atTop atTop) →
      ∀ q, auxiliary.eval (C.reference q) = max (c₀ q) (c₁ q) / min (c₀ q) (c₁ q) := by
    by_cases hu : Tendsto (fun q => c₁ q / c₀ q) atTop (𝓝 0) ∨
        Tendsto (fun q => c₁ q / c₀ q) atTop atTop
    · obtain ⟨slot, hslot⟩ := hreg.2.2.2 hu
      have hdiv : Tendsto (fun q => retainedAffineMap D E C (C.reference q) slot) atTop atTop := by
        simpa only [hslot] using positive_clock_auxiliary_diverges c₀ c₁ hreg.1 hreg.2.1 hu
      obtain ⟨auxiliary, hidentity⟩ := retainedAffineMap_primary D E C hdependent hlogs
        M hM hbound (ContinuousLinearMap.proj slot) hdiv
      exact ⟨auxiliary, fun _ q => (hidentity (C.reference q)).trans (hslot q)⟩
    · exact ⟨p₀, fun h => False.elim (hu h)⟩
  obtain ⟨ordinary, hordinary⟩ := retained_call_withoutClocks hargs
  exact ⟨mixed_clock_call_input P C (retainedAffineMap D E C) S certificate hmodel p₀ p₁ auxiliary
    (retained_call_arguments_analytic D E C P)
    (large_call_admitted_on_argument_room room hargs hchamber)
    (fun x _ => (hp₀ x).symm) (fun x _ => (hp₁ x).symm)
    hreg.1 hreg.2.1 hreg.2.2.1 hauxiliary ordinary
    (fun t _ => ordinary.analyticAt t) (fun x _ => hordinary x)⟩

end Hilbert16.RawPackets
