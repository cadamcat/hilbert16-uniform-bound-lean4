import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualIdentity
/-! # Actual stable action sources fixed before an initial fast cut -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- The residual source retains the full old action forcing, with an
independent ordinary shift and all slow coordinates independent. -/
theorem additiveAActionResidualField_real {S : AdditiveASpec}
    {center : Space (S.ordinaryDimension + S.slow.count + 2)}
    (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
    (ξ : Space (S.ordinaryDimension + S.slow.count + 2)) (θ t v : ℝ)
    (hx : complexify (stableSlowArgument (stableResidualParameter ξ θ) t v) ∈ B.field.domain) :
    B.field.realValue (stableSlowArgument (stableResidualParameter ξ θ) t v) =
      (1 - θ) * slowRealActionForcing (additiveAActionReverse S)
        (fun j => (S.slow.exponent j : ℝ)) (additiveAActionOrderedField S)
        (stableSlowArgument ξ (θ + (1 - θ) * t) v) := by
  have hsource := B.source_domain hx
  change stableResidualArgument (complexify (stableSlowArgument (stableResidualParameter ξ θ) t v)) ∈
    b.field.domain at hsource
  rw [stableResidualArgument_complexify, stableResidualArgument_real_slow] at hsource
  rw [B.real_field ξ θ t v hx]
  change (1 - θ) * b.field.realValue (stableSlowArgument ξ (θ + (1 - θ) * t) v) = _
  rw [b.realValue _ hsource]

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

end Hilbert16.RawPackets
