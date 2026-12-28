import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearCallFreePullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteActualComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The normalized independent boundary coordinates are linear in all old arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} (D : MixedBoundaryClockData C sequence)

namespace MixedBoundaryClockData

def argumentLinear : Space a →L[ℝ] MixedFiniteParameters D.spec :=
  let L := (ContinuousLinearMap.fst ℝ ℝ _).comp C.layout.toContinuousLinearMap
  let tail := (ContinuousLinearMap.snd ℝ ℝ _).comp C.layout.toContinuousLinearMap
  L.prod (((D.sign : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ _).comp tail-(D.root : ℝ) • L)).prod
    ((ContinuousLinearMap.snd ℝ ℝ _).comp tail))

theorem argumentLinear_apply (x : Space a) : D.argumentLinear x = D.arguments x := rfl

/-- The actual normalized tuple is a linear image of EVERY old independent
coordinate, including all state and coefficient copies. No numerical kernel
or domain is identified by this equality. Source: 10-terminal.tex:846–945. -/
def referenceLinear : Space a →L[ℝ] MixedPoint D.spec :=
  D.referenceCertificate.layout.symm.toContinuousLinearMap.comp D.argumentLinear

theorem referenceLinear_apply (x : Space a) : D.referenceLinear x = D.referencePoint x := rfl

end MixedBoundaryClockData
end Hilbert16.RawPackets
