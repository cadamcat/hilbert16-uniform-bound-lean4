import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdmittedSourceBase
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOrdinaryExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
/-! # Independent analytic room for the first ordinary mixed value -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}
  (U : MixedUndampedPreparedSource C V limit r rates)

/-- Restrict the independent ratio ambient by the actual first ordinary
ball before forming the new source arguments. Source: 10-terminal.tex:890–945;
11-counting.tex:724–778. -/
def mixedUndampedFirstValueGraph (L : BoundedAnalyticOperation a) : RegularGraph a 2 :=
  terminalRegularGraphExpressionsWithin (mixedReciprocalRatioGraph C)
    (fun _ : Fin 1 => mixedUndampedFirstValueExpression C U.cut L)
    (mixedUndampedEntryDomain C U L) (mixedUndampedEntryDomain_open C U L)
    (fun _ hx => hx.1.1)
    (fun _ hx _ => mixedUndampedFirstValueExpression_regular C U.cut L hx.1.1 hx.2)

theorem mixedUndampedFirstValueGraph_equations (L : BoundedAnalyticOperation a)
    {z : Space (a+2)} (hz : z ∈ (mixedUndampedFirstValueGraph C U L).ambient) :
    ∀ j, (mixedReciprocalRatioEquations C j).RegularAt z ∧
      (mixedReciprocalRatioEquations C j).eval z = (mixedUndampedFirstValueGraph C U L).equation z j :=
  fun j => mixedReciprocalRatioEquations_finite C hz.1 j

theorem mixedUndampedFirstValueGraph_anchor_regular (swapped : Bool) (L : BoundedAnalyticOperation a)
    {z : Space (a+2)} (hz : z ∈ (mixedUndampedFirstValueGraph C U L).ambient) :
    ∀ j, (mixedUndampedAnchorExpressions C U.cut swapped L j).RegularAt z :=
  mixedUndampedAnchorExpressions_regular C U.cut swapped L (mem_iInter.mp hz.2 0)

end Hilbert16.RawPackets
