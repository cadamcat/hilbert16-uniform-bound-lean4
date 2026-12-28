import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedLastValueExpression
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOrdinaryExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Full finite graph and original jets for the undamped mixed composition -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}
  (U : MixedUndampedPreparedSource C V limit r rates)

def mixedUndampedFullValueGraph (swapped : Bool) (op : Bool → BoundedAnalyticOperation a) :
    RegularGraph a (MixedUndampedGraphExtra a S) :=
  terminalRegularGraphWithin
    (terminalRegularGraphOn (mixedUndampedSourceGraph C U swapped (op true))
      (mixedUndampedCompositeDomain C U op) (mixedUndampedCompositeDomain_open C U op)
      (fun x hx => (mixedUndampedSourceGraph_base C U swapped (op true) x).mpr hx.1))
    {z | (mixedUndampedLastValueExpression C U (op false)).RegularAt z}
    (terminalExpression_regular_open _)
    (fun _ hx => mixedUndampedLastValueExpression_regular C U swapped op hx)

theorem mixedUndampedFullValueGraph_equations (swapped : Bool) (op : Bool → BoundedAnalyticOperation a)
    {z : Space (a+MixedUndampedGraphExtra a S)} (hz : z ∈ (mixedUndampedFullValueGraph C U swapped op).ambient) :
    ∀ j, (mixedUndampedSourceEquations C U swapped (op true) j).RegularAt z ∧
      (mixedUndampedSourceEquations C U swapped (op true) j).eval z =
        (mixedUndampedFullValueGraph C U swapped op).equation z j :=
  mixedUndampedSourceEquations_finite C U swapped (op true) hz.1

theorem mixedUndampedFullValueGraph_calls (swapped : Bool) (op : Bool → BoundedAnalyticOperation a)
    {z : Space (a+MixedUndampedGraphExtra a S)} (hz : z ∈ (mixedUndampedFullValueGraph C U swapped op).ambient) :
    ∀ j, (mixedUndampedSourceCalls C U j).arguments z ∈ (mixedUndampedSourceCalls C U j).primitive.kernel.domain :=
  mixedUndampedSourceCalls_admitted C U swapped (op true) hz.1

theorem mixedUndampedFullValueGraph_old (swapped : Bool) (op : Bool → BoundedAnalyticOperation a) :
    (mixedUndampedFullValueGraph C U swapped op).base ⊆ K.domain := fun _ hx => hx.1.1.1.1

/-- The finite equations and full identity on the original open domain
construct every requested old independent jet. Only the original source
call appears; both endpoints are bounded analytic operations.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
def mixedUndampedImplicitRewriting (swapped : Bool) (F : Bool → MixedFiniteFlowOperation C)
    (whole : U.WholeMiddle) (words : Finset (List (Fin a))) : KernelJetRewriting K words :=
  terminalImplicitKernelRewriting (P := mixedUndampedSourceCalls C U) words
    (mixedUndampedFullValueGraph C U swapped (fun left => (F left).operation))
    (mixedUndampedFullValueGraph_old C U swapped (fun left => (F left).operation))
    (mixedUndampedSourceEquations C U swapped (F true).operation)
    (fun _ hz => mixedUndampedFullValueGraph_equations C U swapped (fun left => (F left).operation) hz)
    (fun _ hz => mixedUndampedFullValueGraph_calls C U swapped (fun left => (F left).operation) hz)
    (mixedUndampedLastValueExpression C U (F false).operation) (fun _ hz => hz.2)
    (fun _ hx => (mixedUndampedLastValueExpression_eval C U swapped (fun left => (F left).operation) hx.1).trans
      (mixed_undamped_composition_domain_original C U F whole hx).2.2)

end Hilbert16.RawPackets
