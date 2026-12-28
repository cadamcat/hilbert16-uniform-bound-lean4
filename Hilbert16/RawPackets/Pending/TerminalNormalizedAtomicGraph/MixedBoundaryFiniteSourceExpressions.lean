import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearCallFreePullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryActualNormalization
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSeriesStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSourceLinearPullbackCompatibility
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual independent shifted source arguments as finite expressions in the old coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryFiniteSource D limit)

namespace MixedBoundaryFiniteSource

/-- The full source tuple is computed from the first ordinary operation,
with every old independent coefficient copy retained in the linear map.
Source: 10-terminal.tex:846–945; 11-counting.tex:742–778. -/
def sourceExpressions (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate)
    (j : Fin (MixedIntegerArity D.spec)) : CallFreeTerminalExpression a :=
  linearPullbackTerminal D.referenceLinear
    (mixedSeriesSourceExpressions D.referenceCertificate F.normalization Fin.elim0
      (Function.Embedding.refl _) F.interior.center A (O true).operation j)
    (mixedSeriesSourceExpressions_linearCompatible D.referenceCertificate F.normalization
      (Function.Embedding.refl _) F.interior.center A (O true).operation j)

theorem sourceExpressions_eval (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate)
    {x : Space a} (hL : (C.layout x).1 ≠ 0) :
    terminalExplicitBranch (F.sourceExpressions A O) x = F.seriesArguments A O x := by
  unfold terminalExplicitBranch sourceExpressions
  simp only [linearPullbackTerminal_eval,D.referenceLinear_apply]
  exact mixedSeriesSourceExpressions_eval D.referenceCertificate F.normalization Fin.elim0
    (Function.Embedding.refl _) F.fieldRoom A (O true).operation (D.referencePoint x)
    (by change (D.referenceCertificate.layout (D.referencePoint x)).1 ≠ 0; rw [D.reference_layout]; exact hL)

/-- The only extra finite-expression guard is a bounded cut correction;
it holds on the actual selected tail because the shifted second clock is finite.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
def finiteSourceDomain (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) : Set (Space a) :=
  F.seriesDomain A O ∩ {x | |F.shift A x*(D.arguments x).2.1| < 1}

theorem finiteSourceDomain_open (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) :
    IsOpen (F.finiteSourceDomain A O) := by
  have ha : ContinuousOn (fun x => |F.shift A x*(D.arguments x).2.1|) (F.seriesDomain A O) := by
    intro x hx
    have hl := C.layout.toContinuousLinearMap.analyticAt x
    have hq : AnalyticAt ℝ F.clock x := (analyticAt_fst.comp hl).div_const (c := (F.normalization.scale : ℝ))
    have hp : F.clock x ≠ 0 := (F.normalization.clock_positive ((C.admitted x).mp hx.1).1).ne'
    exact ((analyticAt_const.div hq hp).mul
      ((analyticAt_fst.comp analyticAt_snd).comp (D.arguments_analytic x))).continuousAt.abs.continuousWithinAt
  exact ha.isOpen_inter_preimage (F.seriesDomain_open A O) isOpen_Iio

theorem sourceExpressions_regular (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate)
    {x : Space a} (hx : x ∈ F.finiteSourceDomain A O) :
    ∀ j, (F.sourceExpressions A O j).RegularAt x := by
  have hL : (D.referenceCertificate.layout (D.referencePoint x)).1 ≠ 0 := by
    rw [D.reference_layout]
    exact ((C.admitted x).mp hx.1.1).1.ne'
  have hq : F.normalization.clock (D.referenceCertificate.layout (D.referencePoint x)).1 ≠ 0 := by
    rw [D.reference_layout]
    exact (F.normalization.clock_positive ((C.admitted x).mp hx.1.1).1).ne'
  have hs : |(A/F.normalization.clock (D.referenceCertificate.layout (D.referencePoint x)).1)*
      (D.referenceCertificate.layout (D.referencePoint x)).2.1| < 1 := by
    rw [D.reference_layout]
    exact hx.2
  intro j
  apply (linearPullbackTerminal_regular _ _ _ _).mpr
  rw [D.referenceLinear_apply]
  exact mixedSeriesStateExpressions_regular D.referenceCertificate F.normalization Fin.elim0
    (Function.Embedding.refl _) F.interior.center A _ (D.referencePoint x) hq
      (mixedSeriesFirstValueExpression_regular D.referenceCertificate F.normalization Fin.elim0
        (Function.Embedding.refl _) A (O true).operation (D.referencePoint x) hL hq hs hx.1.2.1.1.2) j

end MixedBoundaryFiniteSource
end Hilbert16.RawPackets
