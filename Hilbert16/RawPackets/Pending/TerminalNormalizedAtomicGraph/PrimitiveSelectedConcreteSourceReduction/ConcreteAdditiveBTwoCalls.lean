import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.FullJetRewriting
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.TwoCallGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Concrete plans on the two finite-inner source calls

The central and right calls keep the concrete plans of their libraries.
The jet rewriting uses that same call family.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {S : AdditiveBSpec}

theorem twoCallFamily_concretePlanSources
    (pc : AdmittedPrimitive (bDim S)) (pr : AdmittedPrimitive (segmentCount S))
    (hc : PrimitiveLibraryConcretePlanSources pc.library)
    (hr : PrimitiveLibraryConcretePlanSources pr.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (twoCallFamily (a := a) (S := S) pc pr j).primitive.library := by
  intro j
  fin_cases j
  · exact hc
  · exact hr

theorem twoCallFamily_forwardPlanSources
    (pc : AdmittedPrimitive (bDim S)) (pr : AdmittedPrimitive (segmentCount S))
    (hc : PrimitiveLibraryForwardPlanSources pc.library)
    (hr : PrimitiveLibraryForwardPlanSources pr.library) :
    ∀ j, PrimitiveLibraryForwardPlanSources
      (twoCallFamily (a := a) (S := S) pc pr j).primitive.library := by
  intro j
  fin_cases j
  · exact hc
  · exact hr

variable {K : ScalarKernel a} (C : AdditiveBCertificate K S)
  {xseq : ℕ → Space a} (D : InfiniteRatioCenterData C xseq) (Qc : ResidualSourceKernel D.spec)
  {χ : Space S.slow.count} {η : Space S.ordinaryDimension} {δ M : ℝ}
  (R : SegmentFieldRoom S D.reference χ η δ M) (Qr : SegmentKernel R)
  (working : (PrimitiveCertificate.additiveB S C).WorkingRoom)
  (k : ℕ) (T : ℝ) (hT : 0 < T) (leftOp rightOp : BoundedAnalyticOperation (segmentCount S))
  (hleft : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
    segmentPoint C y 0 u T ∈ Metric.ball leftOp.center leftOp.radius →
    leftOp.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))
  (hright : ∀ y ∈ K.domain, ∀ u : ℝ, 0 ≤ u → u + T ≤ additiveBActionLength C y →
    segmentPoint C y 0 u T ∈ Metric.ball rightOp.center rightOp.radius →
    rightOp.value (segmentPoint C y 0 u T) = additiveBActionState C y (u + T))

theorem twoSourceJetRewriting_concretePlanSources (words : Finset (List (Fin a)))
    (hc : PrimitiveLibraryConcretePlanSources Qc.library)
    (hr : PrimitiveLibraryConcretePlanSources Qr.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      ((twoSourceJetRewriting C D Qc R Qr working k T hT leftOp rightOp hleft hright words).call j).primitive.library :=
  twoCallFamily_concretePlanSources (a := a) Qc.primitive Qr.primitive hc hr

theorem twoSourceJetRewriting_forwardPlanSources (words : Finset (List (Fin a)))
    (hc : PrimitiveLibraryForwardPlanSources Qc.library)
    (hr : PrimitiveLibraryForwardPlanSources Qr.library) :
    ∀ j, PrimitiveLibraryForwardPlanSources
      ((twoSourceJetRewriting C D Qc R Qr working k T hT leftOp rightOp hleft hright words).call j).primitive.library :=
  twoCallFamily_forwardPlanSources (a := a) Qc.primitive Qr.primitive hc hr

end Hilbert16.RawPackets.AdditiveBActionNormalization
