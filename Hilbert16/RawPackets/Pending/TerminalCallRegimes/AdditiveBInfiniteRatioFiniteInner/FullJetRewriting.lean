import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ActualGraphAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.OpenComposition
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.GraphLogCoordinates
/-! # All original independent jets from the exact two-source graph -/

noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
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

/-- The fixed source kernels, independent copies and exact original
composition produce every requested old independent derivative. Only
the actual nonzero state determinant guard is added by differentiation.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
def twoSourceJetRewriting (words : Finset (List (Fin a))) : KernelJetRewriting K words :=
  terminalImplicitKernelRewriting words
    (twoCallGraph C k T hT leftOp Qc.primitive Qr.primitive D.reference rightOp)
    (twoCallGraph_old_domain C k T hT leftOp Qc.primitive Qr.primitive D.reference rightOp)
    (twoCallEquations C k T leftOp Qc.primitive Qr.primitive D.reference)
    (twoCallGraph_finite C k T hT leftOp Qc.primitive Qr.primitive D.reference rightOp)
    (twoCallGraph_calls_admitted C k T hT leftOp Qc.primitive Qr.primitive D.reference rightOp)
    (lastStripExpression C k T Qc.primitive Qr.primitive D.reference rightOp)
    (twoCallGraph_expression_regular C k T hT leftOp Qc.primitive Qr.primitive D.reference rightOp)
    (fun _ hx => twoCallGraph_original_identity C D Qc R Qr working hT leftOp rightOp hleft hright hx)

end Hilbert16.RawPackets.AdditiveBActionNormalization
