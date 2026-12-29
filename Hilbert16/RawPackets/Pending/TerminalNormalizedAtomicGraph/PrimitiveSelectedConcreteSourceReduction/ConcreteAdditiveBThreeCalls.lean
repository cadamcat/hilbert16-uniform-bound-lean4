import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.FullJetRewriting
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # Concrete plans on the three additive inner calls

The left, central, and right calls keep the concrete plans of their
libraries. The full jet rewriting uses that same call family.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (c T w : ℝ) (A B : BoundedAnalyticOperation (segmentCount S))
  (Pl : AdmittedPrimitive (segmentCount S)) (Pc : AdmittedPrimitive (bDim S))
  (Pr : AdmittedPrimitive (segmentCount S)) (hc : 1 < c) (hT : 0 < T)
  (hid : ∀ x ∈ fivePieceDomain C c T w A B Pl.kernel Pc.kernel Pr.kernel,
    K.transfer x = fivePieceTransfer C c T w A B Pl.kernel.transfer Pc.kernel.transfer
      Pr.kernel.transfer x)
  (words : Finset (List (Fin a)))

theorem largeInnerThreeCallFamily_forwardPlanSources
    (hl : PrimitiveLibraryForwardPlanSources Pl.library)
    (hm : PrimitiveLibraryForwardPlanSources Pc.library)
    (hr : PrimitiveLibraryForwardPlanSources Pr.library) :
    ∀ j, PrimitiveLibraryForwardPlanSources
      (largeInnerThreeCallFamily (a := a) Pl Pc Pr j).primitive.library := by
  intro j
  fin_cases j
  · exact hl
  · exact hm
  · exact hr

theorem largeInnerFullJetRewriting_forwardPlanSources
    (hl : PrimitiveLibraryForwardPlanSources Pl.library)
    (hm : PrimitiveLibraryForwardPlanSources Pc.library)
    (hr : PrimitiveLibraryForwardPlanSources Pr.library) :
    ∀ j, PrimitiveLibraryForwardPlanSources
      ((largeInnerFullJetRewriting C c T w A B Pl Pc Pr hc hT hid words).call j).primitive.library :=
  largeInnerThreeCallFamily_forwardPlanSources Pl Pc Pr hl hm hr

end Hilbert16.RawPackets.AdditiveBActionNormalization
