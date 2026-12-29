import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullIdentity
/-! # Full independent composition on the same actual sources and sequence -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData

def FullComposition : Prop :=
  O.EndpointSeries ∧ IsOpen O.fullDomain ∧ AnalyticOnNhd ℝ O.fullTransfer O.fullDomain ∧
  (∀ x ∈ O.fullDomain,
    O.fullFirstValue x = K.solution x (F.shift x) ∧
    O.fullMiddleArguments x = F.arguments x ∧
    O.fullMiddleValue x = K.solution x (1-F.shift x) ∧
    O.fullRightArguments x = F.actualEndpointArguments false x ∧
    O.fullTransfer x = K.transfer x) ∧
  (∀ word x, x ∈ O.fullDomain →
    independentJet word O.fullTransfer x = independentJet word K.transfer x) ∧
  ∀ n, T.originalPoint (B.subsequence (O.subsequence n)) ∈ O.fullDomain

/-- Both endpoint series and the absolute central source construct one
open full composition containing the actual common sequence. Every old
independent jet is retained on the same three source libraries.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem full_composition (series : O.EndpointSeries) (whole : F.WholeMiddle) : O.FullComposition := by
  refine ⟨series,O.fullDomain_open,O.fullTransfer_analytic,?_,
    fun word _ hx => O.full_old_jets series whole word hx,?_⟩
  · intro x hx
    have hid := O.fullDomain_original series whole hx
    exact ⟨O.fullFirstValue_original series hx.1.1,hid.1,
      O.fullMiddleValue_original series whole hx.1,hid.2⟩
  · intro n
    exact O.fullDomain_admitted series whole
      (T.middle_admitted _).1 (T.middle_admitted _).2
      (fun outer => (series.2.1 n outer).1)

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
