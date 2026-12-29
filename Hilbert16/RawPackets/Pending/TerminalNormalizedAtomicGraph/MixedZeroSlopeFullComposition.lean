import Hilbert16.Blueprint.Controls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullIdentity
/-! # Actual seven-stage composition on the same three source libraries -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

def FullComposition : Prop :=
  O.EndpointSeries ∧ IsOpen O.fullDomain ∧ AnalyticOnNhd ℝ O.fullTransfer O.fullDomain ∧
  (∀ x ∈ O.fullDomain,
    O.fullFirstValue x = K.solution x (mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) ∧
    O.fullMiddleArguments x = mixedUndampedMiddleArguments (S := S) C U.cut x ∧
    O.fullMiddleValue x = K.solution x (1-mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1) ∧
    O.fullRightArguments x = mixedUndampedEndpointArguments C U.cut false x ∧
    O.fullTransfer x = K.transfer x) ∧
  (∀ word x, x ∈ O.fullDomain →
    independentJet word O.fullTransfer x = independentJet word K.transfer x) ∧
  ∀ n, D.originalPoint (T.subsequence (O.subsequence n)) ∈ O.fullDomain

/-- The same actual subsequence supplies every successive guard of the
full seven-stage formula. All three source rooms and four ordinary
operations are retained, along with both independent endpoint series.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem full_composition (series : O.EndpointSeries) (whole : U.WholeMiddle) : O.FullComposition := by
  refine ⟨series,O.fullDomain_open,O.fullTransfer_analytic,?_,
    fun word _ hx => O.full_old_jets series whole word hx,?_⟩
  · intro x hx
    have hid := O.fullDomain_original series whole hx
    exact ⟨O.fullFirstValue_original series hx.1.1,hid.1,
      O.fullMiddleValue_original series whole hx.1,hid.2⟩
  · intro n
    exact O.fullDomain_admitted series whole
      ⟨D.selection.admitted _,(D.middle_admitted _).1⟩ (D.middle_admitted _).2
      (fun outer => (series.2.1 n outer).1)

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
