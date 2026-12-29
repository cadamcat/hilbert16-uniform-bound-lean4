import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
/-! # The original normalized endpoint paths solve their actual integer fields -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}

/-- Original coefficient bounds and the actual old initial state give
an endpoint box without reference numerical admission. -/
theorem MixedBoundaryLargeEndpointData.endpoint_box (T : MixedBoundaryLargeEndpointData F)
    (n : ℕ) (left : Bool) :
    let x := sequence (F.index (T.selection.subsequence n))
    let y := F.actualEndpointArguments left x
    D.referenceCertificate.layout y ∈ mixedFiniteParameterBox D.spec
      (D.referenceCertificate.layout y).1 (D.referenceCertificate.layout y).2.1 C.amplitude T.bound C.parameterSlack := by
  let x := sequence (F.index (T.selection.subsequence n))
  have hp := D.arguments_positive (T.selection.admitted n)
  have hδ : F.shift x ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds F.cut _ _ F.cut_positive.le hp.1 hp.2).1,
      (T.middle_admitted n).1.2.le.trans (by norm_num)⟩
  have h := F.endpoint_box left (T.selection.admitted n) hδ _ T.bound ((T.paths n left 0 (by norm_num)).1)
  simpa only [MixedBoundaryLargeSource.actualEndpointArguments,F.endpoint_layout,mixedFiniteEndpointParameters] using h

theorem MixedBoundaryLargeEndpointData.endpointLength_positive (T : MixedBoundaryLargeEndpointData F)
    (n : ℕ) (left : Bool) :
    0 < (D.referenceCertificate.layout (F.actualEndpointArguments left
      (sequence (F.index (T.selection.subsequence n))))).1 := by
  rw [MixedBoundaryLargeSource.actualEndpointArguments,F.endpoint_layout]
  apply mul_pos (D.arguments_positive (T.selection.admitted n)).1
  exact add_pos (div_pos F.cut_positive (D.arguments_positive (T.selection.admitted n)).1)
    (div_pos F.cut_positive (D.arguments_positive (T.selection.admitted n)).2)

end Hilbert16.RawPackets
