import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBroadBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
/-! # Actual endpoint paths solve the constructed independent gauge fields -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

theorem MixedZeroSlopeEndpointData.endpoint_box (D : MixedZeroSlopeEndpointData U)
    (n : ℕ) (left : Bool) :
    let x := sequence (V.subsequence (D.selection.subsequence n))
    let y := mixedUndampedEndpointArguments C U.cut left x
    C.layout y ∈ mixedFiniteParameterBox S (C.layout y).1 (C.layout y).2.1
      C.amplitude D.bound C.parameterSlack := by
  let x := sequence (V.subsequence (D.selection.subsequence n))
  let δ := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
  have had := (C.admitted x).mp (D.selection.admitted n)
  have hδ : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨(mixedReciprocalCut_bounds U.cut _ _ U.cut_positive.le had.1 had.2.1).1,
      (D.middle_admitted n).1.le.trans (by norm_num)⟩
  exact mixed_endpoint_extended_box_mem C δ left x (D.selection.admitted n) hδ _ D.bound _ _
    ((D.paths n left 0 (by norm_num)).1)
    (by rw [mixedUndampedEndpointArguments,mixedDampedEndpointArguments,mixedEndpointArguments_layout]; exact le_rfl)
    (by rw [mixedUndampedEndpointArguments,mixedDampedEndpointArguments,mixedEndpointArguments_layout]; exact le_rfl)

end Hilbert16.RawPackets
