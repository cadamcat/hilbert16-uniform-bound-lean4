import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedClockConeLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedEndpointBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
/-! # The reciprocal-cut endpoints at zero limiting slope -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}

/-- At zero actual slope both endpoint lengths diverge, while their
second clocks converge to the same fixed cut. The endpoints therefore
require the bounded-second-clock construction.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_zero_slope_endpoint_clocks
    (U : MixedUndampedPreparedSource C V limit 0 rates)
    (admitted : ∀ n, sequence n ∈ K.domain) :
    Tendsto (fun n => mixedReciprocalEndpointLength U.cut
      (C.layout (sequence (V.subsequence n))).1 (C.layout (sequence (V.subsequence n))).2.1)
      atTop atTop ∧
    Tendsto (fun n => mixedReciprocalEndpointDamping U.cut
      (C.layout (sequence (V.subsequence n))).1 (C.layout (sequence (V.subsequence n))).2.1)
      atTop (𝓝 U.cut) := by
  have positive (n : ℕ) := (C.admitted _).mp (admitted (V.subsequence n))
  have hrec : Tendsto (fun n => (C.layout (sequence (V.subsequence n))).1 /
      (C.layout (sequence (V.subsequence n))).2.1) atTop atTop :=
    mixed_zero_ratio_reciprocal
      (fun n => (C.layout (sequence (V.subsequence n))).1)
      (fun n => (C.layout (sequence (V.subsequence n))).2.1)
      (fun n => ⟨(positive n).1,(positive n).2.1⟩) U.ratio_limit
  constructor
  · simpa only [mixedReciprocalEndpointLength,add_comm] using!
      (tendsto_atTop_add_const_left atTop (1 : ℝ) hrec).const_mul_atTop U.cut_positive
  · simpa only [mixedReciprocalEndpointDamping,add_zero,mul_one] using
      (tendsto_const_nhds (x := U.cut)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add U.ratio_limit)

end Hilbert16.RawPackets
