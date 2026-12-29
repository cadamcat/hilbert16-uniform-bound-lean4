import Hilbert16.Blueprint.Kernels
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalProfileDecay
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
/-! # The actual undamped source is fixed before its reciprocal cut -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

/-- The already selected actual state center is retained literally. Its
source and all numerical radii are chosen before the single fixed cut. -/
structure MixedUndampedPreparedSource {sequence : ℕ → Space a}
    (V : MixedUndampedInteriorCenter C sequence) (limit : Space a)
    (r : ℝ) (rates : MixedUndampedSlopeData S r) where
  parameter_bound : ‖(C.layout limit).2.2.2.2.2-S.parameterCenter‖ ≤ C.parameterSlack
  source : MixedUndampedMiddleSource
    (mixedUndampedRecenteredSpec S r rates V.center V.center_room
      (C.layout limit).2.2.2.2.2 C.parameterSlack C.parameterSlack_small parameter_bound)
  cut : ℝ
  cut_positive : 0 < cut
  profiles : ∀ᶠ n in atTop,
    let x := sequence (V.subsequence n)
    let s := mixedReciprocalCut cut (C.layout x).1 (C.layout x).2.1
    ‖mixedProfiles S.left (C.layout x).1 (C.layout x).2.1 s (C.layout x).2.2.1‖ < source.room.amp/2 ∧
    ‖mixedProfiles S.right (C.layout x).1 (C.layout x).2.1 s (C.layout x).2.2.2.1‖ < source.room.amp/2
  middle_states : ∀ᶠ n in atTop,
    let x := sequence (V.subsequence n)
    let s := mixedReciprocalCut cut (C.layout x).1 (C.layout x).2.1
    0 ≤ s ∧ s < 1/2 ∧ ∀ t ∈ Icc s (1-s), |K.solution x t-V.center| < source.room.inRad/2
  parameter_converges : Tendsto (fun n => (C.layout (sequence (V.subsequence n))).2.2.2.2.2)
    atTop (𝓝 (C.layout limit).2.2.2.2.2)
  parameter_margin : ∀ᶠ n in atTop,
    ‖(C.layout (sequence (V.subsequence n))).2.2.2.2.2-(C.layout limit).2.2.2.2.2‖ < source.room.pSlack/2
  ratio_limit : Tendsto (fun n => (C.layout (sequence (V.subsequence n))).2.1/
    (C.layout (sequence (V.subsequence n))).1) atTop (𝓝 r)
  middle_length_large : Tendsto (fun n => mixedReciprocalMiddleLength cut
    (C.layout (sequence (V.subsequence n))).1 (C.layout (sequence (V.subsequence n))).2.1) atTop atTop
  middle_second_large : Tendsto (fun n => mixedReciprocalMiddleDamping cut
    (C.layout (sequence (V.subsequence n))).1 (C.layout (sequence (V.subsequence n))).2.1) atTop atTop

end Hilbert16.RawPackets
