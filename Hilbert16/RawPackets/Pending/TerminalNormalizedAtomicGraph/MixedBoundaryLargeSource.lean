import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryActualNormalization
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # A recentered source for divergent shifted mixed clocks -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a}

abbrev mixedBoundaryLargeSpec (D : MixedBoundaryClockData C sequence) (limit : Space a)
    (V : MixedUndampedInteriorCenter C (sequence ∘ D.subsequence))
    (bound : ‖(C.layout limit).2.2.2.2.2-S.parameterCenter‖ ≤ C.parameterSlack) : MixedSpec :=
  mixedUndampedRecenteredSpec D.spec 0 D.zero_rates V.center V.center_room
    (C.layout limit).2.2.2.2.2 C.parameterSlack C.parameterSlack_small bound

/-- The source is chosen at an actual OLD interior state center before
one fixed reciprocal cut. Its profiles and whole middle trajectory have
half-margins in that SAME source. Source: 10-terminal.tex:890–945,973–1029. -/
structure MixedBoundaryLargeSource (D : MixedBoundaryClockData C sequence) (limit : Space a) where
  interior : MixedUndampedInteriorCenter C (sequence ∘ D.subsequence)
  parameter_bound : ‖(C.layout limit).2.2.2.2.2-S.parameterCenter‖ ≤ C.parameterSlack
  source : MixedUndampedMiddleSource (mixedBoundaryLargeSpec D limit interior parameter_bound)
  cut : ℝ
  cut_positive : 0 < cut
  profiles : ∀ᶠ n in atTop,
    let x := sequence (D.subsequence (interior.subsequence n))
    let p := D.arguments x
    let δ := mixedReciprocalCut cut p.1 p.2.1
    ‖mixedProfiles D.spec.left p.1 p.2.1 δ p.2.2.1‖ < source.room.amp/2 ∧
    ‖mixedProfiles D.spec.right p.1 p.2.1 δ p.2.2.2.1‖ < source.room.amp/2
  middle_states : ∀ᶠ n in atTop,
    let x := sequence (D.subsequence (interior.subsequence n))
    let p := D.arguments x
    let δ := mixedReciprocalCut cut p.1 p.2.1
    0 ≤ δ ∧ δ < 1/2 ∧ ∀ t ∈ Icc δ (1-δ), |K.solution x t-interior.center| < source.room.inRad/2
  parameter_converges : Tendsto
    (fun n => (C.layout (sequence (D.subsequence (interior.subsequence n)))).2.2.2.2.2)
    atTop (𝓝 (C.layout limit).2.2.2.2.2)
  parameter_margin : ∀ᶠ n in atTop,
    ‖(C.layout (sequence (D.subsequence (interior.subsequence n)))).2.2.2.2.2-
      (C.layout limit).2.2.2.2.2‖ < source.room.pSlack/2
  ratio_limit : Tendsto (fun n =>
    (D.arguments (sequence (D.subsequence (interior.subsequence n)))).2.1/
      (D.arguments (sequence (D.subsequence (interior.subsequence n)))).1) atTop (𝓝 0)
  middle_length_large : Tendsto (fun n =>
    let p := D.arguments (sequence (D.subsequence (interior.subsequence n)))
    mixedReciprocalMiddleLength cut p.1 p.2.1) atTop atTop
  middle_second_large : Tendsto (fun n =>
    let p := D.arguments (sequence (D.subsequence (interior.subsequence n)))
    mixedReciprocalMiddleDamping cut p.1 p.2.1) atTop atTop

namespace MixedBoundaryLargeSource

variable {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

def index (n : ℕ) : ℕ := D.subsequence (F.interior.subsequence n)

theorem index_strictMono : StrictMono F.index := D.strictMono.comp F.interior.strictMono

def shift (x : Space a) : ℝ := mixedReciprocalCut F.cut (D.arguments x).1 (D.arguments x).2.1

def arguments (x : Space a) : MixedPoint D.spec :=
  (mixedEquiv _ _ _).symm
    (mixedReciprocalMiddleLength F.cut (D.arguments x).1 (D.arguments x).2.1,
      mixedReciprocalMiddleDamping F.cut (D.arguments x).1 (D.arguments x).2.1,
      mixedProfiles D.spec.left (D.arguments x).1 (D.arguments x).2.1 (F.shift x) (D.arguments x).2.2.1,
      mixedProfiles D.spec.right (D.arguments x).1 (D.arguments x).2.1 (F.shift x) (D.arguments x).2.2.2.1,
      K.solution x (F.shift x),(D.arguments x).2.2.2.2.2)

end MixedBoundaryLargeSource
end Hilbert16.RawPackets
