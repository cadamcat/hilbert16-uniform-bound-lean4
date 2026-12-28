import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CorrectedStrips
import Hilbert16.CleanRoom.Calculus.EnteringCorrectionReads
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # The two-column correction of a frame trial

A correction of the ordinary strip keeps the chart's trial at the
complex target when it keeps its value and the requested real jets
there. The new ordinary range and the same free ray serve the corrected
test, including its second real column.
Source: `04-calculus.tex:46–77,101–127,663–709,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ContDiff Topology

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁}
  {ι : Type} {A : ControlledPacketTests F b₁ R ι} {near near' : Set (ComplexSpace n)} {order : ℕ}

/-- A common radius about the former compact range pays the ordinary
fit of every uniformly small correction. -/
theorem FrameTrials.correction_room (X : FrameTrials C near order A) (opened : IsOpen near') (fit : X.box ⊆ near') :
    ∃ margin : ℝ, 0 < margin ∧ ∃ room : Set (ComplexSpace n),
      IsCompact room ∧ room ⊆ near' ∧ ∀ (ψ : StripCorrections n ι) (narrow : X.tests.width ≤ 1),
        (∀ i, ψ.size i ≤ margin) → ∀ i,
          MapsTo ((correctedStrips X.tests ψ narrow).value i) (interpolationStrip X.tests.width) room :=
  X.tests.correction_room X.box_compact X.range opened fit

/-- The corrected strips still form trials of the same chart over the
same reference points. Their higher derivatives remain slow after the
trial starts by the common bound on the correction at its centre. -/
def FrameTrials.corrected (X : FrameTrials C near order A) (ψ : StripCorrections n ι) (narrow : X.tests.width ≤ 1)
    (small : ∃ μ : VanishingModulus, ∀ i, ψ.size i ≤ μ.value (ψ.centre i))
    {box : Set (ComplexSpace n)} (compact : IsCompact box) (inside : box ⊆ near')
    (range : ∀ i, MapsTo ((correctedStrips X.tests ψ narrow).value i) (interpolationStrip X.tests.width) box)
    (ordinary : ∀ x ∈ box, (fun j => (x j).re) ∈ C.ordinaryDomain)
    (jets : ∀ i a, a ≤ order → ∀ j,
      realJet a (fun t => ((correctedStrips X.tests ψ narrow).reference i t j : ℂ)) (X.point i).re =
        realJet a (fun t => (X.tests.reference i t j : ℂ)) (X.point i).re) :
    FrameTrials C near' order A := by
  let O := correctedStrips X.tests ψ narrow
  have room (i : ι) (t : ℝ) (past : X.start i < t) :
      freePathInput (A.test i).path (O.reference i) t ∈ C.realDomain :=
    X.tests.corrected_real_room ψ narrow range ordinary (X.real_room i t past)
  refine {
    tests := O
    box := box
    box_compact := compact
    box_near := inside
    range := range
    sign := X.sign
    band := X.band
    point := X.point
    usable := X.usable
    upward := X.upward
    start := X.start
    start_before := X.start_before
    start_after := X.start_after
    tests_started := X.tests_started
    slow := slowAfter_correctedStrips narrow X.slow small
    real_room := room
    background_jets := ?_ }
  intro i l a ha
  have cut := (X.start_after i).trans_lt (X.start_before i)
  exact (X.tests.background_jets_eq O cut (room i _ (X.start_before i)) (jets i) l a ha).trans
    (X.background_jets i l a ha)

#print axioms FrameTrials.correction_room
#print axioms FrameTrials.corrected

end Hilbert16.CleanRoom
