import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealLiftAnchorCopies
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftDifferentiatedCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.Systems
/-! # Original anchor histories with a reselected real lift -/

noncomputable section

namespace Hilbert16.Blueprint

/-- Read an independent anchor family at the original targets: the subsequence,
the family members and the evaluations are unchanged, and the target data enter
only through their point, lift and first band.
Formal detail (no source line, bookkeeping). -/
private def independentAnchorTests_toOriginalRealLift {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTargets (C.reselectRealLift L hL) R}
    {expressions : List (RateExpression m)}
    (I : IndependentAnchorTests (T.toOriginalRealLift C L hL) expressions) :
    IndependentAnchorTests T expressions where
  subsequence := I.subsequence
  strictMono := I.strictMono
  family := I.family
  evaluation := fun q => (I.evaluation q).reselectRealLift C L hL
  comparisons := I.comparisons
  coverage := I.coverage
  anchor_input := I.anchor_input
  anchor_room := I.anchor_room
  anchor_lift := I.anchor_lift
  anchors_far := I.anchors_far
  threshold_clockFree := I.threshold_clockFree

/-- Apply the old supply to the inverse-mapped target and transport its SAME
anchor family and history sequence. The target roundtrip keeps all data fields;
only lift certificates differ. No new family or source tail is selected.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,704–794. -/
theorem packetAvailability_reselect_through_anchors {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (V : PacketAvailability C plan) (R : PacketRequest m n k b)
    (T : PacketTargets (C.reselectRealLift L hL) (plan R).working) :
    ∃ I : IndependentAnchorTests T (plan R).comparisons,
      ∃ history : ℕ → V.History, ∀ q,
        (V.state (history q)).request = (plan R).working ∧
        HEq ((V.state (history q)).family.test ()) (I.family.test q) ∧
        ((V.state (history q)).evaluation ()).lift = (I.evaluation q).lift := by
  obtain ⟨I, history, hhistory⟩ := V.through_anchors R (T.toOriginalRealLift C L hL)
  exact ⟨independentAnchorTests_toOriginalRealLift C L hL I, history, hhistory⟩

end Hilbert16.Blueprint
