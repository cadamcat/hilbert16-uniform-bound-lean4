import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RealLiftAnchorHistories
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftDifferentiatedCopies
import Hilbert16.Blueprint.RealLiftGrowthCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.Systems
/-! # Copying selected availability trees under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

/-- Preserve the original history type, state selection and next operation.
Every actual finite request, input path, join, anchor and lift is retained.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,101–158. -/
def PacketAvailability.reselectRealLift {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (V : PacketAvailability C plan) :
    PacketAvailability (C.reselectRealLift L hL)
      (fun R => (plan R).reselectRealLift C L hL) :=
  { V with
    History := V.History
    state := fun h => (V.state h).reselectRealLift C L hL
    next := V.next
    requested := V.requested
    compatible := V.compatible
    initial_joins := V.initial_joins
    extension_joins := V.extension_joins
    clock_expression := V.clock_expression
    gap_expressions := V.gap_expressions
    same_path := V.same_path
    anchor := V.anchor
    lifts := V.lifts
    joins := V.joins
    join_collars := V.join_collars
    collar_window := V.collar_window
    through_anchors := packetAvailability_reselect_through_anchors C L hL plan V }

end Hilbert16.Blueprint
