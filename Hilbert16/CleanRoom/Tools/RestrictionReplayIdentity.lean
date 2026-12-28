import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.RestrictionPlain
/-! # The unmodified lower start in exact elimination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y J E : Endpoint source}

/-- When the lower assertion uses its unchanged start, neither
retesting nor a new placement of the restriction prefix is needed. -/
theorem exact_prepend_identity_start (B : Segment X X Y) (S : Segment Y J E)
    (pb : B.Plain) (hb : B.Hits) (hs : S.Hits)
    (initial : ∃ _ : Y = J, HEq S.retention (Retention.identity Y) ∧ S.clock = id)
    (first : ∀ j c, B.changes[j]? = some c → B.validChange j c)
    (second : ∀ j c, S.changes[j]? = some c → S.validChange j c)
    (dim : Y.n ≤ X.n) (dim' : E.n ≤ Y.n) (i : Fin (X.d + 1))
    (zero : (E.slots (S.outputSlot (B.outputSlot i hb.slots) hs.slots)).core.tree.array.IsZero) :
    ExactOutput X i := by
  obtain ⟨rfl, same, clock⟩ := initial
  exact exact_prepend_plain B S pb ⟨eq_of_heq same,clock⟩ hb hs first second dim dim' i zero

#print axioms exact_prepend_identity_start

end Hilbert16.CleanRoom.Segment
