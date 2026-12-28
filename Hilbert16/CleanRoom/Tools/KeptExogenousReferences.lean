import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ExogenousReferenceAlignment
/-! # Exact exogenous values from the kept reference anchors

The entire earlier anchor is retained by an exact-hit regular
calculation without a reference adjustment. In particular every
exogenous coordinate keeps its prescribed reference value.
Source: `05-elimination.tex:84–98,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} {L : Layout C e r}

/-- A member whose actual earlier references are kept also keeps
all its exogenous inputs exactly at those references. -/
theorem exogenous_kept_of_anchors (kept : I.AnchorsKept E C.earlier) : L.ExogenousAnchorsKept := by
  filter_upwards [kept] with a eq i
  exact congrFun eq (L.exogenous i)

#print axioms exogenous_kept_of_anchors

end Hilbert16.CleanRoom.Layout
