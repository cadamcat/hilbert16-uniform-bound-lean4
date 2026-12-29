import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.DerivativeLaw
import Hilbert16.CleanRoom.SolveScalarNear
import Hilbert16.CleanRoom.OrdinaryPull
import Hilbert16.CleanRoom.TrackingChange
/-! # The square of a completed prefix followed by a response

The moving coordinates of a completed prefix are the ordinary coordinates and
the added free coordinates of its final chart. A response of that chart moves
the ordinary coordinates and holds every free coordinate of the chart fixed.
In the composed calculation the added free coordinates of the prefix move as
well. Its square is the square of the prefix after a map which keeps these
coordinates and moves the ordinary ones by the square of the response plus a
term in the added free coordinates. The inverse Jacobian of the composed square
has a power bound when both squares have one and the response moves its physical
output by a power of the scale in its added free coordinates.
Source: `05-elimination.tex:84–98,495–526,793–816`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Layout

variable {X I E : Endpoint source} {C : Segment X I E} {r : ℕ} (L : Layout C 0 r)

/-- A moving coordinate of the layout which is an ordinary coordinate of the chart. -/
def OrdinaryRow (i : Fin (X.n+0)) : Prop := (L.perm (Fin.castAdd X.k i)).val < E.n

instance (i : Fin (X.n+0)) : Decidable (L.OrdinaryRow i) := Nat.decLt _ _

end Layout

section composed

variable {X I E I' D J : Endpoint source}
  {C : Segment X I E} {S : Segment E I' D} {V : Segment X J D} {r r' r'' : ℕ}
  (L : Layout C 0 r) (L' : Layout S 0 r') (M : Layout V 0 r'')

variable {L L' M}

end composed

end Hilbert16.CleanRoom
