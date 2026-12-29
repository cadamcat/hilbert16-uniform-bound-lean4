import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.SolveScalarNear
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.RoomAcross
/-! # Power balls about corrected hits on the slice of a chosen family

The room of the lower layout across the free inputs outside a chosen family
gives, at each earlier chart, a power ball about the transported hit on the
slice where only the chosen free inputs are held; projection of the retained
slice of the lift then gives the projected room of the comparisons, as the
bounds do on the slice of the whole family.
Source: `05-elimination.tex:96–98,233–245,387–400,425–435,495–506`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

namespace LiftRequest

variable {E : Endpoint source} {R : LiftRequest X I L} {V : Segment X I E} {ρ : ℕ → ℝ}
  {time : ℕ → ℕ} {l : ℕ}

/-- The room of the lower layout of a lift across the free inputs outside a
chosen family of the base, at a width on the lower indices and a power. -/
class LowerRoomAcross (R : LiftRequest X I L) {kF : ℕ} (fr : Fin kF → Fin X.k) (w : ℕ → ℝ) (π : ℕ) :
    Prop where
  room : L.RoomAcross (fun j => Fin.cast R.center.2.1 (fr j)) w π

end LiftRequest

namespace CommonInputs

variable {W : Endpoint source} (p : CommonInputs J W 1) {j : Fin W.n}

end CommonInputs

namespace LiftRequest

variable (R : LiftRequest X I L)

end LiftRequest

end Hilbert16.CleanRoom
