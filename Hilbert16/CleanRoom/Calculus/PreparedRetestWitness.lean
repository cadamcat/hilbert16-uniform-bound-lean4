import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # A retested packet with its prepared singleton records -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.Refinement Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}

/-- One retested packet carries the original test, its selected
anchor regime, and the prepared and legacy singleton records.
Source: `04-calculus.tex:1107–1144` and `05-elimination.tex:233–262`. -/
structure PreparedTested (flag : Tag = FlagLift F) (e : Presented Tag C)
    (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount) : Type 1 where
  tested : Joint.Tested (P := P) (A := A) flag e S free
  regime : PacketRegimeWitness tested.2.2.val
  rebuilt : Joint.Rebuilt (P := P) (A := A) flag e S free tested.2.1 regime
  offset : ℕ
  point_eq : ∀ q, regime.point q = point S (q + offset)
  scale_eq : ∀ q, regime.flag.scale q = S.flag.sequence.scale (q + offset)
  hit : ∀ q, project S free (regime.point q) = A.point (S.subsequence (q + offset))
  recorded : JointGrowth.Recorded tested.2.2.val (fun _ : Fin 1 => tested.2.2.val)
  prepared : ReserveDraft.PreparedRecorded tested.2.2.val (fun _ : Fin 1 => tested.2.2.val)

/-- The given presentation admits a prepared test on every eligible
saturation of the given root. -/
def PreparedEligible (flag : Tag = FlagLift F) (e : Presented Tag C) : Prop :=
  ∀ (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount),
    P.Positive → FloorPlan.eligible S free → Nonempty (PreparedTested (P := P) (A := A) flag e S free)

end Hilbert16.CleanRoom.Joint
