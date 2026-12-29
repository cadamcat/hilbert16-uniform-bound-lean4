import Hilbert16.CleanRoom.Calculus.PositiveCappedTerminalFamily
import Hilbert16.CleanRoom.Calculus.TerminalTrackedRead
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Calculus.TerminalRawGrowthClock
import Hilbert16.CleanRoom.Calculus.TerminalPrefixReindex
import Hilbert16.CleanRoom.Calculus.TerminalInnerProxiesClock
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
/-! # The terminal read at a selected answer

The numerical length of the last comparison is chosen with the answer.
A tracked family then takes a tail on which the later answer serves, and
the capped comparison takes a further tail on the same marked paths.
Source: `03-separation.tex:91–112,142–172,1118–1147,1335–1427`;
`04-calculus.tex:34–77,95–158,223–241`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {D : PacketData C} {ell : Space m}

theorem TerminalReadsOn.of_tail {S : ControlledHistoryFamily D R} {anchor : ℕ → ℝ}
    {cap : Fin m → ℝ} {L : ℝ} {N : ℕ}
    (tail : TerminalReadsOn (S.reindexCofinal (fun q => q + N) (tendsto_add_atTop_nat N))
      ell (fun q => anchor (q + N)) cap L) :
    TerminalReadsOn S ell anchor cap L := by
  obtain ⟨J, T, anchors, paths, lifts, window, rooms, angles, backstep, labels⟩ := tail
  refine ⟨J + N, T, ?_, ?_, ?_, window, ?_, angles, backstep, labels⟩
  · intro q
    rw [← Nat.add_assoc]
    exact anchors q
  · intro q
    rw [← Nat.add_assoc]
    exact paths q
  · intro q
    rw [← Nat.add_assoc]
    exact lifts q
  · intro q sign j
    rw [← Nat.add_assoc]
    exact rooms q sign j

namespace JointGrowth.OwnAnswers

open Hilbert16.FramePolynomial

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C} {within : P.FirstRoomsIn service}

local notation "H" => (P.trackedHistories service regime within)

end JointGrowth.OwnAnswers

end Hilbert16.CleanRoom
