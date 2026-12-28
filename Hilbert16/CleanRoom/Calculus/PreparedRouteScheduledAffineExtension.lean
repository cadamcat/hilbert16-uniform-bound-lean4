import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMovePair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMoveProducts
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayMoves
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.RetestAffineChoice
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
/-! # The affine step on the receiving product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledReplayPair

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {R : ScheduledReplayPair D E} {used : Set (Space D.m)}
  {c : Space D.n} {L : Space D.n ≃L[ℝ] Space D.n}

/-- Extend an affine substitution by the identity on the extra
parameters. The simultaneous change commutes exactly with selection.
Source: `05-elimination.tex:233–245,254–269,387–400`. -/
theorem affine (names : R.Names used)
    (old : Move.ScheduledPreparedMove (.affine D.b c L) D.slots D.anchors)
    (t : ℕ → ℕ) (ht : StrictMono t) (clock : R.clock = old.clock ∘ t) :
    ∃ (c' : Space E.n) (L' : Space E.n ≃L[ℝ] Space E.n)
      (new : Move.ScheduledPreparedMove (.affine E.b c' L') E.slots E.anchors)
      (S : ScheduledMovePair R used old new),
      S.ord = R.ordinary ∧ S.next = t ∧ RetainedAffine R.ordinary D.b c L E.b c' L' := by
  obtain ⟨c', L', lift⟩ := RetainedAffine.exists_extension R.ordinary D.b c L E.b R.base
  let new : Move.ScheduledPreparedMove (.affine E.b c' L') E.slots E.anchors :=
    Move.ScheduledPreparedMove.affine_of_record L' E.chain.rawReady.2.2.1
      E.chain.rawReady.2.2.2 (E.chain.recorded.affine L')
  have commute (x : Space (E.n+E.k)) :
      R.input (affinePacketInput E.k E.b c' L' x) = affinePacketInput D.k D.b c L (R.input x) := by
    funext j
    unfold input
    induction j using Fin.addCases with
    | left i =>
      simp only [select_ordinary, affinePacketInput_ordinary]
      exact congrFun (lift.project (fun l => x (Fin.castAdd E.k l))) i
    | right i => simp only [select_free, affinePacketInput_free]
  exact ⟨c', L', new, ⟨names, R.ordinary, fun i => (lift.1 i).2, commute, t, ht, clock⟩, rfl, rfl, lift⟩

#print axioms affine

end Hilbert16.CleanRoom.Route.ScheduledReplayPair
