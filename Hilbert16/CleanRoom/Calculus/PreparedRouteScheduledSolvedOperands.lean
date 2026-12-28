import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSolvedPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSolvedTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Propagation of the operand estimates through the new graph -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T TU TW : Type} {m k n MU KU NU MW KW NW dU dW q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
  {freeU : Fin k ↪o Fin KU} {freeW : Fin k ↪o Fin KW}
  {HU : ScheduledPreparedChain source freeU YU BU} {HW : ScheduledPreparedChain source freeW YW BW}

namespace ScheduledSolvedPair

variable {R : ScheduledReplayPair HU.endpoint HW.endpoint} {used : Set (Space MU)}
  (S : ScheduledSolvedPair R used)

/-- The actual new slots and the monomial expressions available
after a regular solve satisfy the requested comparisons, including
the derivatives in all independent free directions.
Source: `05-elimination.tex:264–281,307–332,490–556`. -/
theorem operands (formation : ScheduledPreparedFormationOn source) {B : ℕ → ℕ} {requested : ℕ}
    (ops : R.Operands B (budget B requested) used) : S.after.Operands B requested used := by
  refine ⟨fun _ => trivial, fun γ hγ => (S.power_pullback formation γ hγ (ops.2.1 γ hγ)).1, ?_⟩
  intro j a le
  constructor
  · intro i
    refine S.transfer ops le (fW := (YW (S.names.slot i)).value) (fU := (YU i).value)
      (gW := (S.lifted.slots (S.names.slot i)).value) (gU := (S.before.slots i).value)
      (S.lifted.slot_value _) (S.before.slot_value _) ?_
    intro l t h
    have old := (ops.2.2 l t h).1 i
    rw [S.names.agrees i] at old
    exact old
  · intro γ hγ
    refine S.transfer ops le (fW := PacketFormula.value YW (R.powers γ))
      (fU := monomialValue (YU 0) γ)
      (gW := PacketFormula.value S.result.slots (S.after.powers γ))
      (gU := monomialValue S.old.field γ)
      (S.power_pullback formation γ hγ (ops.2.1 γ hγ)).2 ?_
      (fun l t h => (ops.2.2 l t h).2 γ hγ)
    intro x hx
    have eq : S.old.field.scale x = (YU 0).scale ((S.before.scalarMap 0).map x) :=
      funext fun l => (S.before.scalarMap 0).current_scale _ hx l
    exact congrArg (fun z : Space MU => Real.exp (-(∑ l, γ l * z l))) eq

#print axioms operands

end ScheduledSolvedPair
end Hilbert16.CleanRoom.Route
