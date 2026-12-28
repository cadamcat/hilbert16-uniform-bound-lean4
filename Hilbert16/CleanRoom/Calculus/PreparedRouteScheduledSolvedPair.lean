import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCarried
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.PrefixSupport
/-! # The pair of products after a regular solve -/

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

/-- The unknown block stays last on both products. The matched
slots name the actual fields of the regular equations. The clock
on the old source is factored through the old solve.
Source: `05-elimination.tex:319–337,474–506,528–556`. -/
structure ScheduledSolvedPair (R : ScheduledReplayPair HU.endpoint HW.endpoint) (used : Set (Space MU)) where
  names : R.Names used
  idx : Fin q → Fin (dU+1)
  regular : Stage.Regular YU idx
  before : ScheduledPreparedRegularStep (Stage.system YU idx HU.solverReady regular) YU BU
  reached : Stage.Regular YW (names.slot ∘ idx)
  lifted : ScheduledPreparedRegularStep (Stage.system YW (names.slot ∘ idx) HW.solverReady reached) YW BW
  ord : Fin NU ↪ Fin NW
  keep : ∀ i, R.ordinary i = passiveSigma ord q i
  next : ℕ → ℕ
  strict : StrictMono next
  clock : R.clock = before.clock ∘ next

namespace ScheduledSolvedPair

variable {R : ScheduledReplayPair HU.endpoint HW.endpoint} {used : Set (Space MU)}
  (S : ScheduledSolvedPair R used)

def old := (HU.implicit S.idx HU.solverReady S.regular S.before).endpoint
def result := (HW.implicit (S.names.slot ∘ S.idx) HW.solverReady S.reached S.lifted).endpoint

include S in
private theorem some_power (γ : Space MU) :
    ∃ v : ScheduledCarried (dW + 1) MW, γ ∈ used → R.powers γ = v.formula := by
  by_cases h : γ ∈ used
  · obtain ⟨v, eq⟩ := S.names.power γ h
    exact ⟨v, fun _ => eq⟩
  · exact ⟨.slot 0, fun yes => (h yes).elim⟩

def power (γ : Space MU) : ScheduledCarried (dW + 1) MW := (S.some_power γ).choose

theorem power_read (γ : Space MU) (h : γ ∈ used) : R.powers γ = (S.power γ).formula :=
  (S.some_power γ).choose_spec h

theorem base (i : Fin NU) : bW (S.ord i) = bU i := by
  have eq := R.base (Fin.castAdd q i)
  change Fin.append bW u (R.ordinary (Fin.castAdd q i)) = Fin.append bU u (Fin.castAdd q i) at eq
  erw [S.keep (Fin.castAdd q i)] at eq
  simpa only [passiveSigma, Fin.addCases_left, Fin.append_left] using eq

def after : ScheduledReplayPair S.old S.result where
  ordinary := S.ord
  free := R.free
  base := S.base
  clock := S.next ∘ S.lifted.clock
  strict := S.strict.comp S.lifted.strict
  maps := ScheduledRoots.selected R S.before S.lifted S.ord S.keep S.next S.clock
  center := ScheduledRoots.uncut HU S.before R.center
  uncut := ScheduledRoots.uncut HW S.lifted R.uncut
  width := R.width
  positive := R.positive
  slots := fun i => .base (S.names.slot i)
  powers := fun γ => ((S.power γ).rename id (S.lifted.scalarMap 0).oldNode).formula

def afterNames : S.after.Names used where
  slot := S.names.slot
  agrees := fun _ => rfl
  power := fun γ _ => ⟨(S.power γ).rename id (S.lifted.scalarMap 0).oldNode, rfl⟩

theorem power_pullback (formation : ScheduledPreparedFormationOn source) (γ : Space MU)
    (h : γ ∈ used) (valid : Stage.wellFormed YW BW (R.powers γ)) :
    Stage.wellFormed S.result.slots S.result.anchors (S.after.powers γ) ∧
    ∀ x ∈ S.result.field.core.realDomain, PacketFormula.value S.result.slots (S.after.powers γ) x =
      PacketFormula.value YW (R.powers γ) ((S.lifted.scalarMap 0).map x) := by
  rw [S.power_read γ h] at valid ⊢
  exact ScheduledCarried.pullback (D := HW.endpoint) (E := S.result) formation
    (S.lifted.scalarMap 0) R.uncut S.after.uncut
    ((ScheduledRoots.sends HW S.lifted R.uncut).tendsto_source S.lifted.strict)
    id S.lifted.slot_value (S.power γ) valid

#print axioms power_read
#print axioms base
#print axioms after
#print axioms afterNames
#print axioms power_pullback

end ScheduledSolvedPair
end Hilbert16.CleanRoom.Route
