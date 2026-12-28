import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCarried
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMoveSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Paired ordinary substitutions during replay -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {l l' : ℕ} {c : Space l} {c' : Space l'} {M : Move D.b c} {N : Move E.b c'}

/-- The projections commute before and after the change of
ordinary coordinates, with the old selection of samples factored
through the same operation.
Source: `05-elimination.tex:233–245,254–269,387–400`. -/
structure ScheduledMovePair (R : ScheduledReplayPair D E) (used : Set (Space D.m))
    (old : Move.ScheduledPreparedMove M D.slots D.anchors)
    (new : Move.ScheduledPreparedMove N E.slots E.anchors) where
  names : R.Names used
  ord : Fin l ↪ Fin l'
  base : ∀ i, c' (ord i) = c i
  commute : ∀ x, R.input (N.input E.k x) = M.input D.k (select ord R.free x)
  next : ℕ → ℕ
  strict : StrictMono next
  clock : R.clock = old.clock ∘ next

namespace ScheduledMovePair

variable {R : ScheduledReplayPair D E} {used : Set (Space D.m)}
  {old : Move.ScheduledPreparedMove M D.slots D.anchors}
  {new : Move.ScheduledPreparedMove N E.slots E.anchors}
  (S : ScheduledMovePair R used old new)


include S in
private theorem some_power (γ : Space D.m) :
    ∃ v : ScheduledCarried (E.d + 1) E.m, γ ∈ used → R.powers γ = v.formula := by
  by_cases h : γ ∈ used
  · obtain ⟨v, eq⟩ := S.names.power γ h
    exact ⟨v, fun _ => eq⟩
  · exact ⟨.slot 0, fun yes => (h yes).elim⟩

def power (γ : Space D.m) : ScheduledCarried (E.d + 1) E.m := (S.some_power γ).choose

theorem power_read (γ : Space D.m) (h : γ ∈ used) : R.powers γ = (S.power γ).formula :=
  (S.some_power γ).choose_spec h

def after : ScheduledReplayPair (D.chain.move M old).endpoint (E.chain.move N new).endpoint where
  ordinary := S.ord
  free := R.free
  base := S.base
  clock := S.next ∘ new.clock
  strict := S.strict.comp new.strict
  maps := ScheduledMoves.selected old new R S.ord S.base S.next S.strict S.clock
  center := ScheduledMoves.uncut old R.center
  uncut := ScheduledMoves.uncut new R.uncut
  width := R.width
  positive := R.positive
  slots := fun i => .base (S.names.slot i)
  powers := fun γ => ((S.power γ).rename id (new.scalarMap 0).oldNode).formula

def afterNames : S.after.Names used where
  slot := S.names.slot
  agrees := fun _ => rfl
  power := fun γ _ => ⟨(S.power γ).rename id (new.scalarMap 0).oldNode, rfl⟩

theorem power_pullback (formation : ScheduledPreparedFormationOn source) (γ : Space D.m)
    (h : γ ∈ used) (valid : Stage.wellFormed E.slots E.anchors (R.powers γ)) :
    Stage.wellFormed (E.chain.move N new).endpoint.slots (E.chain.move N new).endpoint.anchors (S.after.powers γ) ∧
    ∀ x ∈ (E.chain.move N new).endpoint.field.core.realDomain, PacketFormula.value (E.chain.move N new).endpoint.slots (S.after.powers γ) x =
      PacketFormula.value E.slots (R.powers γ) (N.input E.k x) := by
  rw [S.power_read γ h] at valid ⊢
  exact ScheduledCarried.pullback (D := E) (E := (E.chain.move N new).endpoint) formation
    (new.scalarMap 0) R.uncut S.after.uncut
    ((ScheduledMoves.sends new R.uncut).tendsto_source new.strict)
    id (ScheduledMoves.slot_value new) (S.power γ) valid

#print axioms power_read
#print axioms after
#print axioms afterNames
#print axioms power_pullback

end ScheduledMovePair
end Hilbert16.CleanRoom.Route
