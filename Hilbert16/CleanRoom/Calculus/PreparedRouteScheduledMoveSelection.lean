import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledOneMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTwoMaps
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Free coordinates through an ordinary substitution -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledMoves

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {l : ℕ} {c : Space l} {M : Move D.b c}
  (old : Move.ScheduledPreparedMove M D.slots D.anchors)

private theorem ordinary_uncut {i j : ℕ} {u : Space i} {v : Space j} (m : Move u v) :
    m.instruction.NoCut := by cases m <;> trivial

theorem uncut (good : D.NoCut) :
    (D.chain.move M old).endpoint.NoCut := by
  simp only [ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
    ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
  exact ⟨good, ordinary_uncut M⟩

theorem sends (good : D.NoCut) :
    (D.chain.move M old).endpoint.SendsBalls D (M.input D.k) old.clock := by
  let J := D.chain.move M old
  let p : ScheduledPreparedPosition source (l+D.k) :=
    ⟨D, M.instruction, (M.input D.k), old.clock, old.strict⟩
  have mem : p ∈ J.path := List.mem_append_right _ (List.mem_singleton_self _)
  exact J.suffix_balls (uncut old good) p mem

theorem slot_value (i : Fin (D.d + 1)) (x) (hx : x ∈ (old.slots 0).core.realDomain) :
    (old.slots i).value x = (D.slots i).value (M.input D.k x) :=
  (old.scalarMap i).actual_pullback x (by rw [show (old.slots i).core.realDomain =
      (old.slots 0).core.realDomain from old.domains i]; exact hx)

/-- Both maps are the same ordinary substitution, with the
original independent free coordinates fixed.
Source: `05-elimination.tex:233–245,254–269,383–400`. -/
def maps (good : D.NoCut) (β : Space D.m) (pos : 0 < exponentOfCoordinates D.m β) :
    ScheduledPreparedEndpoint.TwoMaps D (D.chain.move M old).endpoint β β
      (M.input D.k) (M.input D.k) := by
  let J := D.chain.move M old
  have ok := uncut old good
  refine ⟨ok, pos, old.clock, old.strict, sends old good,
    fun x i => M.free x _, fun x i => M.free x _, ?_, ?_, ?_⟩
  · filter_upwards [ok.source_inside] with x hx
    have eq : J.endpoint.field.scale x = D.field.scale (M.input D.k x) :=
      funext fun j => (old.scalarMap 0).current_scale x hx j
    exact congrArg (fun z : Space D.m => Real.exp (-(∑ j, β j * z j))) eq.symm
  · exact Eventually.of_forall fun x => ⟨M.analytic x, M.analytic x⟩
  · intro order
    let p : ScheduledPreparedPosition source (l+D.k) :=
      ⟨D, M.instruction, M.input D.k, old.clock, old.strict⟩
    have mem : p ∈ J.path := List.mem_append_right _ (List.mem_singleton_self _)
    have jets := J.position_forward_jets ok order p mem
    exact ⟨jets, jets⟩

variable {l' : ℕ} {c' : Space l'} {N : Move E.b c'}
  (new : Move.ScheduledPreparedMove N E.slots E.anchors)

/-- Projecting the free coordinates of the moved product on the
factored clock preserves both the ordinary neighborhoods and the
original frozen coordinates.
Source: `05-elimination.tex:254–269,387–400,439–489`. -/
theorem selected (R : ScheduledReplayPair D E)
    (σ : Fin l → Fin l') (base : ∀ i, c' (σ i) = c i)
    (t : ℕ → ℕ) (ht : StrictMono t) (clock : R.clock = old.clock ∘ t) :
    (E.chain.move N new).endpoint.SendsBalls (D.chain.move M old).endpoint
      (select σ R.free) (t ∘ new.clock) := by
  apply ScheduledPreparedEndpoint.sends_selection (D := (D.chain.move M old).endpoint)
    (E := (E.chain.move N new).endpoint) σ R.free base (ht.comp new.strict)
  intro ε pos
  obtain ⟨r, hr, room⟩ := R.maps.comp (sends new R.uncut) new.strict ε pos
  refine ⟨r, hr, ?_⟩
  filter_upwards [room] with a on x hx
  let y := R.input (N.input E.k x)
  let j := t (new.clock a)
  have oldBall : y ∈ D.sourceBall ε (old.clock j) := by
    have h := on hx
    change y ∈ D.sourceBall ε (R.clock (new.clock a)) at h
    rw [clock] at h
    exact h
  have newEq (i : Fin D.k) : y (Fin.natAdd D.n i) = x (Fin.natAdd l' (R.free i)) :=
    (select_free _ _ _ _).trans (N.free x (R.free i))
  have oldEq (i : Fin D.k) : old.regime.point j (Fin.natAdd l i) =
      D.anchors.point (old.clock j) (Fin.natAdd D.n i) :=
    (congrFun (congrFun old.along.choose_spec j) _).trans (M.free_sample _ j i)
  constructor
  · intro i
    change dist (x (Fin.natAdd l' (R.free i))) (old.regime.point j (Fin.natAdd l i)) < ε
    refine (congrArg₂ dist (newEq i).symm (oldEq i)).trans_lt ?_
    exact (dist_le_pi_dist y (D.anchors.point (old.clock j)) _).trans_lt (mem_ball.mp oldBall.1)
  · intro i
    exact (newEq (D.oldFree i)).symm.trans ((oldBall.2 i).trans (oldEq _).symm)

#print axioms uncut
#print axioms sends
#print axioms slot_value
#print axioms maps
#print axioms selected

end Hilbert16.CleanRoom.Route.ScheduledMoves
