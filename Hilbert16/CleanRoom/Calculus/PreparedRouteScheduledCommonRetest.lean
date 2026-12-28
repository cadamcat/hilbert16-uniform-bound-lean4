import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChargePosition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedGraphRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionNumber
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
/-! # The initial comparison of a retested calculation -/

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

open Hilbert16.CleanRoom.ScheduledPreparedRetention

private theorem initial_of_empty (E : ScheduledPreparedEndpoint source) (empty : E.path = []) :
    E = E.chain.initial := by
  obtain ⟨Tag, a, d, l, r, G, c, Y, B, free, H⟩ := E
  cases H with
  | start | startRetested => rfl
  | _ => simp [ScheduledPreparedEndpoint.path, ScheduledPreparedChain.path,
      ScheduledPreparedPosition.append] at empty

variable {p : ScheduledPreparedRetention D E} {s : ℕ → ℕ}
    {compare : SlotComparison source}

/-- Read the first comparison on its own independent chart.
It retains the original inserted coordinates even if the remaining
calculation has changed their anchors.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269`. -/
theorem scheduled_first_comparison (whole : p.Chronological s compare) (old : D.NoCut) :
    ∃ (W : ScheduledPreparedEndpoint source) (g : ScheduledPreparedRetention D.chain.initial W)
      (u t : ℕ → ℕ), p.sameInsertion g ∧ g.Chronological t (noSlots source) ∧ StrictMono u ∧
        W.chain.index ∘ u = E.chain.index ∧ W.chain.initial = E.chain.initial := by
  suffices hh : ∃ (A W : ScheduledPreparedEndpoint source) (g : ScheduledPreparedRetention A W)
      (u t : ℕ → ℕ), A = D.chain.initial ∧ p.sameInsertion g ∧
        g.Chronological t (noSlots source) ∧ StrictMono u ∧
        W.chain.index ∘ u = E.chain.index ∧ W.chain.initial = E.chain.initial by
    obtain ⟨A, W, g, u, t, same, rest⟩ := hh
    subst A
    exact ⟨W, g, u, t, rest⟩
  by_cases empty : D.path = []
  · exact ⟨D, E, p, id, s, initial_of_empty _ empty,
      ⟨HEq.rfl, HEq.rfl, whole.2.1, rfl⟩, whole.earlier.chronological whole.1 whole.2.1,
      strictMono_id, rfl, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, D.path[0]? = some j := by
    cases h : D.path with
    | nil => exact (empty h).elim
    | cons j rest => exact ⟨j, rfl⟩
  have member : j ∈ D.path := List.mem_iff_getElem?.mpr ⟨0, hj⟩
  obtain ⟨q, hq, g, clock, same, ins, _, deep, _⟩ := matched_position whole old member
  have nil : j.before.path = [] := List.length_eq_zero_iff.mp (ScheduledPositions.index (E := D) hj)
  have before := (D.chain.suffix_map j member).choose_spec.2.2.2.1
  have after := (E.chain.suffix_map q hq).choose_spec.2.2.2.1
  exact ⟨j.before, q.before, g, q.index, clock, (initial_of_empty _ nil).trans before,
    ins, deep.chronological same ins.2.2.1, q.strict, (E.chain.path_index q hq).symm, after⟩


#print axioms scheduled_first_comparison

end Hilbert16.CleanRoom.Route
