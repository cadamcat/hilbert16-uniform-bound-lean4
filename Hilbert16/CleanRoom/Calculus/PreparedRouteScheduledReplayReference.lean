import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPlan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySpan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayState
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Reference selections in chronological replay -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledCanReplay

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable (D : ScheduledPreparedEndpoint source) (used : ∀ l : ℕ, Set (Space l))

theorem reindex (s : ℕ → ℕ) (hs : StrictMono s) :
    ScheduledCanReplay D (D.chain.subsequence s hs).endpoint id s used := by
  intro B requested
  refine ⟨requested, ?_⟩
  intro E R extra t ht tick ready
  let S := R.reindex s hs t ht tick
  refine ⟨E, S, ⟨⟨ready.size, ready.shift, ready.graph, ?_, ready.bounds⟩⟩, ⟨{
    pull := (AnchoredPacketMap.identity E.field E.anchors).toRealPacketMap
    clock := id
    strict := strictMono_id
    indices := rfl
    initial := rfl
    index := rfl
    root := rfl
    count := rfl
    scale := rfl
    width := HEq.rfl
    free := HEq.rfl
    fixed := id
    maps := fun ε pos => ⟨ε, pos, Eventually.of_forall fun _ _ h => h⟩
    node := fun _ => rfl
    original := fun _ => rfl
    samples := by rintro a i j eq; obtain rfl := Fin.ext eq; rfl
    extra_input := by rintro x i j eq _; obtain rfl := Fin.ext eq; rfl
    extra_sample := by rintro a i j eq _; obtain rfl := Fin.ext eq; rfl
    prior := fun _ h => h
    charges := fun _ h => h
    transfer := fun _ _ h => h
  }⟩⟩
  exact ⟨ready.names.slot, ready.names.agrees, ready.names.power⟩

/-- A vanishing reference displacement at the center preserves the
same receiving operations, neighborhoods and derivative budgets.
Source: `05-elimination.tex:233–245,387–400`. -/
theorem adjust (offset : ℕ → Space (D.n+D.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd D.n (D.oldFree i)) = 0)
    (ok : RegimeAt (D.slots 0).core (fun a => D.anchors.point a + offset a)) :
    ScheduledCanReplay D (D.chain.adjust offset small fixed ok).endpoint id id used := by
  intro B requested
  refine ⟨requested, ?_⟩
  intro E R extra t ht tick ready
  have eq : R.clock = t := tick
  subst t
  let S := R.adjust offset small fixed ok
  refine ⟨E, S, ⟨⟨ready.size, ready.shift, ready.graph, ?_, ready.bounds⟩⟩, ⟨{
    pull := (AnchoredPacketMap.identity E.field E.anchors).toRealPacketMap
    clock := id
    strict := strictMono_id
    indices := rfl
    initial := rfl
    index := rfl
    root := rfl
    count := rfl
    scale := rfl
    width := HEq.rfl
    free := HEq.rfl
    fixed := id
    maps := fun ε pos => ⟨ε, pos, Eventually.of_forall fun _ _ h => h⟩
    node := fun _ => rfl
    original := fun _ => rfl
    samples := by rintro a i j eq; obtain rfl := Fin.ext eq; rfl
    extra_input := by rintro x i j eq _; obtain rfl := Fin.ext eq; rfl
    extra_sample := by rintro a i j eq _; obtain rfl := Fin.ext eq; rfl
    prior := fun _ h => h
    charges := fun _ h => h
    transfer := fun _ _ h => h
  }⟩⟩
  exact ⟨ready.names.slot, ready.names.agrees, ready.names.power⟩

#print axioms reindex
#print axioms adjust

end Hilbert16.CleanRoom.Route.ScheduledCanReplay
