import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAbsorb
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLinear
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPlan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySquare
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTail
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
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
/-! # Chronological replay after any regular solve -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledReplayTail

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K}
  {c : Space N} {Y : Fin (d+1) → RealPacketField Tag G N c}
  {C : PacketRegimeWitness (Y 0).core}

set_option maxHeartbeats 1200000 in
/-- Replay an arbitrary suffix of the actual graph calculation,
starting just after the selected regular solve. Each formula is
handled on its own independent product. The required monomials
are those used by subsequent operations only.
Source: `05-elimination.tex:233–245,254–269,307–332,387–400`. -/
theorem of_chain (laws : ScheduledPreparedRouteLaws source) (used : ∀ l : ℕ, Set (Space l))
    (H : ScheduledPreparedChain source free Y C)
    (graph : H.endpoint.GraphRecipe) (uncut : H.endpoint.NoCut) :
    Ordered H.endpoint ∧ ScheduledReplayTail H.endpoint used := by
  change ScheduledPreparedPosition.AllSteps H.path Instruction.IsGraphStep at graph
  change ScheduledPreparedPosition.AllSteps H.path Instruction.NoCut at uncut
  induction H with
  | start | startRetested =>
    constructor <;> intro p hp <;> exact (List.not_mem_nil hp).elim
  | absorb H f valid read positive ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp graph).1
      (ScheduledPreparedPosition.allSteps_append.mp uncut).1
    exact append (D := H.endpoint) (f := id) (.absorb f) read.storedMap.strictMono rfl prev
      (ScheduledCanReplay.absorb used laws.formation H.endpoint f valid read positive)
      (fun h => False.elim h)
  | move H M step ih =>
    obtain ⟨prior, ok⟩ := ScheduledPreparedPosition.allSteps_append.mp graph
    have prev := ih prior (ScheduledPreparedPosition.allSteps_append.mp uncut).1
    cases M with
    | affine _ z L =>
      exact append (D := H.endpoint) (f := (step.scalarMap 0).map) (.affine H.endpoint.b z L) step.strict rfl prev
        (fun _ => ScheduledCanReplay.affine used laws.formation H.endpoint step)
        (fun h => False.elim h)
    | passive | «section» => exact False.elim ok
  | narrow => exact False.elim (ScheduledPreparedPosition.allSteps_append.mp uncut).2
  | @implicit Tag N d q b u Y C H idx ready regular step ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp graph).1
      (ScheduledPreparedPosition.allSteps_append.mp uncut).1
    refine append (D := H.endpoint) (f := (step.scalarMap 0).map) (.solve b u idx)
      step.strict rfl prev (fun _ => ScheduledCanReplay.solve (HU := H) used laws idx regular step) ?_
    intro _
    let J := (H.implicit idx ready regular step).endpoint
    exact ScheduledAfterSolve.solved (U := J) (used := used) H idx regular step id id
      strictMono_id (ScheduledCanReplay.refl J used)
  | adjust H offset small fixed ok ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp graph).1
      (ScheduledPreparedPosition.allSteps_append.mp uncut).1
    exact append (D := H.endpoint) (f := id) .adjust strictMono_id rfl prev
      (fun _ => ScheduledCanReplay.adjust H.endpoint used offset small fixed ok)
      (fun h => False.elim h)
  | subsequence H s hs ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp graph).1
      (ScheduledPreparedPosition.allSteps_append.mp uncut).1
    exact append (D := H.endpoint) (f := id) .select hs rfl prev
      (fun _ => ScheduledCanReplay.reindex H.endpoint used s hs)
      (fun h => False.elim h)

#print axioms of_chain

end Hilbert16.CleanRoom.Route.ScheduledReplayTail
