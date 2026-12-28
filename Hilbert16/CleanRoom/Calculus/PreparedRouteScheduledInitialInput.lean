import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitialProjection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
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
/-! # The initial input of a scheduled graph with a passive block -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedChain

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open ScheduledPreparedEndpoint

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

set_option maxHeartbeats 1500000 in
/-- Each retained scale is evaluated at the actual initial point
reached through all remaining maps. The added independent ordinary
block stays fixed, and the initial ordinary arguments stay in the
chosen neighborhood on a single smaller ball.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,387–400`. -/
theorem initial_input (H : ScheduledPreparedChain source free Y B) {l : ℕ}
    (graph : H.endpoint.GraphRecipe) (uncut : H.endpoint.NoCut)
    (passive : ScheduledPreparedPosition.AllSteps H.path (Instruction.FixesFirst l)) :
    Nonempty (H.endpoint.InitialProjection H.initial l) := by
  change ScheduledPreparedPosition.AllSteps H.path Instruction.IsGraphStep at graph
  change ScheduledPreparedPosition.AllSteps H.path Instruction.NoCut at uncut
  induction H with
  | start | startRetested => exact ⟨InitialProjection.start _ _⟩
  | absorb H f valid read pos ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp passive).1
      (ScheduledPreparedPosition.allSteps_append.mp graph).1
      (ScheduledPreparedPosition.allSteps_append.mp uncut).1
    exact InitialProjection.append prev uncut (.absorb f) read.storedMap.map read.storedMap.subsequence
      read.storedMap.strictMono rfl (fun x hx => read.storedMap.admissible x hx)
      (fun x hx i => ⟨i, rfl, read.storedMap.current_scale x hx i⟩)
      (fun x i _ => ⟨i, rfl, rfl⟩)
  | narrow => exact False.elim (ScheduledPreparedPosition.allSteps_append.mp uncut).2
  | adjust H offset small fixed ok ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp passive).1
      (ScheduledPreparedPosition.allSteps_append.mp graph).1
      (ScheduledPreparedPosition.allSteps_append.mp uncut).1
    exact InitialProjection.append prev uncut .adjust id id strictMono_id rfl (fun _ hx => hx)
      (fun _ _ i => ⟨i, rfl, rfl⟩) (fun _ i _ => ⟨i, rfl, rfl⟩)
  | subsequence H s hs ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp passive).1
      (ScheduledPreparedPosition.allSteps_append.mp graph).1
      (ScheduledPreparedPosition.allSteps_append.mp uncut).1
    exact InitialProjection.append prev uncut .select id s hs rfl (fun _ hx => hx)
      (fun _ _ i => ⟨i, rfl, rfl⟩) (fun _ i _ => ⟨i, rfl, rfl⟩)
  | move H change step ih =>
    obtain ⟨graph₁, ok⟩ := ScheduledPreparedPosition.allSteps_append.mp graph
    obtain ⟨passive₁, fixed⟩ := ScheduledPreparedPosition.allSteps_append.mp passive
    have prev := ih passive₁ graph₁ (ScheduledPreparedPosition.allSteps_append.mp uncut).1
    cases change with
    | passive | «section» => exact False.elim ok
    | affine _ c L =>
      refine InitialProjection.append prev uncut (.affine H.endpoint.b c L) (step.scalarMap 0).map
        step.clock step.strict rfl (fun x hx => (step.scalarMap 0).admissible x hx)
        (fun x hx i => ⟨i, rfl, (step.scalarMap 0).current_scale x hx i⟩) ?_
      intro x i small
      refine ⟨i, rfl, ?_⟩
      exact ((affinePacketInput_ordinary (k := k) H.endpoint.b c L x i).trans
        (fixed (packetOrdinaryInput x) i small)).symm
  | @implicit Tag n d q b u Y W H idx ready reg step ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp passive).1
      (ScheduledPreparedPosition.allSteps_append.mp graph).1
      (ScheduledPreparedPosition.allSteps_append.mp uncut).1
    refine InitialProjection.append prev uncut (.solve b u idx) (step.scalarMap 0).map step.clock
      step.strict rfl (fun x hx => (step.scalarMap 0).admissible x hx)
      (fun x hx i => ⟨i, rfl, (step.scalarMap 0).current_scale x hx i⟩) ?_
    intro x i _
    refine ⟨Fin.castAdd q i, rfl, ?_⟩
    exact ((Fin.append_left (Fin.append (packetOrdinaryInput (n := n) (k := k) x) (step.branch.value x))
      (packetFreeInput (n := n) (k := k) x) (Fin.castAdd q i)).trans (Fin.append_left _ _ i)).symm

#print axioms initial_input

end Hilbert16.CleanRoom.ScheduledPreparedChain
