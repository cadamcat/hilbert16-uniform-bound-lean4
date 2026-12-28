import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitialInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The complete scale tuple at an earlier position of a graph -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

namespace ScheduledPreparedPosition

private theorem suffix_append {E : ScheduledPreparedEndpoint source}
    (prior : ∀ p ∈ E.path, ∃ M : RealPacketMap p.before.field E.field,
      M.map = p.input ∧ (∀ j, (M.oldNode j).val = j.val) ∧
      E.chain.rootMap.map = p.before.chain.rootMap.map ∘ M.map ∧
      p.before.chain.initial = E.chain.initial ∧ (E.GraphRecipe → p.before.GraphRecipe))
    (L : RealPacketMap E.field (Y 0)) (nodes : ∀ j, (L.oldNode j).val = j.val)
    {i : Instruction} {s : ℕ → ℕ} {strict : StrictMono s} :
    ∀ p ∈ append E E.path i L.map s strict, ∃ M : RealPacketMap p.before.field (Y 0),
      M.map = p.input ∧ (∀ j, (M.oldNode j).val = j.val) ∧
      E.chain.rootMap.map ∘ L.map = p.before.chain.rootMap.map ∘ M.map ∧
      p.before.chain.initial = E.chain.initial ∧
      (AllSteps (append E E.path i L.map s strict) Instruction.IsGraphStep → p.before.GraphRecipe) := by
  intro p hp
  rcases List.mem_append.mp hp with earlier | current
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier
    obtain ⟨M, maps, keep, root, start, graph⟩ := prior q hq
    refine ⟨M.comp L, ?_, fun j => (nodes (M.oldNode j)).trans (keep j),
      congrArg (fun f => f ∘ L.map) root, start, fun h => graph (allSteps_append.mp h).1⟩
    exact congrArg (fun f => f ∘ L.map) maps
  · obtain rfl := List.mem_singleton.mp current
    exact ⟨L, rfl, nodes, rfl, rfl, fun h => (allSteps_append.mp h).1⟩

end ScheduledPreparedPosition

/-- All the scale nodes of the retested initial chart, including the
ones inserted for the lower calculation, are present at each position.
The suffix also supplies the literal input and the original root map.
Source: `05-elimination.tex:233–269,387–400,750–767`. -/
theorem ScheduledPreparedChain.suffix_map (H : ScheduledPreparedChain source free Y B) :
    ∀ p ∈ H.path, ∃ M : RealPacketMap p.before.field (Y 0),
      M.map = p.input ∧ (∀ j, (M.oldNode j).val = j.val) ∧
      H.rootMap.map = p.before.chain.rootMap.map ∘ M.map ∧
      p.before.chain.initial = H.initial ∧ (H.endpoint.GraphRecipe → p.before.GraphRecipe) := by
  induction H with
  | start | startRetested => intro p hp; exact (List.not_mem_nil hp).elim
  | absorb H _ _ read _ ih =>
    exact ScheduledPreparedPosition.suffix_append (E := H.endpoint) ih
      read.storedMap.toRealPacketMap (fun _ => rfl)
  | move H _ step ih =>
    exact ScheduledPreparedPosition.suffix_append (E := H.endpoint) ih (step.scalarMap 0) (fun _ => rfl)
  | narrow H _ _ ready cut ih =>
    exact ScheduledPreparedPosition.suffix_append (E := H.endpoint) ih
      (cut.scheduledScalarMap ready).toRealPacketMap (fun _ => rfl)
  | implicit H _ _ _ step ih =>
    exact ScheduledPreparedPosition.suffix_append (E := H.endpoint) ih (step.scalarMap 0) (fun _ => rfl)
  | adjust H _ _ _ _ ih | subsequence H _ _ ih =>
    exact ScheduledPreparedPosition.suffix_append (E := H.endpoint) ih
      (AnchoredPacketMap.identity _ H.endpoint.anchors).toRealPacketMap (fun _ => rfl)

#print axioms ScheduledPreparedChain.suffix_map

end Hilbert16.CleanRoom
