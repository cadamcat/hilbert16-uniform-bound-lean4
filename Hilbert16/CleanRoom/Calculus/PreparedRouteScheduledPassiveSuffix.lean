import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveInputs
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
/-! # The inserted ordinary inputs at every earlier position -/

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


private def KeepsFirst (l n k : ℕ) (ps : List (ScheduledPreparedPosition source (n+k))) : Prop :=
  ∀ p ∈ ps, ∀ (i : Fin n) (j : Fin p.before.n), i.val = j.val → i.val < l →
    ∀ x, p.input x (Fin.castAdd p.before.k j) = x (Fin.castAdd k i)

private theorem keeps_append {l N : ℕ} (H : ScheduledPreparedChain source free Y B)
    (previous : KeepsFirst l n k H.path) (step : Instruction) (f : Space (N+k) → Space (n+k))
    (s : ℕ → ℕ) (hs : StrictMono s) (fixed : ∀ x (i : Fin N), i.val < l →
      ∃ j : Fin n, i.val = j.val ∧ x (Fin.castAdd k i) = f x (Fin.castAdd k j)) :
    KeepsFirst l N k (ScheduledPreparedPosition.append H.endpoint H.path step f s hs) := by
  intro p hp i j eq small x
  obtain ⟨z, iz, actual⟩ := fixed x i small
  rcases List.mem_append.mp hp with earlier | current
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier
    exact (previous q hq z j (iz.symm.trans eq) (iz ▸ small) (f x)).trans actual.symm
  · obtain rfl := List.mem_singleton.mp current
    change Fin n at j
    obtain rfl : z = j := Fin.ext (iz.symm.trans eq)
    exact actual.symm

/-- Every intervening affine change fixes the passive block,
and a regular graph only appends its dependent ordinary entries.
The conclusion holds with the later equations still open.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,836–849`. -/
theorem passive_suffix (H : ScheduledPreparedChain source free Y B) {l : ℕ}
    (graph : H.endpoint.GraphRecipe)
    (passive : ScheduledPreparedPosition.AllSteps H.path (Instruction.FixesFirst l)) :
    ∀ p ∈ H.path, ∀ (i : Fin n) (j : Fin p.before.n), i.val = j.val → i.val < l →
      ∀ x, p.input x (Fin.castAdd p.before.k j) = x (Fin.castAdd k i) := by
  change KeepsFirst l n k H.path
  change ScheduledPreparedPosition.AllSteps H.path Instruction.IsGraphStep at graph
  induction H with
  | start | startRetested => intro p hp; exact (List.not_mem_nil hp).elim
  | absorb H f valid read pos ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp passive).1
      (ScheduledPreparedPosition.allSteps_append.mp graph).1
    exact keeps_append H prev (.absorb f) read.storedMap.map read.storedMap.subsequence
      read.storedMap.strictMono (fun x i _ => ⟨i, rfl, rfl⟩)
  | narrow H U W ready cut ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp passive).1
      (ScheduledPreparedPosition.allSteps_append.mp graph).1
    exact keeps_append H prev (.narrow U W) (cut.scheduledScalarMap ready).map id strictMono_id
      (fun x i _ => ⟨i, rfl, rfl⟩)
  | adjust H offset small fixed ok ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp passive).1
      (ScheduledPreparedPosition.allSteps_append.mp graph).1
    exact keeps_append H prev .adjust id id strictMono_id (fun _ i _ => ⟨i, rfl, rfl⟩)
  | subsequence H s hs ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp passive).1
      (ScheduledPreparedPosition.allSteps_append.mp graph).1
    exact keeps_append H prev .select id s hs (fun _ i _ => ⟨i, rfl, rfl⟩)
  | move H change step ih =>
    obtain ⟨graph₁, ok⟩ := ScheduledPreparedPosition.allSteps_append.mp graph
    obtain ⟨passive₁, fixed⟩ := ScheduledPreparedPosition.allSteps_append.mp passive
    cases change with
    | passive | «section» => exact False.elim ok
    | affine _ c L =>
      refine keeps_append H (ih passive₁ graph₁) (.affine H.endpoint.b c L) (step.scalarMap 0).map
        step.clock step.strict ?_
      intro x i small
      refine ⟨i, rfl, ?_⟩
      exact ((affinePacketInput_ordinary (k := k) H.endpoint.b c L x i).trans
        (fixed (packetOrdinaryInput x) i small)).symm
  | @implicit Tag n d q b u Y W H idx ready reg step ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp passive).1
      (ScheduledPreparedPosition.allSteps_append.mp graph).1
    refine keeps_append H prev (.solve b u idx) (step.scalarMap 0).map step.clock step.strict ?_
    intro x i _
    refine ⟨Fin.castAdd q i, rfl, ?_⟩
    exact ((Fin.append_left (Fin.append (packetOrdinaryInput (n := n) (k := k) x) (step.branch.value x))
      (packetFreeInput (n := n) (k := k) x) (Fin.castAdd q i)).trans (Fin.append_left _ _ i)).symm

#print axioms passive_suffix

end Hilbert16.CleanRoom.ScheduledPreparedChain
