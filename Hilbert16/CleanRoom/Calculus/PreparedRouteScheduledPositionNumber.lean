import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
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
/-! # Indices of actual positions in a scheduled calculation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledPositions

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K}
  {c : Space N} {Y : Fin (d+1) → RealPacketField Tag G N c}
  {C : PacketRegimeWitness (Y 0).core}

private theorem numbered_append {n : ℕ} (i : Instruction)
    {f : Space n → Space (D.n+D.k)} {s : ℕ → ℕ} (hs : StrictMono s)
    (earlier : D.path.map (fun p => p.before.path.length) = List.range D.path.length) :
    let ps := ScheduledPreparedPosition.append D D.path i f s hs
    ps.map (fun p => p.before.path.length) = List.range ps.length := by
  intro ps
  simp only [ps, ScheduledPreparedPosition.append, List.map_append, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil, List.length_append, List.length_map,
    List.length_cons, List.length_nil, List.range_succ, earlier]

theorem numbered (H : ScheduledPreparedChain source free Y C) :
    H.path.map (fun p => p.before.path.length) = List.range H.path.length := by
  induction H with
  | start | startRetested => rfl
  | absorb H f _ read _ ih =>
    exact numbered_append (D := H.endpoint) (.absorb f) (f := read.storedMap.map)
      read.storedMap.strictMono ih
  | move H move step ih =>
    exact numbered_append (D := H.endpoint) move.instruction (f := (step.scalarMap 0).map) step.strict ih
  | narrow H U V ready cut ih =>
    exact numbered_append (D := H.endpoint) (.narrow U V)
      (f := (cut.scheduledScalarMap ready).map) strictMono_id ih
  | implicit H idx _ _ step ih =>
    rw [ScheduledPreparedChain.path]
    apply numbered_append
    exact ih
  | adjust H _ _ _ _ ih =>
    exact numbered_append (D := H.endpoint) .adjust (f := id) strictMono_id ih
  | subsequence H s hs ih =>
    exact numbered_append (D := H.endpoint) .select (f := id) hs ih

theorem index {p : ScheduledPreparedPosition source (E.n+E.k)} {j : ℕ}
    (member : E.path[j]? = some p) : p.before.path.length = j := by
  have eq : E.path.map (fun p => p.before.path.length) = List.range E.path.length := numbered E.chain
  have atj := congrArg (fun l : List ℕ => l[j]?) eq
  have lt : j < E.path.length := (List.getElem?_eq_some_iff.mp member).choose
  simp only [List.getElem?_map, member, Option.map_some, List.getElem?_eq_getElem
    (show j < (List.range E.path.length).length by rwa [List.length_range]), List.getElem_range,
    Option.some.injEq] at atj
  exact atj

theorem matching_right {α β : Type*} {r : α → β → Prop} {xs : List α} {ys : List β}
    (pairs : List.Forall₂ r xs ys) {j : ℕ} {y : β} (member : ys[j]? = some y) :
    ∃ x, xs[j]? = some x ∧ r x y := by
  induction pairs generalizing j with
  | nil => simp at member
  | cons h _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at member
      subst y
      exact ⟨_, rfl, h⟩
    | succ j => exact ih (j := j) member

#print axioms numbered
#print axioms index
#print axioms matching_right

end Hilbert16.CleanRoom.Route.ScheduledPositions
