import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPlan
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # The calculation following a specified center equation -/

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

variable {U : ScheduledPreparedEndpoint source} {used : ∀ l : ℕ, Set (Space l)}

/-- The chosen occurrence of a solve, together with the actual
remaining map and its selection of reference points. Only the
operations strictly after this occurrence need Taylor replay.
Source: `05-elimination.tex:233–245,254–269,307–332`. -/
inductive ScheduledAfterSolve (U : ScheduledPreparedEndpoint source) (used : ∀ l : ℕ, Set (Space l)) :
    ScheduledPreparedPosition source (U.n+U.k) → Prop where
  | solved {Tag : Type} {M K N d q : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K}
      {c : Space N} {u : Space q}
      {Y : Fin (d+1) → RealPacketField Tag G (N+q) (Fin.append c u)}
      {C : PacketRegimeWitness (Y 0).core} (H : ScheduledPreparedChain source free Y C)
      (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx)
      (step : ScheduledPreparedRegularStep (Stage.system Y idx H.solverReady reg) Y C)
      (map : Space (U.n+U.k) → Space (N+K)) (clock : ℕ → ℕ) (strict : StrictMono clock)
      (replay : ScheduledCanReplay (H.implicit idx H.solverReady reg step).endpoint U map clock used) :
      ScheduledAfterSolve U used
        ⟨H.endpoint, .solve c u idx, (step.scalarMap 0).map ∘ map,
          step.clock ∘ clock, step.strict.comp strict⟩

def solveInstruction : Instruction → Prop
  | .solve _ _ _ => True
  | _ => False

def listedInstruction (used : ∀ l : ℕ, Set (Space l)) : Instruction → Prop
  | .absorb f => f.Monomials ⊆ used _
  | _ => True

def ScheduledReplayTail (U : ScheduledPreparedEndpoint source) (used : ∀ l : ℕ, Set (Space l)) : Prop :=
  ∀ p ∈ U.path, solveInstruction p.instruction →
    (∀ q ∈ U.path, p.before.path.length < q.before.path.length → listedInstruction used q.instruction) →
    ScheduledAfterSolve U used p

namespace ScheduledAfterSolve

theorem extend {p : ScheduledPreparedPosition source (D.n+D.k)} (h : ScheduledAfterSolve D used p)
    {f : Space (E.n+E.k) → Space (D.n+D.k)} {s : ℕ → ℕ} (strict : StrictMono s)
    (last : ScheduledCanReplay D E f s used) :
    ScheduledAfterSolve E used
      ⟨p.before, p.instruction, p.input ∘ f, p.index ∘ s, p.strict.comp strict⟩ := by
  cases h with
  | solved H idx reg step map clock hs replay =>
    exact .solved H idx reg step (map ∘ f) (clock ∘ s) (hs.comp strict)
      (ScheduledCanReplay.comp strict replay last)

end ScheduledAfterSolve

namespace ScheduledReplayTail

def Ordered (E : ScheduledPreparedEndpoint source) : Prop :=
  ∀ p ∈ E.path, p.before.path.length < E.path.length

theorem append {f : Space (E.n+E.k) → Space (D.n+D.k)} {s : ℕ → ℕ}
    (i : Instruction) (strict : StrictMono s)
    (path : E.path = ScheduledPreparedPosition.append D D.path i f s strict)
    (earlier : Ordered D ∧ ScheduledReplayTail D used)
    (last : listedInstruction used i → ScheduledCanReplay D E f s used)
    (solved : solveInstruction i → ScheduledAfterSolve E used ⟨D, i, f, s, strict⟩) :
    Ordered E ∧ ScheduledReplayTail E used := by
  have length : E.path.length = D.path.length + 1 := by
    rw [path]
    simp [ScheduledPreparedPosition.append]
  have final : (⟨D, i, f, s, strict⟩ : ScheduledPreparedPosition source (E.n+E.k)) ∈ E.path := by
    rw [path]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have prior (p : ScheduledPreparedPosition source (D.n+D.k)) (hp : p ∈ D.path) :
      (⟨p.before, p.instruction, p.input ∘ f, p.index ∘ s, p.strict.comp strict⟩ :
        ScheduledPreparedPosition source (E.n+E.k)) ∈ E.path := by
    rw [path]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  constructor
  · intro p hp
    rw [length]
    rw [path, ScheduledPreparedPosition.append, List.mem_append] at hp
    rcases hp with earlier' | last'
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier'
      exact Nat.lt_succ_of_lt (earlier.1 q hq)
    · obtain rfl := List.mem_singleton.mp last'
      exact Nat.lt_succ_self _
  · intro p hp
    rw [path, ScheduledPreparedPosition.append, List.mem_append] at hp
    rcases hp with earlier' | last'
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier'
      intro isSolve listed
      have tail := earlier.2 q hq isSolve (fun r hr lt => listed _ (prior r hr) lt)
      exact tail.extend strict (last (listed _ final (earlier.1 q hq)))
    · obtain rfl := List.mem_singleton.mp last'
      exact fun h _ => solved h

#print axioms append

end ScheduledReplayTail

#print axioms ScheduledAfterSolve.extend

end Hilbert16.CleanRoom.Route
