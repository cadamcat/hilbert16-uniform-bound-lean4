import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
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
/-! # The chronological positions of the prepared calculation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- A prepared endpoint packages its actual list, anchors and history.
Source: `05-elimination.tex:48–67,254–269,653–673`. -/
structure ScheduledPreparedEndpoint (source : RootCertificate P A) where
  Tag : Type
  m : ℕ
  k : ℕ
  n : ℕ
  d : ℕ
  F : FlagSignature m k
  b : Space n
  slots : Fin (d + 1) → RealPacketField Tag F n b
  anchors : PacketRegimeWitness (slots 0).core
  oldFree : Fin k₀ ↪o Fin k
  chain : ScheduledPreparedChain source oldFree slots anchors

namespace ScheduledPreparedChain

variable {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {free : Fin k₀ ↪o Fin k}

def endpoint (H : ScheduledPreparedChain source free Y B) : ScheduledPreparedEndpoint source :=
  ⟨Tag, m, k, n, d, F, b, Y, B, free, H⟩

end ScheduledPreparedChain

/-- Each position is an actual earlier endpoint. The coordinate map and
clock read it from the current endpoint by the realized suffix.
Source: `05-elimination.tex:256–262,319–332,653–673`. -/
structure ScheduledPreparedPosition (source : RootCertificate P A) (N : ℕ) where
  before : ScheduledPreparedEndpoint source
  instruction : Instruction
  input : Space N → Space (before.n + before.k)
  index : ℕ → ℕ
  strict : StrictMono index

namespace ScheduledPreparedPosition

/-- Append the selected change to the maps of all actual earlier
positions and then record the change's own preceding position. -/
def append {N : ℕ} (E : ScheduledPreparedEndpoint source)
    (ps : List (ScheduledPreparedPosition source (E.n + E.k))) (i : Instruction)
    (f : Space N → Space (E.n + E.k)) (s : ℕ → ℕ) (strict : StrictMono s) :
    List (ScheduledPreparedPosition source N) :=
  ps.map (fun p => ⟨p.before, p.instruction, p.input ∘ f, p.index ∘ s, p.strict.comp strict⟩) ++
    [⟨E, i, f, s, strict⟩]

theorem append_index {N : ℕ} {E : ScheduledPreparedEndpoint source}
    {ps : List (ScheduledPreparedPosition source (E.n + E.k))} {i : Instruction}
    {f : Space N → Space (E.n + E.k)} {s : ℕ → ℕ} {strict : StrictMono s}
    (old : ∀ p ∈ ps, E.chain.index = p.before.chain.index ∘ p.index) :
    ∀ q ∈ append E ps i f s strict, E.chain.index ∘ s = q.before.chain.index ∘ q.index := by
  intro q hq
  rw [append, List.mem_append] at hq
  rcases hq with prior | last
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp prior
    exact congrArg (fun clock : ℕ → ℕ => clock ∘ s) (old p hp)
  · obtain rfl := List.mem_singleton.mp last
    rfl

end ScheduledPreparedPosition

namespace ScheduledPreparedChain

variable {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {free : Fin k₀ ↪o Fin k}

/-- Store the actual formula and actual equation slots as chronological
instructions, using their selected maps and clocks.
Source: `05-elimination.tex:48–58,254–269,408–435,653–673`. -/
def path : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d + 1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    ScheduledPreparedChain source free Y B → List (ScheduledPreparedPosition source (n + k))
  | _, _, _, _, _, _, .start _ _ _ => []
  | _, _, _, _, _, _, .startRetested _ _ => []
  | _, _, _, _, _, _, .absorb H f _ read _ =>
      ScheduledPreparedPosition.append H.endpoint H.path (.absorb f) read.storedMap.map
        read.storedMap.subsequence read.storedMap.strictMono
  | _, _, _, _, _, _, .move H M step =>
      ScheduledPreparedPosition.append H.endpoint H.path M.instruction (step.scalarMap 0).map step.clock step.strict
  | _, _, _, _, _, _, .narrow H U W prepared cut =>
      ScheduledPreparedPosition.append H.endpoint H.path (.narrow U W) (cut.scheduledScalarMap prepared).map id strictMono_id
  | _, _, _, _, _, _, .implicit (b := b) (u := u) H idx _ _ step =>
      ScheduledPreparedPosition.append H.endpoint H.path (.solve b u idx) (step.scalarMap 0).map step.clock step.strict
  | _, _, _, _, _, _, .adjust H _ _ _ _ =>
      ScheduledPreparedPosition.append H.endpoint H.path .adjust id id strictMono_id
  | _, _, _, _, _, _, .subsequence H s strict =>
      ScheduledPreparedPosition.append H.endpoint H.path .select id s strict

/-- The suffix position uses the same root clock as the complete history. -/
theorem path_index (H : ScheduledPreparedChain source free Y B) :
    ∀ p ∈ H.path, H.index = p.before.chain.index ∘ p.index := by
  induction H with
  | start | startRetested => simp only [path, List.not_mem_nil, false_implies, implies_true]
  | absorb _ _ _ _ _ ih => exact ScheduledPreparedPosition.append_index ih
  | move _ _ _ ih => exact ScheduledPreparedPosition.append_index ih
  | narrow _ _ _ _ _ ih => exact ScheduledPreparedPosition.append_index ih
  | implicit _ _ _ _ _ ih => exact ScheduledPreparedPosition.append_index ih
  | adjust _ _ _ _ _ ih => exact ScheduledPreparedPosition.append_index ih
  | subsequence _ _ _ ih => exact ScheduledPreparedPosition.append_index ih

end ScheduledPreparedChain

namespace ScheduledPreparedEndpoint

def path (E : ScheduledPreparedEndpoint source) := E.chain.path

def instructions (E : ScheduledPreparedEndpoint source) := E.path.map ScheduledPreparedPosition.instruction

/-- An earlier prepared endpoint is an actual position of the selected
history, or the endpoint itself. Source: `05-elimination.tex:256–262,653–673`. -/
def Earlier (D E : ScheduledPreparedEndpoint source) : Prop :=
  D = E ∨ ∃ p ∈ E.path, p.before = D

def inputAt (D E : ScheduledPreparedEndpoint source) (h : D.Earlier E) :
    Space (E.n + E.k) → Space (D.n + D.k) := by
  classical
  by_cases eq : D = E
  · subst D
    exact id
  · exact (h.resolve_left eq).choose_spec.2 ▸ (h.resolve_left eq).choose.input

open Classical in
def indexAt (D E : ScheduledPreparedEndpoint source) (h : D.Earlier E) : ℕ → ℕ :=
  if eq : D = E then id else (h.resolve_left eq).choose.index

theorem indexAt_strict (D E : ScheduledPreparedEndpoint source) (h : D.Earlier E) :
    StrictMono (D.indexAt E h) := by
  classical
  unfold indexAt
  split
  · exact strictMono_id
  · exact (h.resolve_left ‹D ≠ E›).choose.strict

end ScheduledPreparedEndpoint

#print axioms ScheduledPreparedChain.path
#print axioms ScheduledPreparedChain.path_index
#print axioms ScheduledPreparedEndpoint.inputAt
#print axioms ScheduledPreparedEndpoint.indexAt_strict

end Hilbert16.CleanRoom
