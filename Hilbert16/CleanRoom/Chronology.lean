import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-!
# Chronological prefixes

Each position in a history has its own independent inputs. Pull the
later inputs back to each position by composing the computed step
maps. These maps retain the trial unknowns before a regular solve.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination


variable {Tag₀ Tag : Type} {m₀ k₀ n₀ m k n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The exact instructions of the fixed finite calculation. Increasing
a Taylor depth can change the stored expressions. A retest, in contrast,
uses the same expressions with raised exponents and reindexed inputs.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:254–281,403–413`. -/
inductive Instruction where
  | absorb {count n m k : ℕ} (formula : PacketFormula count n m k)
  | affine {n : ℕ} (old new : Space n) (linear : Space n ≃L[ℝ] Space n)
  | passive {q : ℕ} (point : Space q)
  | restrict (n : ℕ)
  | solve {n q d : ℕ} (source : Space n) (root : Space q) (indices : Fin q → Fin (d + 1))
  | narrow {n k : ℕ} (ordinary : Set (Space n)) (free : Set (Space k))
  | select
  | adjust

/-- An earlier stage, with the instruction it precedes. The input and
index of this position are calculated by `StageHistory.path`. -/
structure Position (source : RootCertificate P A) (N : ℕ) where
  before : Endpoint source
  instruction : Instruction
  input : Space N → Space (before.n + before.k)
  index : ℕ → ℕ

def Move.instruction : {n l : ℕ} → {b : Space n} → {c : Space l} → Move b c → Instruction
  | _, _, _, _, .affine b c L => .affine b c L
  | _, _, _, _, .passive _ r _ _ => .passive r
  | _, _, _, _, .section n => .restrict n

namespace Position

/-- Append one step to all the maps already calculated, then add its
own position. Source: `05-elimination.tex:256–262,319–332`. -/
def append {N : ℕ} (E : Endpoint source)
    (ps : List (Position source (E.n + E.k))) (i : Instruction)
    (f : Space N → Space (E.n + E.k)) (s : ℕ → ℕ) : List (Position source N) :=
  ps.map (fun p => ⟨p.before, p.instruction, p.input ∘ f, p.index ∘ s⟩) ++ [⟨E,i,f,s⟩]

end Position

/-- Evaluate every chronological prefix, including the actual equation
slots, affine changes, and the graph maps used after regular solves.
Source: `05-elimination.tex:48–58,254–269,408–435,660–673`. -/
def StageChain.path {free : Fin k₀ ↪o Fin k} : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d + 1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    StageChain source free Y B → List (Position source (n + k))
  | _, _, _, _, _, _, .start _ _ => []
  | _, _, _, _, _, _, .absorb (Y := Y) (B := B) H ready f _ ok _ can =>
      let N := (Stage.store_tail Y B f ok ready can).choose
      Position.append H.endpoint H.path (.absorb f) id (fun a => a + N)
  | _, _, _, _, _, _, .move H M _ _ =>
      Position.append H.endpoint H.path M.instruction (M.input k) id
  | _, _, _, _, _, _, .implicit (b := b) (u := u) (Y := Y) (B := B) H idx ready reg ok s _ _ =>
      Position.append H.endpoint H.path (.solve b u idx)
        ((Stage.solveWithRaws Y B idx ready reg).get ok).input s
  | _, _, _, _, _, _, .adjust H _ _ _ _ => Position.append H.endpoint H.path .adjust id id
  | _, _, _, _, _, _, .narrow H U W _ _ => Position.append H.endpoint H.path (.narrow U W) id id
  | _, _, _, _, _, _, .subsequence H s _ =>
      Position.append H.endpoint H.path .select id s

def StageHistory.path {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B) := H.chain.path

namespace Endpoint

def path (E : Endpoint source) := E.history.path

def instructions (E : Endpoint source) := E.path.map Position.instruction

/-- Actual ancestry of stages within one calculation. In particular
agreement of the lists of instruction kinds is insufficient.
Source: `05-elimination.tex:256–262,653–673`. -/
def Earlier (D E : Endpoint source) : Prop :=
  D = E ∨ ∃ p ∈ E.path, p.before = D

/-- The suffix input on an ancestor is computed by the same step maps.
In the empty case it is the identity. -/
def inputAt (D E : Endpoint source) (h : D.Earlier E) :
    Space (E.n + E.k) → Space (D.n + D.k) := by
  classical
  by_cases eq : D = E
  · subst D
    exact id
  · exact (h.resolve_left eq).choose_spec.2 ▸ (h.resolve_left eq).choose.input

open Classical in
def indexAt (D E : Endpoint source) (h : D.Earlier E) : ℕ → ℕ :=
  if eq : D = E then id else (h.resolve_left eq).choose.index

end Endpoint

#print axioms StageHistory.path
#print axioms Endpoint.inputAt

end Hilbert16.CleanRoom
