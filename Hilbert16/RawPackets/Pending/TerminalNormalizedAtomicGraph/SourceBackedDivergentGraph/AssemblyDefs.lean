import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.GeneratedUsedCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Finite simultaneous replacements of independent terminal jets -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.SourceBackedGraph
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalRecords
open scoped Topology

variable {B D count N : ℕ} (P : Fin count → PrimitiveCall B)
  (old : Fin B ↪ Fin D) (sequence : ℕ → Space D)

/-- The invariant for a finite collection of processed original calls.
Every replacement is an identity on the original open graph base.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
structure Assembly (done : Finset (Fin count)) where
  added : ℕ
  graph : RegularGraph D added
  admitted : ∀ q, sequence q ∈ graph.base
  callCount : ℕ
  call : Fin callCount → PrimitiveCall (D+added)
  sources : ∀ j, PrimitiveLibraryChartCohortSources (call j).primitive.library
  regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (call j)
    (fun q => Fin.append (sequence q) (graph.branch (sequence q))))
  equation : Fin added → TerminalExpression call
  finite_equation : ∀ z ∈ graph.ambient, ∀ j,
    (equation j).RegularAt z ∧ (equation j).eval z = graph.equation z j
  jet : ∀ j, List (Fin (P j).argumentCount) → TerminalExpression call
  jet_correct : ∀ x ∈ graph.base, ∀ j ∈ done, ∀ word,
    word.length ≤ N →
    (jet j word).RegularAt (Fin.append x (graph.branch x)) ∧
      (jet j word).eval (Fin.append x (graph.branch x)) =
        independentJet word (P j).primitive.kernel.transfer ((P j).arguments (fun i => x (old i)))

/-- The empty collection introduces no coordinates or primitive calls. -/
def empty : Assembly (N := N) P old sequence ∅ where
  added := 0
  graph := trivialEnlargedGraph D
  admitted := fun _ => Set.mem_univ _
  callCount := 0
  call := Fin.elim0
  sources := fun j => Fin.elim0 j
  regimes := fun j => Fin.elim0 j
  equation := Fin.elim0
  finite_equation := fun _ _ j => Fin.elim0 j
  jet := fun _ _ => .constant 0
  jet_correct := fun _ _ _ h => False.elim (Finset.notMem_empty _ h)

/-- Original argument slots retain the entire original tuple as a first block. -/
def slots {done : Finset (Fin count)} (C : Assembly (N := N) P old sequence done)
    (j : Fin count) : Fin (P j).argumentCount ↪ Fin (D+C.added) :=
  ((P j).slot.trans old).trans (Fin.castAddEmb C.added)

theorem slots_arguments {done : Finset (Fin count)} (C : Assembly (N := N) P old sequence done)
    (j : Fin count) (x : Space D) :
    terminalGraphArguments C.graph (terminalSlotProjection (slots P old sequence C j)) x =
      (P j).arguments (fun i => x (old i)) := by
  ext i
  simp [terminalGraphArguments, terminalSlotProjection, terminalBranchLift,
    slots, PrimitiveCall.arguments]

theorem word_mem {r : ℕ} (word : List (Fin r)) (h : word.length ≤ N) :
    word ∈ wordsThrough r N := by
  classical
  unfold wordsThrough
  apply Finset.mem_biUnion.mpr
  refine ⟨word.length, Finset.mem_range.mpr (by omega), ?_⟩
  exact Finset.mem_image.mpr ⟨word.get, Finset.mem_univ _, by simp⟩

end Hilbert16.RawPackets.SourceBackedGraph
