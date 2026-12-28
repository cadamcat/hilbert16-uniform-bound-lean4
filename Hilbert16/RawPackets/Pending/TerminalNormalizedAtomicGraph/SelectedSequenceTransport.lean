import Hilbert16.Blueprint.Matching.Clearing.DemandOrder
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.JetLifts.PrimitiveOrder2
import Hilbert16.Blueprint.Matching.JetLifts.UsedCalls2
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Retaining terminal graphs after preliminary subsequence selection -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A bounded corner of a preliminary subsequence is a bounded corner of
the original sequence with the same graph rewritings and extensions.
Source: 11-counting.tex:724–836. -/
def boundedTerminalCornerFromSubsequence {a n m extra : ℕ} {S : OpenSystem a n m}
    {E : TerminalSystem S} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (C : BoundedTerminalJetCorner E G (sequence ∘ σ)) :
    BoundedTerminalJetCorner E G sequence where
  subsequence := σ ∘ C.subsequence
  strictMono := hσ.comp C.strictMono
  originalLimit := C.originalLimit
  original_converges := C.original_converges
  domain := C.domain
  rewriting := C.rewriting
  admitted := C.admitted
  bounded := C.bounded

/-- A graph constructed on a selected subsequence retains its actual
equations, old zero germs and divergent coordinate on the original sequence.
Source: 11-counting.tex:724–778,838–854. -/
def divergentTerminalGraphFromSubsequence {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (T : DivergentTerminalGraph G (sequence ∘ σ)) :
    DivergentTerminalGraph G sequence where
  added := T.added
  graph := T.graph
  subsequence := σ ∘ T.subsequence
  strictMono := hσ.comp T.strictMono
  admissible := T.admissible
  callCount := T.callCount
  call := T.call
  equationCount := T.equationCount
  equation := T.equation
  domain := T.domain
  domain_open := T.domain_open
  regular := T.regular
  retains := T.retains
  zero_germ := T.zero_germ
  coordinate := T.coordinate
  diverges := T.diverges

/-- Preliminary ratio selection preserves the SAME normalized independent
calls, libraries, rooms and atomic presentation when returned to the old
sequence. Only the recorded subsequence map is composed.
Source: 11-counting.tex:724–778,838–871. -/
def normalizedTerminalGraphFromSubsequence {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (N : NormalizedTerminalAtomicGraph G (sequence ∘ σ)) :
    NormalizedTerminalAtomicGraph G sequence where
  graph := divergentTerminalGraphFromSubsequence σ hσ N.graph
  presentation := {
    count := N.presentation.count
    atom := N.presentation.atom
    polynomial := N.presentation.polynomial
    equation := N.presentation.equation
    regular := N.presentation.regular }
  calls := N.calls
  sources := N.sources
  ordinary_limits := by
    intro i
    have h := N.ordinary_limits i
    cases hAtom : N.presentation.atom i with
    | coordinate j => trivial
    | primitive j word => trivial
    | affineExponential c a => trivial
    | ordinaryAnalytic arity op slot =>
      simp only [hAtom] at h
      obtain ⟨limit, hlimit, hconverges⟩ := h
      exact ⟨limit, hlimit, hconverges⟩

end Hilbert16.RawPackets
