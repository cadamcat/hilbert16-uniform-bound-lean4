import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraph
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Source libraries and independent regimes on the appended argument graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a d b calls : ℕ} (G : RegularGraph a d) (P : Fin calls → PrimitiveCall (a + d))
  (source : PrimitiveCall b) (args : Fin b → TerminalExpression P)
  (hreg : ∀ z ∈ G.ambient, ∀ j, (args j).RegularAt z)
  (hadmit : ∀ x ∈ G.base, source.arguments (fun j => (args j).eval (Fin.append x (G.branch x))) ∈
    source.primitive.kernel.domain)

theorem terminalSourceArgumentGraph_sources
    (old : ∀ j, PrimitiveLibraryChartCohortSources (P j).primitive.library)
    (new : PrimitiveLibraryChartCohortSources source.primitive.library) :
    ∀ j, PrimitiveLibraryChartCohortSources (terminalAppendedCallFamily P source j).primitive.library := by
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [terminalAppendedCallFamily_old]
    exact old k
  · rw [terminalAppendedCallFamily_new]
    exact new

/-- Old calls retain their exact coordinate projections, including every
mixed auxiliary guard. The new call reads the appended argument block and
keeps its own source regime on that same independent call family.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871. -/
theorem terminalSourceArgumentGraph_regimes (sequence : ℕ → Space a)
    (old : ∀ j, Nonempty (TerminalCallSequenceRegime (P j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (new : Nonempty (TerminalCallSequenceRegime source
      (fun n j => (args j).eval (Fin.append (sequence n) (G.branch (sequence n)))))) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (terminalAppendedCallFamily P source j)
      (fun n => Fin.append (sequence n) ((terminalSourceArgumentGraph G source args hreg hadmit).branch (sequence n)))) := by
  let T := terminalSourceArgumentGraph G source args hreg hadmit
  have hproject (n : ℕ) : terminalExtensionOldProjection a d b (Fin.append (sequence n) (T.branch (sequence n))) =
      Fin.append (sequence n) (G.branch (sequence n)) := by
    rw [terminalSourceArgumentGraph_branch, terminalExtensionOldProjection_append]
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [terminalAppendedCallFamily_old]
    obtain ⟨room⟩ := old k
    exact ⟨terminalExtendedCallRegime b (P k) _ _ hproject room⟩
  · rw [terminalAppendedCallFamily_new]
    obtain ⟨room⟩ := new
    refine ⟨terminalCallRegime_rename source (terminalExtensionNewEmbedding a d b) _ ?_⟩
    have heq : (fun n j => (Fin.append (sequence n) (T.branch (sequence n)))
        (terminalExtensionNewEmbedding a d b j)) =
        (fun n j => (args j).eval (Fin.append (sequence n) (G.branch (sequence n)))) := by
      funext n
      rw [terminalExtensionNewEmbedding_projection, terminalSourceArgumentGraph_branch,
        terminalExtensionNewProjection_append]
    rw [heq]
    exact room

end Hilbert16.RawPackets
