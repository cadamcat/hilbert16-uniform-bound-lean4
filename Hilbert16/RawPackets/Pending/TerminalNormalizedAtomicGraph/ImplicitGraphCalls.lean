import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphPullback
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Exact source libraries and independent regimes after implicit pullback -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.TerminalRecords

variable {a d b r p q : ℕ}

theorem terminalImplicitGraphPullback_branch (G : RegularGraph a d) (H : RegularGraph b r)
    (A : Space (a+d) →L[ℝ] Space b) (x : Space a) :
    (terminalImplicitGraphPullback G H A).branch x =
      Fin.append (G.branch x) (H.branch (terminalGraphArguments G A x)) := rfl

theorem terminalImplicitGraphPullback_old (G : RegularGraph a d) (H : RegularGraph b r)
    (A : Space (a+d) →L[ℝ] Space b) (x : Space a) :
    terminalExtensionOldProjection a d r (Fin.append x ((terminalImplicitGraphPullback G H A).branch x)) =
      Fin.append x (G.branch x) := by
  rw [terminalImplicitGraphPullback_branch,terminalExtensionOldProjection_append]

theorem terminalImplicitGraphPullback_inner (G : RegularGraph a d) (H : RegularGraph b r)
    (A : Space (a+d) →L[ℝ] Space b) (x : Space a) :
    terminalImplicitGraphProjection A (Fin.append x ((terminalImplicitGraphPullback G H A).branch x)) =
      Fin.append (terminalGraphArguments G A x) (H.branch (terminalGraphArguments G A x)) := by
  rw [terminalImplicitGraphPullback_branch,terminalImplicitGraphProjection_append]
  rfl

theorem terminalImplicitCallFamily_admitted (G : RegularGraph a d) (H : RegularGraph b r)
    (P : Fin p → PrimitiveCall (a+d)) (Q : Fin q → PrimitiveCall (b+r)) (ι : Fin b ↪ Fin (a+d))
    (hP : ∀ z ∈ G.ambient, ∀ j, (P j).arguments z ∈ (P j).primitive.kernel.domain)
    (hQ : ∀ z ∈ H.ambient, ∀ j, (Q j).arguments z ∈ (Q j).primitive.kernel.domain)
    {z : Space (a+(d+r))} (hz : z ∈ (terminalImplicitGraphPullback G H (terminalSlotProjection ι)).ambient) :
    ∀ j, (terminalImplicitCallFamily P Q ι j).arguments z ∈
      (terminalImplicitCallFamily P Q ι j).primitive.kernel.domain := by
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [terminalImplicitCallFamily_old]
    rw [terminalExtendCall_arguments]
    exact hP _ hz.1 k
  · rw [terminalImplicitCallFamily_inner]
    rw [renameCall_arguments,terminalImplicitInnerEmbedding_projection]
    exact hQ _ hz.2 k

theorem terminalImplicitCallFamily_sources (P : Fin p → PrimitiveCall (a+d))
    (Q : Fin q → PrimitiveCall (b+r)) (ι : Fin b ↪ Fin (a+d))
    (hP : ∀ j, PrimitiveLibraryChartCohortSources (P j).primitive.library)
    (hQ : ∀ j, PrimitiveLibraryChartCohortSources (Q j).primitive.library) :
    ∀ j, PrimitiveLibraryChartCohortSources (terminalImplicitCallFamily P Q ι j).primitive.library := by
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [terminalImplicitCallFamily_old]
    exact hP k
  · rw [terminalImplicitCallFamily_inner]
    exact hQ k

/-- The full old and inner coordinate tuples project back exactly,
including auxiliary coordinates used by independent call chambers. The
renamed calls retain their original sources and their original regimes.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:838–871. -/
theorem terminalImplicitCallFamily_regimes (G : RegularGraph a d) (H : RegularGraph b r)
    (P : Fin p → PrimitiveCall (a+d)) (Q : Fin q → PrimitiveCall (b+r)) (ι : Fin b ↪ Fin (a+d))
    (sequence : ℕ → Space a)
    (hP : ∀ j, Nonempty (TerminalCallSequenceRegime (P j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (hQ : ∀ j, Nonempty (TerminalCallSequenceRegime (Q j)
      (fun n => Fin.append (terminalGraphArguments G (terminalSlotProjection ι) (sequence n))
        (H.branch (terminalGraphArguments G (terminalSlotProjection ι) (sequence n)))))) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (terminalImplicitCallFamily P Q ι j)
      (fun n => Fin.append (sequence n)
        ((terminalImplicitGraphPullback G H (terminalSlotProjection ι)).branch (sequence n)))) := by
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [terminalImplicitCallFamily_old]
    obtain ⟨room⟩ := hP k
    exact ⟨terminalExtendedCallRegime r (P k) _ _
      (fun n => terminalImplicitGraphPullback_old G H _ (sequence n)) room⟩
  · rw [terminalImplicitCallFamily_inner]
    obtain ⟨room⟩ := hQ k
    apply Nonempty.intro
    apply terminalCallRegime_rename (Q k) (terminalImplicitInnerEmbedding ι)
    have heq : (fun n j => (Fin.append (sequence n)
        ((terminalImplicitGraphPullback G H (terminalSlotProjection ι)).branch (sequence n)))
          (terminalImplicitInnerEmbedding ι j)) =
        (fun n => Fin.append (terminalGraphArguments G (terminalSlotProjection ι) (sequence n))
          (H.branch (terminalGraphArguments G (terminalSlotProjection ι) (sequence n)))) := by
      funext n
      rw [terminalImplicitInnerEmbedding_projection,terminalImplicitGraphPullback_inner]
    rw [heq]
    exact room

end Hilbert16.RawPackets
