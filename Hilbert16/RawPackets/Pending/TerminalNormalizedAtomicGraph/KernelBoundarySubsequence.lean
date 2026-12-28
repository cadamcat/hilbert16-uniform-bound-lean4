import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallRegimeSubsequence
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Complete independent kernel reductions on compatible subsequences -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {words : Finset (List (Fin a))}
  {sequence : ℕ → Space a}

/-- Restore an earlier sequence while retaining the identical finite
rewriting, libraries and actual graph anchors. Source: 11-counting.tex:724–778. -/
def kernelBoundaryReductionFromSubsequence (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (R : KernelBoundaryReduction K words (sequence ∘ σ)) : KernelBoundaryReduction K words sequence where
  subsequence := σ ∘ R.subsequence
  strictMono := hσ.comp R.strictMono
  rewriting := R.rewriting
  admissible := R.admissible
  alternative := R.alternative

/-- Further selection changes only the retained indices. A bounded
corner keeps its same limit and extensions; a divergent corner keeps its
same coordinate. All old-jet identities and regular graphs are unchanged.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778,838–871. -/
def kernelBoundaryReductionAlong (R : KernelBoundaryReduction K words sequence)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) : KernelBoundaryReduction K words sequence where
  subsequence := R.subsequence ∘ σ
  strictMono := R.strictMono.comp hσ
  rewriting := R.rewriting
  admissible := fun n => R.admissible (σ n)
  alternative := by
    rcases R.alternative with hb | hd
    · obtain ⟨B⟩ := hb
      exact Or.inl ⟨⟨B.limit,B.converges.comp hσ.tendsto_atTop,
        B.graph_analytic,B.primitive_extension⟩⟩
    · obtain ⟨D⟩ := hd
      exact Or.inr ⟨⟨D.coordinate,D.diverges.comp hσ.tendsto_atTop⟩⟩

theorem kernelBoundaryReductionAlong_regimes (R : KernelBoundaryReduction K words sequence)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j) (kernelBoundaryGraphSequence R))) :
    ∀ j, Nonempty (TerminalCallSequenceRegime ((kernelBoundaryReductionAlong R σ hσ).rewriting.call j)
      (kernelBoundaryGraphSequence (kernelBoundaryReductionAlong R σ hσ))) := by
  intro j
  obtain ⟨room⟩ := regimes j
  exact ⟨terminalCallRegime_subsequence (R.rewriting.call j) (kernelBoundaryGraphSequence R)
    σ hσ.tendsto_atTop room⟩

end Hilbert16.RawPackets
