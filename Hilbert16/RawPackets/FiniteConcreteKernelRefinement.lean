import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelBoundarySubsequence
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Concrete plan sources through finite successive kernel refinement

Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint
universe u

/-- Hereditary independent reductions for a finite collection have one
common strict selection. Each step retains the preceding exact rewritings,
concrete plan sources and independent regimes on the further selected sequence.
Source: 11-counting.tex:724–767; 10-terminal.tex:890–945,973–1029. -/
private theorem finite_kernel_boundary_reductions_of_hereditary_with_sources
    (source : ∀ {arity : ℕ} {K : ScalarKernel arity} {model : PrimitiveCertificate K},
      RetestablePrimitiveLibrary model → Prop)
    {ι : Type u} (arity : ι → ℕ) (kernel : ∀ j, ScalarKernel (arity j))
    (words : ∀ j, Finset (List (Fin (arity j))))
    (sequence : ∀ j, ℕ → Space (arity j)) (used : Finset ι)
    (supply : ∀ j ∈ used, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ R : KernelBoundaryReduction (kernel j) (words j) (sequence j ∘ σ),
        (∀ i, source (R.rewriting.call i).primitive.library) ∧
        ∀ i, Nonempty (TerminalCallSequenceRegime (R.rewriting.call i)
          (kernelBoundaryGraphSequence R))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j ∈ used,
      ∃ R : KernelBoundaryReduction (kernel j) (words j) (sequence j),
        R.subsequence = σ ∧
        (∀ i, source (R.rewriting.call i).primitive.library) ∧
        ∀ i, Nonempty (TerminalCallSequenceRegime (R.rewriting.call i)
          (kernelBoundaryGraphSequence R)) := by
  classical
  induction used using Finset.induction_on with
  | empty =>
    exact ⟨id, strictMono_id, fun j hj => False.elim (Finset.notMem_empty j hj)⟩
  | @insert j rest hj ih =>
    obtain ⟨τ, hτ, previous⟩ := ih (fun k hk => supply k (Finset.mem_insert_of_mem hk))
    obtain ⟨R, libraries, regimes⟩ := supply j (Finset.mem_insert_self j rest) τ hτ
    refine ⟨τ ∘ R.subsequence, hτ.comp R.strictMono, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨kernelBoundaryReductionFromSubsequence τ hτ R, rfl, libraries, regimes⟩
    · obtain ⟨old, hindex, oldLibraries, oldRegimes⟩ := previous k hk
      refine ⟨kernelBoundaryReductionAlong old R.subsequence R.strictMono, ?_,
        oldLibraries, kernelBoundaryReductionAlong_regimes old R.subsequence R.strictMono oldRegimes⟩
      change old.subsequence ∘ R.subsequence = τ ∘ R.subsequence
      rw [hindex]

theorem finite_concrete_kernel_boundary_reductions_of_hereditary
    {ι : Type u} (arity : ι → ℕ) (kernel : ∀ j, ScalarKernel (arity j))
    (words : ∀ j, Finset (List (Fin (arity j))))
    (sequence : ∀ j, ℕ → Space (arity j)) (used : Finset ι)
    (supply : ∀ j ∈ used, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ R : KernelBoundaryReduction (kernel j) (words j) (sequence j ∘ σ),
        (∀ i, PrimitiveLibraryConcretePlanSources (R.rewriting.call i).primitive.library) ∧
        ∀ i, Nonempty (TerminalCallSequenceRegime (R.rewriting.call i)
          (kernelBoundaryGraphSequence R))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j ∈ used,
      ∃ R : KernelBoundaryReduction (kernel j) (words j) (sequence j),
        R.subsequence = σ ∧
        (∀ i, PrimitiveLibraryConcretePlanSources (R.rewriting.call i).primitive.library) ∧
        ∀ i, Nonempty (TerminalCallSequenceRegime (R.rewriting.call i)
          (kernelBoundaryGraphSequence R)) :=
  finite_kernel_boundary_reductions_of_hereditary_with_sources (fun L => PrimitiveLibraryConcretePlanSources L)
    arity kernel words sequence used supply

/-- The common strict selection retains each call's forward source. -/
theorem finite_forward_kernel_boundary_reductions_of_hereditary
    {ι : Type u} (arity : ι → ℕ) (kernel : ∀ j, ScalarKernel (arity j))
    (words : ∀ j, Finset (List (Fin (arity j))))
    (sequence : ∀ j, ℕ → Space (arity j)) (used : Finset ι)
    (supply : ∀ j ∈ used, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ R : KernelBoundaryReduction (kernel j) (words j) (sequence j ∘ σ),
        (∀ i, PrimitiveLibraryForwardPlanSources (R.rewriting.call i).primitive.library) ∧
        ∀ i, Nonempty (TerminalCallSequenceRegime (R.rewriting.call i)
          (kernelBoundaryGraphSequence R))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j ∈ used,
      ∃ R : KernelBoundaryReduction (kernel j) (words j) (sequence j),
        R.subsequence = σ ∧
        (∀ i, PrimitiveLibraryForwardPlanSources (R.rewriting.call i).primitive.library) ∧
        ∀ i, Nonempty (TerminalCallSequenceRegime (R.rewriting.call i)
          (kernelBoundaryGraphSequence R)) :=
  finite_kernel_boundary_reductions_of_hereditary_with_sources (fun L => PrimitiveLibraryForwardPlanSources L)
    arity kernel words sequence used supply

#print axioms finite_forward_kernel_boundary_reductions_of_hereditary

end Hilbert16.RawPackets
