import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteActualSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteJetRewriting
/-! # Boundary-finite reduction with a concrete source plan

The call, whole middle, endpoints and source graph keep the same integer
source. Every rewriting call uses that source library.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryFiniteSource D limit)

private theorem mixed_boundary_finite_reduction_of_graph_with_librarySources
    (source : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J},
      RetestablePrimitiveLibrary model → Prop)
    (hQ : source F.source.library)
    (B : MixedBoundaryFiniteCall F) (graph : B.FiniteSourceGraph)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, source (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨σ, hσ, O, _, room, hdiv, _, htail⟩ := graph
  let W := F.finiteJetRewriting B.cut B.cut_positive.le O words
  let R : KernelBoundaryReduction K words sequence := {
    subsequence := fun n => F.index (B.subsequence (σ n))
    strictMono := F.index_strictMono.comp (B.strictMono.comp hσ)
    rewriting := W
    admissible := fun n => (htail n).1
    alternative := Or.inr ⟨{
      coordinate := (0 : Fin (MixedIntegerArity D.spec)).natAdd a
      diverges := hdiv }⟩ }
  refine ⟨R, fun _ => hQ, ?_⟩
  intro j
  exact ⟨.large (Classical.choice room)⟩

theorem mixed_boundary_finite_reduction_with_librarySources
    (source : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J},
      RetestablePrimitiveLibrary model → Prop)
    (hQ : source F.source.library)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit))
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, source (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨B⟩ := mixed_boundary_finite_call_exists F admitted converges large
  have whole := mixed_boundary_finite_actual_whole_middle F B admitted large
  have endpoints := mixed_boundary_finite_actual_endpoint_operations B working admitted large whole
  have full := mixed_boundary_finite_actual_full_composition B endpoints
  have graph := mixed_boundary_finite_actual_source_graph B large full
  exact mixed_boundary_finite_reduction_of_graph_with_librarySources F source hQ B graph words

end Hilbert16.RawPackets
