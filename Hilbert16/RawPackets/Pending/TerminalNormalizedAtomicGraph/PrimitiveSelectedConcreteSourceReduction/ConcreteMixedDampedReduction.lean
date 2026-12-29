import Hilbert16.Blueprint.Kernels
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBProfileFractions
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedImplicitRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedInfiniteRatioReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerBoundaryReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointClockBound
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedDampedCalls
import Hilbert16.RawPackets.MixedForwardCohortSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelBoundarySubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableEventualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedOrdinaryClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFullMiddleCoordinates
/-! # Damped mixed boundary reduction with a concrete last-transfer plan

The two endpoint rewritings and the prepared source determine the last
transfer calls. The boundary reduction uses that same call family.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

/-- The final rewriting includes the original prepared middle call between
the two endpoint families. The added argument coordinates retain its library.
Source: 10-terminal.tex:973–1029; 11-counting.tex:838–871. -/
private theorem mixed_damped_middle_rewriting_forwardPlan
    (V : MixedDampedPreparedSource C sequence limit)
    {words : Finset (List (Fin a))} (swapped : Bool)
    (first last : KernelJetRewriting K words) (hzero : [] ∈ words)
    (forward : PrimitiveLibraryForwardPlanSources V.source.library) :
    ∃ j, PrimitiveLibraryForwardPlanSources
      ((mixedDampedImplicitRewriting C V swapped first last hzero).call j).primitive.library := by
  let middle := (0 : Fin 1).natAdd (0 + first.callCount)
  refine ⟨middle.castAdd last.callCount, ?_⟩
  change PrimitiveLibraryForwardPlanSources
    (mixedLastTransferCalls C V first last (middle.castAdd last.callCount)).primitive.library
  unfold mixedLastTransferCalls mixedLastPullbackCalls
  rw [terminalImplicitCallFamily_old]
  change PrimitiveLibraryForwardPlanSources (mixedMiddleCallCalls C V first middle).primitive.library
  unfold mixedMiddleCallCalls middle
  rw [terminalAppendedCallFamily_new]
  exact forward

theorem mixed_damped_boundary_reduction_with_librarySources
    (source : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J},
      RetestablePrimitiveLibrary model → Prop)
    (V : MixedDampedPreparedSource C sequence limit)
    (hQ : source V.source.library)
    (words : Finset (List (Fin a))) (hzero : [] ∈ words)
    (Q : MixedAuxiliaryRegimeSelection C sequence) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (R : ∀ left : Bool, KernelBoundaryReduction K words
      (fun n => mixedDampedEndpointArguments C V.cut left (sequence (Q.subsequence n))))
    (hEnds : ∀ left j, source
      ((R left).rewriting.call j).primitive.library)
    (hbase : ∀ n, sequence (Q.subsequence (σ n)) ∈
      (mixedDampedImplicitRewriting C V Q.swapped (R true).rewriting (R false).rewriting hzero).graph.base)
    (hreg : ∀ j, Nonempty (TerminalCallSequenceRegime
      (mixedLastTransferCalls C V (R true).rewriting (R false).rewriting j)
      (fun n => Fin.append (sequence (Q.subsequence (σ n)))
        ((mixedInteriorTransferGraph C V Q.swapped (R true).rewriting (R false).rewriting hzero).branch
          (sequence (Q.subsequence (σ n))))))) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, source (B.rewriting.call j).primitive.library) ∧
      (∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B))) ∧
      (PrimitiveLibraryForwardPlanSources V.source.library →
        ∃ j, PrimitiveLibraryForwardPlanSources (B.rewriting.call j).primitive.library) := by
  let point := fun n => sequence (Q.subsequence (σ n))
  let W := mixedDampedImplicitRewriting C V Q.swapped (R true).rewriting (R false).rewriting hzero
  let z : ℕ → Space (a + W.extra) := fun n => Fin.append (point n) (W.graph.branch (point n))
  let k : Fin (a + W.extra) := mixedFullMiddleAnchorEmbedding a S
    (R true).rewriting.extra (R false).rewriting.extra ((0 : Fin (MixedOriginalArity S)).natAdd (a + 1))
  have hcoord (n : ℕ) : z n k =
      mixedReciprocalMiddleLength V.cut (C.layout (point n)).1 (C.layout (point n)).2.1 :=
    mixedFullMiddleAnchor_clock C V Q.swapped (R true).rewriting (R false).rewriting hzero (hbase n)
  have hclock := V.middle_length_large.comp (Q.strictMono.comp hσ).tendsto_atTop
  have hdiv : Tendsto (fun n => |z n k|) atTop atTop :=
    (tendsto_abs_atTop_atTop.comp hclock).congr'
      (Eventually.of_forall fun n => congrArg abs (hcoord n).symm)
  let B : KernelBoundaryReduction K words sequence := {
    subsequence := Q.subsequence ∘ σ
    strictMono := Q.strictMono.comp hσ
    rewriting := W
    admissible := hbase
    alternative := Or.inr ⟨{ coordinate := k, diverges := hdiv }⟩ }
  refine ⟨B, ?_, hreg, ?_⟩
  · intro j
    exact mixed_damped_last_transfer_librarySources C V source hQ (R true).rewriting (R false).rewriting
      (hEnds true) (hEnds false) j
  · intro forward
    exact mixed_damped_middle_rewriting_forwardPlan V Q.swapped (R true).rewriting
      (R false).rewriting hzero forward

end Hilbert16.RawPackets
