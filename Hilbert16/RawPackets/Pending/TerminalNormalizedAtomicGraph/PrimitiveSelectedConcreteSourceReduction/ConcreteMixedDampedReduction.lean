import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.BoundedKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.DivergentKernelCorner
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.MixedForwardCohortSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedCompleteReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedImplicitRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFullMiddleCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInteriorTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMixedDampedCalls
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Damped mixed boundary reduction with a concrete last-transfer plan

The two endpoint rewritings and the prepared source determine the last
transfer calls. The boundary reduction uses that same call family.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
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

theorem mixed_damped_boundary_reduction_with_middle
    (V : MixedDampedPreparedSource C sequence limit)
    (hQ : PrimitiveLibraryConcretePlanSources V.source.library)
    (words : Finset (List (Fin a))) (hzero : [] ∈ words)
    (Q : MixedAuxiliaryRegimeSelection C sequence) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (R : ∀ left : Bool, KernelBoundaryReduction K words
      (fun n => mixedDampedEndpointArguments C V.cut left (sequence (Q.subsequence n))))
    (hEnds : ∀ left j, PrimitiveLibraryConcretePlanSources
      ((R left).rewriting.call j).primitive.library)
    (hbase : ∀ n, sequence (Q.subsequence (σ n)) ∈
      (mixedDampedImplicitRewriting C V Q.swapped (R true).rewriting (R false).rewriting hzero).graph.base)
    (hreg : ∀ j, Nonempty (TerminalCallSequenceRegime
      (mixedLastTransferCalls C V (R true).rewriting (R false).rewriting j)
      (fun n => Fin.append (sequence (Q.subsequence (σ n)))
        ((mixedInteriorTransferGraph C V Q.swapped (R true).rewriting (R false).rewriting hzero).branch
          (sequence (Q.subsequence (σ n))))))) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (B.rewriting.call j).primitive.library) ∧
      (∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B))) ∧
      (PrimitiveLibraryForwardPlanSources V.source.library →
        ∃ j, PrimitiveLibraryForwardPlanSources (B.rewriting.call j).primitive.library) :=
  mixed_damped_boundary_reduction_with_librarySources
    (fun L => PrimitiveLibraryConcretePlanSources L) V hQ words hzero Q σ hσ R hEnds hbase hreg

theorem mixed_damped_boundary_reduction_concrete
    (V : MixedDampedPreparedSource C sequence limit)
    (hQ : PrimitiveLibraryConcretePlanSources V.source.library)
    (words : Finset (List (Fin a))) (hzero : [] ∈ words)
    (Q : MixedAuxiliaryRegimeSelection C sequence) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (R : ∀ left : Bool, KernelBoundaryReduction K words
      (fun n => mixedDampedEndpointArguments C V.cut left (sequence (Q.subsequence n))))
    (hEnds : ∀ left j, PrimitiveLibraryConcretePlanSources
      ((R left).rewriting.call j).primitive.library)
    (hbase : ∀ n, sequence (Q.subsequence (σ n)) ∈
      (mixedDampedImplicitRewriting C V Q.swapped (R true).rewriting (R false).rewriting hzero).graph.base)
    (hreg : ∀ j, Nonempty (TerminalCallSequenceRegime
      (mixedLastTransferCalls C V (R true).rewriting (R false).rewriting j)
      (fun n => Fin.append (sequence (Q.subsequence (σ n)))
        ((mixedInteriorTransferGraph C V Q.swapped (R true).rewriting (R false).rewriting hzero).branch
          (sequence (Q.subsequence (σ n))))))) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B)) := by
  obtain ⟨B, concrete, regimes, _⟩ :=
    mixed_damped_boundary_reduction_with_middle V hQ words hzero Q σ hσ R hEnds hbase hreg
  exact ⟨B, concrete, regimes⟩

theorem mixed_damped_boundary_of_last_data
    (V : MixedDampedPreparedSource C sequence limit)
    (hQ : PrimitiveLibraryConcretePlanSources V.source.library)
    (words : Finset (List (Fin a))) (hzero : [] ∈ words)
    (Q : MixedAuxiliaryRegimeSelection C sequence) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (R : ∀ left : Bool, KernelBoundaryReduction K words
      (fun n => mixedDampedEndpointArguments C V.cut left (sequence (Q.subsequence n))))
    (hEnds : ∀ left j, PrimitiveLibraryConcretePlanSources
      ((R left).rewriting.call j).primitive.library)
    (hreg : ∀ j, Nonempty (TerminalCallSequenceRegime
      (mixedLastTransferCalls C V (R true).rewriting (R false).rewriting j)
      (fun n => Fin.append (sequence (Q.subsequence (σ n)))
        ((mixedInteriorTransferGraph C V Q.swapped (R true).rewriting (R false).rewriting hzero).branch
          (sequence (Q.subsequence (σ n)))))))
    (tail : ∀ n, sequence (Q.subsequence (σ n)) ∈ K.domain ∧
      mixedReciprocalCut V.cut (C.layout (sequence (Q.subsequence (σ n)))).1
        (C.layout (sequence (Q.subsequence (σ n)))).2.1 < 1/2 ∧
      mixedDampedMiddleArguments (S := S) C V.cut (sequence (Q.subsequence (σ n))) ∈
        V.source.room.kernel.domain ∧ V.EndpointIdentity (sequence (Q.subsequence (σ n))) ∧
      (let F := mixedFirstTransferGraph C V.cut (R true).rewriting hzero
       let x := sequence (Q.subsequence (σ n))
       x ∈ F.base ∧ Fin.append x (F.branch x) ∈ F.ambient ∧
         F.equation (Fin.append x (F.branch x)) = 0 ∧
         lastBlockCLM ((2 + a) + (R true).rewriting.extra) 1 (F.branch x) 0 =
           K.solution x (mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) ∧
         terminalImplicitGraphProjection (terminalSlotProjection (mixedFirstArgumentSlots a))
           (terminalExtensionOldProjection a ((2 + a) + (R true).rewriting.extra) 1
             (Fin.append x (F.branch x))) = kernelBoundaryGraphSequence (R true) n) ∧
      (let M := mixedMiddleTransferGraph C V Q.swapped (R true).rewriting hzero
       let x := sequence (Q.subsequence (σ n))
       x ∈ M.base ∧ Fin.append x (M.branch x) ∈ M.ambient ∧
         M.equation (Fin.append x (M.branch x)) = 0 ∧
         lastBlockCLM ((((2 + a) + (R true).rewriting.extra) + 1) + ((a + 1) + MixedOriginalArity S)) 1
           (M.branch x) 0 = K.solution x (1 - mixedReciprocalCut V.cut (C.layout x).1 (C.layout x).2.1) ∧
         terminalExtensionNewProjection a (((2 + a) + (R true).rewriting.extra) + 1)
           ((a + 1) + MixedOriginalArity S)
           (terminalExtensionOldProjection a
             ((((2 + a) + (R true).rewriting.extra) + 1) + ((a + 1) + MixedOriginalArity S)) 1
             (Fin.append x (M.branch x))) = mixedDampedMiddleAnchor C V.cut Q.swapped x) ∧
      (let T := mixedInteriorTransferGraph C V Q.swapped (R true).rewriting (R false).rewriting hzero
       let x := sequence (Q.subsequence (σ n))
       x ∈ T.base ∧ Fin.append x (T.branch x) ∈ T.ambient ∧
         T.equation (Fin.append x (T.branch x)) = 0 ∧
         (mixedInteriorTransferValue C V (R true).rewriting (R false).rewriting).eval
           (Fin.append x (T.branch x)) = K.transfer x ∧
         terminalImplicitGraphProjection
           (terminalSlotProjection (mixedLastArgumentSlots (a := a) (S := S) (R true).rewriting.extra))
           (terminalExtensionOldProjection a
             (MixedLastArgumentExtra a S (R true).rewriting.extra + (R false).rewriting.extra) 1
             (Fin.append x (T.branch x))) = kernelBoundaryGraphSequence (R false) n)) :
    ∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j)
        (kernelBoundaryGraphSequence B)) :=
  mixed_damped_boundary_reduction_concrete V hQ words hzero Q σ hσ R hEnds
    (fun n => (tail n).2.2.2.2.2.2.1) hreg

#print axioms mixed_damped_boundary_reduction_with_middle

end Hilbert16.RawPackets
