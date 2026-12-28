import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraphRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Concrete plans on renamed source calls

Extending or appending a call keeps the primitive. The concrete plan on
the original library is the plan on the call, and its cohort projection
is the field the older graph constructors still store.
Source: 10-terminal.tex:890–945,973–1029; 04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalRecords

theorem concretePlan_middleCall {S : AdditiveASpec} (Q : AdditiveAMiddleSource S)
    (hQ : PrimitiveLibraryConcretePlanSources Q.library) :
    PrimitiveLibraryConcretePlanSources Q.call.primitive.library := hQ

theorem cohortSources_middleCall {S : AdditiveASpec} (Q : AdditiveAMiddleSource S)
    (hQ : PrimitiveLibraryConcretePlanSources Q.library) :
    PrimitiveLibraryChartCohortSources Q.call.primitive.library := hQ.cohortSources

theorem concretePlan_stableResidualCall {a : ℕ} {S : StableSpec} {η : Space S.ordinaryDimension}
    {b : StableResidualField S η} (Q : StableResidualSource b)
    (hQ : PrimitiveLibraryConcretePlanSources Q.library) :
    PrimitiveLibraryConcretePlanSources (stableResidualGraphCall (a := a) Q).primitive.library := hQ

theorem cohortSources_stableResidualCall {a : ℕ} {S : StableSpec} {η : Space S.ordinaryDimension}
    {b : StableResidualField S η} (Q : StableResidualSource b)
    (hQ : PrimitiveLibraryConcretePlanSources Q.library) :
    PrimitiveLibraryChartCohortSources (stableResidualGraphCall (a := a) Q).primitive.library :=
  hQ.cohortSources

theorem concretePlan_oneStableCall {a : ℕ} {S : StableSpec} {η : Space S.ordinaryDimension}
    {b : StableResidualField S η} (Q : StableResidualSource b)
    (hQ : PrimitiveLibraryConcretePlanSources Q.library) :
    ∀ _j : Fin 1,
      PrimitiveLibraryConcretePlanSources (stableResidualGraphCall (a := a) Q).primitive.library :=
  fun _ => hQ

theorem concretePlan_stableSourceCall {S : StableSpec} {η : Space S.ordinaryDimension}
    {b : StableResidualField S η} (Q : StableResidualSource b)
    (hQ : PrimitiveLibraryConcretePlanSources Q.library) :
    PrimitiveLibraryConcretePlanSources Q.call.primitive.library := hQ

theorem concretePlan_extendCall {a d : ℕ} (r : ℕ) (P : PrimitiveCall (a + d))
    (h : PrimitiveLibraryConcretePlanSources P.primitive.library) :
    PrimitiveLibraryConcretePlanSources (terminalExtendCall r P).primitive.library := h

theorem concretePlan_renameCall {D D' : ℕ} (P : PrimitiveCall D) (e : Fin D ↪ Fin D')
    (h : PrimitiveLibraryConcretePlanSources P.primitive.library) :
    PrimitiveLibraryConcretePlanSources (renameCall P e).primitive.library := h

theorem terminalAppendedCallFamily_librarySources
    (source : ∀ {arity : ℕ} {K : ScalarKernel arity} {model : PrimitiveCertificate K},
      RetestablePrimitiveLibrary model → Prop) {a d b calls : ℕ}
    (P : Fin calls → PrimitiveCall (a + d)) (call : PrimitiveCall b)
    (old : ∀ j, source (P j).primitive.library)
    (new : source call.primitive.library) :
    ∀ j, source
      (terminalAppendedCallFamily P call j).primitive.library := by
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [terminalAppendedCallFamily_old]
    exact old k
  · rw [terminalAppendedCallFamily_new]
    exact new

theorem concretePlan_appendedCalls {a d b calls : ℕ}
    (P : Fin calls → PrimitiveCall (a + d)) (source : PrimitiveCall b)
    (old : ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library)
    (new : PrimitiveLibraryConcretePlanSources source.primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (terminalAppendedCallFamily P source j).primitive.library :=
  terminalAppendedCallFamily_librarySources
    (fun L => PrimitiveLibraryConcretePlanSources L) P source old new

/-- A finite last piece keeps the calls already present. A large last piece
appends its residual call and keeps that call's concrete plan. -/
theorem lastPiece_concrete_sources {a d calls : ℕ} {S : AdditiveASpec}
    (P : Fin calls → PrimitiveCall (a + d)) (piece : AdditiveAEndpointPiece S)
    (hold : ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library)
    (hPlan : match piece with
      | .finite _ => True
      | .large _ _ _ Q _ _ => PrimitiveLibraryConcretePlanSources Q.library) :
    match piece with
    | .finite _ => ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library
    | .large _ _ _ Q _ _ => ∀ j, PrimitiveLibraryConcretePlanSources
        (terminalAppendedCallFamily P Q.call j).primitive.library := by
  cases piece with
  | finite _ => exact hold
  | large _ _ _ Q _ _ =>
      exact concretePlan_appendedCalls P Q.call hold (concretePlan_stableSourceCall Q hPlan)

theorem extendCall_library {a d : ℕ} (r : ℕ) (P : PrimitiveCall (a + d)) :
    (terminalExtendCall r P).primitive.library = P.primitive.library := rfl

theorem concretePlan_of_library_eq {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {L M : RetestablePrimitiveLibrary model} (h : L = M)
    (hM : PrimitiveLibraryConcretePlanSources M) :
    PrimitiveLibraryConcretePlanSources L :=
  h ▸ hM

end Hilbert16.RawPackets
