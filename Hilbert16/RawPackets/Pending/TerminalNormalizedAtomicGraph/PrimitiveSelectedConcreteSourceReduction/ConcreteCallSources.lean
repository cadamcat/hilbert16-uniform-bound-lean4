import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraphRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRewriting
/-! # Concrete plans on renamed source calls

Extending or appending a call keeps the primitive. The concrete plan on
the original library is the plan on the call, and its cohort projection
is the field the older graph constructors still store.
Source: 10-terminal.tex:890–945,973–1029; 04-calculus.tex:95–158.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalRecords

theorem concretePlan_middleCall {S : AdditiveASpec} (Q : AdditiveAMiddleSource S)
    (hQ : PrimitiveLibraryConcretePlanSources Q.library) :
    PrimitiveLibraryConcretePlanSources Q.call.primitive.library := hQ

theorem concretePlan_stableResidualCall {a : ℕ} {S : StableSpec} {η : Space S.ordinaryDimension}
    {b : StableResidualField S η} (Q : StableResidualSource b)
    (hQ : PrimitiveLibraryConcretePlanSources Q.library) :
    PrimitiveLibraryConcretePlanSources (stableResidualGraphCall (a := a) Q).primitive.library := hQ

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

end Hilbert16.RawPackets
