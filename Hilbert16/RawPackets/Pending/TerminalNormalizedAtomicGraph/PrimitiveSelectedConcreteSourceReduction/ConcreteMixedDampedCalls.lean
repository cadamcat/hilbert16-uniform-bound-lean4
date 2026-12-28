import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphEmbeddings
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastPullbackGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedMiddleTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveACallFamily
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # Concrete plans on the damped mixed transfer calls

The prepared source is the middle call. Appending it, pulling back the
last endpoint, and extending by one coordinate keep that primitive.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {sequence : ℕ → Space a} {limit : Space a}
  (V : MixedDampedPreparedSource C sequence limit)

private theorem terminalImplicitCallFamily_librarySources
    (source : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J},
      RetestablePrimitiveLibrary model → Prop) {d b r p q : ℕ}
    (P : Fin p → PrimitiveCall (a + d)) (Q : Fin q → PrimitiveCall (b + r))
    (ι : Fin b ↪ Fin (a + d))
    (old : ∀ j, source (P j).primitive.library)
    (inner : ∀ j, source (Q j).primitive.library) :
    ∀ j, source
      (terminalImplicitCallFamily P Q ι j).primitive.library := by
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [terminalImplicitCallFamily_old]
    exact old k
  · rw [terminalImplicitCallFamily_inner]
    exact inner k

theorem concretePlan_implicitFamily {d b r p q : ℕ}
    (P : Fin p → PrimitiveCall (a + d)) (Q : Fin q → PrimitiveCall (b + r))
    (ι : Fin b ↪ Fin (a + d))
    (old : ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library)
    (inner : ∀ j, PrimitiveLibraryConcretePlanSources (Q j).primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (terminalImplicitCallFamily P Q ι j).primitive.library :=
  terminalImplicitCallFamily_librarySources (fun L => PrimitiveLibraryConcretePlanSources L) P Q ι old inner

theorem mixedMiddleCallCalls_concrete {words : Finset (List (Fin a))}
    (hQ : PrimitiveLibraryConcretePlanSources V.source.library)
    (R : KernelJetRewriting K words)
    (hold : ∀ j, PrimitiveLibraryConcretePlanSources
      (mixedFirstTransferCalls R j).primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (mixedMiddleCallCalls C V R j).primitive.library :=
  concretePlan_appendedCalls (mixedFirstTransferCalls R) V.middleCall hold hQ

theorem mixedMiddleTransferCalls_concrete {words : Finset (List (Fin a))}
    (R : KernelJetRewriting K words)
    (hold : ∀ j, PrimitiveLibraryConcretePlanSources
      (mixedMiddleCallCalls C V R j).primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (mixedMiddleTransferCalls C V R j).primitive.library :=
  concretePlan_extendFamily (mixedMiddleCallCalls C V R) hold

theorem mixedFirstTransferCalls_librarySources
    (source : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J},
      RetestablePrimitiveLibrary model → Prop)
    {words : Finset (List (Fin a))}
    (R : KernelJetRewriting K words)
    (hR : ∀ j, source (R.call j).primitive.library) :
    ∀ j, source
      (mixedFirstTransferCalls R j).primitive.library :=
  terminalImplicitCallFamily_librarySources source
    (mixedFirstArgumentCalls a) R.call (mixedFirstArgumentSlots a) (fun j => j.elim0) hR

theorem mixedFirstTransferCalls_concrete {words : Finset (List (Fin a))}
    (R : KernelJetRewriting K words)
    (hR : ∀ j, PrimitiveLibraryConcretePlanSources (R.call j).primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (mixedFirstTransferCalls R j).primitive.library :=
  mixedFirstTransferCalls_librarySources (fun L => PrimitiveLibraryConcretePlanSources L) R hR

theorem mixedLastArgumentCalls_concrete {words : Finset (List (Fin a))}
    (R : KernelJetRewriting K words)
    (hold : ∀ j, PrimitiveLibraryConcretePlanSources
      (mixedMiddleTransferCalls C V R j).primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (mixedLastArgumentCalls C V R j).primitive.library :=
  fun j => concretePlan_extendCall a (mixedMiddleTransferCalls C V R j) (hold j)

theorem mixedLastTransferCalls_concrete {words : Finset (List (Fin a))}
    (Rfirst Rlast : KernelJetRewriting K words)
    (old : ∀ j, PrimitiveLibraryConcretePlanSources
      (mixedLastArgumentCalls C V Rfirst j).primitive.library)
    (inner : ∀ j, PrimitiveLibraryConcretePlanSources (Rlast.call j).primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (mixedLastTransferCalls C V Rfirst Rlast j).primitive.library := by
  intro j
  exact concretePlan_extendCall 1 (mixedLastPullbackCalls C V Rfirst Rlast j)
    (concretePlan_implicitFamily (mixedLastArgumentCalls C V Rfirst) Rlast.call
      (mixedLastArgumentSlots (a := a) (S := S) Rfirst.extra) old inner j)

theorem mixed_damped_last_transfer_librarySources
    (source : ∀ {arity : ℕ} {J : ScalarKernel arity} {model : PrimitiveCertificate J},
      RetestablePrimitiveLibrary model → Prop)
    {words : Finset (List (Fin a))}
    (hQ : source V.source.library)
    (Rfirst Rlast : KernelJetRewriting K words)
    (hfirst : ∀ j, source (Rfirst.call j).primitive.library)
    (hlast : ∀ j, source (Rlast.call j).primitive.library) :
    ∀ j, source
      (mixedLastTransferCalls C V Rfirst Rlast j).primitive.library := by
  have middle : ∀ j, source (mixedMiddleCallCalls C V Rfirst j).primitive.library :=
    terminalAppendedCallFamily_librarySources source (mixedFirstTransferCalls Rfirst) V.middleCall
      (mixedFirstTransferCalls_librarySources source Rfirst hfirst) hQ
  exact terminalImplicitCallFamily_librarySources source (mixedLastArgumentCalls C V Rfirst)
    Rlast.call (mixedLastArgumentSlots (a := a) (S := S) Rfirst.extra) (fun j => middle j) hlast

theorem mixed_damped_last_transfer_plan {words : Finset (List (Fin a))}
    (hQ : PrimitiveLibraryConcretePlanSources V.source.library)
    (Rfirst Rlast : KernelJetRewriting K words)
    (hfirst : ∀ j, PrimitiveLibraryConcretePlanSources (Rfirst.call j).primitive.library)
    (hlast : ∀ j, PrimitiveLibraryConcretePlanSources (Rlast.call j).primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (mixedLastTransferCalls C V Rfirst Rlast j).primitive.library :=
  mixed_damped_last_transfer_librarySources C V
    (fun L => PrimitiveLibraryConcretePlanSources L) hQ Rfirst Rlast hfirst hlast

end Hilbert16.RawPackets
