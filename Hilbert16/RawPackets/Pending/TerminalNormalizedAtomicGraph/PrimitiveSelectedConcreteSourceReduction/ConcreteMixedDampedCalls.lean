import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLastTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveACallFamily
/-! # Concrete plans on the damped mixed transfer calls

The prepared source is the middle call. Appending it, pulling back the
last endpoint, and extending by one coordinate keep that primitive.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871;
04-calculus.tex:95–158.
-/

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

end Hilbert16.RawPackets
