import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionDomains
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.FiniteEntryGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.FullJetRewriting
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.LeftSourceGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.RightSourceGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ThreeSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraphRegimes
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The same source regimes on the successive independent copies

Exact argument identities transport the existing rooms through all three
copies. Restricting the final ordinary ball and Jacobian guard preserves
the graph branch and every source call.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (c T w : ℝ) (A B : BoundedAnalyticOperation (segmentCount S))
  (Pl : AdmittedPrimitive (segmentCount S)) (Pc : AdmittedPrimitive (bDim S))
  (Pr : AdmittedPrimitive (segmentCount S)) (hc : 1 < c) (hT : 0 < T)

theorem largeInnerThreeSourceGraph_regimes (x : ℕ → Space a)
    (hx : ∀ n, x n ∈ fivePieceDomain C c T w A B Pl.kernel Pc.kernel Pr.kernel)
    (hl : Nonempty (TerminalCallSequenceRegime (largeInnerSourceCall Pl)
      (fun n => fivePieceLeftArguments C c T w A (x n))))
    (hm : Nonempty (TerminalCallSequenceRegime (largeInnerSourceCall Pc)
      (fun n => fivePieceCentralArguments C c T w A Pl.kernel.transfer (x n))))
    (hr : Nonempty (TerminalCallSequenceRegime (largeInnerSourceCall Pr)
      (fun n => fivePieceRightArguments C c T w A Pl.kernel.transfer Pc.kernel.transfer (x n)))) :
    ∀ j, Nonempty (TerminalCallSequenceRegime (largeInnerThreeCallFamily (a := a) Pl Pc Pr j)
      (fun n => Fin.append (x n) ((largeInnerThreeSourceGraph C c T w A B Pl Pc Pr hc hT).branch (x n)))) := by
  have left : ∀ j, Nonempty (TerminalCallSequenceRegime (largeInnerLeftCallFamily (a := a) Pl j)
      (fun n => Fin.append (x n) ((largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).branch (x n)))) := by
    apply terminalSourceArgumentGraph_regimes
      (largeInnerFiniteEntryGraph C c T w A B Pl.kernel Pc.kernel Pr.kernel hc hT)
      Fin.elim0 (largeInnerSourceCall Pl) (largeInnerFiniteLeftExpressions C c T w A)
      (fun _ hz => largeInnerFiniteEntryGraph_left_regular C c T w A B
        Pl.kernel Pc.kernel Pr.kernel hc hT hz)
      (fun _ hy => largeInnerFiniteEntryGraph_left_admitted C c T w A B
        Pl.kernel Pc.kernel Pr.kernel hc hT hy) x
    · exact fun j => Fin.elim0 j
    · have heq : (fun n j => (largeInnerFiniteLeftExpressions C c T w A j).eval
          (Fin.append (x n) ((largeInnerFiniteEntryGraph C c T w A B
            Pl.kernel Pc.kernel Pr.kernel hc hT).branch (x n)))) =
          (fun n => fivePieceLeftArguments C c T w A (x n)) :=
        funext fun n => largeInnerFiniteEntryGraph_left_value C c T w A B
          Pl.kernel Pc.kernel Pr.kernel hc hT (hx n)
      rw [heq]
      exact hl
  have middle : ∀ j, Nonempty (TerminalCallSequenceRegime (largeInnerCentralCallFamily (a := a) Pl Pc j)
      (fun n => Fin.append (x n) ((largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).branch (x n)))) := by
    apply terminalSourceArgumentGraph_regimes (largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT)
      (largeInnerLeftCallFamily Pl) (largeInnerSourceCall Pc) (largeInnerCentralSourceArguments C c T w Pl)
      (largeInnerCentralSourceArguments_regular C c T w A B Pl Pc Pr hc hT)
      (fun y hy => by
        rw [largeInnerSourceCall_arguments,
          largeInnerCentralSourceArguments_value C c T w A B Pl Pc Pr hc hT hy]
        exact hy.1.1.2) x left
    have heq : (fun n j => (largeInnerCentralSourceArguments C c T w Pl j).eval
        (Fin.append (x n) ((largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).branch (x n)))) =
        (fun n => fivePieceCentralArguments C c T w A Pl.kernel.transfer (x n)) :=
      funext fun n => largeInnerCentralSourceArguments_value C c T w A B Pl Pc Pr hc hT (hx n)
    rw [heq]
    exact hm
  apply terminalSourceArgumentGraph_regimes (largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT)
    (largeInnerCentralCallFamily Pl Pc) (largeInnerSourceCall Pr) (largeInnerRightSourceArguments C c T w Pl Pc)
    (largeInnerRightSourceArguments_regular C c T w A B Pl Pc Pr hc hT)
    (fun y hy => by
      rw [largeInnerSourceCall_arguments,
        largeInnerRightSourceArguments_value C c T w A B Pl Pc Pr hc hT hy]
      exact hy.1.2) x middle
  have heq : (fun n j => (largeInnerRightSourceArguments C c T w Pl Pc j).eval
      (Fin.append (x n) ((largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).branch (x n)))) =
      (fun n => fivePieceRightArguments C c T w A Pl.kernel.transfer Pc.kernel.transfer (x n)) :=
    funext fun n => largeInnerRightSourceArguments_value C c T w A B Pl Pc Pr hc hT (hx n)
  rw [heq]
  exact hr

end Hilbert16.RawPackets.AdditiveBActionNormalization
