import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ThreeSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ImplicitKernelRewriting
/-! # Every original independent jet on the three-source graph

The complete open transfer identity is differentiated using the actual
finite equations and their state Jacobian. The graph retains its original
base and branch, and keeps the nonzero determinant as an ambient guard.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (c T w : ℝ) (A B : BoundedAnalyticOperation (segmentCount S))
  (Pl : AdmittedPrimitive (segmentCount S)) (Pc : AdmittedPrimitive (bDim S))
  (Pr : AdmittedPrimitive (segmentCount S)) (hc : 1 < c) (hT : 0 < T)
  (hid : ∀ x ∈ fivePieceDomain C c T w A B Pl.kernel Pc.kernel Pr.kernel,
    K.transfer x = fivePieceTransfer C c T w A B Pl.kernel.transfer Pc.kernel.transfer Pr.kernel.transfer x)
  (words : Finset (List (Fin a)))

def largeInnerFullJetRewriting : KernelJetRewriting K words :=
  terminalImplicitKernelRewriting words (largeInnerThreeSourceGraph C c T w A B Pl Pc Pr hc hT)
    (fun _ hx => hx.1.1.1.1.1.1)
    (largeInnerThreeSourceEquations C c T w A Pl Pc Pr)
    (largeInnerThreeSourceGraph_finite C c T w A B Pl Pc Pr hc hT)
    (largeInnerThreeSourceGraph_calls C c T w A B Pl Pc Pr hc hT)
    (largeInnerFinalSourceExpression C c T w B Pl Pc Pr)
    (largeInnerThreeSourceGraph_value_regular C c T w A B Pl Pc Pr hc hT)
    (fun x hx => (largeInnerThreeSourceGraph_value C c T w A B Pl Pc Pr hc hT hx).trans (hid x hx).symm)

def largeInnerLogqSlot (S : AdditiveBSpec) :
    Fin (((8 + segmentCount S) + bDim S) + segmentCount S) :=
  (((2 : Fin 8).castAdd (segmentCount S)).castAdd (bDim S)).castAdd (segmentCount S)

theorem largeInnerFullJetRewriting_logq (x : Space a) :
    (largeInnerFullJetRewriting C c T w A B Pl Pc Pr hc hT hid words).graph.branch x
      (largeInnerLogqSlot S) = Real.log (C.layout x).1 := by
  change (largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).branch x
    ((((2 : Fin 8).castAdd (segmentCount S)).castAdd (bDim S)).castAdd (segmentCount S)) = _
  rw [largeInnerRightSourceGraph_branch, Fin.append_left,
    largeInnerCentralSourceGraph_branch, Fin.append_left, largeInnerLeftSourceGraph_branch, Fin.append_left]
  rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
