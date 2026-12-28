import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionDomains
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.FirstOperationExpression
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SegmentArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
/-! # The actual finite entry graph and first source arguments

The scalar graph keeps the original open composition base. Its independent
ambient also retains the actual regular locus of the first operation.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (c T w : ℝ) (A B : BoundedAnalyticOperation (segmentCount S))
  (Kl : ScalarKernel (segmentCount S)) (Kc : ScalarKernel (bDim S))
  (Kr : ScalarKernel (segmentCount S))

def largeInnerFiniteFirstExpression : CallFreeTerminalExpression (a + 8) :=
  largeInnerFirstOperation C Fin.elim0 (Function.Embedding.refl _) c T A

def largeInnerFiniteLeftExpressions : Fin (segmentCount S) → CallFreeTerminalExpression (a + 8) :=
  largeInnerLeftExpressions C Fin.elim0 (Function.Embedding.refl _) c T w A

def largeInnerFiniteEntryGraph (hc : 1 < c) (hT : 0 < T) : RegularGraph a 8 :=
  let U := fivePieceDomain C c T w A B Kl Kc Kr
  let G := terminalRegularGraphOn (largeInnerClockGraph C c T hT) U
    (fivePieceDomain_open C c T w A B Kl Kc Kr hT.le) (fun _ hx => hx.1.1.1.1.1)
  terminalRegularGraphWithin G {z | (largeInnerFiniteFirstExpression C c T A).RegularAt z}
    (terminalExpression_regular_open _) (fun x hx =>
      largeInnerFirstOperation_regular C Fin.elim0 (Function.Embedding.refl _) hc hT A
        hx.1.1.1.1 _ rfl)

theorem largeInnerFiniteEntryGraph_finite (hc : 1 < c) (hT : 0 < T)
    (z : Space (a + 8)) (j : Fin 8) :
    (largeInnerClockExpressions C c T j).RegularAt z ∧
      (largeInnerClockExpressions C c T j).eval z =
        (largeInnerFiniteEntryGraph C c T w A B Kl Kc Kr hc hT).equation z j :=
  largeInnerClockGraph_finite_equations C c T hT z j

theorem largeInnerFiniteEntryGraph_left_regular (hc : 1 < c) (hT : 0 < T)
    {z : Space (a + 8)} (hz : z ∈ (largeInnerFiniteEntryGraph C c T w A B Kl Kc Kr hc hT).ambient) :
    ∀ i, (largeInnerFiniteLeftExpressions C c T w A i).RegularAt z :=
  largeInnerSegmentArguments_regular C Fin.elim0 (Function.Embedding.refl _) c T w 1 _ z hz.2

theorem largeInnerFiniteEntryGraph_left_value (hc : 1 < c) (hT : 0 < T)
    {x : Space a} (hx : x ∈ (largeInnerFiniteEntryGraph C c T w A B Kl Kc Kr hc hT).base) :
    (fun i => (largeInnerFiniteLeftExpressions C c T w A i).eval
      (Fin.append x ((largeInnerFiniteEntryGraph C c T w A B Kl Kc Kr hc hT).branch x))) =
        fivePieceLeftArguments C c T w A x :=
  largeInnerLeftExpressions_value C Fin.elim0 (Function.Embedding.refl _) hc hT w A
    hx.1.1.1.1.1 _ rfl

theorem largeInnerFiniteEntryGraph_left_admitted (hc : 1 < c) (hT : 0 < T)
    {x : Space a} (hx : x ∈ (largeInnerFiniteEntryGraph C c T w A B Kl Kc Kr hc hT).base) :
    (fun i => (largeInnerFiniteLeftExpressions C c T w A i).eval
      (Fin.append x ((largeInnerFiniteEntryGraph C c T w A B Kl Kc Kr hc hT).branch x))) ∈ Kl.domain := by
  rw [largeInnerFiniteEntryGraph_left_value C c T w A B Kl Kc Kr hc hT hx]
  exact hx.1.1.1.2

end Hilbert16.RawPackets.AdditiveBActionNormalization
