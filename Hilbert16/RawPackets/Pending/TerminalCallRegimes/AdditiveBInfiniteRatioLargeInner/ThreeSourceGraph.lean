import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.BoundaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionDomains
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.RightSourceGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SegmentArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.StateArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
/-! # One admitted graph for the full five-piece transfer

The final ordinary ball restricts the independent ambient. All three
source domains and finite equations remain valid throughout that ambient.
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

def largeInnerLastSourceArguments : Fin (segmentCount S) →
    TerminalExpression (largeInnerThreeCallFamily (a := a) Pl Pc Pr) :=
  largeInnerSegmentArguments C _ (largeInnerThreeScalarEmbedding (a := a) (S := S)) c T 0 4
    (.add (.constant w) (largeInnerRightSourceValue Pl Pc Pr))

theorem largeInnerLastSourceArguments_regular
    (z : Space (a + (((8 + segmentCount S) + bDim S) + segmentCount S)))
    (hz : z ∈ (largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    ∀ j, (largeInnerLastSourceArguments C c T w Pl Pc Pr j).RegularAt z :=
  largeInnerSegmentArguments_regular C _ _ c T 0 4 _ z
    ⟨trivial, largeInnerRightSourceValue_regular C c T w A B Pl Pc Pr hc hT z hz⟩

theorem largeInnerLastSourceArguments_value {x : Space a}
    (hx : x ∈ (largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).base) :
    (fun j => (largeInnerLastSourceArguments C c T w Pl Pc Pr j).eval
      (Fin.append x ((largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).branch x))) =
        fivePieceLastArguments C c T w A Pl.kernel.transfer Pc.kernel.transfer Pr.kernel.transfer x := by
  rw [largeInnerLastSourceArguments, largeInnerSegmentArguments_value C _ _ hc hT
    hx.1.1.1.1.1 0 4 _ _ (largeInnerRightSourceGraph_scalar C c T w A B Pl Pc Pr hc hT x)]
  change segmentStatePoint C x 0 (additiveBActionLength C x - T)
    (additiveBActionLength C x - (additiveBActionLength C x - T)) (w + _) = _
  rw [largeInnerRightSourceValue_value C c T w A B Pl Pc Pr hc hT hx]
  have hl : additiveBActionLength C x - (additiveBActionLength C x - T) = T := by ring
  rw [hl]
  rfl

def largeInnerFinalSourceExpression : TerminalExpression (largeInnerThreeCallFamily (a := a) Pl Pc Pr) :=
  .analytic _ B (largeInnerLastSourceArguments C c T w Pl Pc Pr)

theorem largeInnerFinalSourceExpression_value {x : Space a}
    (hx : x ∈ (largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).base) :
    (largeInnerFinalSourceExpression C c T w B Pl Pc Pr).eval
      (Fin.append x ((largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).branch x)) =
        fivePieceTransfer C c T w A B Pl.kernel.transfer Pc.kernel.transfer Pr.kernel.transfer x := by
  change B.value _ = _
  rw [largeInnerLastSourceArguments_value C c T w A B Pl Pc Pr hc hT hx]
  rfl

theorem largeInnerFinalSourceExpression_branch_regular {x : Space a}
    (hx : x ∈ (largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).base) :
    (largeInnerFinalSourceExpression C c T w B Pl Pc Pr).RegularAt
      (Fin.append x ((largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).branch x)) := by
  refine ⟨largeInnerLastSourceArguments_regular C c T w A B Pl Pc Pr hc hT _
    ((largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).tied x hx).1, ?_⟩
  rw [largeInnerLastSourceArguments_value C c T w A B Pl Pc Pr hc hT hx]
  exact hx.2

def largeInnerThreeSourceGraph : RegularGraph a (((8 + segmentCount S) + bDim S) + segmentCount S) :=
  terminalRegularGraphWithin (largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT)
    {z | (largeInnerFinalSourceExpression C c T w B Pl Pc Pr).RegularAt z}
    (terminalExpression_regular_open _)
    (fun _ hx => largeInnerFinalSourceExpression_branch_regular C c T w A B Pl Pc Pr hc hT hx)

theorem largeInnerThreeSourceGraph_finite
    (z : Space (a + (((8 + segmentCount S) + bDim S) + segmentCount S)))
    (hz : z ∈ (largeInnerThreeSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    ∀ j, (largeInnerThreeSourceEquations C c T w A Pl Pc Pr j).RegularAt z ∧
      (largeInnerThreeSourceEquations C c T w A Pl Pc Pr j).eval z =
        (largeInnerThreeSourceGraph C c T w A B Pl Pc Pr hc hT).equation z j :=
  largeInnerRightSourceGraph_finite C c T w A B Pl Pc Pr hc hT z hz.1

theorem largeInnerThreeSourceGraph_calls
    (z : Space (a + (((8 + segmentCount S) + bDim S) + segmentCount S)))
    (hz : z ∈ (largeInnerThreeSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    ∀ j, (largeInnerThreeCallFamily (a := a) Pl Pc Pr j).arguments z ∈
      (largeInnerThreeCallFamily (a := a) Pl Pc Pr j).primitive.kernel.domain :=
  largeInnerRightSourceGraph_calls C c T w A B Pl Pc Pr hc hT z hz.1

theorem largeInnerThreeSourceGraph_value_regular
    (z : Space (a + (((8 + segmentCount S) + bDim S) + segmentCount S)))
    (hz : z ∈ (largeInnerThreeSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    (largeInnerFinalSourceExpression C c T w B Pl Pc Pr).RegularAt z := hz.2

theorem largeInnerThreeSourceGraph_value {x : Space a}
    (hx : x ∈ (largeInnerThreeSourceGraph C c T w A B Pl Pc Pr hc hT).base) :
    (largeInnerFinalSourceExpression C c T w B Pl Pc Pr).eval
      (Fin.append x ((largeInnerThreeSourceGraph C c T w A B Pl Pc Pr hc hT).branch x)) =
        fivePieceTransfer C c T w A B Pl.kernel.transfer Pc.kernel.transfer Pr.kernel.transfer x :=
  largeInnerFinalSourceExpression_value C c T w A B Pl Pc Pr hc hT hx

theorem largeInnerThreeSourceGraph_base :
    (largeInnerThreeSourceGraph C c T w A B Pl Pc Pr hc hT).base =
      fivePieceDomain C c T w A B Pl.kernel Pc.kernel Pr.kernel := rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
