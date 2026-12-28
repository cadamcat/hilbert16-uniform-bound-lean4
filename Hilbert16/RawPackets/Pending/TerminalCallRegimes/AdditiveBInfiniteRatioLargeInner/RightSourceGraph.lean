import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.BoundaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CentralSourceGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionDomains
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.LeftSourceGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SegmentArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.StateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraph
/-! # The right source arguments after the actual central transfer

All three source blocks remain independent ambient coordinates, with
their own admission guards and exact successive argument equations.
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

def largeInnerRightSourceArguments : Fin (segmentCount S) →
    TerminalExpression (largeInnerCentralCallFamily (a := a) Pl Pc) :=
  largeInnerSegmentArguments C _ (largeInnerCentralScalarEmbedding (a := a) (S := S)) c T w 3
    (largeInnerCentralSourceValue Pl Pc)

theorem largeInnerRightSourceArguments_regular (z : Space (a + ((8 + segmentCount S) + bDim S)))
    (hz : z ∈ (largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    ∀ j, (largeInnerRightSourceArguments C c T w Pl Pc j).RegularAt z :=
  largeInnerSegmentArguments_regular C _ _ c T w 3 _ z
    (largeInnerCentralSourceValue_regular C c T w A B Pl Pc Pr hc hT z hz)

theorem largeInnerRightSourceArguments_value {x : Space a}
    (hx : x ∈ (largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).base) :
    (fun j => (largeInnerRightSourceArguments C c T w Pl Pc j).eval
      (Fin.append x ((largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).branch x))) =
        fivePieceRightArguments C c T w A Pl.kernel.transfer Pc.kernel.transfer x := by
  rw [largeInnerRightSourceArguments, largeInnerSegmentArguments_value C _ _ hc hT
    hx.1.1.1.1.1 w 3 _ _ (largeInnerCentralSourceGraph_scalar C c T w A B Pl Pc Pr hc hT x),
    largeInnerCentralSourceValue_value C c T w A B Pl Pc Pr hc hT hx]
  rfl

def largeInnerThreeCallFamily : Fin 3 → PrimitiveCall
    (a + (((8 + segmentCount S) + bDim S) + segmentCount S)) :=
  terminalAppendedCallFamily (largeInnerCentralCallFamily (a := a) Pl Pc) (largeInnerSourceCall Pr)

def largeInnerRightSourceGraph : RegularGraph a (((8 + segmentCount S) + bDim S) + segmentCount S) :=
  terminalSourceArgumentGraph (largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT)
    (largeInnerSourceCall Pr) (largeInnerRightSourceArguments C c T w Pl Pc)
    (largeInnerRightSourceArguments_regular C c T w A B Pl Pc Pr hc hT)
    (fun x hx => by
      rw [largeInnerSourceCall_arguments,
        largeInnerRightSourceArguments_value C c T w A B Pl Pc Pr hc hT hx]
      exact hx.1.2)

def largeInnerThreeSourceEquations : Fin (((8 + segmentCount S) + bDim S) + segmentCount S) →
    TerminalExpression (largeInnerThreeCallFamily (a := a) Pl Pc Pr) :=
  terminalSourceArgumentEquations (largeInnerSourceCall Pr) (largeInnerRightSourceArguments C c T w Pl Pc)
    (largeInnerCentralSourceEquations C c T w A Pl Pc)

theorem largeInnerRightSourceGraph_finite
    (z : Space (a + (((8 + segmentCount S) + bDim S) + segmentCount S)))
    (hz : z ∈ (largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    ∀ j, (largeInnerThreeSourceEquations C c T w A Pl Pc Pr j).RegularAt z ∧
      (largeInnerThreeSourceEquations C c T w A Pl Pc Pr j).eval z =
        (largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).equation z j :=
  terminalSourceArgumentEquations_finite _ _ _ _ _ _
    (largeInnerCentralSourceGraph_finite C c T w A B Pl Pc Pr hc hT) z hz

theorem largeInnerRightSourceGraph_calls
    (z : Space (a + (((8 + segmentCount S) + bDim S) + segmentCount S)))
    (hz : z ∈ (largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    ∀ j, (largeInnerThreeCallFamily (a := a) Pl Pc Pr j).arguments z ∈
      (largeInnerThreeCallFamily (a := a) Pl Pc Pr j).primitive.kernel.domain :=
  terminalSourceArgumentGraph_calls_admitted _ _ _ _ _
    (largeInnerCentralSourceGraph_calls C c T w A B Pl Pc Pr hc hT) z hz

theorem largeInnerRightSourceGraph_branch (x : Space a) :
    (largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).branch x =
      Fin.append ((largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).branch x)
        (fun j => (largeInnerRightSourceArguments C c T w Pl Pc j).eval
          (Fin.append x ((largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).branch x))) := rfl

def largeInnerThreeScalarEmbedding : Fin (a + 8) ↪
    Fin (a + (((8 + segmentCount S) + bDim S) + segmentCount S)) :=
  (largeInnerCentralScalarEmbedding (a := a) (S := S)).trans
    (terminalExtensionOldEmbedding a ((8 + segmentCount S) + bDim S) (segmentCount S))

theorem largeInnerRightSourceGraph_scalar (x : Space a) :
    (fun i => (Fin.append x ((largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).branch x))
      (largeInnerThreeScalarEmbedding (a := a) (S := S) i)) = largeInnerGraphLift C c T x := by
  have hp := congrArg (fun y : Space (a + ((8 + segmentCount S) + bDim S)) =>
    fun i => y (largeInnerCentralScalarEmbedding (a := a) (S := S) i))
    (terminalExtensionOldEmbedding_projection
      (Fin.append x ((largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).branch x)))
  rw [largeInnerRightSourceGraph_branch, largeInnerExtensionOldProjection_append] at hp
  exact hp.trans (largeInnerCentralSourceGraph_scalar C c T w A B Pl Pc Pr hc hT x)

def largeInnerRightSourceValue : TerminalExpression (largeInnerThreeCallFamily (a := a) Pl Pc Pr) :=
  terminalAppendedSourceValue (largeInnerCentralCallFamily (a := a) Pl Pc) (largeInnerSourceCall Pr)

theorem largeInnerRightSourceValue_regular
    (z : Space (a + (((8 + segmentCount S) + bDim S) + segmentCount S)))
    (hz : z ∈ (largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    (largeInnerRightSourceValue (a := a) Pl Pc Pr).RegularAt z :=
  (terminalAppendedSourceValue_regular _ _ _).mpr hz.2

theorem largeInnerRightSourceValue_value {x : Space a}
    (hx : x ∈ (largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).base) :
    (largeInnerRightSourceValue (a := a) Pl Pc Pr).eval
      (Fin.append x ((largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).branch x)) =
        Pr.kernel.transfer (fivePieceRightArguments C c T w A Pl.kernel.transfer Pc.kernel.transfer x) := by
  change (terminalAppendedSourceValue (largeInnerCentralCallFamily (a := a) Pl Pc) (largeInnerSourceCall Pr)).eval
    (Fin.append x ((largeInnerRightSourceGraph C c T w A B Pl Pc Pr hc hT).branch x)) = _
  rw [terminalAppendedSourceValue_eval, largeInnerRightSourceGraph_branch]
  rw [largeInnerExtensionNewProjection_append]
  rw [largeInnerSourceCall_arguments, largeInnerRightSourceArguments_value C c T w A B Pl Pc Pr hc hT hx]
  rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
