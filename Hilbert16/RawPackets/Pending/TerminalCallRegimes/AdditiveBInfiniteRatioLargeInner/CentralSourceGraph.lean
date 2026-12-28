import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.BoundaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CentralArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionDomains
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.LeftSourceGraph
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.StateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraph
/-! # The central source arguments after the actual left transfer

The full central tuple receives the left transfer as its input state.
Its independent argument block has its own source-domain restriction.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli Hilbert16.MatchingSystems

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (c T w : ℝ) (A B : BoundedAnalyticOperation (segmentCount S))
  (Pl : AdmittedPrimitive (segmentCount S)) (Pc : AdmittedPrimitive (bDim S))
  (Pr : AdmittedPrimitive (segmentCount S)) (hc : 1 < c) (hT : 0 < T)

def largeInnerCentralSourceArguments : Fin (bDim S) →
    TerminalExpression (largeInnerLeftCallFamily (a := a) Pl) :=
  largeInnerCentralArguments C _ (terminalExtensionOldEmbedding a 8 (segmentCount S)) c T
    (.add (.constant w) (largeInnerLeftSourceValue Pl))

theorem largeInnerCentralSourceArguments_regular (z : Space (a + (8 + segmentCount S)))
    (hz : z ∈ (largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    ∀ j, (largeInnerCentralSourceArguments C c T w Pl j).RegularAt z :=
  largeInnerCentralArguments_regular C _ _ c T _ z
    ⟨trivial, largeInnerLeftSourceValue_regular C c T w A B Pl Pc Pr hc hT z hz⟩

theorem largeInnerCentralSourceArguments_value {x : Space a}
    (hx : x ∈ (largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).base) :
    (fun j => (largeInnerCentralSourceArguments C c T w Pl j).eval
      (Fin.append x ((largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).branch x))) =
        fivePieceCentralArguments C c T w A Pl.kernel.transfer x := by
  rw [largeInnerCentralSourceArguments, largeInnerCentralArguments_value C _ _ c T x _ _
    (largeInnerLeftSourceGraph_scalar C c T w A B Pl Pc Pr hc hT x)]
  change multiplicativeStateArgument C c x (w + _) = _
  rw [largeInnerLeftSourceValue_value C c T w A B Pl Pc Pr hc hT hx]
  rfl

def largeInnerCentralCallFamily : Fin 2 → PrimitiveCall (a + ((8 + segmentCount S) + bDim S)) :=
  terminalAppendedCallFamily (largeInnerLeftCallFamily (a := a) Pl) (largeInnerSourceCall Pc)

def largeInnerCentralSourceGraph : RegularGraph a ((8 + segmentCount S) + bDim S) :=
  terminalSourceArgumentGraph (largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT)
    (largeInnerSourceCall Pc) (largeInnerCentralSourceArguments C c T w Pl)
    (largeInnerCentralSourceArguments_regular C c T w A B Pl Pc Pr hc hT)
    (fun x hx => by
      rw [largeInnerSourceCall_arguments,
        largeInnerCentralSourceArguments_value C c T w A B Pl Pc Pr hc hT hx]
      exact hx.1.1.2)

def largeInnerCentralSourceEquations : Fin ((8 + segmentCount S) + bDim S) →
    TerminalExpression (largeInnerCentralCallFamily (a := a) Pl Pc) :=
  terminalSourceArgumentEquations (largeInnerSourceCall Pc) (largeInnerCentralSourceArguments C c T w Pl)
    (largeInnerLeftSourceEquations C c T w A Pl)

theorem largeInnerCentralSourceGraph_finite (z : Space (a + ((8 + segmentCount S) + bDim S)))
    (hz : z ∈ (largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    ∀ j, (largeInnerCentralSourceEquations C c T w A Pl Pc j).RegularAt z ∧
      (largeInnerCentralSourceEquations C c T w A Pl Pc j).eval z =
        (largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).equation z j :=
  terminalSourceArgumentEquations_finite _ _ _ _ _ _
    (largeInnerLeftSourceGraph_finite C c T w A B Pl Pc Pr hc hT) z hz

theorem largeInnerCentralSourceGraph_calls (z : Space (a + ((8 + segmentCount S) + bDim S)))
    (hz : z ∈ (largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    ∀ j, (largeInnerCentralCallFamily (a := a) Pl Pc j).arguments z ∈
      (largeInnerCentralCallFamily (a := a) Pl Pc j).primitive.kernel.domain :=
  terminalSourceArgumentGraph_calls_admitted _ _ _ _ _
    (largeInnerLeftSourceGraph_calls C c T w A B Pl Pc Pr hc hT) z hz

theorem largeInnerCentralSourceGraph_branch (x : Space a) :
    (largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).branch x =
      Fin.append ((largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).branch x)
        (fun j => (largeInnerCentralSourceArguments C c T w Pl j).eval
          (Fin.append x ((largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).branch x))) := rfl

def largeInnerCentralScalarEmbedding : Fin (a + 8) ↪ Fin (a + ((8 + segmentCount S) + bDim S)) :=
  (terminalExtensionOldEmbedding a 8 (segmentCount S)).trans
    (terminalExtensionOldEmbedding a (8 + segmentCount S) (bDim S))

theorem largeInnerCentralSourceGraph_scalar (x : Space a) :
    (fun i => (Fin.append x ((largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).branch x))
      (largeInnerCentralScalarEmbedding (a := a) (S := S) i)) = largeInnerGraphLift C c T x := by
  have hp := congrArg (fun y : Space (a + (8 + segmentCount S)) =>
    fun i => y (terminalExtensionOldEmbedding a 8 (segmentCount S) i))
    (terminalExtensionOldEmbedding_projection
      (Fin.append x ((largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).branch x)))
  change _ = _ at hp
  rw [largeInnerCentralSourceGraph_branch, largeInnerExtensionOldProjection_append] at hp
  exact hp.trans (largeInnerLeftSourceGraph_scalar C c T w A B Pl Pc Pr hc hT x)

def largeInnerCentralSourceValue : TerminalExpression (largeInnerCentralCallFamily (a := a) Pl Pc) :=
  terminalAppendedSourceValue (largeInnerLeftCallFamily (a := a) Pl) (largeInnerSourceCall Pc)

theorem largeInnerCentralSourceValue_regular (z : Space (a + ((8 + segmentCount S) + bDim S)))
    (hz : z ∈ (largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    (largeInnerCentralSourceValue (a := a) Pl Pc).RegularAt z :=
  (terminalAppendedSourceValue_regular _ _ _).mpr hz.2

theorem largeInnerCentralSourceValue_value {x : Space a}
    (hx : x ∈ (largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).base) :
    (largeInnerCentralSourceValue (a := a) Pl Pc).eval
      (Fin.append x ((largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).branch x)) =
        Pc.kernel.transfer (fivePieceCentralArguments C c T w A Pl.kernel.transfer x) := by
  change (terminalAppendedSourceValue (largeInnerLeftCallFamily (a := a) Pl) (largeInnerSourceCall Pc)).eval
    (Fin.append x ((largeInnerCentralSourceGraph C c T w A B Pl Pc Pr hc hT).branch x)) = _
  rw [terminalAppendedSourceValue_eval,
    largeInnerCentralSourceGraph_branch, largeInnerExtensionNewProjection_append,
    largeInnerSourceCall_arguments, largeInnerCentralSourceArguments_value C c T w A B Pl Pc Pr hc hT hx]
  rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
