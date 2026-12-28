import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.BoundaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockBranch
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.FiniteEntryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceArgumentGraph
/-! # The independent left source argument graph

The first ordinary output supplies the full left argument block. The same
open old base is retained, and the independent source domain is imposed
on the enlarged ambient before any equation is used.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli Hilbert16.MatchingSystems

def largeInnerSourceCall {b : ℕ} (P : AdmittedPrimitive b) : PrimitiveCall b :=
  ⟨b, P, Function.Embedding.refl _⟩

theorem largeInnerSourceCall_arguments {b : ℕ} (P : AdmittedPrimitive b) (z : Space b) :
    (largeInnerSourceCall P).arguments z = z := rfl

theorem largeInnerExtensionOldProjection_append {a d r : ℕ} (x : Space a) (y : Space d) (z : Space r) :
    terminalExtensionOldProjection a d r (Fin.append x (Fin.append y z)) = Fin.append x y := by
  simp [terminalExtensionOldProjection]

theorem largeInnerExtensionNewProjection_append {a d r : ℕ} (x : Space a) (y : Space d) (z : Space r) :
    terminalExtensionNewProjection a d r (Fin.append x (Fin.append y z)) = z := by
  simp [terminalExtensionNewProjection]

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (c T w : ℝ) (A B : BoundedAnalyticOperation (segmentCount S))
  (Pl : AdmittedPrimitive (segmentCount S)) (Pc : AdmittedPrimitive (bDim S))
  (Pr : AdmittedPrimitive (segmentCount S)) (hc : 1 < c) (hT : 0 < T)

def largeInnerLeftCallFamily : Fin 1 → PrimitiveCall (a + (8 + segmentCount S)) :=
  terminalAppendedCallFamily (a := a) (d := 8) Fin.elim0 (largeInnerSourceCall Pl)

def largeInnerLeftSourceGraph : RegularGraph a (8 + segmentCount S) :=
  terminalSourceArgumentGraph
    (largeInnerFiniteEntryGraph C c T w A B Pl.kernel Pc.kernel Pr.kernel hc hT)
    (largeInnerSourceCall Pl) (largeInnerFiniteLeftExpressions C c T w A)
    (fun _ hz => largeInnerFiniteEntryGraph_left_regular C c T w A B
      Pl.kernel Pc.kernel Pr.kernel hc hT hz)
    (fun _ hx => largeInnerFiniteEntryGraph_left_admitted C c T w A B
      Pl.kernel Pc.kernel Pr.kernel hc hT hx)

def largeInnerLeftSourceEquations : Fin (8 + segmentCount S) →
    TerminalExpression (largeInnerLeftCallFamily (a := a) Pl) :=
  terminalSourceArgumentEquations (largeInnerSourceCall Pl)
    (largeInnerFiniteLeftExpressions C c T w A) (largeInnerClockExpressions C c T)

theorem largeInnerLeftSourceGraph_finite (z : Space (a + (8 + segmentCount S)))
    (hz : z ∈ (largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    ∀ j, (largeInnerLeftSourceEquations C c T w A Pl j).RegularAt z ∧
      (largeInnerLeftSourceEquations C c T w A Pl j).eval z =
        (largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).equation z j :=
  terminalSourceArgumentEquations_finite _ _ _ _ _ _
    (fun z _ j => largeInnerFiniteEntryGraph_finite C c T w A B
      Pl.kernel Pc.kernel Pr.kernel hc hT z j) z hz

theorem largeInnerLeftSourceGraph_calls (z : Space (a + (8 + segmentCount S)))
    (hz : z ∈ (largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    ∀ j, (largeInnerLeftCallFamily (a := a) Pl j).arguments z ∈
      (largeInnerLeftCallFamily (a := a) Pl j).primitive.kernel.domain :=
  terminalSourceArgumentGraph_calls_admitted _ _ _ _ _ (fun _ _ j => Fin.elim0 j) z hz

theorem largeInnerLeftSourceGraph_branch (x : Space a) :
    (largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).branch x =
      Fin.append (largeInnerClockBranch C c T x)
        (fun j => (largeInnerFiniteLeftExpressions C c T w A j).eval (largeInnerGraphLift C c T x)) := rfl

theorem largeInnerLeftSourceGraph_scalar (x : Space a) :
    (fun i => (Fin.append x ((largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).branch x))
      (terminalExtensionOldEmbedding a 8 (segmentCount S) i)) = largeInnerGraphLift C c T x := by
  rw [terminalExtensionOldEmbedding_projection, largeInnerLeftSourceGraph_branch,
    largeInnerExtensionOldProjection_append]
  rfl

def largeInnerLeftSourceValue : TerminalExpression (largeInnerLeftCallFamily (a := a) Pl) :=
  terminalAppendedSourceValue (a := a) (d := 8) Fin.elim0 (largeInnerSourceCall Pl)

theorem largeInnerLeftSourceValue_regular (z : Space (a + (8 + segmentCount S)))
    (hz : z ∈ (largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).ambient) :
    (largeInnerLeftSourceValue (a := a) Pl).RegularAt z :=
  (terminalAppendedSourceValue_regular _ _ _).mpr hz.2

theorem largeInnerLeftSourceValue_value {x : Space a}
    (hx : x ∈ (largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).base) :
    (largeInnerLeftSourceValue (a := a) Pl).eval
      (Fin.append x ((largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).branch x)) =
        Pl.kernel.transfer (fivePieceLeftArguments C c T w A x) := by
  change (terminalAppendedSourceValue (a := a) (d := 8)
    (Fin.elim0 : Fin 0 → PrimitiveCall (a + 8)) (largeInnerSourceCall Pl)).eval
      (Fin.append x ((largeInnerLeftSourceGraph C c T w A B Pl Pc Pr hc hT).branch x)) = _
  rw [terminalAppendedSourceValue_eval,
    largeInnerLeftSourceGraph_branch, largeInnerExtensionNewProjection_append,
    largeInnerSourceCall_arguments]
  congr 1
  exact largeInnerFiniteEntryGraph_left_value C c T w A B Pl.kernel Pc.kernel Pr.kernel hc hT hx

end Hilbert16.RawPackets.AdditiveBActionNormalization
