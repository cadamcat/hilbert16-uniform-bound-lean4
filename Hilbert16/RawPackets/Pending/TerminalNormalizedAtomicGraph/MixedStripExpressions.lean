import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedOppositeProfileExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSmallExponential
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Finite endpoint arguments with an independent incoming state expression -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (N : MixedChargeNormalization S)

def mixedStripExpressions {D calls : ℕ} (P : Fin calls → PrimitiveCall D) (ι : Fin a ↪ Fin D)
    (A : ℝ) (left : Bool) (z : TerminalExpression P) :
    Fin (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))) → TerminalExpression P :=
  mixedExpressionPack (.constant (A*(N.scale : ℝ)))
    (liftCallFreeTerminal P ι (mixedCutClockProductExpression C N A))
    (fun j => liftCallFreeTerminal P ι (if left then mixedLeftExpression C j else mixedLeftOppositeExpression C N A j))
    (fun j => liftCallFreeTerminal P ι (if left then mixedRightOppositeExpression C N A j else mixedRightExpression C j))
    z (fun j => liftCallFreeTerminal P ι (mixedParameterExpression C j))

theorem mixedStripExpressions_eval {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (A : ℝ) (left : Bool) (z : TerminalExpression P) (x : Space D)
    (hL : (C.layout (fun j => x (ι j))).1 ≠ 0) :
    (fun j => (mixedStripExpressions C N P ι A left z j).eval x) =
      mixedStripStateArguments C N A left (fun j => x (ι j)) (z.eval x) := by
  rw [mixedStripExpressions,mixedExpressionPack_eval]
  cases left <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,liftCallFreeTerminal_eval,TerminalExpression.eval,
      mixedCutClockProductExpression_eval,mixedLeftExpression_eval,mixedRightExpression_eval,
      mixedParameterExpression_eval,mixedLeftOppositeExpression_eval C N A _ _ hL,
      mixedRightOppositeExpression_eval C N A _ _ hL] <;> rfl

theorem mixedStripExpressions_regular {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (A : ℝ) (left : Bool) (z : TerminalExpression P) (x : Space D)
    (hq : N.clock (C.layout (fun j => x (ι j))).1 ≠ 0)
    (hsmall : |(A/N.clock (C.layout (fun j => x (ι j))).1)*(C.layout (fun j => x (ι j))).2.1| < 1)
    (hz : z.RegularAt x) : ∀ j, (mixedStripExpressions C N P ι A left z j).RegularAt x := by
  apply mixedExpressionPack_regular
  · trivial
  · exact (liftCallFreeTerminal_regular _ _ _ _).mpr (mixedCutClockProductExpression_regular C N A _ hq)
  · intro j
    apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    cases left
    · exact mixedOppositeProfileExpression_regular C N A _ _ _ _ (terminalLinearExpression_regular _ _) hq hsmall
    · exact terminalLinearExpression_regular _ _
  · intro j
    apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    cases left
    · exact terminalLinearExpression_regular _ _
    · exact mixedOppositeProfileExpression_regular C N A _ _ _ _ (terminalLinearExpression_regular _ _) hq hsmall
  · exact hz
  · exact fun j => (liftCallFreeTerminal_regular _ _ _ _).mpr (terminalLinearExpression_regular _ _)

def mixedLeftStripExpressions (A : ℝ) :
    Fin (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))) → CallFreeTerminalExpression a :=
  mixedStripExpressions C N Fin.elim0 (Function.Embedding.refl _) A true (mixedInputExpression C)

theorem mixedLeftStripExpressions_eval (A : ℝ) (x : Space a) (hL : (C.layout x).1 ≠ 0) :
    terminalExplicitBranch (mixedLeftStripExpressions C N A) x = mixedLeftOperationArguments C N A x := by
  exact (mixedStripExpressions_eval C N _ _ A true (mixedInputExpression C) x hL).trans
    (congrArg (mixedStripStateArguments C N A true x) (mixedInputExpression_eval C x))

theorem mixedLeftStripExpressions_regular (A : ℝ) (x : Space a) (hq : N.clock (C.layout x).1 ≠ 0)
    (hsmall : |(A/N.clock (C.layout x).1)*(C.layout x).2.1| < 1) :
    ∀ j, (mixedLeftStripExpressions C N A j).RegularAt x :=
  mixedStripExpressions_regular C N _ _ A true _ x hq hsmall (terminalLinearExpression_regular _ _)

end Hilbert16.RawPackets
