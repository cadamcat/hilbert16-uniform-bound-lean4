import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
/-! # Explicit terminal expressions for the two fixed layer strips -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : LayerSpec} (C : LayerCertificate K S)

def layerLeftReanchoredExpression (A : ℝ) (j : Fin S.left.count) : CallFreeTerminalExpression a :=
  .mul (layerLeftExpression C j)
    (layerClockExponential C ((S.left.weight j : ℝ) * A) (-(S.left.weight j : ℝ)))
def layerRightReanchoredExpression (A : ℝ) (j : Fin S.right.count) : CallFreeTerminalExpression a :=
  .mul (layerRightExpression C j)
    (layerClockExponential C ((S.right.weight j : ℝ) * A) (-(S.right.weight j : ℝ)))

theorem layerLeftReanchoredExpression_eval (A : ℝ) (j : Fin S.left.count) (x : Space a) :
    (layerLeftReanchoredExpression C A j).eval x =
      layerProfiles S.left ((C.layout x).1 - A) 1 (C.layout x).2.1 j := by
  simp only [layerLeftReanchoredExpression, TerminalExpression.eval,
    layerLeftExpression_eval, layerClockExponential_eval, layerProfiles, mul_one]
  congr 2
  ring

theorem layerRightReanchoredExpression_eval (A : ℝ) (j : Fin S.right.count) (x : Space a) :
    (layerRightReanchoredExpression C A j).eval x =
      layerProfiles S.right ((C.layout x).1 - A) 1 (C.layout x).2.2.1 j := by
  simp only [layerRightReanchoredExpression, TerminalExpression.eval,
    layerRightExpression_eval, layerClockExponential_eval, layerProfiles, mul_one]
  congr 2
  ring

def layerStripExpressions {D calls : ℕ} (P : Fin calls → PrimitiveCall D) (ι : Fin a ↪ Fin D)
    (A : ℝ) (left : Bool) (z : TerminalExpression P) :
    Fin (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))) → TerminalExpression P :=
  layerExpressionPack
    (liftCallFreeTerminal P ι (.inv (layerClockExpression C)))
    (fun j => liftCallFreeTerminal P ι
      (if left then layerLeftExpression C j else layerLeftReanchoredExpression C A j))
    (fun j => liftCallFreeTerminal P ι
      (if left then layerRightReanchoredExpression C A j else layerRightExpression C j))
    z (fun j => liftCallFreeTerminal P ι (layerParameterExpression C j))

/-- The argument identity keeps the incoming state as an expression,
allowing the forward right operation to read the middle source output.
Source: 10-terminal.tex:846–945; 11-counting.tex:742–778. -/
theorem layerStripExpressions_eval {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (A : ℝ) (left : Bool) (z : TerminalExpression P) (x : Space D) :
    (fun j => (layerStripExpressions C P ι A left z j).eval x) =
      layerStripStateArguments C A left (fun j => x (ι j)) (z.eval x) := by
  rw [layerStripExpressions, layerExpressionPack_eval]
  cases left <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, liftCallFreeTerminal_eval,
      TerminalExpression.eval, layerClockExpression_eval, layerLeftExpression_eval,
      layerRightExpression_eval, layerLeftReanchoredExpression_eval,
      layerRightReanchoredExpression_eval, layerParameterExpression_eval] <;> rfl

theorem layerStripExpressions_regular {D calls : ℕ} (P : Fin calls → PrimitiveCall D)
    (ι : Fin a ↪ Fin D) (A : ℝ) (left : Bool) (z : TerminalExpression P) (x : Space D)
    (hq : (C.layout (fun j => x (ι j))).1 ≠ 0) (hz : z.RegularAt x) :
    ∀ j, (layerStripExpressions C P ι A left z j).RegularAt x := by
  apply layerExpressionPack_regular
  · apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    exact ⟨terminalLinearExpression_regular _ _, by rwa [layerClockExpression_eval]⟩
  · intro j
    apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    cases left
    · exact ⟨terminalLinearExpression_regular _ _, trivial⟩
    · exact terminalLinearExpression_regular _ _
  · intro j
    apply (liftCallFreeTerminal_regular _ _ _ _).mpr
    cases left
    · exact terminalLinearExpression_regular _ _
    · exact ⟨terminalLinearExpression_regular _ _, trivial⟩
  · exact hz
  · intro j
    exact (liftCallFreeTerminal_regular _ _ _ _).mpr (terminalLinearExpression_regular _ _)

def layerLeftStripExpressions (A : ℝ) :
    Fin (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))) → CallFreeTerminalExpression a :=
  layerStripExpressions C Fin.elim0 (Function.Embedding.refl _) A true (layerInputExpression C)

theorem layerLeftStripExpressions_eval (A : ℝ) (x : Space a) :
    terminalExplicitBranch (layerLeftStripExpressions C A) x = layerLeftOperationArguments C A x := by
  exact (layerStripExpressions_eval C _ _ A true (layerInputExpression C) x).trans
    (congrArg (layerStripStateArguments C A true x) (layerInputExpression_eval C x))

theorem layerLeftStripExpressions_regular (A : ℝ) (x : Space a) (hq : (C.layout x).1 ≠ 0) :
    ∀ j, (layerLeftStripExpressions C A j).RegularAt x :=
  layerStripExpressions_regular C _ _ A true _ x hq (terminalLinearExpression_regular _ _)

end Hilbert16.RawPackets
