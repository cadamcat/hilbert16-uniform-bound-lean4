import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ActionLogSolve
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Finite expressions for the implicit logarithmic action derivatives -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.MatchingSystems Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAActionLogGammaExpression : CallFreeTerminalExpression (a + 3) :=
  .mul (additiveAActionLogOldExpression (additiveAActionDeltaExpression C))
    (additiveAActionLogOldExpression (additiveAActionInnerExpression C))

theorem additiveAActionLogGammaExpression_eval (z : Space (a + 3)) :
    (additiveAActionLogGammaExpression C).eval z =
      (C.layout (firstBlockCLM a 3 z)).2.2.1 * (C.layout (firstBlockCLM a 3 z)).1 := by
  simp only [additiveAActionLogGammaExpression, TerminalExpression.eval,
    additiveAActionLogOldExpression_eval, additiveAActionDeltaExpression_eval, additiveAActionInnerExpression_eval]

theorem additiveAActionLogGammaExpression_regular (z : Space (a + 3)) :
    (additiveAActionLogGammaExpression C).RegularAt z := by
  constructor <;> apply (liftCallFreeTerminal_regular _ _ _ _).mpr <;>
    exact terminalLinearExpression_regular _ _

def additiveAActionLogOldPartial (A : ℝ) (i : Fin a) (j : Fin 3) : CallFreeTerminalExpression (a + 3) :=
  TerminalExpression.partialDeriv (i.castAdd 3) (additiveAActionLogExpressions C A j)

def additiveAActionLogFirstPartial (A : ℝ) (i : Fin a) : CallFreeTerminalExpression (a + 3) :=
  .mul (.constant (-1)) (.mul (additiveAActionLogOldPartial C A i 0)
    (.inv (terminalExpCoordinateExpression ((0 : Fin 3).natAdd a))))

def additiveAActionLogPartialExpressions (A : ℝ) (i : Fin a) : Fin 3 → CallFreeTerminalExpression (a + 3) :=
  let first := additiveAActionLogFirstPartial C A i
  let numerator := fun j : Fin 3 => TerminalExpression.add
    (.mul (additiveAActionLogGammaExpression C) first)
    (.mul (.constant (-1)) (additiveAActionLogOldPartial C A i j))
  let denominator := fun j : Fin 3 => TerminalExpression.add
    (terminalExpCoordinateExpression (j.natAdd a)) (additiveAActionLogGammaExpression C)
  ![first, .mul (numerator 1) (.inv (denominator 1)), .mul (numerator 2) (.inv (denominator 2))]

theorem additiveAActionLogPartialExpressions_eval (A : ℝ) (i : Fin a) (z : Space (a + 3)) :
    (fun j => (additiveAActionLogPartialExpressions C A i j).eval z) =
      actionLogSolve (Real.exp (z ((0 : Fin 3).natAdd a)))
        ((C.layout (firstBlockCLM a 3 z)).2.2.1 * (C.layout (firstBlockCLM a 3 z)).1)
        (Real.exp (z ((1 : Fin 3).natAdd a)) +
          (C.layout (firstBlockCLM a 3 z)).2.2.1 * (C.layout (firstBlockCLM a 3 z)).1)
        (Real.exp (z ((2 : Fin 3).natAdd a)) +
          (C.layout (firstBlockCLM a 3 z)).2.2.1 * (C.layout (firstBlockCLM a 3 z)).1)
        (fun j => (additiveAActionLogOldPartial C A i j).eval z) := by
  ext j
  fin_cases j <;> simp [additiveAActionLogPartialExpressions, additiveAActionLogFirstPartial,
    TerminalExpression.eval, terminalExpCoordinateExpression_eval, additiveAActionLogGammaExpression_eval,
    actionLogSolve, div_eq_mul_inv] <;> ring <;> tauto

/-- The declared divisors in the implicit derivative formulas are nonzero
throughout the OPEN independent graph ambient domain, before graph ties.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem additiveAActionLogAmbient_slopes (A : ℝ) {z : Space (a + 3)}
    (hz : z ∈ additiveAActionLogAmbient C A) :
    0 < Real.exp (z ((1 : Fin 3).natAdd a)) +
        (C.layout (firstBlockCLM a 3 z)).2.2.1 * (C.layout (firstBlockCLM a 3 z)).1 ∧
      0 < Real.exp (z ((2 : Fin 3).natAdd a)) +
        (C.layout (firstBlockCLM a 3 z)).2.2.1 * (C.layout (firstBlockCLM a 3 z)).1 := by
  have h := additiveAAction_admitted C hz.1.1
  have hδ : 0 < ((C.layout (firstBlockCLM a 3 z)).2.2.1 + 1 / 4) * (C.layout (firstBlockCLM a 3 z)).1 :=
    mul_pos (by linarith only [(abs_lt.mp h.2.1).1]) h.1
  have ho : (C.layout (firstBlockCLM a 3 z)).1 < Real.exp (z ((1 : Fin 3).natAdd a)) := hz.2.1
  have hm : (C.layout (firstBlockCLM a 3 z)).1 < Real.exp (z ((2 : Fin 3).natAdd a)) := hz.2.2
  constructor <;> nlinarith only [hδ, ho, hm, h.1]

theorem additiveAActionLogPartialExpressions_regular (A : ℝ) (i : Fin a) (z : Space (a + 3))
    (hz : z ∈ additiveAActionLogAmbient C A) :
    ∀ j, (additiveAActionLogPartialExpressions C A i j).RegularAt z := by
  have hE (j : Fin 3) : (additiveAActionLogOldPartial C A i j).RegularAt z :=
    TerminalExpression.regularAt_partialDeriv _ _ (additiveAActionLogExpressions_regular C A z j)
  have hfirst : (additiveAActionLogFirstPartial C A i).RegularAt z :=
    ⟨trivial, hE 0, trivial, by rw [terminalExpCoordinateExpression_eval]; exact (Real.exp_pos _).ne'⟩
  have hγ := additiveAActionLogGammaExpression_regular C z
  have hs := additiveAActionLogAmbient_slopes C A hz
  have hden (j : Fin 3) :
      (TerminalExpression.add (terminalExpCoordinateExpression (j.natAdd a))
        (additiveAActionLogGammaExpression C)).eval z =
      Real.exp (z (j.natAdd a)) + (C.layout (firstBlockCLM a 3 z)).2.2.1 * (C.layout (firstBlockCLM a 3 z)).1 := by
    simp only [TerminalExpression.eval, terminalExpCoordinateExpression_eval, additiveAActionLogGammaExpression_eval]
  intro j
  fin_cases j
  · exact hfirst
  · exact ⟨⟨⟨hγ, hfirst⟩, trivial, hE 1⟩, ⟨trivial, hγ⟩, by rw [hden]; exact hs.1.ne'⟩
  · exact ⟨⟨⟨hγ, hfirst⟩, trivial, hE 2⟩, ⟨trivial, hγ⟩, by rw [hden]; exact hs.2.ne'⟩

end Hilbert16.RawPackets
