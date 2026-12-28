import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFastTimeOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableLargeCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.StableCoordinates
/-! # Finite terminal expressions for residual stable arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.MatchingSystems Hilbert16.TerminalModels

def terminalLinearExpression {a : ℕ} (L : Space a →L[ℝ] ℝ) : CallFreeTerminalExpression a :=
  terminalSum ((List.finRange a).map fun j =>
    .mul (.constant (L (Pi.single j 1))) (.coordinate j))

theorem terminalLinearExpression_regular {a : ℕ} (L : Space a →L[ℝ] ℝ) (x : Space a) :
    (terminalLinearExpression L).RegularAt x := by
  apply (regularAt_terminalSum _ _).mpr
  intro e he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
  exact ⟨trivial, trivial⟩

theorem terminalLinearExpression_eval {a : ℕ} (L : Space a →L[ℝ] ℝ) (x : Space a) :
    (terminalLinearExpression L).eval x = L x := by
  have hx : x = ∑ j : Fin a, x j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  change (terminalSum _).eval x = _
  rw [eval_terminalSum, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul, TerminalExpression.eval]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

def stableClockExpression {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) : CallFreeTerminalExpression a :=
  terminalLinearExpression ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space S.ordinaryDimension)).comp
    C.layout.toContinuousLinearMap)

def stableInputExpression {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) : CallFreeTerminalExpression a :=
  terminalLinearExpression ((ContinuousLinearMap.fst ℝ ℝ (Space S.ordinaryDimension)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Space S.ordinaryDimension)).comp
      C.layout.toContinuousLinearMap))

def stableParameterExpression {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (j : Fin S.ordinaryDimension) : CallFreeTerminalExpression a :=
  terminalLinearExpression ((ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Space S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Space S.ordinaryDimension)).comp
        C.layout.toContinuousLinearMap)))

theorem stableClockExpression_eval {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (x : Space a) :
    (stableClockExpression C).eval x = (C.layout x).1 := terminalLinearExpression_eval _ _

theorem stableInputExpression_eval {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (x : Space a) :
    (stableInputExpression C).eval x = (C.layout x).2.1 := terminalLinearExpression_eval _ _

theorem stableParameterExpression_eval {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (j : Fin S.ordinaryDimension) (x : Space a) :
    (stableParameterExpression C j).eval x = (C.layout x).2.2 j := terminalLinearExpression_eval _ _

def stableInverseClockExpressions {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) : Fin (S.ordinaryDimension + 1 + 1) → CallFreeTerminalExpression a :=
  Fin.snoc (Fin.cons (.inv (stableClockExpression C)) (stableParameterExpression C))
    (stableInputExpression C)

theorem stableInverseClockExpressions_eval {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (x : Space a) :
    (fun j => (stableInverseClockExpressions C j).eval x) = stableInverseClockArguments C x := by
  change ((fun e : CallFreeTerminalExpression a => e.eval x) ∘ Fin.snoc _ _) = _
  rw [Fin.comp_snoc, Fin.comp_cons]
  simp only [TerminalExpression.eval, stableClockExpression_eval, stableInputExpression_eval,
    Function.comp_def, stableParameterExpression_eval]
  rfl

theorem stableInverseClockExpressions_regular {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (x : Space a) (hq : (C.layout x).1 ≠ 0) :
    ∀ j, (stableInverseClockExpressions C j).RegularAt x := by
  intro j
  simp only [stableInverseClockExpressions]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [Fin.snoc_last]
    exact terminalLinearExpression_regular _ _
  · simp only [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.cons_zero]
      exact ⟨terminalLinearExpression_regular _ _, by rwa [stableClockExpression_eval]⟩
    · simp only [Fin.cons_succ]
      exact terminalLinearExpression_regular _ _

def stableResidualArgumentExpressions {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (A : ℝ)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1)) :
    Fin ((S.ordinaryDimension + 1) + 1 + 1) → CallFreeTerminalExpression a :=
  Fin.snoc
    (Fin.cons (.add (stableClockExpression C) (.constant (-A)))
      (Fin.append (stableParameterExpression C)
        (fun _ : Fin 1 => .mul (.constant A) (.inv (stableClockExpression C)))))
    (.analytic _ op (stableInverseClockExpressions C))

/-- The exact residual arguments use only finite linear operations, a
declared nonzero inverse clock and the ordinary analytic initial segment.
The original certificate layout is retained without a coordinate convention.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–767. -/
theorem stableResidualArgumentExpressions_eval {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (A : ℝ)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1)) (x : Space a) :
    terminalExplicitBranch (stableResidualArgumentExpressions C A op) x =
      (stableLayout (S.ordinaryDimension + 1)).symm
        ((C.layout x).1 - A, op.value (stableInverseClockArguments C x),
          stableResidualParameter (C.layout x).2.2 (A / (C.layout x).1)) := by
  change ((fun e : CallFreeTerminalExpression a => e.eval x) ∘ Fin.snoc _ _) = _
  rw [Fin.comp_snoc, Fin.comp_cons]
  simp only [TerminalExpression.eval, stableClockExpression_eval, stableInputExpression_eval,
    stableParameterExpression_eval, stableInverseClockExpressions_eval]
  have hparameters : ((fun e : CallFreeTerminalExpression a => e.eval x) ∘
      Fin.append (stableParameterExpression C)
        (fun _ : Fin 1 => .mul (.constant A) (.inv (stableClockExpression C)))) =
          stableResidualParameter (C.layout x).2.2 (A / (C.layout x).1) := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, stableResidualParameter, Fin.append_left,
        stableParameterExpression_eval]
    · simp only [Function.comp_apply, stableResidualParameter, Fin.append_right,
        TerminalExpression.eval, stableClockExpression_eval, div_eq_mul_inv]
  rw [hparameters]
  rfl

theorem stableResidualArgumentExpressions_regular {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (A : ℝ)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1)) (x : Space a)
    (hq : (C.layout x).1 ≠ 0)
    (hop : stableInverseClockArguments C x ∈ Metric.ball op.center op.radius) :
    ∀ j, (stableResidualArgumentExpressions C A op j).RegularAt x := by
  intro j
  simp only [stableResidualArgumentExpressions]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [Fin.snoc_last]
    exact ⟨stableInverseClockExpressions_regular C x hq,
      by rwa [stableInverseClockExpressions_eval]⟩
  · simp only [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.cons_zero]
      exact ⟨terminalLinearExpression_regular _ _, trivial⟩
    · simp only [Fin.cons_succ]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simp only [Fin.append_left]
        exact terminalLinearExpression_regular _ _
      · simp only [Fin.append_right]
        exact ⟨trivial, terminalLinearExpression_regular _ _, by rwa [stableClockExpression_eval]⟩

end Hilbert16.RawPackets
