import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # The normalized unbalanced ratio on the original independent domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} (D : MixedBoundaryClockData C sequence)

namespace MixedBoundaryClockData

def largeNumerator : CallFreeTerminalExpression a :=
  terminalLinearExpression ((ContinuousLinearMap.fst ℝ ℝ _).comp D.argumentLinear)

def largeDenominator : CallFreeTerminalExpression a :=
  terminalLinearExpression ((ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp D.argumentLinear))

def largeRatioExpression : CallFreeTerminalExpression a :=
  .mul D.largeNumerator (.inv D.largeDenominator)

theorem largeNumerator_eval (x : Space a) : D.largeNumerator.eval x = (D.arguments x).1 :=
  terminalLinearExpression_eval _ _

theorem largeDenominator_eval (x : Space a) : D.largeDenominator.eval x = (D.arguments x).2.1 :=
  terminalLinearExpression_eval _ _

theorem largeRatioExpression_eval (x : Space a) :
    D.largeRatioExpression.eval x = (D.arguments x).1/(D.arguments x).2.1 := by
  change D.largeNumerator.eval x * (D.largeDenominator.eval x)⁻¹ = _
  rw [D.largeNumerator_eval,D.largeDenominator_eval,div_eq_mul_inv]

theorem largeRatioExpression_regular {x : Space a} (hx : x ∈ K.domain) :
    D.largeRatioExpression.RegularAt x := by
  exact ⟨terminalLinearExpression_regular _ _,terminalLinearExpression_regular _ _,
    by rw [D.largeDenominator_eval]; exact (D.arguments_positive hx).2.ne'⟩

/-- The auxiliary tie keeps EVERY old independent argument and uses the
original open domain. Source: 10-terminal.tex:890–945; 11-counting.tex:724–750. -/
def largeAuxiliaryGraph : RegularGraph a 1 :=
  terminalExplicitGraph K.domain K.domain_open (fun _ => D.largeRatioExpression)
    (fun _ hx _ => D.largeRatioExpression_regular hx)

def largeAuxiliaryEquation : CallFreeTerminalExpression (a+1) :=
  terminalExplicitGraphExpression (Fin.elim0 : Fin 0 → PrimitiveCall (a+1))
    (fun _ : Fin 1 => D.largeRatioExpression) 0

theorem largeAuxiliaryGraph_finite {z : Space (a+1)} (hz : z ∈ D.largeAuxiliaryGraph.ambient) :
    D.largeAuxiliaryEquation.RegularAt z ∧
      D.largeAuxiliaryEquation.eval z = D.largeAuxiliaryGraph.equation z 0 := by
  refine ⟨terminalExplicitGraphExpression_regular _ _ z 0 (D.largeRatioExpression_regular hz),?_⟩
  rw [largeAuxiliaryEquation,terminalExplicitGraphExpression_eval]
  rfl

def largeClearedEquation : CallFreeTerminalExpression (a+1) :=
  .add (.mul (liftCallFreeTerminal _ (Fin.castAddEmb 1) D.largeDenominator)
      (.coordinate ((0 : Fin 1).natAdd a)))
    (.mul (.constant (-1)) (liftCallFreeTerminal _ (Fin.castAddEmb 1) D.largeNumerator))

theorem largeClearedEquation_regular (z : Space (a+1)) : D.largeClearedEquation.RegularAt z := by
  exact ⟨⟨(liftCallFreeTerminal_regular _ _ _ _).mpr (terminalLinearExpression_regular _ _),trivial⟩,
    trivial,(liftCallFreeTerminal_regular _ _ _ _).mpr (terminalLinearExpression_regular _ _)⟩

theorem largeClearedEquation_eval {z : Space (a+1)} (hz : z ∈ D.largeAuxiliaryGraph.ambient) :
    D.largeClearedEquation.eval z =
      D.largeDenominator.eval (firstBlockCLM a 1 z)*D.largeAuxiliaryGraph.equation z 0 := by
  have hd : D.largeDenominator.eval (firstBlockCLM a 1 z) ≠ 0 := by
    rw [D.largeDenominator_eval]; exact (D.arguments_positive hz).2.ne'
  change (liftCallFreeTerminal _ _ _).eval z*z ((0 : Fin 1).natAdd a)+
    -1*(liftCallFreeTerminal _ _ _).eval z = _
  rw [liftCallFreeTerminal_eval,liftCallFreeTerminal_eval]
  change D.largeDenominator.eval (firstBlockCLM a 1 z)*z ((0 : Fin 1).natAdd a)+
    -1*D.largeNumerator.eval (firstBlockCLM a 1 z) =
    D.largeDenominator.eval (firstBlockCLM a 1 z)*(z ((0 : Fin 1).natAdd a)-
      D.largeNumerator.eval (firstBlockCLM a 1 z)*(D.largeDenominator.eval (firstBlockCLM a 1 z))⁻¹)
  field_simp [hd]
  <;> ring

/-- Clearing the tie keeps its actual positive divisor on the OLD domain.
Source: 10-terminal.tex:916–945; 11-counting.tex:724–750. -/
theorem largeAuxiliaryGraph_cleared_iff {z : Space (a+1)} (hz : z ∈ D.largeAuxiliaryGraph.ambient) :
    0 < D.largeDenominator.eval (firstBlockCLM a 1 z) ∧
      (D.largeClearedEquation.eval z = 0 ↔ D.largeAuxiliaryGraph.equation z 0 = 0) := by
  have hp : 0 < D.largeDenominator.eval (firstBlockCLM a 1 z) := by
    rw [D.largeDenominator_eval]; exact (D.arguments_positive hz).2
  exact ⟨hp,by rw [D.largeClearedEquation_eval hz,mul_eq_zero]; simp [hp.ne']⟩

end MixedBoundaryClockData
end Hilbert16.RawPackets
