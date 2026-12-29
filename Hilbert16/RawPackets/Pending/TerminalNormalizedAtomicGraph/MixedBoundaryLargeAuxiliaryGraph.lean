import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLinearCoordinates
/-! # The normalized unbalanced ratio on the original independent domain -/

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

end MixedBoundaryClockData
end Hilbert16.RawPackets
