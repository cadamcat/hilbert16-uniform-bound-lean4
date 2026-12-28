import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Affine clock exponentials and bounded analytic cut corrections -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint

def terminalLinearExponential {a : ℕ} (c : ℝ) (L : Space a →L[ℝ] ℝ) : CallFreeTerminalExpression a :=
  .affineExponential c (fun j => L (Pi.single j 1))

theorem terminalLinearExponential_eval {a : ℕ} (c : ℝ) (L : Space a →L[ℝ] ℝ) (x : Space a) :
    (terminalLinearExponential c L).eval x = Real.exp (c+L x) := by
  have hx : x = ∑ j : Fin a, x j • Pi.single j (1 : ℝ) := by ext j; simp [Pi.single_apply]
  change Real.exp (c+∑ j, L (Pi.single j 1)*x j) = _
  congr 2
  conv_rhs => rw [hx]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

def terminalSmallExpOperation (c : ℝ) : BoundedAnalyticOperation 1 where
  center := 0
  radius := 1
  radius_positive := zero_lt_one
  value := fun x => Real.exp (c*x 0)
  analytic := fun x _ =>
    (analyticAt_const.mul ((ContinuousLinearMap.proj (0 : Fin 1) : Space 1 →L[ℝ] ℝ).analyticAt x)).rexp'

def terminalSmallExp {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (c : ℝ) (w : TerminalExpression P) : TerminalExpression P :=
  .analytic 1 (terminalSmallExpOperation c) (fun _ => w)

theorem terminalSmallExp_eval {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (c : ℝ) (w : TerminalExpression P) (x : Space D) :
    (terminalSmallExp c w).eval x = Real.exp (c*w.eval x) := rfl

theorem terminalSmallExp_regular {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (c : ℝ) (w : TerminalExpression P) (x : Space D) (hw : w.RegularAt x) (hsmall : |w.eval x| < 1) :
    (terminalSmallExp c w).RegularAt x := by
  refine ⟨fun _ => hw,?_⟩
  change (fun _ : Fin 1 => w.eval x) ∈ ball (0 : Space 1) 1
  simpa only [mem_ball,dist_eq_norm,sub_zero,pi_norm_const,Real.norm_eq_abs] using hsmall

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (N : MixedChargeNormalization S)

def mixedIntegerClockExpression : CallFreeTerminalExpression a :=
  .mul (.constant (N.scale : ℝ)⁻¹) (mixedLengthExpression C)
def mixedCutFractionExpression (A : ℝ) : CallFreeTerminalExpression a :=
  .mul (.constant A) (.inv (mixedIntegerClockExpression C N))
def mixedCutClockProductExpression (A : ℝ) : CallFreeTerminalExpression a :=
  .mul (mixedCutFractionExpression C N A) (mixedSecondClockExpression C)

theorem mixedIntegerClockExpression_eval (x : Space a) :
    (mixedIntegerClockExpression C N).eval x = N.clock (C.layout x).1 := by
  simp only [mixedIntegerClockExpression,TerminalExpression.eval,mixedLengthExpression_eval,
    MixedChargeNormalization.clock,div_eq_mul_inv,mul_comm]
theorem mixedCutFractionExpression_eval (A : ℝ) (x : Space a) :
    (mixedCutFractionExpression C N A).eval x = A/N.clock (C.layout x).1 := by
  simp only [mixedCutFractionExpression,TerminalExpression.eval,mixedIntegerClockExpression_eval,div_eq_mul_inv]
theorem mixedCutClockProductExpression_eval (A : ℝ) (x : Space a) :
    (mixedCutClockProductExpression C N A).eval x = (A/N.clock (C.layout x).1)*(C.layout x).2.1 := by
  simp only [mixedCutClockProductExpression,TerminalExpression.eval,mixedCutFractionExpression_eval,
    mixedSecondClockExpression_eval]
theorem mixedCutClockProductExpression_regular (A : ℝ) (x : Space a) (hq : N.clock (C.layout x).1 ≠ 0) :
    (mixedCutClockProductExpression C N A).RegularAt x :=
  ⟨⟨trivial,⟨trivial,terminalLinearExpression_regular _ _⟩,
    by rwa [mixedIntegerClockExpression_eval]⟩,terminalLinearExpression_regular _ _⟩

end Hilbert16.RawPackets
