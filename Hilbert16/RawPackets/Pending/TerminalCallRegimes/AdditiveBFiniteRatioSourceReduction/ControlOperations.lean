import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlFunctions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Ordinary operations for finite additive scalar controls

Each fixed scalar function is retained exactly, with its own local analytic
ball. No common radius over all signed powers is asserted.
Source: 10-terminal.tex:530–555,973–1029; 11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint

def scalarOperation {n : ℕ} (f : Space n → ℝ) (p : Space n) (hf : AnalyticAt ℝ f p) :
    BoundedAnalyticOperation n :=
  let r := Classical.choose hf.exists_ball_analyticOnNhd
  let hr := Classical.choose_spec hf.exists_ball_analyticOnNhd
  { center := p
    radius := r / 4
    radius_positive := div_pos hr.1 (by norm_num)
    value := f
    analytic := hr.2.mono (Metric.ball_subset_ball (by linarith only [hr.1])) }

theorem scalarOperation_center {n : ℕ} (f : Space n → ℝ) (p : Space n)
    (hf : AnalyticAt ℝ f p) : (scalarOperation f p hf).center = p := rfl

theorem scalarOperation_value {n : ℕ} (f : Space n → ℝ) (p : Space n)
    (hf : AnalyticAt ℝ f p) : (scalarOperation f p hf).value = f := rfl

def controlPowerOp (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (i j : Fin 5) (r : ℚ) :
    BoundedAnalyticOperation 3 :=
  scalarOperation (fun x => Real.rpow (controlBase i x / controlBase j x) (r : ℝ))
    (controlCenter δ M) (controlPower_analytic δ M hδ hM i j r)

def controlQuotientOp (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (i : Fin 3) (j : Fin 5) :
    BoundedAnalyticOperation 3 :=
  scalarOperation (fun x => controlNumerator i x / controlBase j x)
    (controlCenter δ M) (controlQuotient_analytic δ M hδ hM i j)

end Hilbert16.RawPackets.AdditiveBActionNormalization
