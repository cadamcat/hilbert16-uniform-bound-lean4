import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlExpressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlFunctions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlOperations
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
/-! # Literal scalar expressions with actual independent room

Every requested fixed power or quotient uses the actual original control
tuple. Its ordinary argument converges to its own strict operation center.
Source: 10-terminal.tex:530–555,890–945,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M)

def powerExpression (T : ℝ) (i j : Fin 5) (r : ℚ) : CallFreeTerminalExpression a :=
  .analytic 3 (controlPowerOp δ M hδ hM i j r) (controlExpressions C T)

def quotientExpression (T : ℝ) (i : Fin 3) (j : Fin 5) : CallFreeTerminalExpression a :=
  .analytic 3 (controlQuotientOp δ M hδ hM i j) (controlExpressions C T)

theorem powerExpression_eval (T : ℝ) (i j : Fin 5) (r : ℚ) (x : Space a) :
    (powerExpression C δ M hδ hM T i j r).eval x =
      Real.rpow (controlBase i (controlArguments C x T) / controlBase j (controlArguments C x T))
        (r : ℝ) := by
  change (controlPowerOp δ M hδ hM i j r).value _ = _
  rw [controlExpressions_eval]
  rfl

theorem quotientExpression_eval (T : ℝ) (i : Fin 3) (j : Fin 5) (x : Space a) :
    (quotientExpression C δ M hδ hM T i j).eval x =
      controlNumerator i (controlArguments C x T) / controlBase j (controlArguments C x T) := by
  change (controlQuotientOp δ M hδ hM i j).value _ = _
  rw [controlExpressions_eval]
  rfl

theorem powerExpression_eventually_regular (T : ℝ) (i j : Fin 5) (r : ℚ)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hc : Tendsto (fun n => controlArguments C (x n) T) atTop (𝓝 (controlCenter δ M))) :
    ∀ᶠ n in atTop, (powerExpression C δ M hδ hM T i j r).RegularAt (x n) := by
  have hb := hc.eventually (Metric.ball_mem_nhds (controlCenter δ M)
    (controlPowerOp δ M hδ hM i j r).radius_positive)
  filter_upwards [hb] with n hn
  refine ⟨controlExpressions_regular C T _ (additiveB_admitted_action_ratio C (hx n)).1.ne', ?_⟩
  rwa [controlExpressions_eval]

theorem quotientExpression_eventually_regular (T : ℝ) (i : Fin 3) (j : Fin 5)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (hc : Tendsto (fun n => controlArguments C (x n) T) atTop (𝓝 (controlCenter δ M))) :
    ∀ᶠ n in atTop, (quotientExpression C δ M hδ hM T i j).RegularAt (x n) := by
  have hb := hc.eventually (Metric.ball_mem_nhds (controlCenter δ M)
    (controlQuotientOp δ M hδ hM i j).radius_positive)
  filter_upwards [hb] with n hn
  refine ⟨controlExpressions_regular C T _ (additiveB_admitted_action_ratio C (hx n)).1.ne', ?_⟩
  rwa [controlExpressions_eval]

end Hilbert16.RawPackets.AdditiveBActionNormalization
