import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Half-radius analytic operation for an ordinary kernel transfer

An ordinary kernel on a ball carries an analytic transfer. The concentric
ball of half the radius leaves the spare room required of a bounded analytic
operation, so the transfer is a terminal expression with no primitive call.
Source: 10-terminal.tex:64–80,160–173.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric

/-- The transfer of a kernel whose domain is a ball, read on the concentric
half-radius ball. -/
def transferOperation {a : ℕ} (K : ScalarKernel a) (center : Space a) (ρ : ℝ)
    (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) : BoundedAnalyticOperation a where
  center := center
  radius := ρ / 2
  radius_positive := by linarith
  value := K.transfer
  analytic := by
    have hr : 2 * (ρ / 2) = ρ := by ring
    rw [hr, ← hdom]
    exact K.transfer_analytic

theorem transferOperation_ball_subset {a : ℕ} (K : ScalarKernel a) (center : Space a)
    (ρ : ℝ) (hρ : 0 < ρ) (hdom : K.domain = ball center ρ) :
    ball center (transferOperation K center ρ hρ hdom).radius ⊆ K.domain := by
  rw [hdom]
  exact ball_subset_ball (by
    have : (transferOperation K center ρ hρ hdom).radius = ρ / 2 := rfl
    linarith)

#print axioms transferOperation
#print axioms transferOperation_ball_subset

end Hilbert16.BoxKernels
