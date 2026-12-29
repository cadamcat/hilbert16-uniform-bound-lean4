import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.ClockReparam
/-!
# Actual subarcs of logarithmic annuli in logarithmic clock time

Along an actual subarc the logarithmic chart clock `θ = log τ` is strictly
monotone on a slightly larger open time interval inside the piece, and the
logarithmic state `v = log u`, as a function of `θ`, solves
`v' = A₀ F(X(θ, v))` with `X_j = χ_j exp(a_j θ + β_j v)`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A compact time interval inside an open set has a uniform open margin. -/
theorem exists_Ioo_superset_of_Icc {U : Set ℝ} (hU : IsOpen U) {s₀ s₁ : ℝ}
    (hsub : Icc s₀ s₁ ⊆ U) (h01 : s₀ ≤ s₁) :
    ∃ δ > 0, Ioo (s₀ - δ) (s₁ + δ) ⊆ U := by
  obtain ⟨δ₀, hδ₀, h₀⟩ := Metric.isOpen_iff.mp hU s₀ (hsub (left_mem_Icc.mpr h01))
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.isOpen_iff.mp hU s₁ (hsub (right_mem_Icc.mpr h01))
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun y hy => ?_⟩
  by_cases hy0 : y < s₀
  · apply h₀
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, min_le_left δ₀ δ₁]
  by_cases hy1 : s₁ < y
  · apply h₁
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.2, min_le_right δ₀ δ₁]
  exact hsub ⟨not_lt.mp hy0, not_lt.mp hy1⟩

/-- Logarithmic clock and state along a curve. -/
def logClockAlong (P : ScalarIdentityPiece A) (V : PolynomialVectorField) (curve : ℝ → Plane)
    (s : ℝ) : ℝ := Real.log (chartAlong P V curve s).1

def logStateAlong (P : ScalarIdentityPiece A) (V : PolynomialVectorField) (curve : ℝ → Plane)
    (s : ℝ) : ℝ := Real.log (chartAlong P V curve s).2

end Hilbert16.TerminalAnnuli
