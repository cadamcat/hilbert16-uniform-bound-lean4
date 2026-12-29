import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Hilbert16.AnalyticOperations.LiftedComposition
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.SegmentTaylor
/-! # Uniform Taylor bounds on a compact argument ball -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Metric
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

/-- If both actual endpoints lie in the same closed argument ball, its
convexity supplies every intermediate point required by Taylor's theorem. -/
theorem analytic_colored_taylor_on_closedBall {f : ComplexSpace s → ℂ}
    {z₀ y v : ComplexSpace s} {δ M : ℝ} (N : ℕ) (hN : 0 < N)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ δ))
    (hM : ∀ z ∈ closedBall z₀ δ, ‖iteratedFDeriv ℂ N f z‖ ≤ M)
    (hy : y ∈ closedBall z₀ δ) (hyv : y + v ∈ closedBall z₀ δ) :
    ‖f (y + v) - ∑ p ∈ Finset.range N,
      (1 / (p.factorial : ℂ)) *
        ∑ color : Fin p → Fin s, analyticCoordinateJet (List.ofFn color) f y *
          ∏ q : Fin p, v (color q)‖ ≤
      M * ‖v‖ ^ N / ((N - 1).factorial : ℝ) := by
  apply analytic_colored_taylor_remainder N hN M
  · intro t ht
    exact hf _ ((convex_closedBall z₀ δ).add_smul_mem hy hyv ht)
  · intro t ht
    exact hM _ ((convex_closedBall z₀ δ).add_smul_mem hy hyv ht)

end Hilbert16.AnalyticOperations
