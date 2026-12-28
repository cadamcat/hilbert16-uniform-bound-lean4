import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.Blueprint.Controls
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- Leibniz bound for a product of two functions smooth on an open set. -/
theorem norm_iteratedDeriv_mul_le {f g : 𝕜 → ℂ} {U : Set 𝕜} (hU : IsOpen U)
    (hf : ∀ n : ℕ, ContDiffOn 𝕜 n f U) (hg : ∀ n : ℕ, ContDiffOn 𝕜 n g U) {x : 𝕜}
    (hx : x ∈ U) (n : ℕ) :
    ‖iteratedDeriv n (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedDeriv i f x‖ * ‖iteratedDeriv (n - i) g x‖ := by
  have hfc : ContDiffAt 𝕜 n f x := (hf n x hx).contDiffAt (hU.mem_nhds hx)
  have hgc : ContDiffAt 𝕜 n g x := (hg n x hx).contDiffAt (hU.mem_nhds hx)
  change ‖iteratedDeriv n (f * g) x‖ ≤ _
  rw [iteratedDeriv_mul hfc hgc]
  calc
    ‖∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x‖ ≤
        ∑ i ∈ Finset.range (n + 1),
          ‖(n.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedDeriv i f x‖ * ‖iteratedDeriv (n - i) g x‖ := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [norm_mul, Complex.norm_natCast]
      exact le_rfl

end Hilbert16.PackageProofs.PathEstimates
