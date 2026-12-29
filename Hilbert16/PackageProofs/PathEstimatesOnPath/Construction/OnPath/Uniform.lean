import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.TowerCompare
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Blocks
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.UniformBounds
/-!
# Uniform constants and elementary error bounds

Finitely many monotone tail bounds have common constants; polylogarithmic
factors are absorbed into `e^(-u/2)` once the logarithms exceed `e^u`.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

/-- The polynomial loss behind the exceptional modulus. -/
theorem exc_err {Ce D f u : ℝ} {p : ℕ} (hCe : 0 ≤ Ce)
    (hD : ∀ y, 0 ≤ y → (1 + y) ^ (p + 1) ≤ D * Real.exp (y / 2)) (hf : 0 ≤ f)
    (hu : Real.exp u ≤ f) :
    Ce * f ≤ Ce * D * Real.exp (-(Real.exp u / 2)) * Real.exp f / (1 + f) ^ p := by
  have hpos : 0 < (1 + f) ^ p := by positivity
  have h1 : f * (1 + f) ^ p ≤ (1 + f) ^ (p + 1) := by
    rw [pow_succ]; nlinarith
  have h2 := hD f hf
  have h3 : Real.exp (f / 2) ≤ Real.exp (-(Real.exp u / 2)) * Real.exp f := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hD0 : 0 ≤ D := by
    have := hD 0 le_rfl
    simp at this
    linarith
  have h4 : f * (1 + f) ^ p ≤ D * Real.exp (-(Real.exp u / 2)) * Real.exp f := by
    calc f * (1 + f) ^ p ≤ D * Real.exp (f / 2) := h1.trans h2
      _ ≤ D * (Real.exp (-(Real.exp u / 2)) * Real.exp f) := mul_le_mul_of_nonneg_left h3 hD0
      _ = _ := by ring
  have h5 : f ≤ D * Real.exp (-(Real.exp u / 2)) * Real.exp f / (1 + f) ^ p := by
    rw [le_div_iff₀ hpos]; exact h4
  calc Ce * f ≤ Ce * (D * Real.exp (-(Real.exp u / 2)) * Real.exp f / (1 + f) ^ p) :=
        mul_le_mul_of_nonneg_left h5 hCe
    _ = _ := by ring

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
