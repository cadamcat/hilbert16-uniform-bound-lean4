import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.TowerCompare
import Hilbert16.Blueprint.FreeRuleData
import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Blocks
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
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

theorem exists_poly_exp_half (P : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ y, 0 ≤ y → (1 + y) ^ P ≤ D * Real.exp (y / 2) := by
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (eventually_poly_le_exp 1 P)
  refine ⟨2 ^ P + (1 + 2 * |y₀|) ^ P, ?_, fun y hy => ?_⟩
  · have : 1 ≤ (2 : ℝ) ^ P := one_le_pow₀ (by norm_num)
    have : 0 ≤ (1 + 2 * |y₀|) ^ P := by positivity
    linarith
  · have he := Real.one_le_exp (show 0 ≤ y / 2 by linarith)
    rcases le_total y₀ (y / 2) with h | h
    · have h1 := hy₀ (y / 2) h
      rw [one_mul] at h1
      have h2 : (1 + y) ^ P ≤ 2 ^ P * (1 + y / 2) ^ P := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) P
      have h3 : 2 ^ P * (1 + y / 2) ^ P ≤ 2 ^ P * Real.exp (y / 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have : 0 ≤ (1 + 2 * |y₀|) ^ P * Real.exp (y / 2) := by positivity
      nlinarith
    · have h1 : (1 + y) ^ P ≤ (1 + 2 * |y₀|) ^ P :=
        pow_le_pow_left₀ (by linarith) (by linarith [le_abs_self y₀]) P
      have h2 : (1 + 2 * |y₀|) ^ P ≤ (1 + 2 * |y₀|) ^ P * Real.exp (y / 2) :=
        le_mul_of_one_le_right (by positivity) he
      have : 0 ≤ (2 : ℝ) ^ P * Real.exp (y / 2) := by positivity
      nlinarith

/-- A modulus `E e^(-g(u)/2)` for `g → ∞`. -/
def expModulus (E : ℝ) (hE : 0 ≤ E) (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    VanishingModulus where
  value u := E * Real.exp (-(g u / 2))
  nonnegative u := mul_nonneg hE (Real.exp_pos _).le
  tends_zero := by
    have h1 : Tendsto (fun u => Real.exp (-(g u / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hg.atTop_div_const two_pos))
    simpa using h1.const_mul E

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
