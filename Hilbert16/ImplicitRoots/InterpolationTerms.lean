import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationCoefficients
/-!
# Translated interpolation terms

Each term of an interpolant is a real multiple of a translated bump or basis
function. Their sums are holomorphic on the pole-free strip; derivatives are
the translated derivatives, and Cauchy's estimate bounds them.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Complex Set Filter Metric
open scoped Topology Real Nat
open Hilbert16.Blueprint

theorem interpolationBump_eq (c₀ u : ℝ) (z : ℂ) :
    interpolationBump c₀ u z = bumpC c₀ (z - u) := rfl

theorem interpolationBasis_eq (c c₀ u : ℝ) (a : ℕ) (z : ℂ) :
    interpolationBasis c c₀ u a z = basisC c c₀ a (z - u) := rfl

theorem sub_ofReal_mem_poleFree {s : ℝ} {z : ℂ} (u : ℝ) (hz : z ∈ poleFree s) :
    z - u ∈ poleFree s := by
  simpa [poleFree] using hz

theorem analyticAt_translate {Φ : ℂ → ℂ} {s : ℝ} (hΦ : AnalyticOnNhd ℂ Φ (poleFree s)) (u : ℝ)
    (κ : ℂ) {z : ℂ} (hz : z ∈ poleFree s) :
    AnalyticAt ℂ (fun z => κ * Φ (z - u)) z := by
  have h1 : AnalyticAt ℂ (fun w : ℂ => w - (u : ℂ)) z := analyticAt_id.sub analyticAt_const
  have h2 : AnalyticAt ℂ (fun z => Φ (z - u)) z :=
    (hΦ _ (sub_ofReal_mem_poleFree u hz)).comp_of_eq h1 rfl
  exact analyticAt_const.mul h2

theorem analyticAt_translate' {Φ : ℂ → ℂ} {s : ℝ} (hΦ : AnalyticOnNhd ℂ Φ (poleFree s)) (u : ℝ)
    (κ : ℂ) {z : ℂ} (hz : z ∈ poleFree s) :
    AnalyticAt ℂ (fun z => Φ (z - u) * κ) z := by
  have h1 : AnalyticAt ℂ (fun w : ℂ => w - (u : ℂ)) z := analyticAt_id.sub analyticAt_const
  have h2 : AnalyticAt ℂ (fun z => Φ (z - u)) z :=
    (hΦ _ (sub_ofReal_mem_poleFree u hz)).comp_of_eq h1 rfl
  exact h2.mul analyticAt_const

theorem iteratedDeriv_translate (Φ : ℂ → ℂ) (u : ℝ) (κ : ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun z => κ * Φ (z - u)) z = κ * iteratedDeriv k Φ (z - u) := by
  rw [iteratedDeriv_const_mul_field]
  congr 1
  exact congrFun (iteratedDeriv_comp_sub_const k Φ (u : ℂ)) z

theorem iteratedDeriv_translate' (Φ : ℂ → ℂ) (u : ℝ) (κ : ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun z => Φ (z - u) * κ) z = iteratedDeriv k Φ (z - u) * κ := by
  rw [iteratedDeriv_mul_const_field]
  congr 1
  exact congrFun (iteratedDeriv_comp_sub_const k Φ (u : ℂ)) z

end Hilbert16.ImplicitRoots
