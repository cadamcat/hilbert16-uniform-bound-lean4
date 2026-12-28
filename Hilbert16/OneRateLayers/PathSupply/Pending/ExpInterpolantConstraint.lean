import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Interpolant
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/- Proof sketch. `OrdinaryConstraint b M w` is `∀ e, ∑ i, M e i * (w i - b i) = 0`. For the interpolant,
`w i - b i = (x i - b i) * exp (…)` (`expInterpolant`, `add_sub_cancel_left`), so the sum is
`exp (…) * ∑ i, M e i * ((x i : ℂ) - b i)` (`Finset.sum_mul`, `ring`), which is `0` by `h e`. -/
/-- The interpolant stays in an affine ordinary subspace through the germ that
contains its anchor value. -/
theorem expInterpolant_constraint {n p : ℕ} (b x : Space n) (M : Fin p → Fin n → ℝ)
    (h : OrdinaryConstraint b M (fun j => (x j : ℂ))) (δ a : ℝ) (z : ℂ) :
    OrdinaryConstraint b M (expInterpolant b x δ a z) := by
  intro e
  have hsum :
      ∑ i, (M e i : ℂ) * ((x i - b i : ℝ) : ℂ) = 0 := by
    simpa only [Complex.ofReal_sub] using h e
  have hcoord (i : Fin n) :
      expInterpolant b x δ a z i - (b i : ℂ) =
        ((x i - b i : ℝ) : ℂ) * Complex.exp (-((δ : ℂ) * (z - a)) ^ 2) := by
    simp [expInterpolant, add_sub_cancel_left]
  calc
    ∑ i, (M e i : ℂ) * (expInterpolant b x δ a z i - (b i : ℂ)) =
        ∑ i, ((M e i : ℂ) * ((x i - b i : ℝ) : ℂ)) *
          Complex.exp (-((δ : ℂ) * (z - a)) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcoord]
      ring
    _ = (∑ i, (M e i : ℂ) * ((x i - b i : ℝ) : ℂ)) *
        Complex.exp (-((δ : ℂ) * (z - a)) ^ 2) := by
      rw [Finset.sum_mul]
    _ = 0 := by rw [hsum, zero_mul]

end Hilbert16.OneRateLayers.PathSupply
