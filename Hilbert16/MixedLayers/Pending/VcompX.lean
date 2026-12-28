import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.VcompTrunc
/-!
# State substitution: vcomp_X
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n : ℕ}

/- Proof sketch. Expand the finite sum defining `vcomp` at each fast index. If its additive degree
is zero, the index is zero and `hφ` gives the common constant coefficient. Otherwise the sum
contains `m = 1`; `PowerSeries.coeff_X` makes every other summand vanish. -/
theorem vcomp_X {φ : FastSeries n} (hφ : MvPowerSeries.constantCoeff φ = 0) :
    vcomp PowerSeries.X φ = φ := by
  classical
  funext d
  by_cases hdeg : additiveFastDegree (⇑d) = 0
  · have hd0 : d = 0 := by
      apply Finsupp.ext
      intro i
      have hsum : (∑ j : Fin n, (⇑d) j) = 0 := by
        simpa [additiveFastDegree] using hdeg
      have hi : (⇑d) i ≤ ∑ j : Fin n, (⇑d) j :=
        Finset.single_le_sum (fun j hj => Nat.zero_le _) (Finset.mem_univ i)
      exact Nat.eq_zero_of_le_zero (hsum ▸ hi)
    subst d
    have hφ0 : φ 0 = 0 := by
      change MvPowerSeries.coeff 0 φ = 0
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hφ
    simp [vcomp, PowerSeries.coeff_X, additiveFastDegree, MvPowerSeries.coeff_apply, hφ0]; rfl
  · have h1 : 1 ∈ Finset.range (additiveFastDegree (⇑d) + 1) := by
      simp
      omega
    simp only [vcomp]
    rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X, MvPowerSeries.coeff_apply]
    · intro m hm hm1
      simp [PowerSeries.coeff_X, MvPowerSeries.coeff_apply, hm1]; rfl
    · intro hnot
      exact (hnot h1).elim

end Hilbert16.MixedLayers
