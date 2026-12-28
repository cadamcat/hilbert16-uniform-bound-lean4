import Mathlib.Analysis.Complex.Exponential
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.EntireCapDefs
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

/- Proof sketch. If `ζ = 0`: `capPhi 0 = deriv (fun ζ => 1 - exp (-ζ)) 0 = 1` (`dslope_same`,
derivative of `exp ∘ neg` at `0`), and `‖1‖ ≤ 2`. If `ζ ≠ 0`: `capPhi ζ = (1 - exp (-ζ)) / ζ`
(`dslope_of_ne`, `slope_def_field` or `sub_smul_dslope`), and
`‖1 - exp (-ζ)‖ = ‖exp (-ζ) - 1‖ ≤ 2 ‖-ζ‖ = 2 ‖ζ‖` by `Complex.norm_exp_sub_one_le`
(`‖-ζ‖ ≤ 1`); divide by `‖ζ‖ > 0`. -/
/-- `|(1 - e^(-ζ)) / ζ| ≤ 2` on the closed unit disc. -/
theorem norm_capPhi_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : ‖capPhi ζ‖ ≤ 2 := by
  by_cases hζ0 : ζ = 0
  · subst ζ
    have hd : HasDerivAt (fun w : ℂ => Complex.exp (-w)) (-1) 0 := by
      have hd' : HasDerivAt (Complex.exp ∘ Neg.neg) (Complex.exp (-0) * (-1)) 0 :=
        HasDerivAt.comp 0 (Complex.hasDerivAt_exp (-0)) (hasDerivAt_neg 0)
      simpa [Function.comp_def] using hd'
    simp [capPhi, dslope_same, hd.deriv]
  · have hid : ζ * capPhi ζ = 1 - Complex.exp (-ζ) := by
      have h := sub_smul_dslope
        (f := fun w : ℂ => 1 - Complex.exp (-w)) (a := 0) (b := ζ)
      simpa [capPhi] using h
    have hexp : ‖Complex.exp (-ζ) - 1‖ ≤ 2 * ‖ζ‖ := by
      calc
        ‖Complex.exp (-ζ) - 1‖ ≤ 2 * ‖-ζ‖ :=
          Complex.norm_exp_sub_one_le (by simpa using hζ)
        _ = 2 * ‖ζ‖ := by rw [norm_neg]
    have hnum : ‖1 - Complex.exp (-ζ)‖ ≤ 2 * ‖ζ‖ := by
      calc
        ‖1 - Complex.exp (-ζ)‖ = ‖-(Complex.exp (-ζ) - 1)‖ := by
          congr 1; ring
        _ = ‖Complex.exp (-ζ) - 1‖ := norm_neg _
        _ ≤ 2 * ‖ζ‖ := hexp
    have hnorm : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
    apply le_of_mul_le_mul_left ?_ hnorm
    calc
      ‖ζ‖ * ‖capPhi ζ‖ = ‖ζ * capPhi ζ‖ := (norm_mul _ _).symm
      _ = ‖1 - Complex.exp (-ζ)‖ := by rw [hid]
      _ ≤ ‖ζ‖ * 2 := by simpa [mul_comm] using hnum

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
