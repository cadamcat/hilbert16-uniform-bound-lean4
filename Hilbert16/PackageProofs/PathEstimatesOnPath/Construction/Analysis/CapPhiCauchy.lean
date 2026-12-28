import Mathlib.Analysis.Complex.Liouville
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.CapPhiBound
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.CapPhiDifferentiable
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.EntireCapDefs
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Metric

/- Proof sketch. The function defining `capPhi` is differentiable, so its divided difference is
differentiable by `Complex.differentiableOn_dslope`. On the circle of radius `1/2` around `ζ`,
`‖ξ‖ ≤ ‖ζ‖ + 1/2 ≤ 1`. The value at zero is `1`; away from zero,
`Complex.norm_exp_sub_one_le` bounds the quotient by `2`. Cauchy's estimate then gives
`i! * 2 / (1/2)^i = i! * 2 * 2^i`. -/
/-- Cauchy bounds for the derivatives of `(1 - e^(-ζ)) / ζ` on the disc of radius `1/2`. -/
theorem norm_iteratedDeriv_capPhi_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 2) (i : ℕ) :
    ‖iteratedDeriv i capPhi ζ‖ ≤ (i.factorial : ℝ) * 2 * 2 ^ i := by
  let f : ℂ → ℂ := fun z => 1 - Complex.exp (-z)
  have hf : Differentiable ℂ f := by
    dsimp [f]
    exact (differentiable_const _).sub (Complex.differentiable_exp.comp differentiable_neg)
  have hcapDiff : Differentiable ℂ capPhi := by
    change Differentiable ℂ (dslope f 0)
    apply differentiableOn_univ.mp
    rw [Complex.differentiableOn_dslope (s := Set.univ)
      (isOpen_univ.mem_nhds (show (0 : ℂ) ∈ Set.univ by simp))]
    exact hf.differentiableOn
  have hbound (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖capPhi z‖ ≤ 2 := by
    by_cases hz0 : z = 0
    · subst z
      have hcomp : HasDerivAt (fun w : ℂ => Complex.exp (-w)) (-1) 0 := by
        simpa using (hasDerivAt_neg' (x := (0 : ℂ))).cexp
      have hderiv : HasDerivAt f 1 0 := by
        dsimp [f]
        simpa using hcomp.const_sub (1 : ℂ)
      have hzero : capPhi 0 = 1 := by
        change dslope f 0 0 = 1
        rw [dslope_same]
        exact hderiv.deriv
      rw [hzero]
      norm_num
    · have hformula : capPhi z = (1 - Complex.exp (-z)) / z := by
        change dslope f 0 z = _
        rw [dslope_of_ne f hz0, slope_def_field]
        simp [f, Complex.exp_zero]
      rw [hformula]
      have hexp := Complex.norm_exp_sub_one_le (x := -z) (by simpa using hz)
      calc
        ‖(1 - Complex.exp (-z)) / z‖ = ‖1 - Complex.exp (-z)‖ / ‖z‖ := norm_div _ _
        _ = ‖Complex.exp (-z) - 1‖ / ‖z‖ := by rw [norm_sub_rev]
        _ ≤ (2 * ‖-z‖) / ‖z‖ := div_le_div_of_nonneg_right hexp (norm_nonneg _)
        _ = 2 := by
          rw [norm_neg]
          field_simp [norm_ne_zero_iff.mpr hz0]
  have hdiff : DiffContOnCl ℂ capPhi (ball ζ (1 / 2)) :=
    hcapDiff.diffContOnCl
  have hC : ∀ ξ ∈ sphere ζ (1 / 2), ‖capPhi ξ‖ ≤ 2 := by
    intro ξ hξ
    have hdist : ‖ξ - ζ‖ = (1 / 2 : ℝ) := mem_sphere_iff_norm.1 hξ
    have hξnorm : ‖ξ‖ ≤ 1 := by
      have htriangle : ‖ξ‖ ≤ ‖ξ - ζ‖ + ‖ζ‖ := by
        simpa only [sub_add_cancel] using norm_add_le (ξ - ζ) ζ
      rw [hdist] at htriangle
      linarith
    exact hbound ξ hξnorm
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i
    (show 0 < (1 / 2 : ℝ) by norm_num) hdiff hC
  have hpow : (1 / 2 : ℝ) ^ i = ((2 : ℝ) ^ i)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
  calc
    ‖iteratedDeriv i capPhi ζ‖ ≤ i.factorial * 2 / (1 / 2 : ℝ) ^ i := hcauchy
    _ = (i.factorial : ℝ) * 2 * 2 ^ i := by rw [hpow]; field_simp

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
