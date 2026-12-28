import Mathlib.Analysis.Complex.RemovableSingularity
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.EntireCapDefs
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

/- Proof sketch. `capPhi = dslope f 0` with `f ζ = 1 - exp (-ζ)` entire.
`Complex.differentiableOn_dslope (s := univ) univ_mem` turns differentiability of `f` on `univ`
(`(differentiable_const _).sub (Complex.differentiable_exp.comp differentiable_neg)`) into that of
`dslope f 0`; conclude with `differentiableOn_univ`. -/
/-- The function `(1 - e^(-ζ)) / ζ` is entire. -/
theorem capPhi_differentiable : Differentiable ℂ capPhi := by
  rw [← differentiableOn_univ, capPhi]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).2
    ((differentiable_const (1 : ℂ)).sub
      (Complex.differentiable_exp.comp differentiable_neg)).differentiableOn

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
