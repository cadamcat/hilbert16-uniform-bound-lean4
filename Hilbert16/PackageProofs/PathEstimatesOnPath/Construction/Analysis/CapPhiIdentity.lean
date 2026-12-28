import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.EntireCapDefs
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

/- Proof sketch. `sub_smul_dslope f 0 ζ : (ζ - 0) • dslope f 0 ζ = f ζ - f 0` with
`f ζ = 1 - exp (-ζ)`; `f 0 = 0` (`neg_zero`, `Complex.exp_zero`, `sub_self`); `smul_eq_mul`,
`sub_zero`; unfold `capPhi`. -/
/-- `1 - e^(-ζ) = ζ φ(ζ)` for every `ζ`. -/
theorem one_sub_exp_neg_eq (ζ : ℂ) : 1 - Complex.exp (-ζ) = ζ * capPhi ζ := by
  simpa [capPhi, smul_eq_mul] using
    (sub_smul_dslope (fun w : ℂ => 1 - Complex.exp (-w)) 0 ζ).symm

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
