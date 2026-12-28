import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionMultiplicity
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionOutsideProduct
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `convolutionResiduePolynomial`

One declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Exact finite polynomial multiplying the separated shift `exp(-v*L)`.
All multiplicities and derivative orders come from the original cost list.
Source: `08-mixed.tex:326–356,480–485,529–569`. -/
def convolutionResiduePolynomial {r : ℕ} (a : Fin (r + 1) → ℂ) (v L : ℂ) : ℂ :=
  let m := convolutionMultiplicity a v
  ∑ l ∈ Finset.range m, L ^ l / (l.factorial : ℂ) *
    (iteratedDeriv (m - 1 - l) (convolutionOutsideProduct a v) 0 /
      ((m - 1 - l).factorial : ℂ))
