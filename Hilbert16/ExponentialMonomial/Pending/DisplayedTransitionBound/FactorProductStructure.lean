import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductCoefficients
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Scale product structure of the original finite atlas product -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ} {F : FlagSignature m k}

/-- A factor expansion contains only single atlas factors. -/
theorem BandExpansion.factorSeries_scaleProducts (K : BandChildren m d)
    (l : Fin m) (α : Space d) : TaylorSeries.ScaleProducts F (factorSeries K l α) := by
  intro p hp
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
  exact TaylorTerm.ScaleProduct.factor l _

/-- The complete original factor product has scale product coefficients,
including repeated factors and the empty product. -/
theorem BandExpansion.factorProduct_scaleProducts (K : BandChildren m d)
    (τ : TaylorTerm m d) : TaylorSeries.ScaleProducts F (factorProduct K τ) := by
  unfold factorProduct
  induction τ.factors with
  | nil => exact TaylorSeries.ScaleProducts.one
  | cons f fs ih => exact (factorSeries_scaleProducts K f.1 f.2).mul ih

end Hilbert16.ExponentialMonomial
