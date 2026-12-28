import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Differences of extracted functions -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Extraction is additive: the extraction of a difference of two functions analytic at the evaluation
point is the difference of the extractions.

Proof sketch. Unfold `paramExtract` and `smallTaylorCoeffParam`; termwise
`iteratedFDeriv ℂ r (f₁ - f₂) y = iteratedFDeriv ℂ r f₁ y - iteratedFDeriv ℂ r f₂ y` at
`y := ((P.pointAt j x).1, (g x, complexOrdinaryPart x))` (`iteratedFDeriv_sub_apply` with `ContDiffAt` from
`AnalyticAt.contDiffAt`), then `ContinuousMultilinearMap.sub_apply`, `sub_div`, `sub_mul`,
`Finset.sum_sub_distrib`.
Source: `06-additive.tex:1209–1300`. -/
theorem paramExtract_sub {E : FlagChartExtension D} (P : FlagPresentation E)
    (f₁ f₂ : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ) (g : ComplexSpace (n + k) → ℂ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (h₁ : AnalyticAt ℂ f₁ ((P.pointAt j x).1, (g x, complexOrdinaryPart x)))
    (h₂ : AnalyticAt ℂ f₂ ((P.pointAt j x).1, (g x, complexOrdinaryPart x))) :
    paramExtract P f₁ g j hj α x - paramExtract P f₂ g j hj α x =
      paramExtract P (fun y => f₁ y - f₂ y) g j hj α x := by
  have hcoeff : ∀ β : Fin P.count → ℕ,
      smallTaylorCoeffParam (fun y => f₁ y - f₂ y)
          ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) β =
        smallTaylorCoeffParam f₁ ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) β -
          smallTaylorCoeffParam f₂ ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) β := by
    intro β
    have hI : iteratedFDeriv ℂ (multiIndexList β).length (fun y => f₁ y - f₂ y)
        ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) =
        iteratedFDeriv ℂ (multiIndexList β).length f₁
            ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) -
        iteratedFDeriv ℂ (multiIndexList β).length f₂
            ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) :=
      iteratedFDeriv_sub_apply (f := f₁) (g := f₂) h₁.contDiffAt h₂.contDiffAt
    unfold smallTaylorCoeffParam
    rw [hI, sub_apply, sub_div]
  unfold paramExtract
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hcoeff β, sub_mul]

end Hilbert16.AdditiveA
