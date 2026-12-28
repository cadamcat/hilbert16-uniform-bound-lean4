import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
/-!
# Holomorphic functions of the ordinary part
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {n k : ℕ}

/- Proof sketch. `complexOrdinaryPart` is a continuous linear map (`ContinuousLinearMap.pi` of projections), hence analytic; compose with `hf` (`AnalyticAt.comp`). -/
/-- A holomorphic function of the ordinary part is holomorphic on the preimage of its domain. -/
theorem analyticOnNhd_comp_complexOrdinaryPart {U : Set (ComplexSpace n)} {f : ComplexSpace n → ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => f (complexOrdinaryPart x))
      {x | complexOrdinaryPart x ∈ U} := by
  intro x hx
  have hordinary : AnalyticAt ℂ complexOrdinaryPart x := by
    apply AnalyticAt.pi
    intro j
    exact (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (n + k) => ℂ) (Fin.castAdd k j)).analyticAt x
  exact (hf (complexOrdinaryPart x) hx).comp hordinary

end Hilbert16.OneRateLayers
