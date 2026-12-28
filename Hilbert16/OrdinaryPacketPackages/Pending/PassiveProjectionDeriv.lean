import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.Systems
/-! # Derivatives of the old coordinates of an extended ordinary test -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/- Proof sketch. `O.value` is analytic, hence differentiable, at `z` (`O.holomorphic z hz`).
`passiveOrdinaryProjection n q` is a continuous linear map, so the derivative of the composite is
the projection of `deriv O.value z` (`ContinuousLinearMap.hasFDerivAt.comp_hasDerivAt`, or
`HasDerivAt.clm_apply` / `(passiveOrdinaryProjection n q).hasFDerivAt.comp_hasDerivAt`). The
projection selects the coordinates `Fin.castAdd q j` (`coordinateSelector`), so each coordinate of
the image is a coordinate of `deriv O.value z`, and `pi_norm_le_iff_of_nonneg` with `norm_le_pi_norm`
gives the bound.
source: 04-calculus.tex:1089–1144 (the old coordinates of the passive extension).
constants: factor 1. -/
/-- The old coordinates of an extended ordinary test have derivative at most that of the test.
Source: 04-calculus.tex:46–62,1089–1144. -/
theorem passiveOrdinaryProjection_deriv_le {n q N : ℕ} {b : Space (n + q)}
    (O : OrdinaryTest (n + q) b N) (z : ℂ) (hz : z ∈ O.domain) :
    ‖deriv (fun w => passiveOrdinaryProjection (𝕜 := ℂ) n q (O.value w)) z‖ ≤
      ‖deriv O.value z‖ := by
  have hdiff : DifferentiableAt ℂ O.value z := (O.holomorphic z hz).differentiableAt
  have hcomp : HasDerivAt (fun w => passiveOrdinaryProjection (𝕜 := ℂ) n q (O.value w))
      (passiveOrdinaryProjection (𝕜 := ℂ) n q (deriv O.value z)) z :=
    (passiveOrdinaryProjection (𝕜 := ℂ) n q).hasFDerivAt.comp_hasDerivAt z hdiff.hasDerivAt
  rw [hcomp.deriv, pi_norm_le_iff_of_nonneg (norm_nonneg (deriv O.value z))]
  intro j
  rw [passiveOrdinaryProjection, coordinateSelector_apply]
  exact norm_le_pi_norm (deriv O.value z) (Fin.castAdd q j)

end Hilbert16.OrdinaryPacketPackages
