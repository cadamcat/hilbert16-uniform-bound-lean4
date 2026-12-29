import Hilbert16.ScalarSubdivision.PreparedOuterDomains
import Hilbert16.ScalarSubdivision.PreparedInnerCore
/-! # Overlapping physical inner and outer prepared regimes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic parameterBase)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}

/-- A vanishing prepared scale puts every positive state directly in
the open outer regime; no division by that scale is performed. -/
theorem prepared_outer_of_zero_scale (Q : PreparedFamily V f) (i : Fin N)
    {H η : ℝ} {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P V)
    (hstate : 0 < (P.coordinate x).2) (hroom : (P.coordinate x).2 < η)
    (hscale : preparedScaleValue P Q i x = 0) :
    x ∈ preparedOuterRegion P Q i H η := by
  refine ⟨hx, hstate, ?_, hroom⟩
  simpa only [hscale, mul_zero] using hstate

end Hilbert16.ScalarSubdivision
