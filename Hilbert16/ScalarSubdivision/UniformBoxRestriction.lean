import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Uniform boxes on physical restrictions with the same scalar coordinates -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}
  {P R : ScalarIdentityPiece A}

/-- Restriction preserves the actual extension and all uniform constants.
Source: 09-subdivision.tex:543–550. -/
def UniformBoxForm.restrictTo (B : UniformBoxForm P)
    (hsub : R.region ⊆ P.region) (hcoord : R.coordinate = P.coordinate)
    (hscalar : R.scalar = P.scalar) : UniformBoxForm R where
  order := B.order
  radius := B.radius
  constant := B.constant
  radius_positive := B.radius_positive
  constant_positive := B.constant_positive
  scale := B.scale
  scale_positive x hx := by rw [hcoord]; exact B.scale_positive x (hsub hx)
  extension := B.extension
  analytic := B.analytic
  actual x hx := by rw [hcoord, hscalar]; exact B.actual x (hsub hx)
  estimates x hx := by rw [hcoord]; exact B.estimates x (hsub hx)

#print axioms UniformBoxForm.restrictTo

end Hilbert16.ScalarSubdivision
