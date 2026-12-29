import Hilbert16.ScalarSubdivision.ReflectedCriticalBranches
import Hilbert16.ScalarSubdivision.ReflectedRationalData
/-! # The negative signed physical chart as a reflected positive center chart -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem scalarIdentityPiece_eq_of_data {P R : ScalarIdentityPiece A}
    (hregion : P.region = R.region) (hcoordinate : P.coordinate = R.coordinate)
    (hscalar : P.scalar = R.scalar) (hclock : P.clockVelocity = R.clockVelocity) : P = R := by
  cases P
  cases R
  cases hregion
  cases hcoordinate
  cases hscalar
  cases hclock
  rfl

variable {P : ScalarIdentityPiece A} {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

end RegularCriticalBranch

end Hilbert16.ScalarSubdivision
