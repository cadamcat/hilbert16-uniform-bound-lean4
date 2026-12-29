import Hilbert16.ScalarSubdivision.ScalarFactorPullback
import Hilbert16.ScalarSubdivision.CompactRealFieldRooms
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Finite actual scalar factors retaining the state variable -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def stateDependentFactor {a n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (ordinary : Space a → Space n) (center : ComplexSpace (n + r + 1))
    (radius : ℝ) (hradius : 0 < radius)
    (hroom : Metric.ball center (2 * radius) ⊆ E.domain) : ScalarFactor a r where
  ordinaryCount := n
  ordinary := ordinary
  center := center
  radius := radius
  radius_positive := hradius
  field := E
  larger_room := hroom

end Hilbert16.ScalarSubdivision
