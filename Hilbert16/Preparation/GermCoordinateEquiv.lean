import Mathlib.Algebra.Ring.Equiv
import Hilbert16.Preparation.GermPullback
import Hilbert16.Preparation.Germs
import Hilbert16.Preparation.Statements
/-!
# Changes of coordinates for real analytic germs

An invertible continuous linear map induces a ring equivalence on analytic
germs by pullback. Its inverse is pullback by the inverse linear map.
-/

namespace Hilbert16.Preparation

/-- Pullback along an invertible linear change of coordinates is a ring equivalence. -/
noncomputable def analyticGermCoordinateEquiv {m n : ℕ}
    (L : Space m ≃L[ℝ] Space n) : AnalyticGerm n ≃+* AnalyticGerm m := by
  refine RingEquiv.ofRingHom (analyticGermPullback L.toContinuousLinearMap)
    (analyticGermPullback L.symm.toContinuousLinearMap) ?_ ?_
  · apply RingHom.ext
    exact analyticGermPullback_leftInverse L.symm.toContinuousLinearMap
      L.toContinuousLinearMap (by
        apply ContinuousLinearMap.ext
        intro x
        exact L.symm_apply_apply x)
  · apply RingHom.ext
    exact analyticGermPullback_leftInverse L.toContinuousLinearMap
      L.symm.toContinuousLinearMap (by
        apply ContinuousLinearMap.ext
        intro x
        exact L.apply_symm_apply x)

end Hilbert16.Preparation
