import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ClockChangeAfterScaling
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.StateScaling
import Hilbert16.ScalarSubdivision.UniformBoxRestriction
/-! # Actual prepared charts on arbitrary open physical subregions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic PreparedFamily parameterBase)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}
  {V : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}

variable (P : ScalarIdentityPiece A) (hV : GloballySubanalytic V)
  (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
  (Q : PreparedFamily V f) (i : Fin N)
  (hne : ∀ p ∈ parameterBase V, Q.coefficient i p ≠ 0)
  (R : ScalarIdentityPiece A) (hsub : R.region ⊆ preparedClockRegion P V)

def preparedRestrictedScalingDomain : StateScalingDomain P (PreparedFamily.clockScale Q i) where
  region := R.region
  subset := fun _ hx => (hsub hx).1
  fiber_open := R.region_fiber_open
  definable := R.region_definable
  scale_analytic p z hz := (preparedStateScalingDomain P hV hopen Q i hne).scale_analytic p z (hsub hz)
  scale_definable := globallySubanalyticOn_mono
    (preparedStateScalingDomain P hV hopen Q i hne).scale_definable R.region_definable hsub
  scale_nonzero x hx := (preparedStateScalingDomain P hV hopen Q i hne).scale_nonzero x (hsub hx)

/-- Restricting the physical domain before the coordinate changes keeps
the same full prepared scalar function everywhere.
Source: 09-subdivision.tex:479–493,543–550. -/
def preparedRestrictedStatePiece : ScalarIdentityPiece A :=
  let D := preparedRestrictedScalingDomain P hV hopen Q i hne R hsub
  clockChangePiece (stateScalingPiece P (PreparedFamily.clockScale Q i) D) Q.center Q.sideSign
    (clockChangeDomain_afterStateScaling _ D Q.center Q.side
      (preparedClockDomain P hV hopen Q) hsub)

theorem preparedRestrictedStatePiece_coordinate :
    (preparedRestrictedStatePiece P hV hopen Q i hne R hsub).coordinate =
      (preparedStatePiece P hV hopen Q i hne).coordinate := rfl

theorem preparedRestrictedStatePiece_scalar :
    (preparedRestrictedStatePiece P hV hopen Q i hne R hsub).scalar =
      (preparedStatePiece P hV hopen Q i hne).scalar := rfl

#print axioms preparedRestrictedScalingDomain
#print axioms preparedRestrictedStatePiece
#print axioms preparedRestrictedStatePiece_coordinate
#print axioms preparedRestrictedStatePiece_scalar

end Hilbert16.ScalarSubdivision
