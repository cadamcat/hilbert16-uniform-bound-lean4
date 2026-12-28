import Hilbert16.AdditiveA.Pending.LogAgree
import Hilbert16.AdditiveA.Pending.ProfilesAgree
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.PrimitiveModels
/-! # The slow partial sums do not depend on the outer anchor -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold `additiveASlowPartial` and `lateralFormalArguments`. The logarithm at
`x.2.1` agrees for the two anchors (`lateral_logarithm_agree`), and the slow profiles agree
(`(lateral_profiles_agree …).1`); the ordinary slots do not involve the anchor. -/
/-- The slow partial sums of two anchors `R ≤ R'` agree on the polygon of `R`. -/
theorem slowPartial_anchor {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (coefficient : AdditiveASlowEntry → ℕ →
      ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) → ℂ)
    (e : AdditiveASlowEntry) (J : ℕ) {upper : Bool} {q R R' : ℝ}
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) (hRR : R ≤ R')
    {x : AdditiveLateralPoint S}
    (h1 : x.1 ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q R upper)
    (h2 : x.2.1 ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q R upper) :
    additiveASlowPartial L coefficient e J upper q R' x =
      additiveASlowPartial L coefficient e J upper q R x := by
  have hprofiles : lateralSlowProfiles L.geometry S.slow upper q R x =
      lateralSlowProfiles L.geometry S.slow upper q R' x :=
    (lateral_profiles_agree L.geometry S upper hq hR hRR h1 h2).1
  have hlog : L.geometry.logarithm upper q R x.2.1 =
      L.geometry.logarithm upper q R' x.2.1 :=
    lateral_logarithm_agree L.geometry upper hq hR hRR h2
  have hargs : lateralFormalArguments L.geometry S upper q R' x =
      lateralFormalArguments L.geometry S upper q R x := by
    unfold lateralFormalArguments
    rw [hprofiles.symm]
  unfold additiveASlowPartial
  apply Finset.sum_congr rfl
  intro j hj
  rw [hlog.symm, hargs]

end Hilbert16.AdditiveA
