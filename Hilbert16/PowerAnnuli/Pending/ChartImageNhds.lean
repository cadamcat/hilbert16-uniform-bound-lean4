import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
/-!
# The chart of a piece maps neighbourhoods to neighbourhoods

The chart of a scalar identity piece is analytic with bijective derivative on
every physical fiber, so by the inverse function theorem the image of a
neighbourhood of a fiber point is a neighbourhood of its chart value.
Source: 09-subdivision.tex:78-105.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Set Filter Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/- Proof sketch. Put f w := P.coordinate (Fin.append p (planeCoordinates w)). It is analytic at z
(`P.coordinate_analytic p z hz`), hence `HasStrictFDerivAt f (fderiv ℝ f z) z`
(`AnalyticAt.hasStrictFDerivAt`). By `P.chart_regular p z hz` the derivative is bijective; let
e := (LinearEquiv.ofBijective (fderiv ℝ f z) h).toContinuousLinearEquiv (finite dimension).
`HasStrictFDerivAt.map_nhds_eq_of_equiv` (with f' = e) gives `map f (𝓝 z) = 𝓝 (f z)`; conclude
with `Filter.image_mem_map ho`. -/
/-- The chart image of a neighbourhood of a fiber point is a neighbourhood of
its chart value. Source: 09-subdivision.tex:78-105. -/
theorem chart_image_mem_nhds (P : ScalarIdentityPiece A) (p : Space a) {z : Plane}
    (hz : Fin.append p (planeCoordinates z) ∈ P.region) {o : Set Plane} (ho : o ∈ 𝓝 z) :
    (fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w))) '' o ∈
      𝓝 (P.coordinate (Fin.append p (planeCoordinates z))) := by
  let f : Plane → Plane := fun w => P.coordinate (Fin.append p (planeCoordinates w))
  have hbij : Function.Bijective (fderiv ℝ f z) := by
    simpa only [f] using P.chart_regular p z hz
  let e : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
    (LinearMap.ker_eq_bot.mpr hbij.injective)
    (LinearMap.range_eq_top.mpr hbij.surjective)
  have hstrict : HasStrictFDerivAt f (e : Plane →L[ℝ] Plane) z := by
    simpa only [f, e, ContinuousLinearEquiv.coe_ofBijective] using
      (P.coordinate_analytic p z hz).hasStrictFDerivAt
  have hmap : map f (𝓝 z) = 𝓝 (f z) := hstrict.map_nhds_eq_of_equiv
  rw [← hmap]
  exact Filter.image_mem_map ho

end Hilbert16.PowerAnnuli
