import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.PhysicalScalarSmoothness
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
/-! # Smooth scalar fields on actual coordinate images -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Filter Hilbert16.Blueprint
open scoped Topology ContDiff

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A regular physical chart transports the actual smooth scalar field
to its coordinate image by its genuine local inverse.
Source: 09-subdivision.tex:78–105,355–379. -/
theorem ScalarIdentityPiece.scalar_contDiffAt (P : ScalarIdentityPiece A)
    (p : Space a) {z : Plane} (hz : Fin.append p (planeCoordinates z) ∈ P.region) :
    ContDiffAt ℝ ∞ (P.scalar p) (P.coordinate (Fin.append p (planeCoordinates z))) := by
  let g : Plane → Plane := fun w => P.coordinate (Fin.append p (planeCoordinates w))
  let L := fderiv ℝ g z
  have hbij : Function.Bijective L := P.chart_regular p z hz
  let e : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hbij.injective) (LinearMap.range_eq_top.mpr hbij.surjective)
  have hg : ContDiffAt ℝ ∞ g z := (P.coordinate_analytic p z hz).contDiffAt
  have hd : HasFDerivAt g (e : Plane →L[ℝ] Plane) z := by
    simpa only [e, ContinuousLinearEquiv.coe_ofBijective] using
      (P.coordinate_analytic p z hz).differentiableAt.hasFDerivAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let inv := hg.localInverse hd hn
  have hInv : ContDiffAt ℝ ∞ inv (g z) := hg.to_localInverse hd hn
  have hInvPoint : inv (g z) = z := hg.localInverse_apply_image hd hn
  have hactual : ContDiffAt ℝ ∞ (fun w => P.scalar p (g w)) (inv (g z)) := by
    rw [hInvPoint]
    exact ScalarIdentityPiece.actual_scalar_contDiffAt P p hz
  have hcompose := hactual.comp (g z) hInv
  apply hcompose.congr_of_eventuallyEq
  have hright := (hg.hasStrictFDerivAt' hd hn).eventually_right_inverse
  filter_upwards [hright] with q hq
  change P.scalar p q = P.scalar p (g (inv q))
  rw [show g (inv q) = q from hq]

theorem scalarCoordinateValue_contDiffOn (P : ScalarIdentityPiece A) (p : Space a) :
    ContDiffOn ℝ ∞ (P.scalar p)
      {q : Plane | Fin.append p (planeCoordinates q) ∈ scalarCoordinateDomain P} := by
  intro q hq
  obtain ⟨z, hz, rfl⟩ := (scalarCoordinateDomain_mem_iff P p q).mp hq
  exact (ScalarIdentityPiece.scalar_contDiffAt P p hz).contDiffWithinAt

#print axioms ScalarIdentityPiece.scalar_contDiffAt
#print axioms scalarCoordinateValue_contDiffOn

end Hilbert16.ScalarSubdivision
