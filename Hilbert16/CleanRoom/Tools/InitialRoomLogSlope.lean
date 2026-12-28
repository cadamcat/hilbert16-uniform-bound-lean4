import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Contour
import Hilbert16.PackageProofs.RetainedContours.Construction.SideDerivPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The vertical logarithm speed in an original angular room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- The angular and vertical-real speed estimates bound the norm of the
vertical logarithm derivative throughout an original room.
Source `02-flags.tex:352–364,581–630`. -/
theorem initialOldRoom_norm_logarithm_derivative
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j i : Fin m} (order : j ≤ i) {u t : ℝ}
    (inside : atHeight sign u t ∈ (G.room sign j).domain) :
    ‖dlg (G.determination sign j) sign i u t‖ ≤ (1 + 2 * G.error.value u) * P.rate i u := by
  let z := atHeight sign u t
  let L := G.determination sign j
  let speed := dlg L sign i u t
  have hz : z ∈ L.domain := G.domain_inside sign j inside
  have realAt : z.re = u := atHeight_re sign u t
  have starts : (G.room sign i).start < u := by
    have earlier : (G.room sign j).start < u := realAt ▸ inside.1
    rwa [G.common_start] at earlier ⊢
  have rate_nonneg : 0 ≤ P.rate i u := (G.rates_positive sign i u starts).le
  have realDerivative : HasFDerivAt (fun w => (L.logarithm i w).re)
      (Complex.reCLM.comp (fderiv ℝ (L.logarithm i) z)) z :=
    Complex.reCLM.hasFDerivAt.comp z (logarithm_differentiableAt L i hz).hasFDerivAt
  have realPart : |speed.re| ≤ G.error.value u * P.rate i u := by
    have bound := G.vertical_real_speed sign j i z order inside
    have realApply : fderiv ℝ (fun w => (L.logarithm i w).re) z Complex.I =
        (fderiv ℝ (L.logarithm i) z Complex.I).re := by
      rw [realDerivative.fderiv]
      simp
    rw [realAt, realApply] at bound
    change |(dlg L sign i u t).re| ≤ _
    rw [dlg_eq_smul]
    simpa only [Complex.smul_re, smul_eq_mul, abs_mul, abs_lateralSign, one_mul] using bound
  have angular : |lateralSign sign * speed.im - P.rate i u| ≤ G.error.value u * P.rate i u := by
    simpa only [speed, signed_im_dlg L sign i hz, realAt] using G.angular_speed sign j i z order inside
  have imaginaryPart : |speed.im| ≤ G.error.value u * P.rate i u + P.rate i u := by
    have bound : |lateralSign sign * speed.im| ≤ G.error.value u * P.rate i u + P.rate i u := by
      calc
        |lateralSign sign * speed.im| = |(lateralSign sign * speed.im - P.rate i u) + P.rate i u| := by
          rw [sub_add_cancel]
        _ ≤ |lateralSign sign * speed.im - P.rate i u| + |P.rate i u| := abs_add_le _ _
        _ ≤ _ := add_le_add angular (le_of_eq (abs_of_nonneg rate_nonneg))
    simpa only [abs_mul, abs_lateralSign, one_mul] using bound
  calc
    ‖speed‖ ≤ |speed.re| + |speed.im| := Complex.norm_le_abs_re_add_abs_im speed
    _ ≤ G.error.value u * P.rate i u + (G.error.value u * P.rate i u + P.rate i u) :=
      add_le_add realPart imaginaryPart
    _ = (1 + 2 * G.error.value u) * P.rate i u := by ring

#print axioms initialOldRoom_norm_logarithm_derivative

end Hilbert16.FramePolynomial.ChartRoomAssembly
