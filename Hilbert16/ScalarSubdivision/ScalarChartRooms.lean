import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.FiberInteriors
/-! # Open physical coordinate images and real scalar extensions -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The image of an actual open physical fiber contains a neighborhood of
each of its coordinate points. Source: 09-subdivision.tex:365–379. -/
theorem ScalarIdentityPiece.coordinate_image_mem_nhds (P : ScalarIdentityPiece A)
    (p : Space a) (z : Plane) (hz : Fin.append p (planeCoordinates z) ∈ P.region) :
    (fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w))) ''
      {w | Fin.append p (planeCoordinates w) ∈ P.region} ∈
        𝓝 (P.coordinate (Fin.append p (planeCoordinates z))) := by
  have hmap := (P.coordinate_analytic p z hz).hasStrictFDerivAt.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (P.chart_regular p z hz).surjective)
  rw [← hmap]
  exact Filter.image_mem_map ((P.region_fiber_open p).mem_nhds hz)

/-- The actual extension of an arbitrary uniform box is real on a whole
real state neighborhood of each represented point. No coefficient
representation of the scalar chart is required.
Source: 09-subdivision.tex:365–379. -/
theorem UniformBoxForm.extension_real_near_actual {P : ScalarIdentityPiece A}
    (B : UniformBoxForm P) (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ P.region) :
    ∀ᶠ t : ℝ in 𝓝 (P.coordinate (Fin.append p (planeCoordinates z))).2,
      (B.extension p (P.coordinate (Fin.append p (planeCoordinates z))).1 (t : ℂ)).im = 0 := by
  let τ := (P.coordinate (Fin.append p (planeCoordinates z))).1
  let u := (P.coordinate (Fin.append p (planeCoordinates z))).2
  have hcont : ContinuousAt (fun t : ℝ => (τ, t)) u :=
    continuousAt_const.prodMk continuousAt_id
  have hnear := hcont.preimage_mem_nhds (ScalarIdentityPiece.coordinate_image_mem_nhds P p z hz)
  filter_upwards [hnear] with t ht
  obtain ⟨w, hw, hcoordinate⟩ := ht
  have hactual := B.actual (Fin.append p (planeCoordinates w)) hw
  simp only [Fin.append_left, hcoordinate] at hactual
  rw [hactual]
  exact Complex.ofReal_im _

theorem UniformBoxForm.extension_real_near {P : ScalarIdentityPiece A}
    (B : UniformBoxForm P) {x : Space (a + 2)} (hx : x ∈ P.region) :
    ∀ᶠ t : ℝ in 𝓝 (P.coordinate x).2,
      (B.extension (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 (t : ℂ)).im = 0 := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let z : Plane := (x (Fin.natAdd a 0), x (Fin.natAdd a 1))
  have heq : Fin.append p (planeCoordinates z) = x := physicalTuple_reconstruction x
  simpa only [heq] using UniformBoxForm.extension_real_near_actual B p z (by rwa [heq])

#print axioms ScalarIdentityPiece.coordinate_image_mem_nhds
#print axioms UniformBoxForm.extension_real_near_actual
#print axioms UniformBoxForm.extension_real_near

end Hilbert16.ScalarSubdivision
