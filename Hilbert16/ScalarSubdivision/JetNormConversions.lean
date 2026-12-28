import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.PhysicalScalarJets
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarJetBounds
import Hilbert16.ScalarSubdivision.ScalarStateJets
/-! # Jet norms as physical scalar absolute values

The response thresholds selected by the box induction are stated for
iterated-derivative norms of the box extension. On the actual region they
are absolute values of the physical scalar jets; at order zero, the
absolute value of the scalar field itself.
Source: 09-subdivision.tex:355–363.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The zeroth jet norm of a uniform box is the absolute value of its
scalar field on the actual region.
Source: 09-subdivision.tex:365–366. -/
theorem boxZeroJet_norm_eq_scalar_abs (P : ScalarIdentityPiece A)
    (B : UniformBoxForm P) {x : Space (a + 2)} (hx : x ∈ P.region) :
    ‖iteratedDeriv 0 (B.extension (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ =
      |P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x)| := by
  simp only [iteratedDeriv_zero, B.actual x hx, Complex.norm_real, Real.norm_eq_abs]

/-- Every jet norm of a uniform box is the absolute value of the matching
physical scalar jet on the actual region.
Source: 09-subdivision.tex:355–363. -/
theorem boxJet_norm_eq_physical_abs (P : ScalarIdentityPiece A)
    (B : UniformBoxForm P) {x : Space (a + 2)} (hx : x ∈ P.region) (k : ℕ) :
    ‖iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ =
      |physicalScalarJet P k x| := by
  rw [← scalarStateJet_abs_eq_norm P B hx k]
  rfl

#print axioms boxZeroJet_norm_eq_scalar_abs
#print axioms boxJet_norm_eq_physical_abs

end Hilbert16.ScalarSubdivision
