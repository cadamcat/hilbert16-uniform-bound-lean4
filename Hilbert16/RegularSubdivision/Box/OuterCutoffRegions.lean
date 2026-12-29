import Hilbert16.RegularSubdivision.Box.PrecutOuterGeometry
/-! # Open outer cutoff regions inside a signed-near chart -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The state lies below the cutoff and the center radius lies strictly
inside the outer monomial tube. Source: 09-subdivision.tex:540–571. -/
def outerCutoffRegion_reg (P : ScalarIdentityPiece A) (radius : Space (a + 2) → ℝ)
    (α δ : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ (P.coordinate x).2 < δ ∧
    radius x < (α / 2) * (P.coordinate x).2}

variable {P : ScalarIdentityPiece A} {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

end Hilbert16.ScalarSubdivision
