import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge

/-!
# `ScalarSubarc`

One declaration of `Hilbert16.Blueprint.Terminal.Cases`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The actual compact scalar subarc, in the original field and physical
time. Source: 10-terminal.tex:9–49,764–844. -/
structure ScalarSubarc {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (V : PolynomialVectorField)
    (curve : ℝ → Plane) (start finish : ℝ) where
  degree : V.DegreeLE d
  solution : IsSolution V curve
  ordered : start < finish
  admissible : ∀ t ∈ Set.Icc start finish,
    Fin.append (A.parameter V) (planeCoordinates (curve t)) ∈ P.region
