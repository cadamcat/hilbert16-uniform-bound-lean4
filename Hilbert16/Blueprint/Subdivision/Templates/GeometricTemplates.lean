import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricLetter
import Hilbert16.Blueprint.Subdivision.Templates.GeometricWordRepresentation
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs

/-!
# `GeometricTemplates`

One declaration of `Hilbert16.Blueprint.Subdivision.Templates`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The finite list is independent of field coefficients and endpoint cuts.
Only tangential-boundary orbits are excluded, with a degree-uniform bound.
Source: 09-subdivision.tex:746–795. -/
structure GeometricTemplates {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) where
  lengthBound : ℕ
  words : Finset (List (GeometricLetter S.count))
  nonempty : ∀ w ∈ words, w ≠ []
  bounded : ∀ w ∈ words, w.length ≤ lengthBound
  exceptionBound : ℕ
  exceptions : PolynomialVectorField → Set (Set Plane)
  exception_count : ∀ V, V.DegreeLE d → (exceptions V).encard ≤ exceptionBound
  exceptions_periodic : ∀ V C, C ∈ exceptions V → IsPeriodicOrbit V C
  complete : ∀ V, V.DegreeLE d → ∀ C, IsPeriodicOrbit V C → C ⊆ square →
    C ∉ exceptions V → ∃ w ∈ words, Nonempty (GeometricWordRepresentation S V C w)
