import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs

/-!
# `RegularPieceSubdivision`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

/-- A finite regular subdivision of a single scalar piece `P` into child
pieces `piece k` whose regions are dense in `P.region` on each fixed parameter
fiber. Source: 09-subdivision.tex:543–555,586–650. -/
structure RegularPieceSubdivision {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) where
  count : ℕ
  piece : Fin count → ScalarIdentityPiece A
  subset : ∀ k, (piece k).region ⊆ P.region
  dense : ∀ p, {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} ⊆
    ⋃ k, closure {z : Plane | Fin.append p (planeCoordinates z) ∈ (piece k).region}
