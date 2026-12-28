import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.Preparation.Statements

/-!
# `ScalarCover`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

/-- A finite family of actual scalar identity pieces and a definable boundary.
The cover includes every nonsingular point of the square. Its parameter
fibers may be lower-dimensional preparation cells.
Source: 09-subdivision.tex:148–340,657–681,746–795. -/
structure ScalarCover {d a : ℕ} (A : PolynomialFieldFamily d a) where
  count : ℕ
  piece : Fin count → ScalarIdentityPiece A
  boundary : Set (Space (a + 2))
  boundary_definable : Preparation.GloballySubanalytic boundary
  covers : ∀ p z, z ∈ square → (A.field p).toFun z ≠ 0 →
    Fin.append p (planeCoordinates z) ∈ boundary ∨
      ∃ j, Fin.append p (planeCoordinates z) ∈ (piece j).region
  boundary_actual : ∀ p z, Fin.append p (planeCoordinates z) ∈ boundary ↔
    ∃ j, z ∈ frontier {w : Plane | Fin.append p (planeCoordinates w) ∈ (piece j).region}
