import Hilbert16.Blueprint.Subdivision.Boundary.BoundaryEvents
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.BoundaryPassages.Events
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs

/-!
# `scalar_boundary_events`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

namespace Packages

/-- The actual physical frontiers admit a uniform finite event partition,
with equilibrium, tangential and transverse signs separated.
Source: 09-subdivision.tex:657–681. -/
theorem scalar_boundary_events {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) :
    ∃ N : ℕ, Nonempty (BoundaryEvents A
      (fun p => {z | Fin.append p (planeCoordinates z) ∈ S.boundary}) N) := _root_.Hilbert16.Blueprint.Packages.scalar_boundary_events_proof ..
