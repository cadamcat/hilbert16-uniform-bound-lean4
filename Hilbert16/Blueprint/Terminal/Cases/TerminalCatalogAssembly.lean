import Hilbert16.Blueprint.Subdivision.Boundary.BoundaryEvents
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.TerminalForms
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricTemplates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ConnectorCatalog
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalCatalogs.CatalogAssembly

/-!
# `terminal_catalog_assembly`

One declaration of `Hilbert16.Blueprint.Terminal.Cases`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace Packages

/-- Choose short connectors at the finitely many boundary events and select
the finite endpoint-rule alternatives of each scalar piece. This is a finite
word construction, retaining exceptions and actual subarc representations.
Source: 09-subdivision.tex:716–795; 11-counting.tex:249–313. -/
theorem terminal_catalog_assembly {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (ε : ℝ) (hε : 0 < ε) (hS : S.TerminalForms ε)
    (N : ℕ) (events : BoundaryEvents A
      (fun p => {z | Fin.append p (planeCoordinates z) ∈ S.boundary}) N)
    (pieces : ∀ j, TerminalPieceCatalog (S.piece j)) (connectors : ConnectorCatalog d) :
    ∃ T : GeometricTemplates S, Nonempty (TerminalCatalog T) := by apply (config := {allowSynthFailures := true}) @_root_.Hilbert16.Blueprint.Packages.terminal_catalog_assembly_proof <;> assumption
