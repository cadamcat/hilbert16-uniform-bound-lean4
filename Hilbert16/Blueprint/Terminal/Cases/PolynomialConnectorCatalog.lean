import Hilbert16.Blueprint.Terminal.Cases.ConnectorCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.TerminalCatalogs.ConnectorCatalog

/-!
# `polynomial_connector_catalog`

One declaration of `Hilbert16.Blueprint.Terminal.Cases`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace Packages

/-- The normalized polynomial numerator and denominator of a short graph
connector lie in one fixed analytic coefficient box near (0,1), with state
room and positive-margin complete independent domains.
Source: 11-counting.tex:270–298. -/
theorem polynomial_connector_catalog (d : ℕ) : Nonempty (ConnectorCatalog d) := _root_.Hilbert16.Blueprint.Packages.polynomial_connector_catalog_proof ..
