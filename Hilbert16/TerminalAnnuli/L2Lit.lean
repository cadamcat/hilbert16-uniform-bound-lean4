import Hilbert16.TerminalAnnuli.CompFitEx
import Hilbert16.TerminalAnnuli.L2CellBuild
/-!
# Literal systems of the bounded-slope catalog

Over a literal atlas, every short and every trimmed letter of the
bounded-slope catalog with fitted large rooms has a terminal letter system.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')

/-- The literal systems of the bounded-slope catalog over a literal atlas. -/
def l2Literal {ε : ℝ} (N : AnnulusForm P' ε) : L2LiteralSystems (shortAtlas L0 hu) N where
  short := fun D M1 Lmax hL hfit i j =>
    Classical.choice (short_system_exists D M1 Lmax L0 hu i j hL hfit)
  comp := fun D M1 M2 Δ M lib hΔ h1 h2 i j =>
    Classical.choice (comp_system_exists D M1 M2 Δ L0 hu i j M lib hΔ h1 h2)

end Hilbert16.TerminalAnnuli
