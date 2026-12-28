import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.TerminalAnnuli.CompFitEx
import Hilbert16.TerminalAnnuli.CompLetter
import Hilbert16.TerminalAnnuli.L2CellBuild
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.ShortFit
import Hilbert16.TerminalAnnuli.ShortLetter
import Hilbert16.TerminalAnnuli.ShortSys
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

#print axioms l2Literal

end Hilbert16.TerminalAnnuli
