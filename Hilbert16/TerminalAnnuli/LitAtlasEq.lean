import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.L2CellBuild
import Hilbert16.TerminalAnnuli.L2Lit
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# The reversed-clock atlas of a literal atlas

Reversing the clock of the literal atlas of the piece gives the literal atlas
with the negative clock sign, so literal systems over the latter serve the
reversed atlas.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) (hu : ∀ x ∈ P.region, 0 < (P.coordinate x).2)

theorem litAtlas_neg :
    (litAtlas L0 (baseWitness L0 hu 1 (Or.inl rfl))).neg =
      litAtlas L0 (baseWitness L0 hu (-1) (Or.inr rfl)) := by
  unfold LogChartAtlas.neg litAtlas
  congr 1
  funext j x
  simp [LiteralChartPresentation.slotA, baseWitness]

/-- The literal systems of the bounded-slope catalog over the reversed atlas. -/
def l2LiteralNeg {ε : ℝ} (N : AnnulusForm P ε) :
    L2LiteralSystems (litAtlas L0 (baseWitness L0 hu 1 (Or.inl rfl))).neg N :=
  (litAtlas_neg L0 hu) ▸ l2Literal L0 (baseWitness L0 hu (-1) (Or.inr rfl)) N

#print axioms l2LiteralNeg

end Hilbert16.TerminalAnnuli
