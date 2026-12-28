import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Retest.CoefficientFiber

/-!
# `analyticCoordinateJet`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Analytic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Coordinate derivatives of the analytic operation, before substituting
its ordinary limiting tuple. Source: 04-calculus.tex:636–640. -/
def analyticCoordinateJet : List (Fin s) → (ComplexSpace s → ℂ) → ComplexSpace s → ℂ
  | [], f => f
  | i :: rest, f => fun x => fderiv ℂ (analyticCoordinateJet rest f) x (Pi.single i 1)
