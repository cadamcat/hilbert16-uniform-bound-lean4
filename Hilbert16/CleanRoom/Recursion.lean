import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Through
/-!
# The three assertions of simultaneous elimination

An active chart is a stage already reached by a finite history. Its
distinguished positive expression is one slot. New charts extend this
actual calculation, possibly after its revalidation on a larger flag.
The numerical floor does not become an input until the active flag
additions and reference values have been chosen.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I V J E : Endpoint source}

/-- Visibility relative to the selected numerical floor, before any
realization on a chart. Source: `05-elimination.tex:593–605`. -/
def Visible (δ : NumericalWidth) (v : ℕ → ℝ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ᶠ a in atTop, δ.value a ^ K ≤ |v a|

end Hilbert16.CleanRoom
