import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
/-!
# Representatives for analytic operations on lifted functions

Representatives retain every input determination. Their common room is cut
by the actual domain of the analytic operation, before taking derivatives.
Source: `04-calculus.tex:95–109,623–652`.
-/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set

variable {Tag : Type} {d s : ℕ}

/-- Local input representatives with one common determination. -/
structure AnalyticLiftedRepresentative (g : Fin s → LiftedFunction Tag d) where
  lift : Tag
  input : ∀ i, (g i).Representative
  same_lift : ∀ i, (g i).tag (input i) = lift

namespace AnalyticLiftedRepresentative

variable {g : Fin s → LiftedFunction Tag d}

/-- The independent-coordinate input tuple on the chosen representatives. -/
def tuple (R : AnalyticLiftedRepresentative g) (x : ComplexSpace d) : ComplexSpace s :=
  fun i => (g i).value (R.input i) x

/-- The actual common input room, including the analytic operation's domain.
Taking its interior gives an open room without choosing a global radius. -/
def room (R : AnalyticLiftedRepresentative g) (U : Set (ComplexSpace s)) :
    Set (ComplexSpace d) :=
  interior ((⋂ i, (g i).domain (R.input i)) ∩ R.tuple ⁻¹' U)

/-- Composition is evaluated before any path is substituted. -/
def value (R : AnalyticLiftedRepresentative g) (H : ComplexSpace s → ℂ) :
    ComplexSpace d → ℂ := fun x => H (R.tuple x)

end AnalyticLiftedRepresentative

end Hilbert16.AnalyticOperations
