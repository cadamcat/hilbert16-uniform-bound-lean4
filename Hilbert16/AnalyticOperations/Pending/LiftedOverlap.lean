import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set

variable {Tag : Type} {d s : ℕ} {g : Fin s → LiftedFunction Tag d}

/-- On the intersection of the two common rooms, every input has the same
value by its original overlap clause and the retained common tag. Apply
function extensionality to the finite tuple, then apply `H` to its equality.
Source: `04-calculus.tex:95–109,623–652`. -/
theorem AnalyticLiftedRepresentative.overlap_value
    (R S : AnalyticLiftedRepresentative g) (U : Set (ComplexSpace s))
    (H : ComplexSpace s → ℂ) (htag : R.lift = S.lift) :
    EqOn (R.value H) (S.value H) (R.room U ∩ S.room U) := by
  intro x hx
  have hR : x ∈ ⋂ i, (g i).domain (R.input i) :=
    (interior_subset hx.1).1
  have hS : x ∈ ⋂ i, (g i).domain (S.input i) :=
    (interior_subset hx.2).1
  have htuple : R.tuple x = S.tuple x := by
    funext i
    exact (g i).overlap (R.input i) (S.input i)
      ((R.same_lift i).trans (htag.trans (S.same_lift i).symm))
      ⟨mem_iInter.mp hR i, mem_iInter.mp hS i⟩
  exact congrArg H htuple

end Hilbert16.AnalyticOperations
