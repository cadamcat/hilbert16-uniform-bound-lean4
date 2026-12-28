import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set

variable {Tag : Type} {d s : ℕ} {g : Fin s → LiftedFunction Tag d}

/-- The common room contains every point at which the chosen inputs and
analytic argument are defined. Prove continuity of the finite input tuple
on the open intersection using `LiftedFunction.smooth`. Its preimage of
`U` is relatively open there, so the intersection equals its interior.
Source: `04-calculus.tex:95–109,623–652`. -/
theorem AnalyticLiftedRepresentative.room_eq
    (R : AnalyticLiftedRepresentative g) (U : Set (ComplexSpace s)) (hU : IsOpen U) :
    R.room U = (⋂ i, (g i).domain (R.input i)) ∩ R.tuple ⁻¹' U := by
  have hs : IsOpen (⋂ i, (g i).domain (R.input i)) :=
    isOpen_iInter_of_finite fun i => (g i).domain_open (R.input i)
  have hcont : ContinuousOn R.tuple (⋂ i, (g i).domain (R.input i)) :=
    continuousOn_pi.2 fun i => ((g i).smooth (R.input i)).continuousOn.mono (iInter_subset _ i)
  have hopen : IsOpen ((⋂ i, (g i).domain (R.input i)) ∩ R.tuple ⁻¹' U) :=
    hcont.isOpen_inter_preimage hs hU
  exact hopen.interior_eq

end Hilbert16.AnalyticOperations
