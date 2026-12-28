import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set

variable {Tag : Type} {d s : ℕ} {g : Fin s → LiftedFunction Tag d}

/-- The tuple of holomorphic input representatives is holomorphic at each
point of the common room. Compose its finite-pi analytic germ with that
of `H`; interior membership supplies each input and argument domain.
No common radius over different representatives or derivative orders is used.
Source: `04-calculus.tex:95–109,623–652`. -/
theorem AnalyticLiftedRepresentative.analytic_value
    (R : AnalyticLiftedRepresentative g) (U : Set (ComplexSpace s))
    (H : ComplexSpace s → ℂ) (hH : AnalyticOnNhd ℂ H U)
    (hg : ∀ i r, AnalyticOnNhd ℂ ((g i).value r) ((g i).domain r)) :
    AnalyticOnNhd ℂ (R.value H) (R.room U) := by
  unfold AnalyticLiftedRepresentative.value
  intro x hx
  have hxS : x ∈ (⋂ i, (g i).domain (R.input i)) ∩ R.tuple ⁻¹' U :=
    interior_subset hx
  have htuple : AnalyticAt ℂ R.tuple x := by
    rw [analyticAt_pi_iff]
    intro i
    exact hg i (R.input i) x ((mem_iInter.mp hxS.1) i)
  exact (hH (R.tuple x) hxS.2).comp htuple

end Hilbert16.AnalyticOperations
