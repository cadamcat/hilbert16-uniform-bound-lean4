import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Rotation.FiniteSelection
import Hilbert16.Rotation.LocalOrbits
import Hilbert16.Rotation.Neighborhoods
/-!
# Reduction of finite rotation selection to local return realization

The finite count follows from local rotation return data in an arbitrary prescribed isolating
neighborhood of each selected cycle.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set

/-- Local realization supplies the analytic displacement and its orbit correspondence inside
any open isolating region contained in the square. -/
def LocalReturnRealization : Prop :=
  ∀ (V : PolynomialVectorField) (C U : Set Plane),
    IsLimitCycle V C → IsOpen U → C ⊆ U → U ⊆ square →
      (∀ D, IsPeriodicOrbit V D → D ⊆ U → D = C) →
        Nonempty (RotationReturnData V U)

/-- Local return realization implies finite selection by one common small nonzero rotation. -/
theorem finite_selection_rotation_of_local_realization
    (hlocal : LocalReturnRealization) : FiniteSelectionRotation := by
  intro d V S ε hV hcycles hε
  obtain ⟨U, hdisjoint, hU⟩ := exists_disjoint_isolating_neighborhoods S hcycles
  apply finite_selection_of_return_data S U hV hε hdisjoint
  intro C hC
  obtain ⟨hopen, hCU, hUsquare, hisolation⟩ := hU C hC
  exact hlocal V C (U C) (hcycles C hC).1 hopen hCU hUsquare hisolation

end Hilbert16.Rotation
