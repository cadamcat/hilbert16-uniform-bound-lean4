import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.PlanningRooms
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
/-! # Monotone planning points retain the original passive tube guarantee -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/-- A point of the original smaller slice is its own center in the original
closed smaller set. Its distance from that center is zero, strictly below
half the original positive slack. The old passive fiber estimates therefore
apply without changing their numerical radius.
Source: 04-calculus.tex:46–77,1089–1144. -/
theorem passivePlanningLarger_subset_tube {n q : ℕ} {b : Space n} (r : Space q)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    passivePlanningLarger r O ⊆ passivePushLarger r O := by
  intro t ht
  change passiveInsertC r t ∈ O.smaller at ht
  refine ⟨passiveInsertC r t, subset_closure ht, ?_⟩
  simpa using half_pos O.slack_positive

end Hilbert16.OrdinaryPacketPackages
