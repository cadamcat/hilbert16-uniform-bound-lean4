import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.PlanningRooms
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveRoomFacts
/-! # A positive buffer for the monotone passive planning room -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/-- Compact containment in the open larger set gives a positive uniform
ball radius; combine it with the supplied set certificates. This slack
is only a buffer certificate and is never used to define the planning sets.
Source: 04-calculus.tex:46–58,67–77. -/
theorem passivePlanning_slack_exists {n q : ℕ} {b : Space n} (r : Space q)
    (O : OrdinaryRoom (n + q) (Fin.append b r))
    (hregular : PassivePlanningRegularity r O) (hcompact : PassivePlanningCompactness r O) :
    ∃ s : ℝ, RoomFacts b (passivePlanningSmaller r O) (passivePlanningLarger r O) s := by
  rcases hregular with ⟨hSopen, hLopen, hSconv, hLconv, hgerm⟩
  rcases hcompact with ⟨hcompactClosure, hclosureSub⟩
  -- A compact set inside an open set has a positive uniform open-ball radius.
  obtain ⟨δ, hδ, hthick⟩ :=
    hcompactClosure.exists_thickening_subset_open hLopen hclosureSub
  refine ⟨δ, hSopen, hLopen, hSconv, hLconv, hgerm, hcompactClosure, hclosureSub, hδ, ?_, (passiveRoomFacts r O).1.2.2.2.2.2.1⟩
  intro x hx
  exact (Metric.ball_subset_thickening hx δ).trans hthick

end Hilbert16.OrdinaryPacketPackages
