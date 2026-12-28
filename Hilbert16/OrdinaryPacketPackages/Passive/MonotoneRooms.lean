import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.PlanningRooms
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePlanningCompactness
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePlanningRegularity
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePlanningSlack
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePlanningTube
/-! # Buffered monotone planning rooms of passive requests -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {n q : ℕ} {b : Space n}

/-- A positive buffer chosen after the fixed planning sets. Its value does
not affect either set or any request refinement relation.
Source: 04-calculus.tex:46–58,67–77. -/
def passivePlanningSlack (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r)) : ℝ :=
  Classical.choose (passivePlanning_slack_exists r O
    (passivePlanning_regularity r O) (passivePlanning_compactness r O))

/-- The exact fixed inner and outer planning sets, with their positive buffer.
The auxiliary tube remains available for the original passive fiber radius.
Source: 04-calculus.tex:34–77,1089–1144. -/
def passivePlanningRoom (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    OrdinaryRoom n b :=
  roomOfFacts (passivePlanningSmaller r O) (passivePlanningLarger r O)
    (passivePlanningSlack r O)
    (Classical.choose_spec (passivePlanning_slack_exists r O
      (passivePlanning_regularity r O) (passivePlanning_compactness r O)))

end Hilbert16.OrdinaryPacketPackages
