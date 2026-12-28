import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePlannedResponses
import Hilbert16.OrdinaryPacketPackages.SourceControls.Foundations
/-! # Source controls for the coordinate leaf

The coordinate plan overlays the source plan on the prepared parent plan.
Retyping its family retains the paths, ordinary tests, geometry and common
controls, so the parent control carrier supplies current-coordinate bounds.
Source: 04-calculus.tex:46–77,101–158.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The parent source carrier at the actual prepared request of the coordinate
plan. Bounding the retyped family also bounds the current family, whose paths,
ordinary tests, geometry and quantitative controls are unchanged. -/
def coordinateControlSystem (P : RealPacketField Tag F n b) (j : Fin n)
    (S : FamilyControlSystem P.data.plan) : FamilyControlSystem (coordinatePlan P j) where
  Carrier := S.Carrier
  controls R Q := S.controls (coordinatePrepare (coordinatePreplan P j R).working) Q
  Bounds R ι A Q := S.Bounds (coordinatePrepare (coordinatePreplan P j R).working) ι
    (retypeFamily A) Q
  sound R ι A Q h := S.sound _ _ _ _ h

end Hilbert16.OrdinaryPacketPackages
