import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common frame on a reached list

Keep the neighbourhood and the angular ceilings of the chart
before choosing the later derivative orders.
Source: `04-calculus.tex:223–231,663–694,795–869,1077–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

def CommonFrameRooms (V : ServedChart C) (near : Set (ComplexSpace n)) : Prop :=
  RealNeighbourhood V.chart near ∧ (∀ J, WindowBackgroundsIn V.chart near J) ∧
  ∃ (ray : RayDepth V.chart) (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧
    ∀ B : ℕ, ∃ jets : ℕ, ∀ p : ℝ, 2 < p → p ≤ V.power → ∀ Q : PacketRequest m n k b,
      Q.jetOrder ≤ B → Q.taylorOrder ≤ B → (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
      WindowServesRoomsWith V.chart V.mark V.order p near ray jets Q

end Hilbert16.CleanRoom.JointGrowth
