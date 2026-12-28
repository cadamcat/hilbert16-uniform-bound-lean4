import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReservedPairedLabelValues
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
/-! # The finite negative-label calculation on its selected word frames

Each exact derivative packet serves the same marked inputs and the
same side power. The first request of the word is chosen in the room
of all its finitely many read labels before its family is supplied.
Source: 03-separation.tex:91–112,1236–1264,1335–1392;
04-calculus.tex:34–77,223–241,356–402,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected scalar answers and window service of one word packet. -/
structure WindowWorkingWordFrame (core : PacketCore Tag F n b) (growth : PacketRequest m n k b → ℝ) where
  chart : ServedChart core
  near : Set (ComplexSpace n)
  rooms : RoomService chart near
  regime : PacketRegimeWitness core
  answers : OwnAnswers chart growth
  roomFits : answers.FirstRoomsIn rooms
  orderTen : ∀ R, 10 ≤ (answers.plan R).working.taylorOrder
  order : ℕ
  coherence : PacketCoherence core order answers.plan
  window : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
    (∀ j, Q.maximumJoinEpsilon j ≤ rooms.ceiling T j) →
    ∃ (depth : RayDepth chart.chart) (jets : ℕ),
      WindowServesRoomsWith chart.chart chart.mark chart.order chart.power near depth jets Q
  backgrounds : WindowBackgroundsIn chart.chart near chart.order

end Hilbert16.CleanRoom.JointGrowth
