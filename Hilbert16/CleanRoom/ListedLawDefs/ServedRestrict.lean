import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # A served chart of a frame serves every restriction of the frame

A served chart reads its frame only through the backgrounds, the logarithms and, on the real room of the frame, the
real lift. A restriction of the frame keeps all three, so the chart, its level, marks, order and power serve the
restricted frame as well.
Source: `04-calculus.tex:36–77,223–241,623–652,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The served chart of a frame serves every restriction of the frame, with the same chart, level, marks, order and
power: the chart reads the frame only through its backgrounds, logarithms and real marks on its room.
Source: `04-calculus.tex:36–77,223–241,623–652,663–694`. -/
def ServedChart.restrict {D : PacketCore Tag F n b} (V : ServedChart C) (cut : PacketRestriction C D) :
    ServedChart D where
  chart := V.chart
  background := V.background.trans cut.background.symm
  logarithm := V.logarithm.trans cut.logarithm.symm
  lift x here := (V.lift x (cut.real_subset here)).trans (congrFun cut.lift x).symm
  level := V.level
  level_nonneg := V.level_nonneg
  region := V.region
  slow := V.slow
  served := V.served
  mark := V.mark
  order := V.order
  power := V.power
  room := V.room
  serves_at_power := V.serves_at_power
  first_mark := V.first_mark

#print axioms ServedChart.restrict

end Hilbert16.CleanRoom
