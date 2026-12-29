import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.CleanRoom.Tools.JointLawThinReplies
import Hilbert16.CleanRoom.Calculus.LeftSlackOneFamily
/-! # A carried family with thin first rooms and a left slack

A carried family in the angular rooms, with the consecutive floor ready after its common starts, has a left slack. If the
depth of a chart is positive at the real inputs of its members after the anchors of their paths, at the columns where one
common far threshold is ready, the first rooms of the members can be cut below the real ray to the thin bound of that depth
and of the reciprocal of the first rate, from the first persistent column of that threshold on. The cut keeps the paths,
the ordinary tests, the working anchors, the starts, the sides, the upper edges, the side widths and the buffer powers, so
the family stays carried and in the angular rooms; every point of a room at height at least zero stays in its room.
Source: `02-flags.tex:305–336,581–634`; `03-separation.tex:91–147,276–277`; `04-calculus.tex:46–77`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- A family with the consecutive floor ready after its common starts has a left slack, for a signature with the block
shape. Source: `02-flags.tex:305–336`; `04-calculus.tex:46–77`. -/
theorem leftSlack_of_floor (shape : LeftSlack.BlockShape F) (A : ControlledPacketTests F b R ι)
    (floor : ∀ i v, (A.test i).geometry.commonStart < v →
      (Hilbert16.CleanRoom.LeftSlack.consecutiveFloor m).Ready (A.test i).path v) :
    LeftSlack A := fun far common _ c0 short =>
  Hilbert16.CleanRoom.LeftSlack.far_ready_before short
    (Hilbert16.CleanRoom.LeftSlack.back_consecutive shape c0.le short floor) far common

end Hilbert16.CleanRoom.JointGrowth
