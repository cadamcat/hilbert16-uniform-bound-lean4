import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.WindowServiceTrialOrder
import Hilbert16.CleanRoom.Calculus.RequestSweepOrder
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
/-! # The earlier service of the selected real sweep. -/
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Co : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context Co}
  {old : Fin v → FrameAtom Co} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : ListAnswers (V.restrict cut) old g)

/-- The selected old answer may admit its trials at an earlier cut.
The numerical allowance for the paired strips is fixed before sampling. -/
structure ReservedColumnService (R : PacketRequest m n k b) (near : Set (ComplexSpace (n + q)))
    (order jets : ℕ) (side lead span step reserve : ℝ) (a : law.Answer) where
  oldReserve : ℝ
  nonnegative : 0 ≤ oldReserve
  depth : RayDepth V.chart
  shortFit : (law.working a).controls.Refines ((law.working a).controls.withBackstep
    ((law.working a).controls.backstep + oldReserve) (le_add_of_nonneg_right nonnegative))
  service : WindowServesRoomsAt V.chart V.mark order V.power near depth jets ((law.working a).controls.withBackstep
    ((law.working a).controls.backstep + oldReserve) (le_add_of_nonneg_right nonnegative)) side lead
  anchored : R.backstep + span ≤ (law.working a).controls.backstep
  early : span + oldReserve + step + 3 ≤ reserve
  reply : ∀ {ν : Type} (E : ControlledPacketTests F (Fin.append b u) ((law.working a).controls.withBackstep
      ((law.working a).controls.backstep + oldReserve) (le_add_of_nonneg_right nonnegative)) ν),
    E.InAngularRooms → V.carrier.Carries E → law.RepliesOnTrials a (E.weaken shortFit rfl)

/-- The selected earlier paired service pays the real sweep order.
The old list still receives its original working request. -/
structure SweepOrderedColumnService (R : PacketRequest m n k b) (near : Set (ComplexSpace (n + q)))
    (order jets : ℕ) (side lead span step reserve : ℝ) (a : law.Answer) where
  oldReserve : ℝ
  nonnegative : 0 ≤ oldReserve
  depth : RayDepth V.chart
  shortFit : (law.working a).controls.Refines ((law.working a).controls.withBackstep
    ((law.working a).controls.backstep + oldReserve) (le_add_of_nonneg_right nonnegative))
  service : WindowServesRoomsAt V.chart V.mark order V.power near depth jets (((law.working a).controls.forSweepOrder (law.good a).sweeps.order).withBackstep
    ((law.working a).controls.backstep + oldReserve) (le_add_of_nonneg_right nonnegative)) side lead
  anchored : R.backstep + span ≤ (law.working a).controls.backstep
  early : span + oldReserve + step + 3 ≤ reserve
  reply : ∀ {ν : Type} (E : ControlledPacketTests F (Fin.append b u) ((law.working a).controls.withBackstep
      ((law.working a).controls.backstep + oldReserve) (le_add_of_nonneg_right nonnegative)) ν),
    E.InAngularRooms → V.carrier.Carries E → law.RepliesOnTrials a (E.weaken shortFit rfl)

/-- A paired column service either already pays the old sweeps at its
working orders or reads them through the earlier higher-order trial. -/
def PreparedColumnService (R : PacketRequest m n k b) (near : Set (ComplexSpace (n + q)))
    (order jets : ℕ) (side lead span step reserve : ℝ) (a : law.Answer) : Prop :=
  (((WindowServesStartsAt V.chart V.mark order V.power near jets (law.working a).controls side lead ∧
      R.backstep + reserve < (law.working a).controls.backstep) ∨
    Nonempty (ReservedColumnService law R near order jets side lead span step reserve a)) ∧
    (law.good a).sweeps.order ≤ (law.working a).controls.jetOrder ∧
    (law.good a).sweeps.order ≤ (law.working a).controls.taylorOrder) ∨
  Nonempty (SweepOrderedColumnService law R near order jets side lead span step reserve a)

end Hilbert16.CleanRoom.Series
