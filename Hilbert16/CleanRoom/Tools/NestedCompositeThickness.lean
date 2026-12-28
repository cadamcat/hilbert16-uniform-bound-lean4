import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
import Hilbert16.CleanRoom.Tools.MeasuredPrecision
import Hilbert16.CleanRoom.Tools.NestedThicknessAssembly
import Hilbert16.CleanRoom.Tools.QuietPreludeCompose
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The nested thickness replay inside the composite calculation

The completed active prefix ends at the prescribed ambient chart.
The actual lifted suffix, lower measured member and both widths are
exactly the next nested request, with the same fixed profiles and
trial powers. Source: `05-elimination.tex:636–673,891–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E Z ambient : Endpoint source} {center : ActiveCenter source} {centers : List (ActiveCenter source)}
  {request : CenterRequest center} {rest : CenterRequests centers}
  {V : Segment center.physical request.chart Z} {L : Layout V e center.count}
  {R : LiftRequest ambient request.liftedStart L}
  {S : Segment ambient request.liftedStart E} {M : Layout S e center.count}
  (G : Segment X J request.liftedStart) {w : StageWidth J} {tolerance order accuracy precision start : ℕ}

/-- The literal suffix of the composite chart is the entire lift,
with the flag casts identifying the same changes. -/
theorem Segment.suffix_changes_heq {X Y J K E : Endpoint source} (G : Segment X J K) (S : Segment Y K E) :
    HEq S.changes ((G.extend S.suffix).changes.drop G.changes.length) := by
  rw [Segment.extend_changes,List.drop_left]
  change HEq S.changes (S.changes.map (Change.cast G.sameFlag.symm G.sameFree.symm))
  have H {m k m' k' : ℕ} (hm : m=m') (hk : k=k') (cs : List (Change m k)) :
      HEq cs (cs.map (Change.cast hm hk)) := by
    subst m' k'
    rw [show Change.cast (rfl : m=m) (rfl : k=k) = id from funext fun _ => rfl,List.map_id]
  exact H G.sameFlag.symm G.sameFree.symm S.changes

set_option backward.isDefEq.respectTransparency false in
/-- The actual next member and its common correction form the
nested replay at the end of the completed regular prefix. -/
theorem nested_thickness_of_composite
    (quiet : G.QuietPrelude start G.changes.length)
    (fieldPower : 2*center.multiple*tolerance<request.fieldTolerance)
    (derivativeOrder : max order 2+1≤request.order) (accurate : accuracy≤precision)
    (lower : (MeasuredMember center.slot center.block center.pending center.references request.retention request.clock request.width
       request.fieldTolerance request.order precision request.profile V L ∧
      NestedReplay rest request.fieldTolerance request.order precision V request.width center.block.changes.length))
    (thick : R.mode.fresh=1) (calibrated : R.Calibrated)
    (ratio : Tendsto (fun t => R.physicalWidth (R.referenceIndex t) / R.hitScale t) atTop (𝓝 0))
    (ambientWidth : EqOn (R.width.current request.liftedStart) (w.current J ∘ G.atStart)
      request.liftedStart.field.core.realDomain)
    (centerWidth : EqOn (request.width.current request.chart)
      (R.width.current request.liftedStart ∘ request.liftedStart.inputAt request.chart R.augmented.2.2.2.1)
      request.chart.field.core.realDomain)
    (lifted : R.FixedThicknessMember S M request.profile request.liftedProfile request.powers request.trials order precision accuracy) :
    NestedReplay (.cons request rest) tolerance order accuracy (G.extend S.suffix) w start := by
  have stage : (G.extend S.suffix).stage G.changes.length = request.liftedStart :=
    (G.extend_stage S.suffix le_rfl).trans G.stage_last
  exact nested_thickness_of_corrected G.earlier (quiet.extend S.suffix) stage.symm (G.suffix_changes_heq S) fieldPower derivativeOrder accurate
    lower thick calibrated ratio ambientWidth centerWidth lifted

#print axioms Segment.suffix_changes_heq
#print axioms nested_thickness_of_composite

end Hilbert16.CleanRoom
