import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
import Hilbert16.CleanRoom.Tools.ThicknessReferenceCalibration
/-! # The next prescribed member of a nested thickness family

The lower measured member supplies its own nested replay. The
actual common-domain correction supplies all comparisons, trial
tubes and derivative and record bounds for the next lifted member
with the already chosen profile. Source: `05-elimination.tex:636–673,891–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E Z ambient : Endpoint source} {center : ActiveCenter source} {centers : List (ActiveCenter source)}
  {request : CenterRequest center} {rest : CenterRequests centers}
  {V : Segment center.physical request.chart Z} {L : Layout V e center.count}
  {R : LiftRequest ambient request.liftedStart L}
  {S : Segment ambient request.liftedStart E} {M : Layout S e center.count}
  {C : Segment X J E} {w : StageWidth J} {tolerance order accuracy precision start finish : ℕ}

/-- The selected lower measured member and the actual prescribed
common-domain lift are precisely the next nested replay, with both
profiles and the lower tolerance fixed before accuracy. -/
theorem nested_thickness_of_corrected
    (before : J.Earlier request.liftedStart)
    (quiet : C.QuietPrelude start finish)
    (boundary : request.liftedStart = C.stage finish)
    (suffix : HEq S.changes (C.changes.drop finish))
    (fieldPower : 2 * center.multiple * tolerance < request.fieldTolerance)
    (derivativeOrder : max order 2 + 1 ≤ request.order) (accurate : accuracy ≤ precision)
    (lower : (MeasuredMember center.slot center.block center.pending center.references request.retention request.clock request.width
       request.fieldTolerance request.order precision request.profile V L ∧
      NestedReplay rest request.fieldTolerance request.order precision V request.width center.block.changes.length))
    (thick : R.mode.fresh = 1) (calibrated : R.Calibrated)
    (ratio : Tendsto (fun t => R.physicalWidth (R.referenceIndex t) / R.hitScale t) atTop (𝓝 0))
    (ambientWidth : EqOn (R.width.current request.liftedStart) (w.current J ∘ J.inputAt request.liftedStart before)
      request.liftedStart.field.core.realDomain)
    (centerWidth : EqOn (request.width.current request.chart)
      (R.width.current request.liftedStart ∘ request.liftedStart.inputAt request.chart R.augmented.2.2.2.1)
      request.chart.field.core.realDomain)
    (lifted : R.FixedThicknessMember S M request.profile request.liftedProfile request.powers request.trials order precision accuracy) :
    NestedReplay (.cons request rest) tolerance order accuracy C w start := by
  obtain ⟨_,corrected,moderate,invariant,bounds,records,compare,tubes,args,valid⟩ := lifted
  unfold NestedReplay
  apply Z.reached
  apply ambient.reached
  exact ⟨before,V,e,L,R,S,M,precision,finish,quiet,boundary,suffix,fieldPower,derivativeOrder,accurate,
    lower.1,lower.2,thick,calibrated,ratio,ambientWidth,centerWidth,
    corrected,moderate,invariant,bounds,records,compare,tubes,args⟩

#print axioms nested_thickness_of_corrected

end Hilbert16.CleanRoom
