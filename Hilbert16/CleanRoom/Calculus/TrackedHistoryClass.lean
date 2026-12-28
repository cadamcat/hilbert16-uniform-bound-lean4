import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.RayAgreement
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The common history of a request class

The history used in a later tracked family depends on the request before
its side and angle controls. The tail construction can therefore use one
number while keeping the retained angles of each member family.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,95–158,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {W : PacketRequest m n k b} {V : ServedChart C} {near : Set (ComplexSpace n)}

set_option maxHeartbeats 1500000 in
/-- The selected room family on a ray serves at the displayed history. -/
theorem Tracked.servesWithHistory_of_rays {gap : ℝ} (gap0 : 0 ≤ gap)
    (rays : ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
      R.backstep < W.backstep →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)) →
      ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
      box ⊆ W.ordinary.larger → (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
      O.SlowAfter O.start →
      ∃ far : RateThreshold m, CommonFar A far ∧ Nonempty (RoomRays V.chart V.mark V.power W A O far gap)) :
    ServesWithHistory V near W gap := by
  unfold ServesWithHistory
  intro R ι A O box T shorter within
  obtain ⟨far, common, ⟨Y⟩⟩ := rays A shorter T.explicit O box T.compact T.inside within T.range T.slow
  refine ⟨far, common, fun {κ} index lower time early before readyEarly ready => ?_⟩
  have late (a : κ) : (A.test (index a)).workingAnchor - R.backstep ≤ lower a := by linarith [early a]
  let point (a : κ) : RealPoint V.chart A O far gap := RealPoint.ofEarly gap0 (index a) (time a) (lower a) (before a)
    (early a) ((T.started (index a)).trans (early a).le) (T.ray (index a) (early a).le) (readyEarly a) (ready a)
  let U := Y.actual.reindex point
  have starts (a : κ) : lower a ≤ (U.test a).geometry.commonStart := Y.started (point a)
  have oldCut (a : κ) : (A.test (index a)).workingAnchor - R.backstep ≤ (U.test a).geometry.commonStart :=
    (late a).trans (starts a)
  have startQ (a : κ) : (A.test (index a)).path.start ≤ (U.test a).geometry.commonStart :=
    (A.test (index a)).path_backstep.trans (oldCut a)
  have sources (a : κ) (t : ℝ) : packetRealSourcePath (U.test a) t = packetRealSourcePath (A.test (index a)) t := by
    rw [T.source]
    change Fin.append ((Y.actual.test (point a)).ordinary.real_reference t) _ = _
    unfold freePathInput
    rw [Y.ordinary (point a), O.test_reference]
    congr 1
    funext l
    change (Complex.exp ((Y.actual.test (point a)).path.freeLog t l)).re = _
    rw [Y.free_log (point a)]
  have agrees (a : κ) : AgreesAfter (U.test a).path (A.test (index a)).path (U.test a).geometry.commonStart :=
    AgreesAfter.of_backgrounds (Y.free_log (point a)).symm (Y.anchor (point a)).symm
      ((T.explicit (index a)).free_marks.symm.trans (Y.marks (point a)).symm)
      (fun l => (Y.free_reference (point a) l).symm)
      (fun u past => by
        have new := (Y.references (point a) u ((U.test a).geometry_backstep ▸ past)).2
        have old := (T.references (index a) u ((oldCut a).trans_lt past)).2
        rw [old]
        refine Eq.trans ?_ new.symm
        exact congrArg V.chart.realBackgroundFunction (sources a u).symm)
      (U.test a).geometry.path_start (startQ a)
  obtain ⟨B, E, tracked, angular, taylor, rates, data⟩ := Y.exists_tracked T.compact T.inside T.range T.slow point
    (fun a => (A.test (index a)).path) agrees startQ (fun a => T.whole (index a))
    fun a => (T.explicit (index a)).mono (oldCut a)
  refine ⟨B, E, tracked, angular, taylor, rates, fun a => ?_⟩
  obtain ⟨path, start, joins, power, lift⟩ := data a
  refine ⟨path, ?_, ?_, joins, power, ?_⟩
  · rw [start]
    exact starts a
  · rw [start]
    exact Y.before (point a)
  · rw [lift, Y.lifts (point a), path]

/-- The scalar history is fixed before a request's backstep, side weight
and decreased angles, for the same finite calculation and ordinary room. -/
theorem Tracked.servesWithHistory_of_class (S : RoomService V near) (anchors : PacketRegimeWitness C₀)
    (bound : ℕ) (jet : W.jetOrder ≤ bound) (taylor : W.taylorOrder ≤ bound)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling bound j) :
    ∃ gap : ℝ, 0 ≤ gap ∧ ∀ Q : PacketRequest m n k b, W.SameBeforeCeiling Q →
      (∀ j, Q.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) → ServesWithHistory V near Q gap := by
  obtain ⟨lead, lead0, serves⟩ := S.servesStartsLed bound W jet taylor below
  refine ⟨lead + 1 + 1, by linarith, fun Q same angles => ?_⟩
  obtain ⟨side, rays⟩ := serves Q same angles
  apply Tracked.servesWithHistory_of_rays (by linarith)
  exact roomRays_of_explicitAt S.neighbourhood lead0 rays (S.slow V.order) V.room anchors

#print axioms Tracked.servesWithHistory_of_class

end Hilbert16.CleanRoom.JointGrowth
