import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRayTrackedWithSide
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.PreparedWindowRays
import Hilbert16.CleanRoom.Calculus.RayAgreement
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowRoomRaysWithSide
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The prescribed side bound on ray samples

Retyping the actual ray on the retained free path keeps its side weight.
Source: 02-flags.tex:581–634; 03-separation.tex:91–112,142–147;
04-calculus.tex:46–77,223–241,663–694,795–855. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination RateFamilyPreparation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι κ : Type}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {A : ControlledPacketTests F b R ι}
  {O : StripTests n b ι} {box : Set (ComplexSpace n)}

/-- The selected ray samples of one request and one strip. The history
length bounds how far before the chosen lower column is needed. -/
def WindowRaySamplesWithSide (V : ServedChart C) (near : Set (ComplexSpace n)) (W : PacketRequest m n k b)
    (gap side : ℝ) (A : ControlledPacketTests F b R ι) (O : StripTests n b ι) (box : Set (ComplexSpace n)) : Prop :=
  ∃ far : RateThreshold m, CommonFar A far ∧ ∀ {κ : Type} (index : κ → ι) (lower time : κ → ℝ),
    (∀ a, (A.test (index a)).workingAnchor - R.backstep < lower a - gap) → (∀ a, lower a < time a) →
    (∀ a, far.Ready (A.test (index a)).path (lower a - gap)) → (∀ a, far.Ready (A.test (index a)).path (time a)) →
    ∃ (B : ControlledPacketTests F b W κ) (E : ∀ a, PacketFlagEvaluation C (B.test a)),
      WindowTrackedPath V near B (O.reindex index) box ∧ B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧
        CommonFar B B.threshold ∧ ∀ a, (B.test a).path = (A.test (index a)).path ∧
          lower a ≤ (B.test a).geometry.commonStart ∧ (B.test a).geometry.commonStart < time a ∧
          (B.test a).geometry.epsilon = W.maximumJoinEpsilon ∧ (B.test a).geometry.sidePower = V.power ∧
          (E a).lift = V.mark (B.test a).path.freeLog ∧ (B.test a).geometry.sideWeight ≤ side

/-- Serve the later request on the original free paths and the same
ordinary strip, with the common history of the ray service. -/
theorem WindowTrackedPath.samples_of_raysWithSide (T : WindowTrackedPath V near A O box) {gap : ℝ} (gap0 : 0 ≤ gap)
    {far : RateThreshold m} (common : CommonFar A far) (Y : RoomRays V.chart V.mark V.power W A O far gap)
    {side : ℝ} (sideBound : ∀ a, (Y.actual.test a).geometry.sideWeight ≤ side) :
    WindowRaySamplesWithSide V near W gap side A O box := by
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
  obtain ⟨B, E, tracked, angular, taylor, rates, data⟩ := Y.exists_windowTracked_withSide T.compact T.inside T.range T.slow point
    (fun a => (A.test (index a)).path) agrees startQ (fun a => T.whole (index a))
    fun a => (T.explicit (index a)).mono (oldCut a)
  refine ⟨B, E, tracked, angular, taylor, rates, fun a => ?_⟩
  obtain ⟨path, start, joins, power, lift, weight⟩ := data a
  refine ⟨path, ?_, ?_, joins, power, ?_, weight.trans_le (sideBound (point a))⟩
  · rw [start]
    exact starts a
  · rw [start]
    exact Y.before (point a)
  · rw [lift, Y.lifts (point a), path]

#print axioms WindowTrackedPath.samples_of_raysWithSide

end Hilbert16.CleanRoom.JointGrowth
