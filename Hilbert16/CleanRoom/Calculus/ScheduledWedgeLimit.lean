import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringReadyWindows
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeBoundary
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeData
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFamily
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFinish
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSafe
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSmall
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.InnerLevels
/-! # The uniform comparison on the interior of all retained bands

Choose the left cut a fixed distance behind the point in question.
The delay includes one pair of backward windows and one logarithmic
box per inner contour. The numerical threshold can depend on the
word, its weight and the required accuracy.
Source: `03-separation.tex:435–499,1197–1209,1335–1374`,
`04-calculus.tex:34–77,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed} {p : Fin m}
  {w : List (ComplexDerivativeSlot (n + k))} {lead η : ℝ}

def wedgeDelay (m : ℕ) := wedgeSpan m + 4

theorem wedgeDelay_nonneg (m : ℕ) : 0 ≤ wedgeDelay m := by
  unfold wedgeDelay
  linarith [wedgeSpan_nonneg m]

set_option maxHeartbeats 3200000 in
theorem JetWeight.interiorFunction (W : JetWeight F p) (regime : PacketRegimeWitness C)
    (rates : CommonFar A A.threshold) (tests : O.family.test = A.test)
    {hard : FamilyControls m} (within : A.WithinWindowControls hard)
    (short : R.safeIntervalLength ≤ 1) (wide : 4 ≤ R.collarWindowConstant)
    (stop : LastJetAt (n := n) F w p)
    (empty : [] ∈ R.derivatives) (hw : w ∈ Q.derivatives) (words : Q.derivatives ⊆ R.derivatives)
    (labels : ∀ s (j : Fin m), (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (presence : ZeroPrefixPresence O) (lead0 : 0 ≤ lead)
    (gaps : ZeroPrefixGapsOn Q O (fun i z => lead ≤ familyLead A i z)) (tol : 0 < η) (unit : η ≤ 1) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i z, z ∈ innerGoodDomain (O.family.test i).geometry p →
        gate.Ready (A.test i).path z.re → lead + wedgeDelay m ≤ familyLead A i z →
        ∃ g, W.Near (O.evaluation i) w (z.re - wedgeSpan m) η g ∧ ‖g z‖ ≤ Real.exp 1 * (η + η) := by
  have angular : O.family.InAngularRooms :=
    ⟨hard.angles, within.hard.side, by rw [tests]; exact within.hard.rooms⟩
  obtain ⟨H, K, B, named, family⟩ := W.wedgeFamily regime O rates angular within.explicit short wide
    empty (words hw) labels coeff
  obtain ⟨J, common, correct⟩ := W.correct rates angular hw words empty labels coeff presence gaps tol
  obtain ⟨G, cg, edge⟩ := W.weightedLast stop presence gaps rates hw tol
  obtain ⟨N, cn, window⟩ := controlledFamily_ready_entering_window_of_explicit A
    (LeftSlack.blockShape_of_saturated regime.flag_saturated) within.explicit (wedgeSpan_nonneg m)
    ((named.append common).append cg)
  let L := rateGapLevelThreshold m (wedgeDepth (wedgePriceAt K B p.val) (η + η))
  refine ⟨⟨N.comparisons ++ L.comparisons⟩, cn.append (rateGapLevelThreshold_commonFar A _), ?_⟩
  intro i z hit ready late
  obtain ⟨rn, rl⟩ := (RateThreshold.ready_append N L).mp ready
  let a := z.re - wedgeSpan m
  unfold familyLead wedgeDelay at late
  have start : (A.test i).geometry.commonStart + wedgeSpan m + 3 < z.re := by
    rw [(A.test i).geometry_backstep]
    linarith
  have left : (A.test i).geometry.commonStart < a := by unfold a; linarith
  have past : (O.family.test i).geometry.commonStart < a := by rwa [tests]
  have after : lead ≤ a - ((A.test i).workingAnchor - R.backstep) := by unfold a; linarith
  have first (u) (hu : a ≤ u) := (RateThreshold.ready_append _ G).mp (window i z.re start rn u hu)
  have both (u) (hu : a ≤ u) := (RateThreshold.ready_append H J).mp (first u hu).1
  obtain ⟨g, hol, close⟩ := correct i a past after (fun u hu => (both u hu).2)
  have near : W.Near (O.evaluation i) w a η g := close
  obtain ⟨S, data⟩ := family i a left past (fun u hu => (both u hu).1) g hol
    (fun j hj v hv room below => (close j hj v hv room below).trans unit)
  refine ⟨g, near, data.small (add_pos tol tol) (near.boundary past ?_) hit (by unfold a; linarith)
    (rateGapLevelThreshold_log_ge ((O.ready_iff i L z.re).mpr rl) p)⟩
  intro s v fringe hv
  exact edge i s v fringe (first _ hv).2 (after.trans (sub_le_sub hv le_rfl))

#print axioms JetWeight.interiorFunction

end Hilbert16.CleanRoom.Route
