import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringReadyWindows
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledBandBackstep
import Hilbert16.CleanRoom.Calculus.ScheduledBandPropagation
import Hilbert16.CleanRoom.Calculus.ScheduledJetGap
import Hilbert16.CleanRoom.Calculus.ScheduledJetWeight
import Hilbert16.CleanRoom.Calculus.ScheduledLocalJets
import Hilbert16.CleanRoom.Calculus.ScheduledSideAxis
import Hilbert16.CleanRoom.Calculus.ScheduledSideCharge
import Hilbert16.CleanRoom.Calculus.ScheduledSideCost
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
import Hilbert16.CleanRoom.Calculus.ScheduledSideFamily
import Hilbert16.CleanRoom.Calculus.ScheduledSideGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSideThreshold
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFamily
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeLimit
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSmall
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Subexponential growth at the current good collar

The original, unweighted jet is estimated at the current level
using only the differentiated gaps of the earlier levels. The
delay is fixed before the cost fraction is prescribed.
Source: `03-separation.tex:435–499,799–899,1335–1374`,
`04-calculus.tex:34–77,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.Series
open JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed} {p : Fin m}
  {w : List (ComplexDerivativeSlot (n + k))} {lead η : ℝ}

set_option maxHeartbeats 3200000 in
theorem sideCollar (regime : PacketRegimeWitness C) (read : AtlasFarReads V.chart C.toPacketAtlas)
    (rates : CommonFar A A.threshold) (tests : O.family.test = A.test)
    {hard : FamilyControls m} (within : A.WithinWindowControls hard)
    (marks : ∀ i, (seed i).lift = V.mark (A.test i).path.freeLog)
    (short : R.safeIntervalLength ≤ 1) (wide : 4 ≤ R.collarWindowConstant)
    (empty : [] ∈ R.derivatives) (hw : w ∈ R.derivatives)
    (labels : ∀ s (j : Fin m), (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (coeff : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain)
    (presence : ZeroPrefixPresence O) (lead0 : 0 ≤ lead)
    (gaps : JetGapsBelow O w lead p.val) (tol : 0 < η) :
    ∃ (B : ℝ) (H : RateThreshold m), 0 < B ∧ CommonFar A H ∧
      ∀ i s z, z ∈ ((O.family.test i).geometry.room s p).collar →
        H.Ready (A.test i).path z.re → lead + wedgeDelay m ≤ familyLead A i z →
        ‖((O.evaluation i).raw s ⟨p.castSucc, 0⟩).jet w z‖ ≤
          B * Real.exp (η * (O.family.test i).path.joinCost p z.re) := by
  let W := JetWeight.ordinary F p
  have angular : O.family.InAngularRooms :=
    ⟨hard.angles, within.hard.side, by rw [tests]; exact within.hard.rooms⟩
  have tuned (i) : TunedFreeRules (O.family.test i).path := by
    rw [tests]
    exact (within.explicit i).tuned
  have mark (i) : (O.evaluation i).lift = V.mark (O.family.test i).path.freeLog := by
    refine (show (O.evaluation i).lift = (seed i).lift from funext fun s => funext fun j =>
      O.lifts i s j).trans ((marks i).trans ?_)
    rw [tests]
  obtain ⟨H, M, common, price, build⟩ := W.sideFamily regime rates angular within.explicit short wide
    empty hw labels coeff presence gaps
  obtain ⟨L, cl, pay⟩ := sideThreshold O.family angular p price tol
  obtain ⟨N, cn, window⟩ := controlledFamily_ready_entering_window_of_explicit A
    (LeftSlack.blockShape_of_saturated regime.flag_saturated) within.explicit (wedgeSpan_nonneg m) common
  obtain ⟨D, nonneg, term⟩ := terminalJet_bound C coeff w
  refine ⟨2 + D, ⟨N.comparisons ++ L.comparisons⟩, by positivity, cn.append cl, ?_⟩
  intro i s z hz ready late
  obtain ⟨rn, rl⟩ := (RateThreshold.ready_append N L).mp ready
  let T := O.family.test i
  let a := z.re - wedgeSpan m
  unfold familyLead wedgeDelay at late
  have start : (A.test i).geometry.commonStart + wedgeSpan m + 3 < z.re := by
    rw [(A.test i).geometry_backstep]
    linarith
  have left : (A.test i).geometry.commonStart < a := by unfold a; linarith
  have past : T.geometry.commonStart < a := by unfold T; rwa [tests]
  have after : lead ≤ a - ((A.test i).workingAnchor - R.backstep) := by unfold a; linarith
  obtain ⟨g, S, sc, hol, close, bound⟩ := build i a left past after (window i z.re start rn)
  have axis := sideAxis regime read tuned labels hw i (O.evaluation i) (mark i) coeff past hol close
  have before : a < z.re := by
    have length : 0 < 2 * bandDelay := by unfold bandDelay; linarith [bandSpan_pos]
    have big : 0 < wedgeSpan m := by
      unfold wedgeSpan
      have : 0 < bandDelay := by linarith
      positivity
    exact sub_lt_self _ big
  obtain ⟨sign, hit⟩ := collarSide (T := T) hz
  have small := (bound axis z hit (by unfold a; linarith)).trans
    (Real.exp_le_exp.mpr (pay i s z hz ((O.ready_iff i _ _).mpr rl) a S sc before))
  have near := close p le_rfl z before.le (by rw [sign]; exact hz.1) (fun h => (lt_irrefl _ h).elim)
  rw [sign, norm_sub_rev] at near
  simp only [W, JetWeight.error, JetWeight.ordinary, one_mul, jetError] at near
  have diff := (norm_le_norm_sub_add _ _).trans (add_le_add near small)
  have raw := (norm_le_norm_sub_add _ _).trans (add_le_add diff (term T s p z hz.1))
  have v0 : 0 ≤ T.path.joinCost p z.re :=
    div_nonneg (Real.exp_pos _).le (T.geometry.rates_positive s p z.re hz.1.1).le
  have one := Real.one_le_exp_iff.mpr (mul_nonneg tol.le v0)
  exact raw.trans (by linarith [mul_le_mul_of_nonneg_left one nonneg])

#print axioms sideCollar

end Hilbert16.CleanRoom.Route
