import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.EnteringNumericalTrials
import Hilbert16.CleanRoom.Calculus.EnteringReadyWindows
import Hilbert16.CleanRoom.Calculus.EnteringRejoinReady
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedPreparation
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedTrials
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackTwoPath
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPlaces
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.GoodPhase
/-! # Rejoined old trials through all ready entering points

The consecutive floor of the old trials follows from the reference
paths and bounded backgrounds. The trials can then be rejoined strictly
after a ready preparation column, with a prescribed reserve remaining
before the complex read. Source: `02-flags.tex:288–336,389–419,581–697`;
`03-separation.tex:91–124,149–172`; `04-calculus.tex:46–77,101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {W : PacketRequest m n k b}
  {ι κ : Type} {A : ControlledPacketTests F b₁ R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {near : Set (ComplexSpace n)} {order : ℕ} {X : FrameTrials C near order A}
  {pick : κ → ι}

/-- The consecutive floor of the reference is inherited by a family
with the same free logs and bounded real backgrounds on its worked ray. -/
theorem exists_floor_of_ready_starts {actual : ControlledPacketTests F b W κ}
    (start : κ → ℝ) (sameLog : ∀ a, (actual.test a).path.freeLog = (A.test (pick a)).path.freeLog)
    (started : ∀ a, start a ≤ (actual.test a).geometry.commonStart)
    (shape : LeftSlack.BlockShape F) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ a, (A.test (pick a)).workingAnchor - R.backstep < start a →
        gate.Ready (A.test (pick a)).path (start a) →
        ∀ t, (actual.test a).geometry.commonStart < t →
          (LeftSlack.consecutiveFloor m).Ready (actual.test a).path t := by
  have realA (a : κ) (t : ℝ) (j : Fin m) (past : (A.test (pick a)).geometry.commonStart < t) :
      |(A.test (pick a)).path.referenceBackground t j| ≤ max A.commonBound actual.commonBound := by
    rw [(A.test (pick a)).geometry_backstep] at past
    have h := reference_jet_le A (pick a) past j (a := 0) (Nat.zero_le _)
    change ‖((A.test (pick a)).path.referenceBackground t j : ℂ)‖ ≤ A.commonBound at h
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have realS (a : κ) (t : ℝ) (j : Fin m) (past : (actual.test a).geometry.commonStart < t) :
      |(actual.test a).path.referenceBackground t j| ≤ max A.commonBound actual.commonBound := by
    rw [(actual.test a).geometry_backstep] at past
    have h := reference_jet_le actual a past j (a := 0) (Nat.zero_le _)
    change ‖((actual.test a).path.referenceBackground t j : ℂ)‖ ≤ actual.commonBound at h
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (le_max_right _ _)
  obtain ⟨floorGate, floorCommon, oldFloor⟩ := LeftSlack.far_reads (A := A.reindex pick)
    (A' := actual) shape sameLog realA realS (LeftSlack.consecutiveFloor m) LeftSlack.consecutiveFloor_rateGap
  obtain ⟨gate, common, ray⟩ := CommonFar.exists_readyRay A (far := floorGate) floorCommon
  refine ⟨gate, common, fun a past ready t after => ?_⟩
  have later := (started a).trans after.le
  have sourcePast : (A.test (pick a)).geometry.commonStart < t :=
    ((A.test (pick a)).geometry_backstep.trans_lt past).trans_le later
  exact oldFloor a t sourcePast after (ray (pick a) _ past ready t later)

theorem FrameServing.exists_floor_of_ready_starts (S : FrameServing C mark power W (X.reindex pick))
    (shape : LeftSlack.BlockShape F) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ a, (A.test (pick a)).workingAnchor - R.backstep < X.start (pick a) →
        gate.Ready (A.test (pick a)).path (X.start (pick a)) →
        ∀ t, (S.actual.test a).geometry.commonStart < t →
          (LeftSlack.consecutiveFloor m).Ready (S.actual.test a).path t :=
  Hilbert16.CleanRoom.exists_floor_of_ready_starts (fun a => X.start (pick a)) S.free_log S.started shape

/-- Rejoin a family at a prescribed reserve before each complex
column. The angular geometry is built only after a common numerical gate. -/
theorem exists_rejoin_at_columns (actual : ControlledPacketTests F b W κ) (angular : actual.InAngularRooms)
    (rates : CommonFar actual actual.threshold) (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts actual)
    (point : κ → ℝ) (p : Fin m) {ε span : ℝ} (ε0 : 0 < ε) (span0 : 0 ≤ span)
    (angle : ∀ i, 4 * ε ≤ (actual.test i).geometry.epsilon p) :
    ∃ gate : RateThreshold m, CommonFar actual gate ∧
      ∀ (ν : Type) (index : ν → κ),
        (∀ i, (actual.test (index i)).geometry.commonStart + span + 5 < point (index i) ∧
          gate.Ready (actual.test (index i)).path (point (index i))) →
        ∃ D : RejoinedTrialData (actual.reindex index), D.family.InAngularRooms ∧
          ∀ i, (D.geometry i).commonStart = point (index i) - span ∧
            (D.geometry i).epsilon p = ε ∧
            ∀ sign t, (D.geometry i).commonStart < t →
              ((D.geometry i).room sign p).collarWidth t = ε / (4 * ((actual.test (index i)).path.rate p t) ^ 2) := by
  obtain ⟨prepareGate, commonPrepare, U, prepare⟩ := controlledFamily_rejoin_ready actual angular rates p ε0
  obtain ⟨clock, commonClock, readClock⟩ := exists_commonFar_clock actual U
  let both : RateThreshold m := ⟨prepareGate.comparisons ++ clock.comparisons⟩
  obtain ⟨gate, commonGate, live⟩ := controlledFamily_ready_entering_window actual shape floor
    (show 0 ≤ span + 2 by positivity) (H := both) (commonPrepare.append commonClock)
  refine ⟨gate, commonGate, fun ν index paid => ?_⟩
  let pre (i : ν) := point (index i) - (span + 2)
  let start (i : ν) := point (index i) - span
  have past (i : ν) : (actual.test (index i)).geometry.commonStart < pre i := by
    dsimp only [pre]
    linarith [(paid i).1]
  have data (i : ν) : U ≤ pre i ∧ prepareGate.Ready (actual.test (index i)).path (pre i) := by
    have reserve : (actual.test (index i)).geometry.commonStart + (span + 2) + 3 < point (index i) := by
      linarith [(paid i).1]
    have bothReady := live (index i) (point (index i)) reserve (paid i).2 (pre i) le_rfl
    obtain ⟨good, late⟩ := (RateThreshold.ready_append prepareGate clock).mp bothReady
    exact ⟨readClock (index i) (pre i) ((actual.test (index i)).geometry_backstep.symm.trans_lt (past i)) late, good⟩
  have payAt (i : ν) (t : ℝ) (later : pre i < t) :=
    prepare (index i) (pre i) (past i) (data i).1 (data i).2 t later.le
  have selected : (actual.reindex index).InAngularRooms := by
    obtain ⟨params, side, rooms⟩ := angular
    exact ⟨params, side, fun i => rooms (index i)⟩
  obtain ⟨D, rooms, found⟩ := exists_rejoined_trials_at_cuts (actual.reindex index) selected p ε0
    (fun i => angle (index i)) pre start (fun i => (past i).le)
    (fun i => by dsimp only [pre, start]; linarith)
    (fun i t ht => (payAt i t ht).1) (fun i t ht => (payAt i t ht).2.1)
    (fun i sign t ht => (payAt i t ht).2.2.1 sign) (fun i sign t ht => (payAt i t ht).2.2.2 sign)
  exact ⟨D, rooms, fun i => ⟨(found i).1, (found i).2.1, fun sign t ht =>
    (found i).2.2 sign t ((found i).1.symm.trans_lt ht)⟩⟩

/-- From one family of served trials with a reserve at their starts,
select the trials at a common numerical gate and rejoin them with the
requested angle and canonical collar. -/
theorem FrameServing.exists_entering_rejoin (S : FrameServing C mark power W (X.reindex pick))
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts S.actual) (p : Fin m)
    {ε span : ℝ} (ε0 : 0 < ε) (span0 : 0 ≤ span) (angle : 4 * ε ≤ W.maximumJoinEpsilon p) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ (ν : Type) (index : ν → κ),
        (∀ i, (S.actual.test (index i)).geometry.commonStart + span + 5 < (X.point (pick (index i))).re ∧
          gate.Ready (A.test (pick (index i))).path (X.point (pick (index i))).re) →
        ∃ D : RejoinedTrialData (S.rateGapOnly.reindex index).actual, D.family.InAngularRooms ∧
          ∀ i, (D.geometry i).commonStart = (X.point (pick (index i))).re - span ∧
            (D.geometry i).epsilon p = ε ∧
            ∀ sign t, (D.geometry i).commonStart < t →
              ((D.geometry i).room sign p).collarWidth t = ε / (4 * ((S.actual.test (index i)).path.rate p t) ^ 2) := by
  let S₀ := S.rateGapOnly
  obtain ⟨gate, common, rejoin⟩ := exists_rejoin_at_columns S₀.actual S₀.angular S.rateGapOnly_rates shape floor
    (fun i => (X.point (pick i)).re) p ε0 span0 (fun i => by rw [S₀.joins i]; exact angle)
  refine ⟨gate, common, fun ν index paid => rejoin ν index (fun i => ?_)⟩
  exact ⟨(paid i).1, (S₀.ready_iff common (index i)).mpr (paid i).2⟩

#print axioms exists_floor_of_ready_starts
#print axioms exists_rejoin_at_columns
#print axioms FrameServing.exists_floor_of_ready_starts
#print axioms FrameServing.exists_entering_rejoin

end Hilbert16.CleanRoom
