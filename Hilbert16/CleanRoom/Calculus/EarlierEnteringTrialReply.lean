import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EarlierRejoinedWindows
import Hilbert16.CleanRoom.Calculus.EnteringOldReply
import Hilbert16.CleanRoom.Calculus.EnteringReadyWindows
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedWindows
import Hilbert16.CleanRoom.Calculus.EnteringTrialReply
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.PaidEnteringOldReply
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.SolvedThresholds
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPlaces
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The old safe bounds on rejoined frame trials

The old list gives one reply on the rejoined family. Its far thresholds
hold at the trial's complex column and on the whole real sweep window.
A matched safe real input then pays the entering estimate at the complex
point. Source: `03-separation.tex:91–112,149–172`;
`04-calculus.tex:95–127,223–241,1077–1086`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n n₁ k v : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} (law : ListAnswers V L g)
  {a : law.Answer} {R : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ}
  {X : FrameTrials V.chart near order A}

/-- Join the safe-column and real-sweep gates on a rejoined family. The
reply may be read from any carried earlier cut that produces these
bounds. Source: `03-separation.tex:91–124,149–172`; `04-calculus.tex:101–127`. -/
theorem readEarlierSafeWindows
    {W : PacketRequest m n k b} {ι₀ : Type} {old : ControlledPacketTests F b W ι₀}
    (D : RejoinedTrialData old) (point : ι₀ → ℂ) (shape : LeftSlack.BlockShape F)
    (floor : FloorAfterStarts old) (sweeps : GoodSweeps C) {δ : ℝ}
    {v₀ : ℕ} (levels : Fin v₀ → RateThreshold m) (Hjoint : RateThreshold m)
    (boundReady : ∀ e i u, Hjoint.Ready (D.family.test i).path u → (levels e).Ready (D.family.test i).path u)
    (columnSafe : Fin v₀ → ι₀ → ℝ → Prop)
    (replyGate : RateThreshold m) (commonReply : CommonFar D.family replyGate)
    (answerReady : ∀ i z, ForwardTarget D.family replyGate i z → Hjoint.Ready (D.family.test i).path z.re)
    (safe : ∀ e i (u : ℝ), (D.family.test i).geometry.commonStart < u → ForwardTarget D.family replyGate i u →
      GoodWindows (D.family.test i) W.collarWindowConstant
        (Icc (u - W.safeIntervalLength) (u + W.safeIntervalLength))
        (packetRealSourcePath (D.family.test i)) (sweeps.sets (δ / 2)) u → columnSafe e i u)
    (sweepGate : RateThreshold m) (commonSweep : CommonFar D.family sweepGate)
    (windows : ∀ i (u : ℝ),
      (D.geometry i).commonStart < u - 2 * W.safeIntervalLength →
      (∀ t ∈ Icc (u - 2 * W.safeIntervalLength) (u + 2 * W.safeIntervalLength),
        sweepGate.Ready (D.family.test i).path t) →
      (∀ t ∈ Icc (u - W.safeIntervalLength) (u + W.safeIntervalLength), (D.geometry i).error.value t ≤ 1) →
      packetRealSourcePath (D.family.test i) u ∈ sweeps.sets δ none →
      GoodWindows (D.family.test i) W.collarWindowConstant
        (Icc (u - W.safeIntervalLength) (u + W.safeIntervalLength))
        (packetRealSourcePath (D.family.test i)) (sweeps.sets (δ / 2)) u) :
    ∃ gate : RateThreshold m, CommonFar D.family gate ∧
      ∀ i (u : ℝ), (D.geometry i).commonStart + 3 * W.safeIntervalLength + 3 < (point i).re →
        |u - (point i).re| ≤ W.safeIntervalLength →
        gate.Ready (D.family.test i).path (point i).re →
        packetRealSourcePath (D.family.test i) u ∈ sweeps.sets δ none →
        ∀ e, columnSafe e i u ∧ ((D.family.test i).workingAnchor - W.backstep ≤ (point i).re ∧
          (levels e).Ready (D.family.test i).path (point i).re) := by
  let len := W.safeIntervalLength
  have len0 : 0 < len := W.safeIntervalLength_positive
  have floorD : FloorAfterStarts D.family := fun i t past => by
    apply floor i t
    rw [(old.test i).geometry_backstep]
    exact (sub_le_sub_right (D.later i) W.backstep).trans_lt ((D.start i).symm.trans_lt past)
  obtain ⟨U, small⟩ := eventually_atTop.mp
    (D.family.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨clock, commonClock, clockReady⟩ := exists_commonFar_clock D.family U
  let rates := rateGapPart D.family.threshold
  let H : RateThreshold m := ⟨replyGate.comparisons ++ (sweepGate.comparisons ++ (rates.comparisons ++ clock.comparisons))⟩
  have common : CommonFar D.family H :=
    commonReply.append (commonSweep.append ((commonFar_rateGapPart D.family D.family.threshold).append commonClock))
  obtain ⟨gate, commonGate, live⟩ := controlledFamily_ready_entering_window D.family shape floorD
    (show 0 ≤ 3 * len by positivity) common
  refine ⟨gate, commonGate, fun i u start distance ready good e => ?_⟩
  let z := point i
  have near' := abs_le.mp distance
  have gates (t : ℝ) (tNear : z.re - 3 * len ≤ t) :=
    live i z.re start ready t tNear
  have haveH (t : ℝ) (tNear : z.re - 3 * len ≤ t) :
      replyGate.Ready (D.family.test i).path t ∧ sweepGate.Ready (D.family.test i).path t ∧
        RateReady D.family.threshold (D.family.test i).path t ∧ clock.Ready (D.family.test i).path t := by
    obtain ⟨h₁, h₂⟩ := (RateThreshold.ready_append replyGate _).mp (gates t tNear)
    obtain ⟨h₂, h₃⟩ := (RateThreshold.ready_append sweepGate _).mp h₂
    obtain ⟨h₃, h₄⟩ := (RateThreshold.ready_append rates clock).mp h₃
    exact ⟨h₁, h₂, rateGapPart_ready h₃, h₄⟩
  have past (t : ℝ) (tNear : z.re - 3 * len ≤ t) : (D.family.test i).workingAnchor - W.backstep < t := by
    rw [← (D.family.test i).geometry_backstep]
    change (D.geometry i).commonStart < t
    linarith
  have target (t : ℝ) (tNear : z.re - 3 * len ≤ t) : ForwardTarget D.family replyGate i (t : ℂ) := by
    rw [ForwardTarget, Complex.ofReal_re]
    exact ⟨(past t tNear).le, (haveH t tNear).2.2.1, (haveH t tNear).1⟩
  have enter := windows i u (by linarith) (fun t ht => (haveH t (by linarith [ht.1])).2.1) (fun t ht => by
    have tNear : z.re - 3 * len ≤ t := by linarith [ht.1]
    have err := D.family.geometry_error_bound i t (past t tNear).le
    exact err.trans (small t (clockReady i t (past t tNear) (haveH t tNear).2.2.2)).le) good
  have safeU := safe e i u (by change (D.geometry i).commonStart < u; linarith) (target u (by linarith)) enter
  have zv : z.re - 3 * len ≤ z.re := by linarith
  have atZ : ForwardTarget D.family replyGate i z :=
    ⟨(past z.re zv).le, (haveH z.re zv).2.2.1, (haveH z.re zv).1⟩
  exact ⟨safeU, atZ.1, boundReady e i z.re (answerReady i z atZ)⟩

/-- At the rejoined strips the high-order sweep can read a longer
trial on the same free paths, while the old list receives its original
working request. -/
theorem exists_old_safe_reply_on_rejoined_strips_withEarlier
    {old : ControlledPacketTests F b (law.working a).controls ι} (D : RejoinedTrialData old)
    (O : StripTests n b ι) (point : ι → ℂ) {compactBox : Set (ComplexSpace n)}
    (compact : IsCompact compactBox) (stripRange : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) compactBox)
    (ordinary : ∀ i, (old.test i).ordinary = O.test (law.working a).controls.jetOrder i)
    (references : FrameReferences V.chart old)
    (seed : ∀ i, PacketFlagEvaluation V.chart (old.test i))
    (angular : D.family.InAngularRooms) (carried : V.carrier.Carries old)
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts old)
    {w : ℕ} (index : Fin (w + 1) → Fin v) (on : law.On a (range index)) {δ : ℝ} (δ0 : 0 < δ)
    {n₀ : ℕ} {b₀ : Space n₀} {Q : PacketRequest m n₀ k b₀} {κ : Type}
    (B : ControlledPacketTests F b₀ Q κ) (select : ι → κ)
    (paths : ∀ i, (B.test (select i)).path = (old.test i).path)
    (starts : ∀ i, (B.test (select i)).geometry.commonStart ≤ (old.test i).geometry.commonStart)
    (jet : (law.good a).sweeps.order ≤ Q.jetOrder)
    (taylor : (law.good a).sweeps.order ≤ Q.taylorOrder)
    (tuned : ∀ i, TunedFreeRules (B.test i).path)
    (box : compactBox ⊆ (law.good a).sweeps.near)
    (reply : law.RepliesOnTrials a D.family :=
      fun {_} index on seed lifts δ positive =>
        law.reply a index on ι D.family angular (D.carries V.carrier carried) seed lifts δ positive) :
    ∃ J : OwnEstimates ((law.working a).select index) D.family (fun e => L (index e)),
      (∀ e i, (J.evaluation e i).lift = (seed i).lift) ∧
      (∀ e Q, Q.Refines ((law.working a).member (index e)) →
        PacketLabelGrowth (D.family.withItems ((law.working a).items (index e))) (J.evaluation e) Q (g (index e) Q)) ∧
      ∃ gate : RateThreshold m, CommonFar D.family gate ∧
        ∀ i (u : ℝ), (D.geometry i).commonStart + 3 * (law.working a).controls.safeIntervalLength + 3 < (point i).re →
          |u - (point i).re| ≤ (law.working a).controls.safeIntervalLength →
          gate.Ready (D.family.test i).path (point i).re →
          packetRealSourcePath (D.family.test i) u ∈ (law.good a).sets δ none →
          ∀ e, SafeColumn (J.evaluation e i) (J.bounds e).threshold (J.bounds e).constant u ∧
            ((D.family.test i).workingAnchor - (law.working a).controls.backstep ≤ (point i).re ∧
              (J.bounds e).threshold.Ready (D.family.test i).path (point i).re) := by
  obtain ⟨J, lifts, growth, replyGate, commonReply, answerReady, safe⟩ :=
    exists_old_safe_reply_on_rejoined_trials_withPaidAnswer law D angular carried index on V.background V.logarithm seed (half_pos δ0) reply
  obtain ⟨sweepGate, commonSweep, windows⟩ := D.goodWindows_withEarlier O compact stripRange
    ordinary references (law.good a) δ0 B select paths starts jet taylor tuned box
  obtain ⟨gate, common, read⟩ := readEarlierSafeWindows D point shape floor (law.good a)
    (fun e => (J.bounds e).threshold) J.threshold J.bounds_ready
    (fun e i u => SafeColumn (J.evaluation e i) (J.bounds e).threshold (J.bounds e).constant u)
    replyGate commonReply answerReady safe sweepGate commonSweep windows
  exact ⟨J, lifts, growth, gate, common, read⟩

#print axioms readEarlierSafeWindows

#print axioms exists_old_safe_reply_on_rejoined_strips_withEarlier

end Hilbert16.CleanRoom.Series
