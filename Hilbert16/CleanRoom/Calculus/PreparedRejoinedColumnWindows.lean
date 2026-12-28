import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ColumnLaw
import Hilbert16.CleanRoom.Calculus.EarlierEnteringTrialReply
import Hilbert16.CleanRoom.Calculus.EarlierRejoinedWindows
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedRejoinedColumnReply
import Hilbert16.CleanRoom.Calculus.RejoinedTrialReadingCut
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared paired column windows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
  Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} (law : PreparedListAnswerData V L g)
  {a : law.Answer} {ι : Type} {reserve : ℝ} {reserve0 : 0 ≤ reserve}

/-- The prepared paired strips read the actual earlier rejoined family,
then its literal working cut. A detuned real column of the selected
sweeps supplies the needed window on the same tests and frame marks.
Source: `03-separation.tex:91–124,149–172`; `04-calculus.tex:42–77,101–127,223–241,1077–1086`. -/
theorem exists_old_safe_windows_on_preparedRejoin (short : law.ShortWindows)
    {A : ControlledPacketTests F b (replyReferenceRequest (law.working a).controls reserve reserve0) ι}
    (D : RejoinedTrialData A) (enough : law.reserve a ≤ reserve)
    (angular : D.family.InAngularRooms) (carried : V.carrier.Carries A)
    {w : ℕ} (index : Fin (w + 1) → Fin v) (on : law.On a (range index))
    (O : StripTests n b ι) (point : ι → ℂ) {compactBox : Set (ComplexSpace n)}
    (compact : IsCompact compactBox) (stripRange : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) compactBox)
    (ordinary : ∀ i, (A.test i).ordinary = O.test (law.working a).controls.jetOrder i)
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts A)
    {n₀ : ℕ} {b₀ : Space n₀} {Q : PacketRequest m n₀ k b₀} {κ : Type}
    (B : ControlledPacketTests F b₀ Q κ) (select : ι → κ)
    (paths : ∀ i, (B.test (select i)).path = (A.test i).path)
    (starts : ∀ i, (B.test (select i)).geometry.commonStart ≤ (A.test i).geometry.commonStart)
    (jet : (law.good a).sweeps.order ≤ Q.jetOrder) (taylor : (law.good a).sweeps.order ≤ Q.taylorOrder)
    (tuned : ∀ i, TunedFreeRules (B.test i).path) (box : compactBox ⊆ (law.good a).sweeps.near)
    {δ : ℝ} (δ0 : 0 < δ) :
    let fit := refines_replyReference (law.working a).controls reserve0
    let W := (law.working a).controls
    let work := A.weaken fit rfl
    let read := D.readingCut (reserve0 := reserve0) fit
    let family := read.family
    ∀ (references : FrameReferences V.chart work) (seed : ∀ i, PacketFlagEvaluation V.chart (work.test i)),
      ∃ J : OwnEstimates ((law.working a).select index) family (fun e => L (index e)),
        (∀ e i, (J.evaluation e i).lift = (seed i).lift) ∧
        (∀ e Q, Q.Refines ((law.working a).member (index e)) →
          PacketLabelGrowth (family.withItems ((law.working a).items (index e))) (J.evaluation e) Q (g (index e) Q)) ∧
        ∃ gate : RateThreshold m, CommonFar family gate ∧
          ∀ i (u : ℝ), (read.geometry i).commonStart + 3 * W.safeIntervalLength + 3 < (point i).re →
            |u - (point i).re| ≤ W.safeIntervalLength →
            gate.Ready (family.test i).path (point i).re →
            packetRealSourcePath (family.test i) u ∈ (law.good a).sets δ none →
            ∀ e, SafeColumn (J.evaluation e i) (J.bounds e).threshold (J.bounds e).constant u ∧
              ((family.test i).workingAnchor - W.backstep ≤ (point i).re ∧
                (J.bounds e).threshold.Ready (family.test i).path (point i).re) := by
  let W := (law.working a).controls
  let fit := refines_replyReference W reserve0
  let work := A.weaken fit rfl
  let read := D.readingCut (reserve0 := reserve0) fit
  dsimp only
  intro references seed
  obtain ⟨J, lifts, growth, replyGate, commonReply, answerReady, safe⟩ :=
    exists_old_safe_reply_on_preparedRejoin law short D enough angular carried index on
      V.background V.logarithm seed (half_pos δ0)
  have oldStart (i : ι) : (A.test i).geometry.commonStart ≤ (work.test i).geometry.commonStart :=
    (A.test i).commonStart_le_weakenCut fit
  have workFloor : FloorAfterStarts work := fun i r later => floor i r ((oldStart i).trans_lt later)
  obtain ⟨sweepGate, commonSweep, windows⟩ := read.goodWindows_withEarlier O compact stripRange
    ordinary references (law.good a) δ0 B select paths (fun i => (starts i).trans (oldStart i)) jet taylor tuned box
  have width : W.safeIntervalLength / 3 ≤ W.safeIntervalLength := by
    linarith [W.safeIntervalLength_positive]
  obtain ⟨gate, common, answer⟩ := readEarlierSafeWindows read point shape workFloor (law.good a)
    (fun e => (J.bounds e).threshold) J.threshold J.bounds_ready
    (fun e i u => SafeColumn (J.evaluation e i) (J.bounds e).threshold (J.bounds e).constant u)
    replyGate commonReply answerReady
    (fun e i u after ready good => safe e i u after ready
      (good.times_mono fun t ht => ⟨(sub_le_sub_left width u).trans ht.1, by linarith [ht.2]⟩))
    sweepGate commonSweep windows
  exact ⟨J, lifts, growth, gate, common, answer⟩

#print axioms exists_old_safe_windows_on_preparedRejoin

end Hilbert16.CleanRoom.Series
