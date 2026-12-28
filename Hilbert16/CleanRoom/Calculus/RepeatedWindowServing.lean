import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.EnteringWindowStarts
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServingReference
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
/-! # The angular trial on a first serving

The same ordinary tests are served at the separately chosen angular
request. The earlier reference supplies both starts for that service.
Source: `04-calculus.tex:42–77,494–537,839–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {near near' : Set (ComplexSpace n)} {order jets : ℕ}
  {R W : PacketRequest m n k b} {n₀ : ℕ} {b₀ : Space n₀} {R₀ : PacketRequest m n₀ k b₀}
  {ι : Type} {A : ControlledPacketTests F b₀ R₀ ι} {X : WindowFrameTrials C near' order A}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {firstPower power side lead step span : ℝ}

/-- Reserve the angular read at the same points and with the same
ordinary strips. The second serving can use the first contours as
its reference contours. -/
theorem WindowFrameServing.exists_second_trials (S : WindowFrameServing C mark firstPower R X)
    {depth : RayDepth C} (service : WindowServesRoomsAt C mark order power near depth jets W side lead)
    (weight : side ≤ R.minimumSideWeight) (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder) (backstep : R.backstep ≤ W.backstep)
    (explicit : ∀ i, ExplicitPath (S.actual.test i).path ((S.actual.test i).workingAnchor - R.backstep))
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts S.actual) {inner : ℝ} (less : inner < power)
    (powerAt : ∀ i, (S.actual.test i).geometry.sidePower ≤ inner)
    (box : X.box ⊆ near) (oldRoom : X.box ⊆ W.ordinary.larger)
    (span0 : 0 < span) (step0 : 0 ≤ step) (stepLead : lead ≤ step)
    (earlier : ∀ i, (S.actual.test i).geometry.commonStart + (span + step) + 3 < (X.point i).re) :
    ∃ gate : RateThreshold m, CommonFar S.actual gate ∧
      ∃ (κ : Type) (pick : κ → ι) (Y : WindowFrameTrials C near' order (S.actual.reindex pick))
        (U : WindowFrameServing C mark power W Y),
        FloorAfterStarts U.actual ∧
        (∀ a, (U.actual.test a).geometry.commonStart = (X.point (pick a)).re - span) ∧
        (∀ a, Y.input a = X.input (pick a)) ∧
        (∀ a, Y.sign a = X.sign (pick a) ∧ Y.band a = X.band (pick a) ∧ Y.point a = X.point (pick a)) ∧
        (∀ i, gate.Ready (S.actual.test i).path (X.point i).re → i ∈ Set.range pick) := by
  let time (i : ι) := (X.point i).re - span
  have early (i : ι) : (S.actual.test i).workingAnchor - R.backstep < time i - step := by
    rw [← (S.actual.test i).geometry_backstep]
    dsimp [time]
    linarith [earlier i]
  have atStart (i : ι) : (S.actual.test i).workingAnchor - R.backstep ≤ time i :=
    (early i).le.trans (sub_le_self _ step0)
  have pastStrip (i : ι) : X.start i ≤ time i - step :=
    (S.started i).trans ((S.actual.test i).geometry_backstep.trans_le (early i).le)
  let Y := S.trials_on_actual time atStart (fun i => (pastStrip i).trans (sub_le_self _ step0))
    (fun i => sub_lt_self _ span0)
  have anchor (i : ι) : (S.actual.test i).path.anchor - W.backstep ≤ Y.start i :=
    (sub_le_sub (S.actual.test i).working_anchor_after_tuning backstep).trans (atStart i)
  have slow : Y.tests.SlowAbout (fun i => (S.actual.test i).path.anchor) (fun i => Y.start i - step) := by
    have anchors : (fun i => (S.actual.test i).path.anchor) = fun i => (A.test i).path.anchor :=
      funext S.anchor
    rw [anchors]
    exact X.slow.later pastStrip
  have ordinary (i : ι) (t : ℝ) (past : Y.start i - step < t) :
      freePathInput (S.actual.test i).path (Y.tests.reference i) t ∈ C.realDomain := by
    change freePathInput (S.actual.test i).path (X.tests.reference i) t ∈ _
    rw [S.reference_input_eq]
    exact (S.references i t ((early i).trans past)).1
  obtain ⟨H, common, κ, pick, U, hasFloor, starts, _, cover⟩ :=
    WindowServesRoomsAt.entering_frames_atAnchor (A := S.actual) service weight joins jet taylor S.angular explicit shape floor (inner := inner) less
      powerAt Y box oldRoom anchor span0.le step0 stepLead (fun _ => rfl) slow ordinary
  refine ⟨H, common, κ, pick, Y.reindex pick, U, hasFloor, starts, ?_, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
  · intro a
    exact S.trials_on_actual_input time atStart _ _ (pick a)
  · intro i ready
    exact cover i (earlier i) ready

#print axioms WindowFrameServing.exists_second_trials

end Hilbert16.CleanRoom
