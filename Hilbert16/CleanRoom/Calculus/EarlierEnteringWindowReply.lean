import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.EarlierEnteringTrialReply
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringTrialReply
import Hilbert16.CleanRoom.Calculus.EnteringWindowReads
import Hilbert16.CleanRoom.Calculus.EnteringWindowReply
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The old joint reply on the corrected window trials

One reply to the old list controls both the normal and the entering
reads on the rejoined strips. Its safe real input is the prescribed
graph input, and the complex read uses the old chart's marks.
Source: `03-separation.tex:91–112,149–172`;
`04-calculus.tex:101–127,223–241,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {C : PacketCore Tag F (n + q) (Fin.append b u)} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (law : ListAnswers V L g)
  {a : law.Answer} {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace (n + q))}
  {order : ℕ} {X : WindowFrameTrials V.chart near order A}

/-- The higher-order sweep reads the earlier free paths of the same
trial, with its old reply at the literal working request. -/
theorem exists_old_safe_reply_on_rejoined_windows_withEarlier
    (S : WindowFrameServing V.chart mark power (law.working a).controls X) (D : RejoinedTrialData S.actual)
    (angular : D.family.InAngularRooms) (carried : V.carrier.Carries S.actual)
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts S.actual)
    {w : ℕ} (index : Fin (w + 1) → Fin v) (on : law.On a (range index)) {δ : ℝ} (δ0 : 0 < δ)
    {n₀ : ℕ} {b₀ : Space n₀} {Q₀ : PacketRequest m n₀ k b₀} {ω : Type}
    (B : ControlledPacketTests F b₀ Q₀ ω) (select : ι → ω)
    (sweepPath : ∀ i, (B.test (select i)).path = (S.actual.test i).path)
    (sweepStart : ∀ i, (B.test (select i)).geometry.commonStart ≤ (S.actual.test i).geometry.commonStart)
    (jet : (law.good a).sweeps.order ≤ Q₀.jetOrder)
    (taylor : (law.good a).sweeps.order ≤ Q₀.taylorOrder)
    (tuned : ∀ i, TunedFreeRules (B.test i).path)
    (box : X.box ⊆ (law.good a).sweeps.near)
    {branch : Space (n + k) → Space q}
    (reply : law.RepliesOnTrials a D.family :=
      fun {_} index on seed lifts δ positive =>
        law.reply a index on ι D.family angular (D.carries V.carrier carried) seed lifts δ positive) :
    ∃ J : OwnEstimates ((law.working a).select index) D.family (fun e => L (index e)),
      (∀ e i, (J.evaluation e i).lift = mark (A.test i).path.freeLog) ∧
      (∀ e Q, Q.Refines ((law.working a).member (index e)) →
        PacketLabelGrowth (D.family.withItems ((law.working a).items (index e))) (J.evaluation e) Q (g (index e) Q)) ∧
      ∃ gate : RateThreshold m, CommonFar A gate ∧
        ∀ i (t : ℝ), (D.geometry i).commonStart + 3 * (law.working a).controls.safeIntervalLength + 3 < (X.point i).re →
          |t - (X.point i).re| ≤ (law.working a).controls.safeIntervalLength →
          gate.Ready (A.test i).path (X.point i).re →
          X.tests.reference i t = compositeOldReference (A.test i) branch t →
          realOrdinaryGraphInput (packetRealSourcePath (A.test i) t) (branch (packetRealSourcePath (A.test i) t)) ∈
            (law.good a).sets δ none →
          ∀ e, SafeColumn (J.evaluation e i) (J.bounds e).threshold (J.bounds e).constant t ∧
            ((D.family.test i).workingAnchor - (law.working a).controls.backstep ≤ (X.point i).re ∧
              (J.bounds e).threshold.Ready (D.family.test i).path (X.point i).re) := by
  obtain ⟨J, lifts, growth, gate, common, read⟩ :=
    exists_old_safe_reply_on_rejoined_strips_withEarlier law D X.tests X.point X.box_compact X.range S.ordinary S.references
      S.seed angular carried shape floor index on δ0 B select sweepPath sweepStart jet taylor tuned box reply
  refine ⟨J, fun e i => (lifts e i).trans (S.lifts i), growth, gate, common, fun i t start near ready matched good => ?_⟩
  exact read i t start near ((S.ready_iff common i).mpr ready) ((S.rejoined_real_input D i t matched).symm ▸ good)


#print axioms exists_old_safe_reply_on_rejoined_windows_withEarlier

end Hilbert16.CleanRoom.Series
