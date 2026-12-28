import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.SolvedTrimmedWindows
import Hilbert16.CleanRoom.Calculus.SolvedWindowCleanupTransfer
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowCommonReservedCleanedSteps
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The common earlier admission on a recorded sheet -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {Q : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b Q ι}
  {W plan ask : PacketRequest m (n + q) k (Fin.append b u)} {N : ℕ}
  {K : PacketCore Tag F (n + q) (Fin.append b u)} {D : PacketData K} {supply : RoomComplexPathSupply K D}
  {near near' : Set (ComplexSpace (n + q))} {order jets d : ℕ}
  {reserve : ℝ} {reserve0 : 0 ≤ reserve} {power side lead step span : ℝ}

/-- Read the native cleaned steps through the higher-order earlier
serving on the same marked inputs as the shorter sheet. -/
theorem WindowSheetService.cleanedWindowSteps_of_common_datum_reserve (Y : WindowSheetService G V mark branch J ρ W A N)
    {Q' : PacketRequest m n k b} {E : ControlledPacketTests F b Q' Y.Index}
    {X : WindowFrameTrials V.chart near' order E}
    {longRequest : PacketRequest m (n + q) k (Fin.append b u)}
    (long : WindowFrameServing V.chart V.mark V.power longRequest X)
    (short : WindowFrameServing V.chart V.mark V.power W X) (fit : W.Refines longRequest)
    (literal : ∀ i, short.actual.test i = (long.actual.test i).weaken fit)
    (shortTests : ∀ i, short.actual.test i = Y.serving.actual.test i)
    (threshold : short.actual.threshold = Y.serving.actual.threshold)
    (points : ∀ i, X.sign i = Y.trials.sign i ∧ X.band i = Y.trials.band i ∧ X.point i = Y.trials.point i)
    (cuts : ∀ i, (long.actual.test i).geometry.commonStart = (Y.serving.actual.test i).geometry.commonStart - reserve)
    {replyLead padding : ℝ} {depth : RayDepth V.chart}
    (padding0 : 0 ≤ padding) (enoughForDatum : D.familyReserve plan ≤ padding)
    (service : WindowServesRoomsAt V.chart V.mark order power near depth jets
      ((D.plan plan).working.familyAdmission padding padding0) side lead)
    (weight : side ≤ longRequest.minimumSideWeight) (joins : ∀ j, 4 * longRequest.maximumJoinEpsilon j ≤ (D.plan plan).working.maximumJoinEpsilon j)
    (jet : jets ≤ longRequest.jetOrder) (taylor : jets ≤ longRequest.taylorOrder)
    (back : longRequest.backstep ≤ ((D.plan plan).working.familyAdmission padding padding0).backstep)
    (explicit : ∀ i, ExplicitPath (long.actual.test i).path ((long.actual.test i).workingAnchor - longRequest.backstep))
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts long.actual) (less : V.power < power)
    (box : X.box ⊆ near) (oldRoom : X.box ⊆ (D.plan plan).working.ordinary.larger)
    (step0 : 0 ≤ step) (stepLead : lead ≤ step) (leadSpan : replyLead < span) (span0 : 0 < span)
    (enough : span + padding + step + 3 ≤ reserve)
    (reply : RepliesAfterUsing .bounded D supply V.mark plan ask (sourceCleanupCut K ask) replyLead)
    (full : FullForwardData D)
    (carried : ∀ {κ : Type} (U : ControlledPacketTests F (Fin.append b u)
        ((D.plan plan).working.familyAdmission (D.familyReserve plan) (D.familyReserve_nonnegative plan)) κ),
      ChartCarries V.chart power U → D.carrier.Carries U)
    (background : K.background = V.chart.background) (logarithm : K.logarithm = V.chart.logarithm)
    (words : ∀ w : List (ComplexDerivativeSlot (n + q + k)), w.length ≤ d → w ∈ ask.derivatives) :
    Y.CleanedWindowSteps K.toPacketAtlas ask.transitions d := by
  have before (i : Y.Index) : (long.actual.test i).geometry.commonStart + (span + padding + step) + 3 < (X.point i).re := by
    rw [cuts i, (points i).2.2]
    linarith [Y.serving.before i]
  have paid := exists_cleaned_steps_at_common_datum_reserve long short fit literal padding0 enoughForDatum service
    weight joins jet taylor back explicit
    shape floor less (fun i => (long.side_power i).le) box oldRoom step0 stepLead leadSpan span0 before
    reply full carried background logarithm words
  obtain ⟨H, M, _, common, steps⟩ := paid
  refine Y.cleanedWindowSteps_of_same_tests (E := short.actual) shortTests threshold
    (owner := fun i => (X.sign i, X.band i)) (marks := fun i => (short.seed i).lift)
    (funext fun i => (points i).2.2)
    (funext fun i => Prod.ext (points i).1 (points i).2.1) ?_ K.toPacketAtlas ask.transitions d
    ⟨H, M, common, ?_⟩
  · funext i
    have logs : (long.actual.test i).path.freeLog = (Y.serving.actual.test i).path.freeLog := by
      rw [← shortTests i, literal]
      rfl
    have atPath : (short.seed i).lift = V.mark (long.actual.test i).path.freeLog :=
      (short.lifts i).trans (congrArg V.mark (long.free_log i).symm)
    exact atPath.trans (congrArg V.mark (logs.trans (Y.serving.free_log i)))
  · simpa only [V.logarithm] using steps

#print axioms WindowSheetService.cleanedWindowSteps_of_common_datum_reserve

end Hilbert16.CleanRoom.Series
