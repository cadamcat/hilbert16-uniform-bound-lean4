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
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildResponse
import Hilbert16.CleanRoom.Calculus.ScheduledPrimaryCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledSecondChildren
import Hilbert16.CleanRoom.Calculus.ScheduledTrialNegative
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowSheetCommonReserveCleanup
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The second trial bound at the primary sheet marks

The primary sheet and its earlier representative agree at every
selected trial. The trial on the higher order family therefore
pays the negative jets with the original next-band determination.
Source: `03-separation.tex:91–147`, `04-calculus.tex:494–537,839–869,971–1004`. -/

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
  {plan : ChildCut m k (Fin.append b u)} {W ask : PacketRequest m (n + q) k (Fin.append b u)} {N : ℕ}
  {K : PacketCore Tag F (n + q) (Fin.append b u)} {D : PacketData K}
  {near near' : Set (ComplexSpace (n + q))} {order jets d : ℕ}
  {reserve : ℝ} {reserve0 : 0 ≤ reserve} {power side lead step span : ℝ}

theorem WindowSheetService.childJets_of_common_reserve (Y : WindowSheetService G V mark branch J ρ W A N)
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
    (padding0 : 0 ≤ padding) (enoughForDatum : plan.reserve ≤ padding)
    (service : WindowServesRoomsAt V.chart V.mark order power near depth jets
      (plan.working.familyAdmission padding padding0) side lead)
    (weight : side ≤ longRequest.minimumSideWeight) (joins : ∀ j, 4 * longRequest.maximumJoinEpsilon j ≤ plan.working.maximumJoinEpsilon j)
    (jet : jets ≤ longRequest.jetOrder) (taylor : jets ≤ longRequest.taylorOrder)
    (back : longRequest.backstep ≤ (plan.working.familyAdmission padding padding0).backstep)
    (explicit : ∀ i, ExplicitPath (long.actual.test i).path ((long.actual.test i).workingAnchor - longRequest.backstep))
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts long.actual) (less : V.power < power)
    (box : X.box ⊆ near) (oldRoom : X.box ⊆ plan.working.ordinary.larger)
    (step0 : 0 ≤ step) (stepLead : lead ≤ step) (leadSpan : replyLead < span) (span0 : 0 < span)
    (enough : span + padding + step + 3 ≤ reserve)
    {rate : ℝ} (reply : ChildJetReply D V.mark plan ask rate replyLead)
    (carried : ∀ {κ : Type} (U : ControlledPacketTests F (Fin.append b u)
        (plan.working.familyAdmission (plan.reserve) (plan.nonnegative)) κ),
      ChartCarries V.chart power U → D.carrier.Carries U)
    (background : K.background = V.chart.background) (logarithm : K.logarithm = V.chart.logarithm)
    (words : ∀ w : List (ComplexDerivativeSlot (n + q + k)), w.length ≤ d → w ∈ ask.derivatives) :
    TrialChildJets Y.serving.actual K Y.trials.point Y.trialOwner Y.old d rate := by
  have before (i : Y.Index) : (long.actual.test i).geometry.commonStart + (span + padding + step) + 3 < (X.point i).re := by
    rw [cuts i, (points i).2.2]
    linarith [Y.serving.before i]
  have paid := trialChildren_atCommonReserve long short fit literal padding0 enoughForDatum service
    weight joins jet taylor back explicit
    shape floor less (fun i => (long.side_power i).le) box oldRoom step0 stepLead leadSpan span0 before
    reply carried background logarithm words
  have lifts : (fun i => (short.seed i).lift) = Y.old := by
    funext i
    have logs : (long.actual.test i).path.freeLog = (Y.serving.actual.test i).path.freeLog := by
      rw [← shortTests i, literal]
      rfl
    have atPath : (short.seed i).lift = V.mark (long.actual.test i).path.freeLog :=
      (short.lifts i).trans (congrArg V.mark (long.free_log i).symm)
    exact atPath.trans (congrArg V.mark (logs.trans (Y.serving.free_log i)))
  have coords : X.point = Y.trials.point := funext fun i => (points i).2.2
  have owners : (fun i => (X.sign i, X.band i)) = Y.trialOwner :=
    funext fun i => Prod.ext (points i).1 (points i).2.1
  have read := paid.sameTests shortTests threshold
  rwa [coords, owners, lifts] at read

#print axioms WindowSheetService.childJets_of_common_reserve

end Hilbert16.CleanRoom.Series
