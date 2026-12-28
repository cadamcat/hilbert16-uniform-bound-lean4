import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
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
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildResponse
import Hilbert16.CleanRoom.Calculus.ScheduledPointCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPrimaryCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledSheetChildren
import Hilbert16.CleanRoom.Calculus.ScheduledTrialNegative
import Hilbert16.CleanRoom.Calculus.SolvedTrimmedWindows
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowOldAnswerReads
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowSheetCommonReserveCleanup
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Cleanup on a selected member of the old list

An auxiliary reading may carry whole cleaned transitions. When
the original list supplies the raw transitions, it suffices to
read the fixed set of deleted children on the auxiliary trials.
Source: `03-separation.tex:91–147`, `04-calculus.tex:101–127,494–537,839–869,971–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {Q : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b Q ι}
  {plan : ChildCut m k (Fin.append b u)} {W ask : PacketRequest m (n + q) k (Fin.append b u)} {N : ℕ}
  {K : PacketCore Tag F (n + q) (Fin.append b u)} {D : PacketData K}
  {near near' : Set (ComplexSpace (n + q))} {order jets d : ℕ}
  {reserve : ℝ} {reserve0 : 0 ≤ reserve} {power side lead step span : ℝ}


open Set Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
  {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {law : PreparedListAnswerData (V.restrict frameCut) old g} {supply : RoomComplexPathSupply K D}

def TrialCleanupInput (a : law.Answer) (x : Fin v) (cuts : List (TransitionRequest m))
    (supply : RoomComplexPathSupply K D) (plan : ChildCut m k (Fin.append b u)) (ask : PacketRequest m (n + q) k (Fin.append b u))
    (d : ℕ) (replyLead power : ℝ) : Prop :=
  (∃ Q, plan = ChildCut.ofDatum D Q ∧ (∀ t ∈ cuts, t ∈ ask.transitions) ∧
    RepliesAfterUsing .bounded D supply V.mark Q ask (sourceCleanupCut K ask) replyLead) ∨
  (K = (old x).core ∧ (old x).core.tree.array.IsPositive ∧
    (∀ w : List (ComplexDerivativeSlot (n + q + k)), w.length ≤ d → w ∈ ((law.working a).member x).derivatives) ∧
    (∀ t ∈ cuts, t ∈ ((law.working a).member x).transitions) ∧
    ∃ rate, 0 < rate ∧
      (∀ t ∈ cuts, t.prefixValues = 0 →
        (law.working a).controls.maximumJoinEpsilon t.band ≤ deletionCap (old x).core rate t) ∧
      CarriedOn D V.chart power ∧ ChildJetReply D V.mark plan ask rate replyLead)

set_option maxHeartbeats 3200000 in
theorem WindowSheetService.cleanedSteps_of_trialInput (a : law.Answer) (on : law.On a univ)
    (Y : WindowSheetService G V mark branch J ρ (law.working a).controls A N)
    (ordinary : Y.MarkedMemberReplies frameCut old g (W := law.working a))
    (x : Fin v) (transitions : List (TransitionRequest m))
    {Q' : PacketRequest m n k b} {E : ControlledPacketTests F b Q' Y.Index}
    {X : WindowFrameTrials V.chart near' order E}
    {longRequest : PacketRequest m (n + q) k (Fin.append b u)}
    (long : WindowFrameServing V.chart V.mark V.power longRequest X)
    (short : WindowFrameServing V.chart V.mark V.power (law.working a).controls X) (fit : (law.working a).controls.Refines longRequest)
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
    (input : TrialCleanupInput (law := law) a x transitions supply plan ask d replyLead power)
    (full : FullForwardData D)
    (carried : ∀ (Q : PacketRequest m (n + q) k (Fin.append b u)) {κ : Type} (U : ControlledPacketTests F (Fin.append b u)
        ((D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)) κ),
      ChartCarries V.chart power U → D.carrier.Carries U)
    (background : K.background = V.chart.background) (logarithm : K.logarithm = V.chart.logarithm)
    (words : ∀ w : List (ComplexDerivativeSlot (n + q + k)), w.length ≤ d → w ∈ ask.derivatives) :
    Y.CleanedWindowSteps K.toPacketAtlas transitions d := by
  rcases input with ⟨Q, rfl, included, original⟩ | ⟨eq, positive, covered, listed, rate, pos, angle, hold, child⟩
  · obtain ⟨H, M, common, read⟩ := Y.cleanedWindowSteps_of_common_datum_reserve long short fit literal
      shortTests threshold points cuts padding0 enoughForDatum service weight joins jet taylor back explicit
      shape floor less box oldRoom step0 stepLead leadSpan span0 enough original full (fun U h => carried Q U h) background logarithm words
    exact ⟨H, M, common, fun Z use => read Z fun t ht => ⟨included _ (use t ht).1, (use t ht).2⟩⟩
  · have paid := Y.childJets_of_common_reserve long short fit literal shortTests threshold points cuts padding0
      enoughForDatum service weight joins jet taylor back explicit shape floor less box oldRoom step0 stepLead
      leadSpan span0 enough child (fun _ h => hold.carries h) background logarithm words
    rw [eq] at paid ⊢
    exact Y.cleanedSteps_of_primary a on ordinary x positive covered paid pos transitions listed angle

#print axioms WindowSheetService.cleanedSteps_of_trialInput

end Hilbert16.CleanRoom.Series
