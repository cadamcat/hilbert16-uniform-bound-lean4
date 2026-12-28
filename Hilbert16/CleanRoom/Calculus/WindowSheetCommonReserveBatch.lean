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
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.SolvedTrimmedWindows
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowSheetCommonReserveCleanup
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The finite cleanup plans on the same recorded sheet -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates
open Set Metric

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {Q : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b Q ι}
  {W longRequest : PacketRequest m (n + q) k (Fin.append b u)} {N : ℕ}

/-- The selected plans read their zero-prefix transitions on the same sheet
in a shared ordinary set.
One common earlier span covers the individual data reserves, while the
working estimates keep their original leads.
Source: `04-calculus.tex:42–77,223–241,494–537,839–869`. -/
theorem WindowSheetService.cleanedWindowSteps_of_common_reserved_plans_onBox (Y : WindowSheetService G V mark branch J ρ W A N)
    {Q' : PacketRequest m n k b} {E : ControlledPacketTests F b Q' Y.Index}
    {room : Set (ComplexSpace (n + q))} {order d : ℕ}
    {X : WindowFrameTrials V.chart room order E}
    (long : WindowFrameServing V.chart V.mark V.power longRequest X)
    (short : WindowFrameServing V.chart V.mark V.power W X) (fit : W.Refines longRequest)
    (literal : ∀ i, short.actual.test i = (long.actual.test i).weaken fit)
    (shortTests : ∀ i, short.actual.test i = Y.serving.actual.test i)
    (threshold : short.actual.threshold = Y.serving.actual.threshold)
    (points : ∀ i, X.sign i = Y.trials.sign i ∧ X.band i = Y.trials.band i ∧ X.point i = Y.trials.point i)
    {reserve step span power padding : ℝ} {depth : RayDepth V.chart}
    (padding0 : 0 ≤ padding)
    (starts : ∀ i, (long.actual.test i).geometry.commonStart = (Y.serving.actual.test i).geometry.commonStart - reserve)
    (step0 : 0 ≤ step) (stepSpan : step < span) (enough : span + padding + step + 3 ≤ reserve)
    (explicit : ∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - longRequest.backstep))
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts long.actual) (less : V.power < power)
    {box : Set (ComplexSpace (n + q))} (boxFit : X.box ⊆ box)
    {κ : Type} (K : κ → PacketCore Tag F (n + q) (Fin.append b u)) (D : ∀ i, PacketData (K i))
    (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    (cuts : κ → List (TransitionRequest m)) (ask plan : κ → PacketRequest m (n + q) k (Fin.append b u))
    (askCuts : ∀ i τ, τ ∈ cuts i → τ ∈ (ask i).transitions)
    (askWords : ∀ i (w : List (ComplexDerivativeSlot ((n + q) + k))), w.length ≤ d → w ∈ (ask i).derivatives)
    (enoughForDatum : ∀ i, (D i).familyReserve (plan i) ≤ padding)
    (jets : κ → ℕ) (near : κ → Set (ComplexSpace (n + q))) (side frameLead lead : κ → ℝ)
    (cleanupBox : ∀ i, box ⊆ near i)
    (time : ∀ i, lead i ≤ step ∧ frameLead i ≤ step)
    (weight : ∀ i, side i ≤ longRequest.minimumSideWeight)
    (jet : ∀ i, jets i ≤ longRequest.jetOrder) (taylor : ∀ i, jets i ≤ longRequest.taylorOrder)
    (paid : ∀ i,
      let O := ((D i).plan (plan i)).working
      (∀ j, O.maximumJoinEpsilon j = 4 * longRequest.maximumJoinEpsilon j) ∧
        longRequest.backstep ≤ (O.familyAdmission padding padding0).backstep ∧
        box ⊆ O.ordinary.larger ∧
        WindowServesRoomsAt V.chart V.mark order power (near i) depth (jets i) (O.familyAdmission padding padding0) (side i) (frameLead i) ∧
        RepliesAfterUsing .bounded (D i) (supply i) V.mark (plan i) (ask i)
          (sourceCleanupCut (K i) (ask i)) (lead i))
    (full : ∀ i, FullForwardData (D i))
    (carried : ∀ i {ν : Type} (U : ControlledPacketTests F (Fin.append b u)
        (((D i).plan (plan i)).working.familyAdmission ((D i).familyReserve (plan i))
          ((D i).familyReserve_nonnegative (plan i))) ν),
      ChartCarries V.chart power U → (D i).carrier.Carries U)
    (background : ∀ i, (K i).background = V.chart.background)
    (logarithm : ∀ i, (K i).logarithm = V.chart.logarithm) :
    ∀ i, Y.CleanedWindowSteps (K i).toPacketAtlas (cuts i) d := by
  intro i
  obtain ⟨join, back, oldRoom, serve, reply⟩ := paid i
  have run := Y.cleanedWindowSteps_of_common_datum_reserve long short fit literal shortTests threshold points starts
    (step := step) (span := span) padding0 (enoughForDatum i) serve (weight i) (fun j => (join j).symm.le) (jet i) (taylor i)
    back explicit shape floor less (boxFit.trans (cleanupBox i)) (boxFit.trans oldRoom) step0 (time i).2
    ((time i).1.trans_lt stepSpan) (lt_of_le_of_lt step0 stepSpan) enough
    (d := d) reply (full i) (carried i) (background i) (logarithm i) (askWords i)
  obtain ⟨H, M, common, read⟩ := run
  exact ⟨H, M, common, fun Z asked => read Z fun τ hτ =>
    ⟨askCuts i τ (asked τ hτ).1, (asked τ hτ).2⟩⟩

/-- The selected plans read their zero-prefix transitions on the same sheet.
One common earlier span covers the individual data reserves, while the
working estimates keep their original leads.
Source: `04-calculus.tex:42–77,223–241,494–537,839–869`. -/
theorem WindowSheetService.cleanedWindowSteps_of_common_reserved_plans (Y : WindowSheetService G V mark branch J ρ W A N)
    {Q' : PacketRequest m n k b} {E : ControlledPacketTests F b Q' Y.Index}
    {room : Set (ComplexSpace (n + q))} {order d : ℕ}
    {X : WindowFrameTrials V.chart room order E}
    (long : WindowFrameServing V.chart V.mark V.power longRequest X)
    (short : WindowFrameServing V.chart V.mark V.power W X) (fit : W.Refines longRequest)
    (literal : ∀ i, short.actual.test i = (long.actual.test i).weaken fit)
    (shortTests : ∀ i, short.actual.test i = Y.serving.actual.test i)
    (threshold : short.actual.threshold = Y.serving.actual.threshold)
    (points : ∀ i, X.sign i = Y.trials.sign i ∧ X.band i = Y.trials.band i ∧ X.point i = Y.trials.point i)
    {reserve step span radius power padding : ℝ} {depth : RayDepth V.chart}
    (padding0 : 0 ≤ padding)
    (starts : ∀ i, (long.actual.test i).geometry.commonStart = (Y.serving.actual.test i).geometry.commonStart - reserve)
    (step0 : 0 ≤ step) (stepSpan : step < span) (enough : span + padding + step + 3 ≤ reserve)
    (explicit : ∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - longRequest.backstep))
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts long.actual) (less : V.power < power)
    (ballFit : X.box ⊆ ball (Blueprint.complexify (Fin.append b u)) radius)
    {κ : Type} (K : κ → PacketCore Tag F (n + q) (Fin.append b u)) (D : ∀ i, PacketData (K i))
    (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    (cuts : κ → List (TransitionRequest m)) (ask plan : κ → PacketRequest m (n + q) k (Fin.append b u))
    (askCuts : ∀ i τ, τ ∈ cuts i → τ ∈ (ask i).transitions)
    (askWords : ∀ i (w : List (ComplexDerivativeSlot ((n + q) + k))), w.length ≤ d → w ∈ (ask i).derivatives)
    (enoughForDatum : ∀ i, (D i).familyReserve (plan i) ≤ padding)
    (jets : κ → ℕ) (near : κ → Set (ComplexSpace (n + q))) (side frameLead lead : κ → ℝ)
    (box : ∀ i, ball (Blueprint.complexify (Fin.append b u)) radius ⊆ near i)
    (time : ∀ i, lead i ≤ step ∧ frameLead i ≤ step)
    (weight : ∀ i, side i ≤ longRequest.minimumSideWeight)
    (jet : ∀ i, jets i ≤ longRequest.jetOrder) (taylor : ∀ i, jets i ≤ longRequest.taylorOrder)
    (paid : ∀ i,
      let O := ((D i).plan (plan i)).working
      (∀ j, O.maximumJoinEpsilon j = 4 * longRequest.maximumJoinEpsilon j) ∧
        longRequest.backstep ≤ (O.familyAdmission padding padding0).backstep ∧
        ball (Blueprint.complexify (Fin.append b u)) radius ⊆ O.ordinary.larger ∧
        WindowServesRoomsAt V.chart V.mark order power (near i) depth (jets i) (O.familyAdmission padding padding0) (side i) (frameLead i) ∧
        RepliesAfterUsing .bounded (D i) (supply i) V.mark (plan i) (ask i)
          (sourceCleanupCut (K i) (ask i)) (lead i))
    (full : ∀ i, FullForwardData (D i))
    (carried : ∀ i {ν : Type} (U : ControlledPacketTests F (Fin.append b u)
        (((D i).plan (plan i)).working.familyAdmission ((D i).familyReserve (plan i))
          ((D i).familyReserve_nonnegative (plan i))) ν),
      ChartCarries V.chart power U → (D i).carrier.Carries U)
    (background : ∀ i, (K i).background = V.chart.background)
    (logarithm : ∀ i, (K i).logarithm = V.chart.logarithm) :
    ∀ i, Y.CleanedWindowSteps (K i).toPacketAtlas (cuts i) d :=
  Y.cleanedWindowSteps_of_common_reserved_plans_onBox long short fit literal shortTests threshold points
    padding0 starts step0 stepSpan enough explicit shape floor less ballFit K D supply cuts ask plan askCuts
    askWords enoughForDatum jets near side frameLead lead box time weight jet taylor paid full carried background logarithm

#print axioms WindowSheetService.cleanedWindowSteps_of_common_reserved_plans_onBox
#print axioms WindowSheetService.cleanedWindowSteps_of_common_reserved_plans

end Hilbert16.CleanRoom.Series
