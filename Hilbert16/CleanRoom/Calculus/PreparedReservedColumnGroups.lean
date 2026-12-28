import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringWindowReads
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.MemberColumnDemands
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedPairedColumnReads
import Hilbert16.CleanRoom.Calculus.QuietSheetColumn
import Hilbert16.CleanRoom.Calculus.RejoinedTrialReadingCut
import Hilbert16.CleanRoom.Calculus.ReservedColumnGroups
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.SolvedColumnMarks
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared old reply in every solved column group -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {Co : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context Co}
  {old : Fin v → FrameAtom Co} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswerData (V.restrict cut) old g) {a : law.Answer}
  {Q R' : PacketRequest m n k b} {ι κ : Type} {A : ControlledPacketTests F b Q ι}
  {A' : ControlledPacketTests F b R' κ} {near : Set (ComplexSpace (n + q))} {order : ℕ}
  {X : WindowFrameTrials V.chart near order A'}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {d : ℕ} {c : ℝ}
  {e ctx : Fin v} {clean : Bool} {t : Finset (OldItem m q)}

/-- The selected old answer replies to the paired trials at their
literal prepared cut. All column groups use that answer, including
the trials rejoined at the predecessor of an entering window.
Source: `03-separation.tex:142–172`; `04-calculus.tex:42–77,101–127,1077–1086`. -/
theorem exists_quiet_reads_of_prepared_column_groups (short : law.ShortWindows) (on : law.On a univ)
    (native : WindowSheetService G V mark branch J ρ (law.working a).controls A (d + 1))
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    {reserve : ℝ} (nonnegative : 0 ≤ reserve) (enough : law.reserve a ≤ reserve)
    (reserved : WindowFrameServing V.chart V.mark V.power
      (replyReferenceRequest (law.working a).controls reserve nonnegative) X)
    (before : ∀ i, (reserved.actual.test i).workingAnchor - (law.working a).controls.backstep < (X.point i).re)
    (carriedLong : V.carrier.Carries reserved.actual)
    (shape : LeftSlack.BlockShape F) (floorLong : FloorAfterStarts reserved.actual)
    {δ : ℝ} (δ0 : 0 < δ)
    {Q₀ : PacketRequest m (n + q) k (Fin.append b u)}
    (B : ControlledPacketTests F (Fin.append b u) Q₀ κ)
    (sweepPath : ∀ i, (B.test i).path = (reserved.actual.test i).path)
    (sweepStart : ∀ i, (B.test i).geometry.commonStart ≤ (reserved.actual.test i).geometry.commonStart)
    (jet : (law.good a).sweeps.order ≤ Q₀.jetOrder)
    (taylor : (law.good a).sweeps.order ≤ Q₀.taylorOrder)
    (tuned : ∀ i, TunedFreeRules (B.test i).path)
    (box : X.box ⊆ (law.good a).sweeps.near)
    (equation : Fin q → Fin v) (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (contextRoom : ProductRoom S.context) (context : (old ctx).core = contextRoom.core)
    (request : MemberColumnDemands (S := S) old (law.working a) g e ctx equation clean t d)
    (source : κ → ι) (paths : ∀ i, (A'.test i).path = (A.test (source i)).path)
    (column : κ → ℝ) {Hp : RateThreshold m} (commonPrior : CommonFar A Hp) {K p : ℝ} (K0 : 0 ≤ K)
    (prior : ∀ s, BandsRead (memberAtlas (rootCore (old e).core) s) (memberClean clean s) A
      (fun i => mark (A.test i).path.freeLog) t d Hp c K (bandSize A K) (bandMass A K p))
    {span : ℝ} (startLong : ∀ i, (reserved.actual.test i).geometry.commonStart = (X.point i).re - (span + reserve))
    (long : 3 * (law.working a).controls.safeIntervalLength + 9 < span)
    (sides : ∀ i, (A.test (source i)).geometry.sidePower ≤ V.power)
    (angles : Fin m → ℝ) (positiveAngle : ∀ j, 0 < angles j)
    (setAngle : ∀ i j, (A.test (source i)).geometry.epsilon j = angles j)
    (ceilings : ∀ j, 4 * angles j ≤ (law.working a).controls.maximumJoinEpsilon j)
    (windowConstant : Q.collarWindowConstant ≤ (law.working a).controls.collarWindowConstant)
    (past : ∀ i, (A.test (source i)).geometry.commonStart < column i)
    (distance : ∀ i, |column i - (X.point i).re| ≤ (law.working a).controls.safeIntervalLength ∧
      |column i - (X.point i).re| ≤ 1)
    (sameColumn : ∀ i, X.tests.reference i (column i) = compositeOldReference (A'.test i) branch (column i))
    (background : ∀ i, (reserved.actual.test i).path.referenceBackground (column i) =
      (A.test (source i)).path.referenceBackground (column i))
    (positive : ∀ i, 0 < (X.band i).val)
    (free : ∀ i, (⟨(X.band i).val - 1, by omega⟩ : Fin m) ∈ range F.freeNode)
    (below : ∀ i, X.point i ∈ ((A.test (source i)).geometry.room (X.sign i) (X.band i)).belowSide)
    (point : ∀ i, ColumnPoint (A.test (source i)) (column i) (X.sign i) (X.band i) (X.point i))
    (sheet : ∀ i, MarkedColumnSheet native (source i) (X.sign i) (X.band i) (X.point i))
    (input : ∀ i, X.input i = (G.atDepth (X.sign i) (X.band i).castSucc).graphInput (sheet i).sheet.representative
      ((A.test (source i)).input (X.point i))) :
    ∃ (H : RateThreshold m) (price : ℝ), CommonFar A' H ∧ 0 < price ∧
      ∀ i, H.Ready (A'.test i).path (X.point i).re →
        realOrdinaryGraphInput (packetRealSourcePath (A'.test i) (column i)) (branch (packetRealSourcePath (A'.test i) (column i))) ∈
          (law.good a).sets δ none →
        ∀ s, QuietReadAt (memberAtlas (rootCore (old e).core) s) (memberClean clean s) (A.test (source i))
          (mark (A.test (source i)).path.freeLog) t d c price (X.sign i) (X.band i) (X.point i) := by
  classical
  let W := (law.working a).controls
  let fit := refines_replyReference W nonnegative
  let good (i : κ) : Prop := realOrdinaryGraphInput (packetRealSourcePath (A'.test i) (column i))
    (branch (packetRealSourcePath (A'.test i) (column i))) ∈ (law.good a).sets δ none
  let quiet (i : κ) (price : ℝ) : Prop := ∀ s,
    QuietReadAt (memberAtlas (rootCore (old e).core) s) (memberClean clean s) (A.test (source i))
      (mark (A.test (source i)).path.freeLog) t d c price (X.sign i) (X.band i) (X.point i)
  refine exists_column_groups_withEarlier W nonnegative fit reserved before shape floorLong source paths column
    startLong long sides angles positiveAngle setAngle ceilings windowConstant past distance background positive free below point
    good quiet (fun i {_ _} le read s => (read s).mono (below i) le) ?_
  intro ν pick
  dsimp only
  intro D early _ angular same
  let longServing := reserved.rateGapOnly.reindex pick
  have held : V.carrier.Carries longServing.actual :=
    ⟨fun i => carriedLong.tuned (pick i), fun i => carriedLong.side_power (pick i),
      fun i => carriedLong.references (pick i), longServing.taylor⟩
  let read := early.readingCut (reserve0 := nonnegative) fit
  have sameFamily : D.family = read.family := same.trans (early.readingCut_family fit).symm
  have startEq (i : ν) : (D.geometry i).commonStart = (read.geometry i).commonStart :=
    congrArg (fun A => (A.test i).geometry.commonStart) sameFamily
  obtain ⟨H, price, common, price0, pay⟩ := exists_quiet_reads_on_prepared_paired_trials law short on native erased
    nonnegative enough longServing early angular held (fun i => before (pick i)) shape (fun i => floorLong (pick i))
    δ0 B pick (sweepPath := fun i => sweepPath (pick i)) (sweepStart := fun i => sweepStart (pick i))
    jet taylor tuned box equation atlas contextRoom context request (source ∘ pick)
    (fun i => paths (pick i)) (column ∘ pick) commonPrior K0 prior reserved.rateGapOnly_rates
  refine ⟨H, price, common, price0, fun i ready start below' point' good' => ?_⟩
  have start' : (read.geometry i).commonStart + 3 * W.safeIntervalLength + 3 < (X.point (pick i)).re := by
    rwa [← startEq i]
  rw [sameFamily] at below' point'
  exact pay i ready start' (distance (pick i)).1 (sameColumn (pick i)) good' rfl rfl rfl
    (positive (pick i)) below' point' (below (pick i)) (sheet (pick i)) (input (pick i))

#print axioms exists_quiet_reads_of_prepared_column_groups

end Hilbert16.CleanRoom.Series
