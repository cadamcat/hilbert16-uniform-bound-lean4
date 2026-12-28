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
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.EarlierSolvedColumnFamilyReply
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringWindowReads
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.MemberColumnDemands
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedRejoinedColumnWindows
import Hilbert16.CleanRoom.Calculus.RejoinedTrialReadingCut
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.SolvedColumnMarks
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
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
/-! # Quiet solved reads from prepared paired columns -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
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

/-- The selected prepared answer serves the paired trial from the
earlier cut. Its quiet reads use the exact sheet mark and matched real
input at the later working cut. Source: `04-calculus.tex:42–77,101–127,1077–1086`. -/
theorem exists_quiet_reads_on_prepared_paired_trials (short : law.ShortWindows) (on : law.On a univ)
    (native : WindowSheetService G V mark branch J ρ (law.working a).controls A (d + 1))
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    {reserve : ℝ} (reserve0 : 0 ≤ reserve) (enough : law.reserve a ≤ reserve)
    (earlier : WindowFrameServing V.chart V.mark V.power
      (replyReferenceRequest (law.working a).controls reserve reserve0) X)
    (D' : RejoinedTrialData earlier.actual) (angular : D'.family.InAngularRooms)
    (carried : V.carrier.Carries earlier.actual)
    (before : ∀ i, (earlier.actual.test i).workingAnchor - (law.working a).controls.backstep < (X.point i).re)
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts earlier.actual) {δ : ℝ} (δ0 : 0 < δ)
    {n₀ : ℕ} {b₀ : Space n₀} {Q₀ : PacketRequest m n₀ k b₀} {ω : Type}
    (B : ControlledPacketTests F b₀ Q₀ ω) (select : κ → ω)
    (sweepPath : ∀ i, (B.test (select i)).path = (earlier.actual.test i).path)
    (sweepStart : ∀ i, (B.test (select i)).geometry.commonStart ≤ (earlier.actual.test i).geometry.commonStart)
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
    (common : CommonFar D'.family D'.family.threshold) :
    let fit := refines_replyReference (law.working a).controls reserve0
    let D := D'.readingCut (reserve0 := reserve0) fit
    ∃ (H : RateThreshold m) (price : ℝ), CommonFar A' H ∧ 0 < price ∧
      ∀ i, H.Ready (A'.test i).path (X.point i).re →
        (D.geometry i).commonStart + 3 * (law.working a).controls.safeIntervalLength + 3 < (X.point i).re →
        |column i - (X.point i).re| ≤ (law.working a).controls.safeIntervalLength →
        X.tests.reference i (column i) = compositeOldReference (A'.test i) branch (column i) →
        realOrdinaryGraphInput (packetRealSourcePath (A'.test i) (column i)) (branch (packetRealSourcePath (A'.test i) (column i))) ∈
          (law.good a).sets δ none →
        ∀ {sign j z}, X.sign i = sign → X.band i = j → X.point i = z →
          0 < j.val → z ∈ ((D.family.test i).geometry.room sign j).belowSide → ColumnPoint (D.family.test i) (column i) sign j z →
          z ∈ ((A.test (source i)).geometry.room sign j).belowSide →
          ∀ sheet : MarkedColumnSheet native (source i) sign j z,
            X.input i = (G.atDepth sign j.castSucc).graphInput sheet.sheet.representative ((A.test (source i)).input z) →
            ∀ s, QuietReadAt (memberAtlas (rootCore (old e).core) s) (memberClean clean s) (A.test (source i))
              (mark (A.test (source i)).path.freeLog) t d c price sign j z := by
  cases v with
  | zero => exact Fin.elim0 e
  | succ v =>
    dsimp only
    let fit := refines_replyReference (law.working a).controls reserve0
    let D := D'.readingCut (reserve0 := reserve0) fit
    let serve := earlier.atReadingCut (reserve0 := reserve0) fit before
    have on' : law.On a (range (id : Fin (v + 1) → Fin (v + 1))) := by simpa only [range_id] using on
    obtain ⟨J, lifts, growth, gate, commonGate, windows⟩ :=
      exists_old_safe_windows_on_preparedRejoin law short D' enough angular carried id on'
        X.tests X.point X.box_compact X.range earlier.ordinary shape floor B select
        sweepPath sweepStart jet taylor tuned box δ0 serve.references serve.seed
    have common' : CommonFar D.family D.family.threshold := by
      intro c hc
      exact common c hc
    exact exists_quiet_reads_from_old_windows (law.working a) ((law.good a).sets δ none) native erased
      serve D equation atlas contextRoom context request source paths column commonPrior K0 prior common' J
      (fun e i => (lifts e i).trans (serve.lifts i)) growth
      commonGate
      (fun i u start near ready matched good =>
        windows i u start near ((serve.ready_iff commonGate i).mpr ready)
          ((serve.rejoined_real_input D i u matched).symm ▸ good))

#print axioms exists_quiet_reads_on_prepared_paired_trials

end Hilbert16.CleanRoom.Series
