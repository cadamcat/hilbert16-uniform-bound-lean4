import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.EarlierEnteringWindowReply
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringWindowReads
import Hilbert16.CleanRoom.Calculus.EnteringWindowReply
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.MemberColumnDemands
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedColumnFamilyReply
import Hilbert16.CleanRoom.Calculus.SolvedColumnMarks
import Hilbert16.CleanRoom.Calculus.SolvedColumnReply
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.RequestRooms.AngularRooms
/-! # The old joint reply through the paired sheet columns

The ordinary sheet supplies the graph mark and its defect bounds.
The old paired trials use that same mark at the exact complex input.
At their matched real columns the old joint estimates give the
improved raw bounds simultaneously for the member and its backgrounds.
Source: `03-separation.tex:91–124,149–205`;
`04-calculus.tex:101–127,223–241,905–977,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open SheetService (memberAtlas memberClean)

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {Co : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context Co}
  {old : Fin v → FrameAtom Co} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : ListAnswers (V.restrict cut) old g) {a : law.Answer}
  {Q R' : PacketRequest m n k b} {ι κ : Type} {A : ControlledPacketTests F b Q ι}
  {A' : ControlledPacketTests F b R' κ} {near : Set (ComplexSpace (n + q))} {order : ℕ}
  {X : WindowFrameTrials V.chart near order A'}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {d : ℕ} {c : ℝ}
  {e ctx : Fin v} {clean : Bool} {t : Finset (OldItem m q)}

/-- The selected old column estimates give quiet reads of the solved
member through the same mark and graph input. -/
theorem exists_quiet_reads_from_old_windows
    (W : ListRequest m (n + q) k v (Fin.append b u))
    (goodSet : Set (Space ((n + q) + k)))
    (native : WindowSheetService G V mark branch J ρ W.controls A (d + 1))
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    (serve : WindowFrameServing V.chart V.mark V.power W.controls X) (D : RejoinedTrialData serve.actual)
    (equation : Fin q → Fin v) (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (contextRoom : ProductRoom S.context) (context : (old ctx).core = contextRoom.core)
    (request : MemberColumnDemands (S := S) old W g e ctx equation clean t d)
    (source : κ → ι) (paths : ∀ i, (A'.test i).path = (A.test (source i)).path)
    (column : κ → ℝ) {Hp : RateThreshold m} (commonPrior : CommonFar A Hp) {K p : ℝ} (K0 : 0 ≤ K)
    (prior : ∀ s, BandsRead (memberAtlas (rootCore (old e).core) s) (memberClean clean s) A
      (fun i => mark (A.test i).path.freeLog) t d Hp c K (bandSize A K) (bandMass A K p))
    (common : CommonFar D.family D.family.threshold)
    (reply : OwnEstimates W D.family old)
    (lifts : ∀ e i, (reply.evaluation e i).lift = V.mark (A'.test i).path.freeLog)
    (growth : ∀ e Q, Q.Refines (W.member e) →
      PacketLabelGrowth (D.family.withItems (W.items e)) (reply.evaluation e) Q (g e Q))
    {H₀ : RateThreshold m} (common₀ : CommonFar A' H₀)
    (read : ∀ i (u : ℝ), (D.geometry i).commonStart + 3 * W.controls.safeIntervalLength + 3 < (X.point i).re →
      |u - (X.point i).re| ≤ W.controls.safeIntervalLength →
      H₀.Ready (A'.test i).path (X.point i).re →
      X.tests.reference i u = compositeOldReference (A'.test i) branch u →
      realOrdinaryGraphInput (packetRealSourcePath (A'.test i) u) (branch (packetRealSourcePath (A'.test i) u)) ∈ goodSet →
      ∀ e, SafeColumn (reply.evaluation e i) (reply.bounds e).threshold (reply.bounds e).constant u ∧
        ((D.family.test i).workingAnchor - W.controls.backstep ≤ (X.point i).re ∧
          (reply.bounds e).threshold.Ready (D.family.test i).path (X.point i).re)) :
    ∃ (H : RateThreshold m) (price : ℝ), CommonFar A' H ∧ 0 < price ∧
      ∀ i, H.Ready (A'.test i).path (X.point i).re →
        (D.geometry i).commonStart + 3 * W.controls.safeIntervalLength + 3 < (X.point i).re →
        |column i - (X.point i).re| ≤ W.controls.safeIntervalLength →
        X.tests.reference i (column i) = compositeOldReference (A'.test i) branch (column i) →
        realOrdinaryGraphInput (packetRealSourcePath (A'.test i) (column i)) (branch (packetRealSourcePath (A'.test i) (column i))) ∈
          goodSet →
        ∀ {sign j z}, X.sign i = sign → X.band i = j → X.point i = z →
          0 < j.val → z ∈ ((D.family.test i).geometry.room sign j).belowSide → ColumnPoint (D.family.test i) (column i) sign j z →
          z ∈ ((A.test (source i)).geometry.room sign j).belowSide →
          ∀ sheet : MarkedColumnSheet native (source i) sign j z,
            X.input i = (G.atDepth sign j.castSucc).graphInput sheet.sheet.representative ((A.test (source i)).input z) →
            ∀ s, QuietReadAt (memberAtlas (rootCore (old e).core) s) (memberClean clean s) (A.test (source i))
              (mark (A.test (source i)).path.freeLog) t d c price sign j z := by
  obtain ⟨r, long, short, hLong, paid, cover⟩ := request.tails
  obtain ⟨H₁, price, common₁, price0, quiet⟩ := exists_quiet_member_of_old_column (G := G) (c := c) (C := K)
    reply (growth ctx) common contextRoom context request.words equation atlas request.main request.backgrounds request.equations
    long short hLong paid cover
  let H : RateThreshold m := ⟨H₀.comparisons ++ H₁.comparisons ++ Hp.comparisons⟩
  refine ⟨H, price, (common₀.append common₁).append commonPrior, price0, ?_⟩
  intro i ready start distance matchColumn good sign j z hs hj hz positive below point sourceBelow sheet input s
  obtain ⟨oldReady, priorReady⟩ := (RateThreshold.ready_append ⟨H₀.comparisons ++ H₁.comparisons⟩ Hp).mp ready
  obtain ⟨answerReady, ownReady⟩ := (RateThreshold.ready_append H₀ H₁).mp oldReady
  have answer := read i (column i) start distance answerReady matchColumn good
  have lift (x : Fin v) : (reply.evaluation x i).lift sign j = G.erase (mark (A.test (source i)).path.freeLog sign j) := by
    rw [lifts, paths i, erased]
  have input' : (D.family.test i).input z =
      (G.atDepth sign j.castSucc).graphInput sheet.sheet.representative ((A.test (source i)).input z) :=
    (congrArg (D.family.test i).input hz.symm).trans ((serve.rejoined_input_point D i).trans input)
  have seedLift : (D.seed serve.seed i).lift sign j = V.mark (A.test (source i)).path.freeLog sign j := by
    change (serve.seed i).lift sign j = _
    rw [serve.lifts, paths i]
  have scale := sheet.scale_eq (D.seed serve.seed i) below.1 input' seedLift
  have own : (D.family.test i).InWindow H₁ z.re := by
    refine ⟨hz ▸ (answer ctx).2.1, ?_⟩
    rw [← hz]
    exact (serve.ready_iff common₁ i).mpr ownReady
  have atSource : Hp.Ready (A.test (source i)).path z.re := by
    rwa [hz, paths i] at priorReady
  obtain ⟨s', valid⟩ := prior s (source i) sign j z sourceBelow atSource
  have oldInput := input'.trans (sheet.graphInput_eq s')
  have mass0 : 0 ≤ bandMass A K p (source i) sign j z :=
    mul_nonneg K0 (defectSize_nonneg _ _ _ _)
  exact quiet i (column i) (fun x => (answer x).1) sign j z positive below own
    (fun x => hz ▸ (answer x).2) point s (A.test (source i)) _ s' lift oldInput (congrArg Complex.re scale) mass0 valid


/-- The paired columns give the same old marked reply when their
real sweep is computed at the order of the earlier trial. -/
theorem exists_quiet_reads_on_paired_trials_withEarlier (on : law.On a univ)
    (native : WindowSheetService G V mark branch J ρ (law.working a).controls A (d + 1))
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    (serve : WindowFrameServing V.chart V.mark V.power (law.working a).controls X) (D : RejoinedTrialData serve.actual)
    (angular : D.family.InAngularRooms) (carried : V.carrier.Carries serve.actual)
    (shape : LeftSlack.BlockShape F) (floor : FloorAfterStarts serve.actual) {δ : ℝ} (δ0 : 0 < δ)
    {n₀ : ℕ} {b₀ : Space n₀} {Q₀ : PacketRequest m n₀ k b₀} {ω : Type}
    (B : ControlledPacketTests F b₀ Q₀ ω) (select : κ → ω)
    (sweepPath : ∀ i, (B.test (select i)).path = (serve.actual.test i).path)
    (sweepStart : ∀ i, (B.test (select i)).geometry.commonStart ≤ (serve.actual.test i).geometry.commonStart)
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
    (common : CommonFar D.family D.family.threshold)
    (reply : law.RepliesOnTrials a D.family :=
      fun {_} index on seed lifts δ positive =>
        law.reply a index on _ D.family angular (D.carries V.carrier carried) seed lifts δ positive) :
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
    have on' : law.On a (range (id : Fin (v + 1) → Fin (v + 1))) := by simpa only [range_id] using on
    obtain ⟨reply, lifts, growth, H₀, common₀, read⟩ :=
      exists_old_safe_reply_on_rejoined_windows_withEarlier (V := V.restrict cut) law serve D angular carried shape floor id on' δ0
        B select sweepPath sweepStart jet taylor tuned box (reply := reply)
    obtain ⟨r, long, short, hLong, paid, cover⟩ := request.tails
    obtain ⟨H₁, price, common₁, price0, quiet⟩ := exists_quiet_member_of_old_column (G := G) (c := c) (C := K)
      reply (growth ctx) common contextRoom context request.words equation atlas request.main request.backgrounds request.equations
      long short hLong paid cover
    let H : RateThreshold m := ⟨H₀.comparisons ++ H₁.comparisons ++ Hp.comparisons⟩
    refine ⟨H, price, (common₀.append common₁).append commonPrior, price0, ?_⟩
    intro i ready start distance matchColumn good sign j z hs hj hz positive below point sourceBelow sheet input s
    obtain ⟨oldReady, priorReady⟩ := (RateThreshold.ready_append ⟨H₀.comparisons ++ H₁.comparisons⟩ Hp).mp ready
    obtain ⟨answerReady, ownReady⟩ := (RateThreshold.ready_append H₀ H₁).mp oldReady
    have answer := read i (column i) start distance answerReady matchColumn good
    have lift (x : Fin (v + 1)) : (reply.evaluation x i).lift sign j = G.erase (mark (A.test (source i)).path.freeLog sign j) := by
      rw [lifts, paths i, erased]
    have input' : (D.family.test i).input z =
        (G.atDepth sign j.castSucc).graphInput sheet.sheet.representative ((A.test (source i)).input z) :=
      (congrArg (D.family.test i).input hz.symm).trans ((serve.rejoined_input_point D i).trans input)
    have seedLift : (D.seed serve.seed i).lift sign j = V.mark (A.test (source i)).path.freeLog sign j := by
      change (serve.seed i).lift sign j = _
      rw [serve.lifts, paths i]
    have scale := sheet.scale_eq (D.seed serve.seed i) below.1 input' seedLift
    have own : (D.family.test i).InWindow H₁ z.re := by
      refine ⟨hz ▸ (answer ctx).2.1, ?_⟩
      rw [← hz]
      exact (serve.ready_iff common₁ i).mpr ownReady
    have atSource : Hp.Ready (A.test (source i)).path z.re := by
      rwa [hz, paths i] at priorReady
    obtain ⟨s', valid⟩ := prior s (source i) sign j z sourceBelow atSource
    have oldInput := input'.trans (sheet.graphInput_eq s')
    have mass0 : 0 ≤ bandMass A K p (source i) sign j z :=
      mul_nonneg K0 (defectSize_nonneg _ _ _ _)
    exact quiet i (column i) (fun x => (answer x).1) sign j z positive below own
      (fun x => hz ▸ (answer x).2) point s (A.test (source i)) _ s' lift oldInput (congrArg Complex.re scale) mass0 valid


#print axioms exists_quiet_reads_from_old_windows
#print axioms exists_quiet_reads_on_paired_trials_withEarlier

end Hilbert16.CleanRoom.Series
