import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.MemberColumnDemands
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PreparedColumnCurve
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SelectedColumnAnswer
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswerCofinalColumns
import Hilbert16.CleanRoom.Calculus.SolvedColumnMarks
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedPreparedColumnReply
import Hilbert16.CleanRoom.Calculus.SolvedPreparedColumns
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.RequestRooms.AngularRooms
/-! # The fitted auxiliary column read of a selected old answer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.CleanRoom.JointGrowth
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open ScaleLoss Hilbert16.OwningSymbols
open SheetService (memberAtlas memberClean)
open scoped ContDiff

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} {cut : PacketRestriction S.context Co}
  {old : Fin v → FrameAtom Co} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {U : Set (Space n)} {order J branchJets broad d jets : ℕ} {ρ ρT ρ₀ broadRadius C p : ℝ}
  {e ctx : Fin v} {clean : Bool} {t : Finset (OldItem m q)} {c : ℝ}

/-- The selected old answer serves the auxiliary safe columns of the
same primary sheet, using a probe fitted to the earlier service room.
Source: `04-calculus.tex:101–127,795–869,927–939,1077–1087`. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_safe_column_read_of_selected_answer_onProbe_atTrialPower
    (G : SheetGraph Xw L weight) (oldAnswer : SelectedColumnAnswer (V.restrict cut) old g) (on : oldAnswer.servesAll)
    (anchors : PacketRegimeWitness C₀)
    (branch : Xw.square.BranchTestJetsIn G.room G.wide (J + 2) U branchJets ρ₀)
    (σ : G.SheetRoom) (fam : G.RoomFamily σ A) (fit : G.RoomBox σ R U)
    {branchValue : Space (n + k) → Space q}
    (native : WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      branchValue (limitJacobian P) ρT oldAnswer.working.controls A (d + 1))
    (erased : ∀ φ sign j, G.graph.erase (pathMark G.old S.context.firstBand φ sign j) = V.mark φ sign j)
    (sheets : RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag U A
      weight G.sidePower (J + 3) broad (d + 1) ρ broadRadius C p 0) (orderRoot : broad < J + 3) (C0 : 0 ≤ C)
    (marked : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → H.Ready (A.test i).path z.re →
        Nonempty (MarkedColumnSheet native i sign j z))
    (branchJet : max branchJets (J + 2) ≤ R.jetOrder) (branchTaylorOrder : max branchJets (J + 2) ≤ R.taylorOrder)
    {reserve : ℝ} {nonnegative : 0 ≤ reserve} (D : PreparedReferenceData A reserve nonnegative)
    (restriction : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)))
    (literal : ∀ i, A.test i = (D.reference.test i).weaken restriction)
    (angular : D.reference.InAngularRooms) (shape : LeftSlack.BlockShape F)
    {span step side lead : ℝ} {near near' : Set (ComplexSpace (n + q))}
    (service : oldAnswer.columnService R near order jets side lead span step reserve)
    (sideWeight : side ≤ R.minimumSideWeight) (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ oldAnswer.working.controls.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder)
    (span0 : 0 < span) (step0 : 0 ≤ step) (stepLead : lead ≤ step) (reserveFits : span + step + 3 ≤ reserve)
    (spanFits : 3 * oldAnswer.working.controls.safeIntervalLength + 9 < span)
    {trialPower : ℝ} (less : trialPower < V.power)
    (powers : ∀ i, (D.reference.test i).geometry.sidePower ≤ trialPower)
    (opened : IsOpen near') (ordinary : ∀ x ∈ near', (fun j => (x j).re) ∈ V.chart.ordinaryDomain)
    (serviceRoom : near' ⊆ near) (oldRoom : near' ⊆ oldAnswer.working.controls.ordinary.larger)
    (sweepRoom : near' ⊆ oldAnswer.good.sweeps.near)
    (probe : OrdinaryRoom (n + q) (Fin.append b u)) (probeFit : closure probe.larger ⊆ near')
    (orders : order + 3 ≤ J) {Hwide : RateThreshold m} (commonWide : CommonFar A Hwide)
    (readRoom : ∀ i (z : ℂ) sign j, z ∈ usablePacketBand (A.test i) sign j →
      0 < signedHeight sign z → Hwide.Ready (A.test i).path z.re →
      Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
        (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ probe.smaller)
    {Hcurve : RateThreshold m} (commonCurve : CommonFar A Hcurve) {B : ℝ} (B0 : 0 ≤ B)
    (curve : ∀ i (z u : ℝ), (A.test i).geometry.commonStart < z → (A.test i).geometry.commonStart < u →
      Hcurve.Ready (A.test i).path z → |u - z| ≤ 1 → ∀ t ∈ uIcc z u, ∀ j,
        ContDiffAt ℝ (order + 4 : ℕ) (fun s => compositeOldReference (A.test i) G.wide.value s j) t ∧
        ‖realJet (order + 4) (fun s => (compositeOldReference (A.test i) G.wide.value s j : ℂ)) t‖ ≤ B)
    (columnData : ∃ (H : RateThreshold m), CommonFar A H ∧
      ∀ i (v a : ℝ), (A.test i).geometry.commonStart < v → (A.test i).geometry.commonStart < a →
        H.Ready (A.test i).path v → |a - v| ≤ 1 →
        G.wide.value (packetRealSourcePath (A.test i) a) = branchValue (packetRealSourcePath (A.test i) a) ∧
        (A.test i).path.referenceBackground a = V.chart.realBackgroundFunction
          (realOrdinaryGraphInput (packetRealSourcePath (A.test i) a) (branchValue (packetRealSourcePath (A.test i) a))))
    (equation : Fin q → Fin v) (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (contextRoom : ProductRoom S.context) (context : (old ctx).core = contextRoom.core)
    (request : MemberColumnDemands (S := S) old oldAnswer.working g e ctx equation clean t d)
    {Hp : RateThreshold m} (commonPrior : CommonFar A Hp) {K p' : ℝ} (K0 : 0 ≤ K)
    (prior : ∀ s, BandsRead (G := G.graph) (memberAtlas (rootCore (old e).core) s) (memberClean clean s) A
      (fun i => pathMark G.old S.context.firstBand (A.test i).path.freeLog) t d Hp c K (bandSize A K) (bandMass A K p'))
    {δ width : ℝ} (δ0 : 0 < δ) (windowConstant : R.collarWindowConstant ≤ oldAnswer.working.controls.collarWindowConstant) :
    SelectedSolvedSafeReadWithin (G := G.graph) (e := e) (clean := clean) (t := t) (d := d) (c := c)
      (mark := fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      (A := A) oldAnswer branchValue δ width := by
  refine exists_quiet_reads_at_selected_safe_timesWithin oldAnswer δ0 (fun ε ε0 => ?_)
  obtain ⟨H, price, common, positive, quiet⟩ :=
    G.exists_quiet_columns_of_selected_answer_onProbe_atTrialPower oldAnswer on anchors branch σ fam fit native erased
      sheets orderRoot C0 marked branchJet branchTaylorOrder D restriction literal angular shape service
      sideWeight joins jet taylor span0 step0 stepLead reserveFits spanFits less powers opened ordinary
      serviceRoom oldRoom sweepRoom probe probeFit orders commonWide readRoom commonCurve B0 curve
      columnData equation atlas contextRoom context request commonPrior K0 prior ε0 windowConstant
  exact ⟨H, price, common, positive, fun i u safe => quiet i u safe.1 safe.2⟩

/-- The selected old answer serves the auxiliary safe columns of the
same primary sheet, using a probe fitted to the earlier service room.
Source: `04-calculus.tex:101–127,795–869,927–939,1077–1087`. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_safe_column_read_of_selected_answer_onProbe
    (G : SheetGraph Xw L weight) (oldAnswer : SelectedColumnAnswer (V.restrict cut) old g) (on : oldAnswer.servesAll)
    (anchors : PacketRegimeWitness C₀)
    (branch : Xw.square.BranchTestJetsIn G.room G.wide (J + 2) U branchJets ρ₀)
    (σ : G.SheetRoom) (fam : G.RoomFamily σ A) (fit : G.RoomBox σ R U)
    {branchValue : Space (n + k) → Space q}
    (native : WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      branchValue (limitJacobian P) ρT oldAnswer.working.controls A (d + 1))
    (erased : ∀ φ sign j, G.graph.erase (pathMark G.old S.context.firstBand φ sign j) = V.mark φ sign j)
    (sheets : RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag U A
      weight G.sidePower (J + 3) broad (d + 1) ρ broadRadius C p 0) (orderRoot : broad < J + 3) (C0 : 0 ≤ C)
    (marked : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → H.Ready (A.test i).path z.re →
        Nonempty (MarkedColumnSheet native i sign j z))
    (branchJet : max branchJets (J + 2) ≤ R.jetOrder) (branchTaylorOrder : max branchJets (J + 2) ≤ R.taylorOrder)
    {reserve : ℝ} {nonnegative : 0 ≤ reserve} (D : PreparedReferenceData A reserve nonnegative)
    (restriction : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)))
    (literal : ∀ i, A.test i = (D.reference.test i).weaken restriction)
    (angular : D.reference.InAngularRooms) (shape : LeftSlack.BlockShape F)
    {span step side lead : ℝ} {near near' : Set (ComplexSpace (n + q))}
    (service : oldAnswer.columnService R near order jets side lead span step reserve)
    (sideWeight : side ≤ R.minimumSideWeight) (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ oldAnswer.working.controls.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder)
    (span0 : 0 < span) (step0 : 0 ≤ step) (stepLead : lead ≤ step) (reserveFits : span + step + 3 ≤ reserve)
    (spanFits : 3 * oldAnswer.working.controls.safeIntervalLength + 9 < span)
    (less : G.outer < V.power) (powers : ∀ i, (D.reference.test i).geometry.sidePower ≤ G.outer)
    (opened : IsOpen near') (ordinary : ∀ x ∈ near', (fun j => (x j).re) ∈ V.chart.ordinaryDomain)
    (serviceRoom : near' ⊆ near) (oldRoom : near' ⊆ oldAnswer.working.controls.ordinary.larger)
    (sweepRoom : near' ⊆ oldAnswer.good.sweeps.near)
    (probe : OrdinaryRoom (n + q) (Fin.append b u)) (probeFit : closure probe.larger ⊆ near')
    (orders : order + 3 ≤ J) {Hwide : RateThreshold m} (commonWide : CommonFar A Hwide)
    (readRoom : ∀ i (z : ℂ) sign j, z ∈ usablePacketBand (A.test i) sign j →
      0 < signedHeight sign z → Hwide.Ready (A.test i).path z.re →
      Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
        (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ probe.smaller)
    {Hcurve : RateThreshold m} (commonCurve : CommonFar A Hcurve) {B : ℝ} (B0 : 0 ≤ B)
    (curve : ∀ i (z u : ℝ), (A.test i).geometry.commonStart < z → (A.test i).geometry.commonStart < u →
      Hcurve.Ready (A.test i).path z → |u - z| ≤ 1 → ∀ t ∈ uIcc z u, ∀ j,
        ContDiffAt ℝ (order + 4 : ℕ) (fun s => compositeOldReference (A.test i) G.wide.value s j) t ∧
        ‖realJet (order + 4) (fun s => (compositeOldReference (A.test i) G.wide.value s j : ℂ)) t‖ ≤ B)
    (columnData : ∃ (H : RateThreshold m), CommonFar A H ∧
      ∀ i (v a : ℝ), (A.test i).geometry.commonStart < v → (A.test i).geometry.commonStart < a →
        H.Ready (A.test i).path v → |a - v| ≤ 1 →
        G.wide.value (packetRealSourcePath (A.test i) a) = branchValue (packetRealSourcePath (A.test i) a) ∧
        (A.test i).path.referenceBackground a = V.chart.realBackgroundFunction
          (realOrdinaryGraphInput (packetRealSourcePath (A.test i) a) (branchValue (packetRealSourcePath (A.test i) a))))
    (equation : Fin q → Fin v) (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (contextRoom : ProductRoom S.context) (context : (old ctx).core = contextRoom.core)
    (request : MemberColumnDemands (S := S) old oldAnswer.working g e ctx equation clean t d)
    {Hp : RateThreshold m} (commonPrior : CommonFar A Hp) {K p' : ℝ} (K0 : 0 ≤ K)
    (prior : ∀ s, BandsRead (G := G.graph) (memberAtlas (rootCore (old e).core) s) (memberClean clean s) A
      (fun i => pathMark G.old S.context.firstBand (A.test i).path.freeLog) t d Hp c K (bandSize A K) (bandMass A K p'))
    {δ width : ℝ} (δ0 : 0 < δ) (windowConstant : R.collarWindowConstant ≤ oldAnswer.working.controls.collarWindowConstant) :
    SelectedSolvedSafeReadWithin (G := G.graph) (e := e) (clean := clean) (t := t) (d := d) (c := c)
      (mark := fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      (A := A) oldAnswer branchValue δ width :=
  G.exists_safe_column_read_of_selected_answer_onProbe_atTrialPower oldAnswer on anchors branch σ fam fit native erased
    sheets orderRoot C0 marked branchJet branchTaylorOrder D restriction literal angular shape service
    sideWeight joins jet taylor span0 step0 stepLead reserveFits spanFits less powers opened ordinary
    serviceRoom oldRoom sweepRoom probe probeFit orders commonWide readRoom commonCurve B0 curve
    columnData equation atlas contextRoom context request commonPrior K0 prior δ0 windowConstant

#print axioms Hilbert16.CleanRoom.SheetGraph.exists_safe_column_read_of_selected_answer_onProbe_atTrialPower
#print axioms Hilbert16.CleanRoom.SheetGraph.exists_safe_column_read_of_selected_answer_onProbe

/-- At the prepared request margin, the paired curve and the real
centres of one fitted probe supply the selected member's safe-column
reply on the same primary sheet.
Source: `04-calculus.tex:101–127,795–869,927–939,1077–1087`. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_prepared_safe_column_read_onProbe_atTrialPower
    (G : SheetGraph Xw L weight) (oldAnswer : SelectedColumnAnswer (V.restrict cut) old g) (on : oldAnswer.servesAll)
    (anchors : PacketRegimeWitness C₀)
    (branch : Xw.square.BranchTestJetsIn G.room G.wide (J + 2) U branchJets ρ₀)
    (σ : G.SheetRoom) (fam : G.RoomFamily σ A) (fit : G.RoomBox σ R U)
    (native : WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      G.wide.value (limitJacobian P) ρT oldAnswer.working.controls A (d + 1))
    (erased : ∀ φ sign j, G.graph.erase (pathMark G.old S.context.firstBand φ sign j) = V.mark φ sign j)
    (sheets : RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag U A
      weight G.sidePower (J + 3) broad (d + 1) ρ broadRadius C p 0) (orderRoot : broad < J + 3) (C0 : 0 ≤ C)
    (marked : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → H.Ready (A.test i).path z.re →
        Nonempty (MarkedColumnSheet native i sign j z))
    {reserve : ℝ} {nonnegative : 0 ≤ reserve} (D : PreparedReferenceData A reserve nonnegative)
    (restriction : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)))
    (literal : ∀ i, A.test i = (D.reference.test i).weaken restriction)
    (angular : D.reference.InAngularRooms)
    {step side lead : ℝ} {near ambient : Set (ComplexSpace (n + q))} {callerNear : Set (ComplexSpace n)}
    (service : oldAnswer.columnService R near order jets side lead 13 step reserve)
    (controls : TrialControls G.graph callerNear oldAnswer.working.controls side
      (max (order + 4) (max jets (max branchJets (J + 2)))) R)
    (step0 : 0 ≤ step) (stepLead : lead ≤ step) (reserveFits : 16 + step ≤ reserve)
    (safe : oldAnswer.working.controls.safeIntervalLength ≤ 1)
    {trialPower : ℝ} (less : trialPower < V.power)
    (powers : ∀ i, (D.reference.test i).geometry.sidePower ≤ trialPower)
    (opened : IsOpen ambient)
    (ambientFit : ambient ⊆ ((near ∩ oldAnswer.working.controls.ordinary.larger) ∩ oldAnswer.good.sweeps.near) ∩
      {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain})
    (probe : OrdinaryRoom (n + q) (Fin.append b u)) (probeFit : closure probe.larger ⊆ ambient)
    (orders : order + 3 ≤ J) {H : RateThreshold m} (common : CommonFar A H)
    (readRoom : ∀ i (z : ℂ) sign j, z ∈ usablePacketBand (A.test i) sign j →
      0 < signedHeight sign z → H.Ready (A.test i).path z.re →
      Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
        (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ probe.smaller)
    {B : ℝ} (B0 : 0 ≤ B)
    (curve : ∀ i (z u : ℝ), (A.test i).geometry.commonStart < z → (A.test i).geometry.commonStart < u →
      H.Ready (A.test i).path z → |u - z| ≤ 1 → ∀ t ∈ uIcc z u, ∀ j,
        ContDiffAt ℝ (order + 4 : ℕ) (fun s => compositeOldReference (A.test i) G.wide.value s j) t ∧
        ‖realJet (order + 4) (fun s => (compositeOldReference (A.test i) G.wide.value s j : ℂ)) t‖ ≤ B)
    (equation : Fin q → Fin v) (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (contextRoom : ProductRoom S.context) (context : (old ctx).core = contextRoom.core)
    (request : MemberColumnDemands (S := S) old oldAnswer.working g e ctx equation clean t d)
    {Hp : RateThreshold m} (commonPrior : CommonFar A Hp) {K p' : ℝ} (K0 : 0 ≤ K)
    (prior : ∀ s, BandsRead (G := G.graph) (memberAtlas (rootCore (old e).core) s) (memberClean clean s) A
      (fun i => pathMark G.old S.context.firstBand (A.test i).path.freeLog) t d Hp c K (bandSize A K) (bandMass A K p'))
    {δ width : ℝ} (δ0 : 0 < δ) (windowConstant : R.collarWindowConstant ≤ oldAnswer.working.controls.collarWindowConstant) :
    SelectedSolvedSafeReadWithin (G := G.graph) (e := e) (clean := clean) (t := t) (d := d) (c := c)
      (mark := fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      (A := A) oldAnswer G.wide.value δ width := by
  have shape := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  have paths (i : ι) : (D.reference.test i).path = (A.test i).path := by
    rw [literal i]
    rfl
  have enough : 4 ≤ reserve := by linarith
  obtain ⟨Hbackground, commonBackground, background⟩ :=
    G.exists_prepared_wide_column_background σ fam fit enough D paths shape
  exact G.exists_safe_column_read_of_selected_answer_onProbe_atTrialPower oldAnswer on anchors branch σ fam fit native erased
    sheets orderRoot C0 marked
    ((le_max_of_le_right (le_max_of_le_right le_rfl)).trans controls.jets_le)
    ((le_max_of_le_right (le_max_of_le_right le_rfl)).trans controls.taylor_le)
    D restriction literal angular shape service controls.side_le controls.ceilings
    ((le_max_of_le_right (le_max_left _ _)).trans controls.jets_le)
    ((le_max_of_le_right (le_max_left _ _)).trans controls.taylor_le)
    (by norm_num) step0 stepLead (by linarith) (by linarith) less powers opened
    (fun _ hz => (ambientFit hz).2) (fun _ hz => (ambientFit hz).1.1.1)
    (fun _ hz => (ambientFit hz).1.1.2) (fun _ hz => (ambientFit hz).1.2)
    probe probeFit orders common readRoom common B0 curve
    ⟨Hbackground, commonBackground, fun i v u hv hu ready close =>
      ⟨rfl, background i v u hv hu ready close⟩⟩
    equation atlas contextRoom context request commonPrior K0 prior δ0 windowConstant

/-- At the prepared request margin, the paired curve and the real
centres of one fitted probe supply the selected member's safe-column
reply on the same primary sheet.
Source: `04-calculus.tex:101–127,795–869,927–939,1077–1087`. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_prepared_safe_column_read_onProbe
    (G : SheetGraph Xw L weight) (oldAnswer : SelectedColumnAnswer (V.restrict cut) old g) (on : oldAnswer.servesAll)
    (anchors : PacketRegimeWitness C₀)
    (branch : Xw.square.BranchTestJetsIn G.room G.wide (J + 2) U branchJets ρ₀)
    (σ : G.SheetRoom) (fam : G.RoomFamily σ A) (fit : G.RoomBox σ R U)
    (native : WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      G.wide.value (limitJacobian P) ρT oldAnswer.working.controls A (d + 1))
    (erased : ∀ φ sign j, G.graph.erase (pathMark G.old S.context.firstBand φ sign j) = V.mark φ sign j)
    (sheets : RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag U A
      weight G.sidePower (J + 3) broad (d + 1) ρ broadRadius C p 0) (orderRoot : broad < J + 3) (C0 : 0 ≤ C)
    (marked : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → H.Ready (A.test i).path z.re →
        Nonempty (MarkedColumnSheet native i sign j z))
    {reserve : ℝ} {nonnegative : 0 ≤ reserve} (D : PreparedReferenceData A reserve nonnegative)
    (restriction : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)))
    (literal : ∀ i, A.test i = (D.reference.test i).weaken restriction)
    (angular : D.reference.InAngularRooms)
    {step side lead : ℝ} {near ambient : Set (ComplexSpace (n + q))} {callerNear : Set (ComplexSpace n)}
    (service : oldAnswer.columnService R near order jets side lead 13 step reserve)
    (controls : TrialControls G.graph callerNear oldAnswer.working.controls side
      (max (order + 4) (max jets (max branchJets (J + 2)))) R)
    (step0 : 0 ≤ step) (stepLead : lead ≤ step) (reserveFits : 16 + step ≤ reserve)
    (safe : oldAnswer.working.controls.safeIntervalLength ≤ 1)
    (less : G.outer < V.power) (powers : ∀ i, (D.reference.test i).geometry.sidePower ≤ G.outer)
    (opened : IsOpen ambient)
    (ambientFit : ambient ⊆ ((near ∩ oldAnswer.working.controls.ordinary.larger) ∩ oldAnswer.good.sweeps.near) ∩
      {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain})
    (probe : OrdinaryRoom (n + q) (Fin.append b u)) (probeFit : closure probe.larger ⊆ ambient)
    (orders : order + 3 ≤ J) {H : RateThreshold m} (common : CommonFar A H)
    (readRoom : ∀ i (z : ℂ) sign j, z ∈ usablePacketBand (A.test i) sign j →
      0 < signedHeight sign z → H.Ready (A.test i).path z.re →
      Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
        (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ probe.smaller)
    {B : ℝ} (B0 : 0 ≤ B)
    (curve : ∀ i (z u : ℝ), (A.test i).geometry.commonStart < z → (A.test i).geometry.commonStart < u →
      H.Ready (A.test i).path z → |u - z| ≤ 1 → ∀ t ∈ uIcc z u, ∀ j,
        ContDiffAt ℝ (order + 4 : ℕ) (fun s => compositeOldReference (A.test i) G.wide.value s j) t ∧
        ‖realJet (order + 4) (fun s => (compositeOldReference (A.test i) G.wide.value s j : ℂ)) t‖ ≤ B)
    (equation : Fin q → Fin v) (atlas : ∀ r, (old (equation r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (contextRoom : ProductRoom S.context) (context : (old ctx).core = contextRoom.core)
    (request : MemberColumnDemands (S := S) old oldAnswer.working g e ctx equation clean t d)
    {Hp : RateThreshold m} (commonPrior : CommonFar A Hp) {K p' : ℝ} (K0 : 0 ≤ K)
    (prior : ∀ s, BandsRead (G := G.graph) (memberAtlas (rootCore (old e).core) s) (memberClean clean s) A
      (fun i => pathMark G.old S.context.firstBand (A.test i).path.freeLog) t d Hp c K (bandSize A K) (bandMass A K p'))
    {δ width : ℝ} (δ0 : 0 < δ) (windowConstant : R.collarWindowConstant ≤ oldAnswer.working.controls.collarWindowConstant) :
    SelectedSolvedSafeReadWithin (G := G.graph) (e := e) (clean := clean) (t := t) (d := d) (c := c)
      (mark := fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      (A := A) oldAnswer G.wide.value δ width :=
  G.exists_prepared_safe_column_read_onProbe_atTrialPower oldAnswer on anchors branch σ fam fit native erased
    sheets orderRoot C0 marked D restriction literal angular service controls step0 stepLead reserveFits safe less powers
    opened ambientFit probe probeFit orders common readRoom B0 curve equation atlas contextRoom context request
    commonPrior K0 prior δ0 windowConstant

#print axioms Hilbert16.CleanRoom.SheetGraph.exists_prepared_safe_column_read_onProbe_atTrialPower
#print axioms Hilbert16.CleanRoom.SheetGraph.exists_prepared_safe_column_read_onProbe

end Hilbert16.CleanRoom.Series
