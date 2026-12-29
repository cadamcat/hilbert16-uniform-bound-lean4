import Hilbert16.CleanRoom.Calculus.ReservedColumnGroups
import Hilbert16.CleanRoom.Calculus.PreparedSheetColumnOrder
import Hilbert16.CleanRoom.Calculus.PreparedColumnCurve
import Hilbert16.CleanRoom.Calculus.PreparedReservedColumnGroups
import Hilbert16.CleanRoom.Calculus.PreparedNativeColumnTargets
import Hilbert16.CleanRoom.Calculus.SelectedColumnAnswer
import Hilbert16.CleanRoom.Calculus.ExpensiveColumnPoints
/-! # The prepared safe-column reply of a solved member

The recorded roots prescribe the complex sheet inputs. The paired
ordinary tests also pass through the original safe real columns.
One old reply in each of the finitely many entering geometries
then pays the improved jets of every requested source.
Source: `03-separation.tex:91–124,149–205`;
`04-calculus.tex:101–127,223–241,905–977,1077–1086`.
-/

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
  (law : ListAnswers (V.restrict cut) old g) {a : law.Answer}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {U : Set (Space n)} {order J branchJets broad d jets : ℕ} {ρ ρT ρ₀ broadRadius C p : ℝ}
  {e ctx : Fin v} {clean : Bool} {t : Finset (OldItem m q)} {c : ℝ}

section SelectedAnswer

open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

private structure SelectedReservedColumnFamily
    (oldAnswer : SelectedColumnAnswer (V.restrict cut) old g) {ν : Type} {Q : PacketRequest m n k b}
    {E : ControlledPacketTests F b Q ν} {near' : Set (ComplexSpace (n + q))} {order : ℕ}
    {Y : WindowFrameTrials V.chart near' order E}
    (short : WindowFrameServing V.chart V.mark V.power oldAnswer.working.controls Y) where
  reserve : ℝ
  reserve0 : 0 ≤ reserve
  fit : oldAnswer.working.controls.Refines (oldAnswer.working.controls.withBackstep
    (oldAnswer.working.controls.backstep + reserve) (le_add_of_nonneg_right reserve0))
  long : WindowFrameServing V.chart V.mark V.power (oldAnswer.working.controls.withBackstep
    (oldAnswer.working.controls.backstep + reserve) (le_add_of_nonneg_right reserve0)) Y
  floor : FloorAfterStarts long.actual
  same : short.actual = long.actual.weaken fit rfl
  reply : oldAnswer.earlierReply reserve0 fit
  request : PacketRequest m (n + q) k (Fin.append b u)
  sweep : ControlledPacketTests F (Fin.append b u) request ν
  sweepPath : ∀ i, (sweep.test i).path = (long.actual.test i).path
  sweepStart : ∀ i, (sweep.test i).geometry.commonStart ≤ (long.actual.test i).geometry.commonStart
  sweepJet : oldAnswer.good.sweeps.order ≤ request.jetOrder
  sweepTaylor : oldAnswer.good.sweeps.order ≤ request.taylorOrder
  sweepTuned : ∀ i,
    ExplicitRulesTo (E.test i).path ((E.test i).workingAnchor - Q.backstep) → TunedFreeRules (sweep.test i).path

/-- The prepared ordinary trial and the actual old answer give
one common quiet read at every expensive point of an old good column.
The fitted probe bounds the first strips. The ensuing two-column
correction uses the open ordinary service room. The selected trial
power lies strictly inside the power of the old answer.
Source: `04-calculus.tex:101–127,795–869,927–939,1077–1087`. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_quiet_columns_of_selected_answer_onProbe_atTrialPower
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
    {δ : ℝ} (δ0 : 0 < δ) (windowConstant : R.collarWindowConstant ≤ oldAnswer.working.controls.collarWindowConstant) :
    ∃ (H : RateThreshold m) (price : ℝ), CommonFar A H ∧ 0 < price ∧
      ∀ i u, (A.test i).geometry.commonStart < u →
        realOrdinaryGraphInput (packetRealSourcePath (A.test i) u) (branchValue (packetRealSourcePath (A.test i) u)) ∈
          oldAnswer.good.sets δ none →
        ∀ sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → H.Ready (A.test i).path z.re →
          ColumnPoint (A.test i) u sign j z → (((A.test i).geometry.determination sign j).scale j z).re <
            (A.test i).path.enteringExceptional j →
          ∀ s, QuietReadAt (G := G.graph) (memberAtlas (rootCore (old e).core) s) (memberClean clean s)
            (A.test i) (pathMark G.old S.context.firstBand (A.test i).path.freeLog) t d c price sign j z := by
  classical
  have workingPower (i : ι) : (A.test i).geometry.sidePower ≤ V.power := by
    rw [literal i]
    change (D.reference.test i).geometry.sidePower ≤ V.power
    exact (powers i).trans less.le
  have paths (i : ι) : (D.reference.test i).path = (A.test i).path := by rw [literal i]; rfl
  have real (i : ι) : packetRealSourcePath (D.reference.test i) = packetRealSourcePath (A.test i) := by
    funext t
    rw [literal i]
    rfl
  have explicitShort (i : ι) : ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep) := by
    rw [← paths i]
    exact (D.explicit i).mono (sub_le_self _ nonnegative)
  obtain ⟨Hbranch, commonBranch, branchAt⟩ := columnData
  obtain ⟨level, large⟩ := exists_ownSize_large A fam.angular 1
  let largeGate := farThreshold m level
  let additional : RateThreshold m := ⟨Hbranch.comparisons ++ largeGate.comparisons⟩
  have commonAdditional : CommonFar A additional := commonBranch.append (farThreshold_common A level)
  obtain ⟨M, E, M0, E0, targets⟩ := G.exists_prepared_native_column_targets_on (order := order) anchors branch σ fam fit native sheets orderRoot C0
    marked branchJet branchTaylorOrder commonWide readRoom
  obtain ⟨Hn, κ, data, sheet, commonN, slow, _, paid, curves, targetInput, cover⟩ :=
    targets 1 one_pos additional commonAdditional
  have centre (i : κ) : Blueprint.complexify (data.curve i (data.point i).re) ∈ probe.smaller :=
    data.value i
  have cutAt (i : κ) : (A.test (data.member i)).geometry.commonStart < (data.point i).re :=
    ((A.test (data.member i)).geometry.common_start (data.sign i) (data.band i)).symm.trans_lt (data.usable i).1.1
  have smooth (i : κ) (u : ℝ) (pair : data.ExpensivePair i u)
      (ready : Hcurve.Ready (A.test (data.member i)).path (data.point i).re) (close : |u - (data.point i).re| ≤ 1) :
      ∀ t ∈ uIcc (data.point i).re u, ∀ j,
        ContDiffAt ℝ (order + 4 : ℕ) (fun s => data.curve i s j) t ∧
        ‖realJet (order + 4) (fun s => (data.curve i s j : ℂ)) t‖ ≤ B := by
    rw [funext (curves i)]
    exact curve (data.member i) (data.point i).re u (cutAt i) pair.1 ready close
  have select : ∃ (Hc : RateThreshold m), CommonFar A Hc ∧
      ∃ (ν : Type) (pick : ν → κ) (column : ν → ℝ)
        (Y : WindowFrameTrials V.chart near' order (D.reference.reindex (data.member ∘ pick)))
        (served : WindowFrameServing V.chart V.mark V.power oldAnswer.working.controls Y),
        ((oldAnswer.IsOrdinary ∧ FloorAfterStarts served.actual ∧ oldAnswer.good.sweeps.order ≤ oldAnswer.working.controls.jetOrder ∧
          oldAnswer.good.sweeps.order ≤ oldAnswer.working.controls.taylorOrder) ∨
          Nonempty (SelectedReservedColumnFamily oldAnswer served)) ∧
        (∀ i, (served.actual.test i).geometry.commonStart = (data.point (pick i)).re - span) ∧
        (∀ i, Y.sign i = data.sign (pick i) ∧ Y.band i = data.band (pick i) ∧ Y.point i = data.point (pick i)) ∧
        (∀ i, Y.input i = Fin.append (data.target (pick i))
          (fun l => Complex.exp ((A.test (data.member (pick i))).path.freeLog (data.point (pick i)) l))) ∧
        (∀ i, Y.tests.reference i (column i) = data.curve (pick i) (column i)) ∧
        (∀ i, data.ExpensivePair (pick i) (column i) ∧
          |column i - (data.point (pick i)).re| ≤ oldAnswer.working.controls.safeIntervalLength ∧
          |column i - (data.point (pick i)).re| ≤ 1) ∧
        ∀ i u, data.ExpensivePair i u → Hc.Ready (A.test (data.member i)).path (data.point i).re →
          ∃ j, pick j = i ∧ column j = u := by
    cases oldAnswer with
    | ordinary law a =>
      rcases service with ⟨⟨direct, backstep⟩ | reserved, sweepJet, sweepTaylor⟩ | higher
      · obtain ⟨H, common, ν, pick, column, Y, served, floor, rest⟩ :=
          exists_prepared_expensive_column_trials_onRoom (T := data) (D := D) V.toWideChart anchors.flag_saturated direct sideWeight joins jet taylor
            backstep fam.angular angular shape less powers paths opened ordinary serviceRoom oldRoom span0 step0 stepLead reserveFits
            probe probeFit orders M0 E0 commonCurve B0 smooth slow centre
        exact ⟨H, common, ν, pick, column, Y, served, Or.inl ⟨trivial, floor, sweepJet, sweepTaylor⟩, rest⟩
      · obtain ⟨admission⟩ := reserved
        obtain ⟨H, common, ν, pick, column, Y, served, long, floor, same, rest⟩ :=
          exists_prepared_expensive_column_trials_reserved_onRoom (T := data) (D := D) V.toWideChart anchors.flag_saturated
            admission.nonnegative admission.shortFit admission.service sideWeight joins jet taylor
            admission.anchored fam.angular angular shape less powers paths opened ordinary serviceRoom oldRoom
            span0 step0 stepLead admission.early probe probeFit orders M0 E0 commonCurve B0 smooth slow centre
        refine ⟨H, common, ν, pick, column, Y, served, Or.inr ⟨⟨admission.oldReserve, admission.nonnegative,
          admission.shortFit, long, floor, same, @admission.reply, _, long.actual, (fun _ => rfl), (fun _ => le_rfl),
          sweepJet, sweepTaylor, ?_⟩⟩, rest⟩
        intro i rules
        exact (long.explicitRules i rules (fun l =>
          FreePath.monotoneOn_freeReferenceLog _ rules.tuned.follows l)).tuned
      · obtain ⟨higher⟩ := higher
        obtain ⟨H, common, ν, pick, column, Y, served, long, high, floor, same, path, start, rest⟩ :=
          exists_prepared_expensive_column_trials_atSweepOrder_onRoom (T := data) (D := D) V.toWideChart anchors.flag_saturated
            higher.nonnegative (law.good a).sweeps.order higher.shortFit higher.service sideWeight joins jet taylor
            higher.anchored fam.angular angular shape less powers paths opened ordinary serviceRoom oldRoom
            span0 step0 stepLead higher.early probe probeFit orders M0 E0 commonCurve B0 smooth slow centre
        refine ⟨H, common, ν, pick, column, Y, served, Or.inr ⟨⟨higher.oldReserve, higher.nonnegative,
          higher.shortFit, long, floor, same, @higher.reply, _, high.actual, path, (fun i => (start i).le),
          le_max_left _ _, le_max_left _ _, ?_⟩⟩, rest⟩
        intro i rules
        exact (high.explicitRules i rules (fun l =>
          FreePath.monotoneOn_freeReferenceLog _ rules.tuned.follows l)).tuned
    | admitted law a short =>
      obtain ⟨higher⟩ := service
      obtain ⟨H, common, ν, pick, column, Y, served, long, high, floor, same, path, start, rest⟩ :=
        exists_prepared_expensive_column_trials_atSweepOrder_onRoom (T := data) (D := D) V.toWideChart anchors.flag_saturated
          higher.nonnegative (law.good a).sweeps.order (refines_replyReference (law.working a).controls higher.nonnegative) higher.service sideWeight joins jet taylor
          higher.anchored fam.angular angular shape less powers paths opened ordinary serviceRoom oldRoom
          span0 step0 stepLead higher.early probe probeFit orders M0 E0 commonCurve B0 smooth slow centre
      refine ⟨H, common, ν, pick, column, Y, served, Or.inr ⟨⟨higher.oldReserve, higher.nonnegative,
        (refines_replyReference (law.working a).controls higher.nonnegative), long, floor, same, higher.enough, _, high.actual, path, (fun i => (start i).le),
        le_max_left _ _, le_max_left _ _, ?_⟩⟩, rest⟩
      intro i rules
      exact (high.explicitRules i rules (fun l =>
        FreePath.monotoneOn_freeReferenceLog _ rules.tuned.follows l)).tuned
  obtain ⟨Hc, commonC, ν, pick, column, Y, served, receipt, start, places, input, realMatch, pairs, hit⟩ := select
  let member := data.member ∘ pick
  have refPath (i : ν) : ((D.reference.reindex member).test i).path = (A.test (member i)).path := paths (member i)
  have oldExplicit (i : ν) : ExplicitRulesTo (D.reference.test (member i)).path
      ((D.reference.test (member i)).workingAnchor - (R.backstep + reserve)) := by
    have old := (D.reference.test (member i)).geometry_backstep
    change (D.reference.test (member i)).geometry.commonStart = _ - (R.backstep + reserve) at old
    rw [← old, D.cut]
    exact D.explicit (member i)
  have carried : V.carrier.Carries served.actual := V.carrier_carries.mpr
    ⟨fun i => served.explicitRules i (oldExplicit i) (fun l =>
      FreePath.monotoneOn_freeReferenceLog _ (oldExplicit i).tuned.follows l),
      fun i => (served.side_power i).le, served.references, served.taylor⟩
  have controls (i : ν) := (RateThreshold.ready_append Hbranch largeGate).mp (paid (pick i))
  have readBranch (i : ν) := branchAt (member i) (data.point (pick i)).re (column i) (cutAt (pick i)) (pairs i).1.1
    (controls i).1 (pairs i).2.2
  have columnMatch (i : ν) : Y.tests.reference i (column i) =
      compositeOldReference ((D.reference.reindex member).test i) branchValue (column i) := by
    rw [realMatch, curves]
    change Fin.append ((A.test (member i)).ordinary.real_reference (column i))
      (G.wide.value (packetRealSourcePath (A.test (member i)) (column i))) =
      Fin.append ((D.reference.test (member i)).ordinary.real_reference (column i))
        (branchValue (packetRealSourcePath (D.reference.test (member i)) (column i)))
    have ordinaryRef : (A.test (member i)).ordinary.real_reference = (D.reference.test (member i)).ordinary.real_reference := by
      rw [literal (member i)]
      rfl
    rw [(readBranch i).1, congrFun (real (member i)) (column i), ordinaryRef]
  have realOld (i : ν) : realOrdinaryGraphInput (packetRealSourcePath ((D.reference.reindex member).test i) (column i))
      (branchValue (packetRealSourcePath ((D.reference.reindex member).test i) (column i))) =
      realOrdinaryGraphInput (packetRealSourcePath (A.test (member i)) (column i))
      (branchValue (packetRealSourcePath (A.test (member i)) (column i))) := by
    rw [show (D.reference.reindex member).test i = D.reference.test (member i) from rfl, real (member i)]
  have background (i : ν) : (served.actual.test i).path.referenceBackground (column i) = (A.test (member i)).path.referenceBackground (column i) := by
    have before : (served.actual.test i).workingAnchor - oldAnswer.working.controls.backstep < column i := by
      rw [← (served.actual.test i).geometry_backstep, start]
      have span1 : 1 < span := by linarith [oldAnswer.working.controls.safeIntervalLength_positive]
      linarith only [span1, (abs_le.mp (pairs i).2.2).1]
    have read := (served.references i (column i) before).2
    have inputReal : packetRealSourcePath (served.actual.test i) (column i) =
        realOrdinaryGraphInput (packetRealSourcePath (A.test (member i)) (column i))
          (branchValue (packetRealSourcePath (A.test (member i)) (column i))) := by
      rw [← realOld]
      change Fin.append ((served.actual.test i).ordinary.real_reference (column i)) _ = _
      rw [served.ordinary, Y.tests.test_reference, columnMatch, served.free_log]
      exact freePathInput_composite ((D.reference.reindex member).test i) branchValue (column i)
    rw [inputReal] at read
    exact read.trans (readBranch i).2.symm
  have expensive (i : ν) := expensive_column_point
    (A := A) explicitShort (data.usable (pick i))
    (large _ _ _ _ (data.usable (pick i)).1 (farThreshold_ready (controls i).2)).1 (pairs i).1.2.2
  obtain ⟨parameters, _, geometry⟩ := fam.angular
  have angles' : ∃ angles : Fin m → ℝ, (∀ j, 0 < angles j) ∧
      (∀ i j, (A.test (member i)).geometry.epsilon j = angles j) ∧
      ∀ j, 4 * angles j ≤ oldAnswer.working.controls.maximumJoinEpsilon j := by
    rcases isEmpty_or_nonempty ν with empty | ⟨⟨i⟩⟩
    · exact ⟨fun j => oldAnswer.working.controls.maximumJoinEpsilon j / 4,
        fun j => by have := oldAnswer.working.controls.maximumJoinEpsilon_positive j; positivity,
        fun j => (empty.false j).elim, fun _ => by linarith⟩
    · refine ⟨parameters.epsilon, ?_, fun i j => (geometry (member i)).1 j, ?_⟩
      · intro j
        rw [← (geometry (member i)).1 j]
        exact (A.test (member i)).geometry.epsilon_positive j
      · intro j
        rw [← (geometry (member i)).1 j]
        exact (mul_le_mul_of_nonneg_left ((A.test (member i)).join_epsilon_guard j) (by norm_num)).trans (joins j)
  obtain ⟨angles, angles0, angleAt, angleLe⟩ := angles'
  have pairReceipt (i : ν) : ∃ s : MarkedColumnSheet native (member i) (Y.sign i) (Y.band i) (Y.point i),
      Y.input i = (G.graph.atDepth (Y.sign i) (Y.band i).castSucc).graphInput s.sheet.representative
        ((A.test (member i)).input (Y.point i)) := by
    rw [(places i).1, (places i).2.1, (places i).2.2]
    exact ⟨sheet (pick i), (input i).trans (targetInput (pick i))⟩
  choose dataSheet dataInput using pairReceipt
  have positive (i : ν) : 0 < (Y.band i).val := by rw [(places i).2.1]; exact (expensive i).2.2.1
  have free (i : ν) : (⟨(Y.band i).val - 1, by omega⟩ : Fin m) ∈ range F.freeNode := by
    obtain ⟨l, hl⟩ := (expensive i).2.2.2.1
    refine ⟨l, Fin.ext ?_⟩
    change (F.freeNode l).val = (Y.band i).val - 1
    rw [(places i).2.1]
    exact congrArg Fin.val hl
  have below (i : ν) : Y.point i ∈ ((A.test (member i)).geometry.room (Y.sign i) (Y.band i)).belowSide := by
    rw [(places i).1, (places i).2.1, (places i).2.2]
    exact data.usable (pick i)
  have columnPoint (i : ν) : ColumnPoint (A.test (member i)) (column i) (Y.sign i) (Y.band i) (Y.point i) := by
    rw [(places i).1, (places i).2.1, (places i).2.2]
    exact (pairs i).1.2.1
  have width (i : ν) : |column i - (Y.point i).re| ≤ oldAnswer.working.controls.safeIntervalLength ∧
      |column i - (Y.point i).re| ≤ 1 := by rw [(places i).2.2]; exact (pairs i).2
  have quietReply : ∃ (Hq : RateThreshold m) (price : ℝ), CommonFar (D.reference.reindex member) Hq ∧ 0 < price ∧
      ∀ i, Hq.Ready ((D.reference.reindex member).test i).path (Y.point i).re →
        realOrdinaryGraphInput (packetRealSourcePath ((D.reference.reindex member).test i) (column i))
          (branchValue (packetRealSourcePath ((D.reference.reindex member).test i) (column i))) ∈
          oldAnswer.good.sets δ none →
        ∀ s, QuietReadAt (G := G.graph) (memberAtlas (rootCore (old e).core) s) (memberClean clean s)
          (A.test (member i)) (pathMark G.old S.context.firstBand (A.test (member i)).path.freeLog)
          t d c price (Y.sign i) (Y.band i) (Y.point i) := by
    rcases receipt with ⟨directAvailable, floor, sweepJet, sweepTaylor⟩ | actual
    · cases oldAnswer with
      | ordinary law a =>
        change law.On a univ at on
        exact exists_quiet_reads_of_column_groups law on native erased served carried shape floor
            δ0 sweepJet sweepTaylor (Y.box_near.trans sweepRoom) equation atlas contextRoom context request member refPath column commonPrior
            K0 prior (fun i => by rw [start, (places i).2.2]) spanFits (fun i => workingPower (member i))
            angles angles0 angleAt angleLe windowConstant (fun i => (pairs i).1.1) width columnMatch background
            positive free below columnPoint dataSheet dataInput
      | admitted law a short =>
        exact False.elim directAvailable
    · obtain ⟨actual⟩ := actual
      have kept (i : ν) : (served.actual.test i) = (actual.long.actual.test i).weaken actual.fit := by
        rw [actual.same]
        rfl
      have late (i : ν) :
          (actual.long.actual.test i).workingAnchor - oldAnswer.working.controls.backstep < (Y.point i).re := by
        change ((actual.long.actual.test i).weaken actual.fit).workingAnchor -
          oldAnswer.working.controls.backstep < (Y.point i).re
        rw [← kept, ← (served.actual.test i).geometry_backstep, start, (places i).2.2]
        linarith
      have startLong (i : ν) :
          (actual.long.actual.test i).geometry.commonStart = (Y.point i).re - (span + actual.reserve) := by
        have h := (actual.long.actual.test i).geometry_backstep
        change (actual.long.actual.test i).geometry.commonStart =
          (actual.long.actual.test i).workingAnchor - (oldAnswer.working.controls.backstep + actual.reserve) at h
        have h' := (served.actual.test i).geometry_backstep
        rw [start, ← (places i).2.2, kept] at h'
        change (Y.point i).re - span =
          (actual.long.actual.test i).workingAnchor - oldAnswer.working.controls.backstep at h'
        linarith
      have carriedLong : V.carrier.Carries actual.long.actual := V.carrier_carries.mpr
        ⟨fun i => actual.long.explicitRules i (oldExplicit i) (fun l =>
          FreePath.monotoneOn_freeReferenceLog _ (oldExplicit i).tuned.follows l),
          fun i => (actual.long.side_power i).le, actual.long.references, actual.long.taylor⟩
      have readBackground (i : ν) : (actual.long.actual.test i).path.referenceBackground (column i) =
          (A.test (member i)).path.referenceBackground (column i) := by
        have h := background i
        rw [kept] at h
        exact h
      cases oldAnswer with
      | ordinary law a =>
        change law.On a univ at on
        exact exists_quiet_reads_of_column_groups_reserved_withEarlier law on native erased actual.reserve0 actual.fit
          actual.long late carriedLong actual.reply shape actual.floor
          δ0 actual.sweep actual.sweepPath actual.sweepStart actual.sweepJet actual.sweepTaylor
          (fun i => actual.sweepTuned i (oldExplicit i)) (Y.box_near.trans sweepRoom) equation atlas contextRoom context request member refPath column commonPrior
          K0 prior startLong spanFits (fun i => workingPower (member i))
          angles angles0 angleAt angleLe windowConstant (fun i => (pairs i).1.1) width columnMatch readBackground
          positive free below columnPoint dataSheet dataInput
      | admitted law a short =>
        change law.On a univ at on
        exact exists_quiet_reads_of_prepared_column_groups law short on native erased actual.reserve0 actual.reply
          actual.long late carriedLong shape actual.floor
          δ0 actual.sweep actual.sweepPath actual.sweepStart actual.sweepJet actual.sweepTaylor
          (fun i => actual.sweepTuned i (oldExplicit i)) (Y.box_near.trans sweepRoom) equation atlas contextRoom context request member refPath column commonPrior
          K0 prior startLong spanFits (fun i => workingPower (member i))
          angles angles0 angleAt angleLe windowConstant (fun i => (pairs i).1.1) width columnMatch readBackground
          positive free below columnPoint dataSheet dataInput
  obtain ⟨Hq, price, commonQ, price0, quiet⟩ := quietReply
  refine ⟨⟨Hn.comparisons ++ largeGate.comparisons ++ Hc.comparisons ++ Hq.comparisons⟩, price,
    (((commonN.append (farThreshold_common A level)).append commonC).append commonQ), price0, ?_⟩
  intro i u after good sign j z below ready point cost s
  obtain ⟨rest, row⟩ := (RateThreshold.ready_append ⟨Hn.comparisons ++ largeGate.comparisons ++ Hc.comparisons⟩ Hq).mp ready
  obtain ⟨rest, pair⟩ := (RateThreshold.ready_append ⟨Hn.comparisons ++ largeGate.comparisons⟩ Hc).mp rest
  obtain ⟨root, levelReady⟩ := (RateThreshold.ready_append Hn largeGate).mp rest
  have high := (expensive_column_point (A := A) explicitShort below (large _ _ _ _ below.1 (farThreshold_ready levelReady)).1 cost).2.1
  obtain ⟨target, aMember, aSign, aBand, aPoint⟩ := cover i sign j z below high root
  have expensivePair : data.ExpensivePair target u := by
    unfold TargetData.ExpensivePair
    rw [aMember, aSign, aBand, aPoint]
    exact ⟨after, point, cost⟩
  obtain ⟨trial, atTarget, atColumn⟩ := hit target u expensivePair (by rwa [aMember, aPoint])
  have memberEq : member trial = i := by change data.member (pick trial) = i; rwa [atTarget]
  have targetEq : Y.point trial = z := by rw [(places trial).2.2, atTarget, aPoint]
  have quietReady : Hq.Ready ((D.reference.reindex member).test trial).path (Y.point trial).re := by
    rw [refPath, memberEq, targetEq]
    exact row
  have chosenGood : realOrdinaryGraphInput (packetRealSourcePath ((D.reference.reindex member).test trial) (column trial))
      (branchValue (packetRealSourcePath ((D.reference.reindex member).test trial) (column trial))) ∈ oldAnswer.good.sets δ none := by
    rwa [realOld, memberEq, atColumn]
  have read := quiet trial quietReady chosenGood s
  rwa [memberEq, (places trial).1, (places trial).2.1, atTarget, aSign, aBand, targetEq] at read

end SelectedAnswer

end Hilbert16.CleanRoom.Series
