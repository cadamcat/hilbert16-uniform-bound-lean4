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
import Hilbert16.CleanRoom.Calculus.EarlierSolvedColumnFamilyReply
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringWindowReads
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.MemberColumnDemands
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.QuietSheetColumn
import Hilbert16.CleanRoom.Calculus.ReservedEnteringColumnReads
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.SideRejoinedTrialData
import Hilbert16.CleanRoom.Calculus.SolvedColumnGroups
import Hilbert16.CleanRoom.Calculus.SolvedColumnMarks
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SourcePayments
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
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared old reply at the paired sheet columns
Source: `03-separation.tex:91–124,149–172`; `04-calculus.tex:42–77,101–127,795–855,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.CleanRoom.JointGrowth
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

private def reserveRequest {Q₀ : Type} {K : PacketCore Q₀ F (n + q) (Fin.append b u)}
    {U : ServedChart K} {L₀ : Fin v → FrameAtom K}
    {g₀ : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
    (law₀ : ListAnswers U L₀ g₀) (a₀ : law₀.Answer) {reserve : ℝ} (nonnegative : 0 ≤ reserve) :
    PacketRequest m (n + q) k (Fin.append b u) :=
  (law₀.working a₀).controls.withBackstep ((law₀.working a₀).controls.backstep + reserve)
    (le_add_of_nonneg_right nonnegative)

/-- A common threshold and price for all the rejoined column groups.
Each group's reply uses its own earlier family and the literal
restriction to the reading cut. -/
theorem exists_column_groups_withEarlier
    (W : PacketRequest m (n + q) k (Fin.append b u))
    {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (fit : W.Refines (W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right nonnegative)))
    (reserved : WindowFrameServing V.chart V.mark V.power
      (W.withBackstep (W.backstep + reserve) (le_add_of_nonneg_right nonnegative)) X)
    (before : ∀ i, (reserved.actual.test i).workingAnchor - W.backstep < (X.point i).re)
    (shape : LeftSlack.BlockShape F) (floorLong : FloorAfterStarts reserved.actual)
    (source : κ → ι) (paths : ∀ i, (A'.test i).path = (A.test (source i)).path)
    (column : κ → ℝ)
    {span : ℝ} (startLong : ∀ i, (reserved.actual.test i).geometry.commonStart = (X.point i).re - (span + reserve))
    (long : 3 * W.safeIntervalLength + 9 < span)
    (sides : ∀ i, (A.test (source i)).geometry.sidePower ≤ V.power)
    (angles : Fin m → ℝ) (positiveAngle : ∀ j, 0 < angles j)
    (setAngle : ∀ i j, (A.test (source i)).geometry.epsilon j = angles j)
    (ceilings : ∀ j, 4 * angles j ≤ W.maximumJoinEpsilon j)
    (windowConstant : Q.collarWindowConstant ≤ W.collarWindowConstant)
    (past : ∀ i, (A.test (source i)).geometry.commonStart < column i)
    (distance : ∀ i, |column i - (X.point i).re| ≤ W.safeIntervalLength ∧
      |column i - (X.point i).re| ≤ 1)
    (background : ∀ i, (reserved.actual.test i).path.referenceBackground (column i) =
      (A.test (source i)).path.referenceBackground (column i))
    (positive : ∀ i, 0 < (X.band i).val)
    (free : ∀ i, (⟨(X.band i).val - 1, by omega⟩ : Fin m) ∈ range F.freeNode)
    (below : ∀ i, X.point i ∈ ((A.test (source i)).geometry.room (X.sign i) (X.band i)).belowSide)
    (point : ∀ i, ColumnPoint (A.test (source i)) (column i) (X.sign i) (X.band i) (X.point i))
    (good : κ → Prop) (quiet : κ → ℝ → Prop)
    (mono : ∀ i {r r' : ℝ}, r ≤ r' → quiet i r → quiet i r')
    (pay : ∀ {ν : Type} (pick : ν → κ),
      let serve := reserved.atReadingCut (reserve0 := nonnegative) fit before
      ∀ (D : RejoinedTrialData (serve.rateGapOnly.actual.reindex pick))
        (early : RejoinedTrialData (reserved.rateGapOnly.actual.reindex pick)),
        D.family.InAngularRooms → early.family.InAngularRooms →
        D.family = early.family.weaken fit rfl →
        ∃ (H : RateThreshold m) (price : ℝ), CommonFar A' H ∧ 0 < price ∧
          ∀ i, H.Ready (A'.test (pick i)).path (X.point (pick i)).re →
            (D.geometry i).commonStart + 3 * W.safeIntervalLength + 3 < (X.point (pick i)).re →
            (X.point (pick i)) ∈ ((D.family.test i).geometry.room (X.sign (pick i)) (X.band (pick i))).belowSide →
            ColumnPoint (D.family.test i) (column (pick i)) (X.sign (pick i)) (X.band (pick i)) (X.point (pick i)) →
            good (pick i) → quiet (pick i) price) :
    ∃ (H : RateThreshold m) (price : ℝ), CommonFar A' H ∧ 0 < price ∧
      ∀ i, H.Ready (A'.test i).path (X.point i).re → good i → quiet i price := by
  let serve := reserved.atReadingCut (reserve0 := nonnegative) fit before
  have start (i : κ) : (serve.actual.test i).geometry.commonStart = (X.point i).re - span := by
    have old := (reserved.actual.test i).geometry_backstep
    rw [startLong] at old
    change (X.point i).re - (span + reserve) = (reserved.actual.test i).workingAnchor - (W.backstep + reserve) at old
    change (reserved.actual.test i).workingAnchor - W.backstep = (X.point i).re - span
    linarith
  let prev (i : κ) : Fin m := ⟨(X.band i).val - 1, by omega⟩
  let group (k : Option (Fin m)) (i : κ) : Prop :=
    match k with
    | none => (X.point i).re = column i
    | some j => prev i = j ∧ (X.point i).re ≠ column i
  let served := serve.rateGapOnly
  have each (k : Option (Fin m)) : ∃ (H : RateThreshold m) (price : ℝ), CommonFar A' H ∧ 0 < price ∧
      ∀ i, group k i → H.Ready (A'.test i).path (X.point i).re → good i → quiet i price := by
    cases k with
    | none =>
      let D := (SideRejoinedTrialData.unchanged (served.actual.reindex (id : κ → κ))).toRejoinedTrialData
      have angular : D.family.InAngularRooms :=
        serve.angular.elim fun p h => ⟨p, h.1, fun i => h.2 i⟩
      let old := reserved.rateGapOnly.actual.reindex (id : κ → κ)
      let Dold := (SideRejoinedTrialData.unchanged old).toRejoinedTrialData
      have ang : Dold.family.InAngularRooms :=
        reserved.angular.elim fun p h => ⟨p, h.1, fun i => h.2 i⟩
      have sameFamily : D.family = Dold.family.weaken fit rfl := rfl
      obtain ⟨H, price, common, price0, pay⟩ := pay id D Dold angular ang sameFamily
      refine ⟨H, price, common, price0, fun i eq ready good' => pay i ready ?_ (serve.usable i) (Or.inl eq) good'⟩
      change (serve.actual.test i).geometry.commonStart + 3 * W.safeIntervalLength + 3 < (X.point i).re
      rw [start]
      linarith
    | some j =>
      let ν := {i : κ // group (some j) i}
      let pick : ν → κ := Subtype.val
      rcases isEmpty_or_nonempty ν with empty | ⟨⟨a₀⟩⟩
      · exact ⟨⟨[]⟩, 1, CommonFar.nil, one_pos, fun i group _ _ => (empty.false ⟨i, group⟩).elim⟩
      let Sν := reserved.reindex pick
      have freeJ : j ∈ range F.freeNode := by
        have h : prev a₀.val ∈ range F.freeNode := free a₀.val
        rwa [a₀.property.1] at h
      have entered (i : ν) := (point i.val).resolve_left i.property.2
      obtain ⟨H, common, ξ, choose, D, ang, ⟨old, angOld, actual⟩, early, cover⟩ := Sν.exists_reserved_entering_column_reads
        (nonnegative := nonnegative) fit (fun a => before a.val) shape (fun a => floorLong a.val) (A₀ := (A.reindex source).reindex pick)
        (fun a => (paths a.val).symm) j freeJ (positiveAngle j) (ceilings j) (fun a => startLong a.val) long (fun a => positive a.val)
        (fun a => a.property.1) (fun a => setAngle a.val j) (fun a => column a.val)
        (fun a => past a.val) (fun a => (distance a.val).2) (fun a => sides a.val) windowConstant
        (fun a => background a.val) (fun a => by
          obtain ⟨_, active, collar, window⟩ := entered a
          have eq : prev a.val = j := a.property.1
          refine ⟨?_, active, ?_⟩
          · exact Eq.mp (congrArg (fun p => X.point a.val ∈ ((A.test (source a.val)).geometry.room (X.sign a.val) p).collar) eq) collar
          · exact Eq.mp (congrArg (fun p =>
              |(A.test (source a.val)).path.referenceLog p (X.point a.val).re -
                (A.test (source a.val)).path.referenceLog p (column a.val)| ≤
              Q.collarWindowConstant * Real.log (2 + (A.test (source a.val)).path.enteringExceptional (X.band a.val))) eq) window)
      let data : RejoinedTrialData (served.actual.reindex (pick ∘ choose)) := D.toRejoinedTrialData
      obtain ⟨H', price, common', price0, read⟩ :=
        pay (pick ∘ choose) data old.toRejoinedTrialData ang angOld actual
      refine ⟨⟨H.comparisons ++ H'.comparisons⟩, price, common.append common', price0, fun i group ready good' => ?_⟩
      obtain ⟨enter, reply⟩ := (RateThreshold.ready_append H H').mp ready
      let a : ν := ⟨i, group⟩
      obtain ⟨x, hit, room, point⟩ := cover a (by
        change H.Ready (A.test (source i)).path (X.point i).re
        rwa [← paths i])
      have pickEq : (pick ∘ choose) x = i := congrArg pick hit
      have reads := read x (by rwa [pickEq]) (early x) (by rwa [pickEq]) (by rwa [pickEq]) (by rwa [pickEq])
      rwa [pickEq] at reads
  choose Hs price common positivePrice read using each
  obtain ⟨H, commonH, ready⟩ := exists_common_threshold_of_finite A' Hs common
  let priceAll : ℝ := 1 + ∑ j, |price j|
  have price0 : 0 < priceAll := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have dominates (j : Option (Fin m)) : price j ≤ priceAll :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |price j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one))
  refine ⟨H, priceAll, commonH, price0, fun i atI good' => ?_⟩
  by_cases eq : (X.point i).re = column i
  · exact mono i (dominates none) (read none i eq (ready atI none) good')
  · exact mono i (dominates _) (read (some (prev i)) i ⟨rfl, eq⟩ (ready atI _) good')


/-- All the rejoined column groups use the same earlier family to
pay the sweep order and reply at the selected old working request. -/
theorem exists_quiet_reads_of_column_groups_reserved_withEarlier (on : law.On a univ)
    (native : WindowSheetService G V mark branch J ρ (law.working a).controls A (d + 1))
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (fit : (law.working a).controls.Refines (reserveRequest law a nonnegative))
    (reserved : WindowFrameServing V.chart V.mark V.power (reserveRequest law a nonnegative) X)
    (before : ∀ i, (reserved.actual.test i).workingAnchor - (law.working a).controls.backstep < (X.point i).re)
    (carriedLong : V.carrier.Carries reserved.actual)
    (oldReply : ∀ {ν : Type} (E : ControlledPacketTests F (Fin.append b u) (reserveRequest law a nonnegative) ν),
      E.InAngularRooms → V.carrier.Carries E → law.RepliesOnTrials a (E.weaken fit rfl))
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
  let serve := reserved.atReadingCut (reserve0 := nonnegative) fit before
  have carried : V.carrier.Carries serve.actual := CarriedFamily.weaken carriedLong fit (fun _ => rfl)
  have floor : FloorAfterStarts serve.actual := fun i r later =>
    floorLong i r (((reserved.actual.test i).commonStart_le_weakenCut fit).trans_lt later)
  have start (i : κ) : (serve.actual.test i).geometry.commonStart = (X.point i).re - span := by
    have old := (reserved.actual.test i).geometry_backstep
    rw [startLong] at old
    change (X.point i).re - (span + reserve) = (reserved.actual.test i).workingAnchor - (W.backstep + reserve) at old
    change (reserved.actual.test i).workingAnchor - W.backstep = (X.point i).re - span
    linarith
  let prev (i : κ) : Fin m := ⟨(X.band i).val - 1, by omega⟩
  let group (k : Option (Fin m)) (i : κ) : Prop :=
    match k with
    | none => (X.point i).re = column i
    | some j => prev i = j ∧ (X.point i).re ≠ column i
  let quiet (i : κ) (price : ℝ) := ∀ s, QuietReadAt (memberAtlas (rootCore (old e).core) s) (memberClean clean s)
    (A.test (source i)) (mark (A.test (source i)).path.freeLog) t d c price (X.sign i) (X.band i) (X.point i)
  let good (i : κ) : Prop := realOrdinaryGraphInput (packetRealSourcePath (A'.test i) (column i))
    (branch (packetRealSourcePath (A'.test i) (column i))) ∈ (law.good a).sets δ none
  let served := serve.rateGapOnly
  have pay {ν : Type} (pick : ν → κ) (D : RejoinedTrialData (served.actual.reindex pick))
      (angular : D.family.InAngularRooms) (replyOn : law.RepliesOnTrials a D.family) :
      ∃ (H : RateThreshold m) (price : ℝ), CommonFar A' H ∧ 0 < price ∧
        ∀ i, H.Ready (A'.test (pick i)).path (X.point (pick i)).re →
          (D.geometry i).commonStart + 3 * W.safeIntervalLength + 3 < (X.point (pick i)).re →
          (X.point (pick i)) ∈ ((D.family.test i).geometry.room (X.sign (pick i)) (X.band (pick i))).belowSide →
          ColumnPoint (D.family.test i) (column (pick i)) (X.sign (pick i)) (X.band (pick i)) (X.point (pick i)) →
          good (pick i) → quiet (pick i) price := by
    have held : V.carrier.Carries (served.reindex pick).actual :=
      ⟨fun i => carried.tuned (pick i), fun i => carried.side_power (pick i),
        fun i => carried.references (pick i), (served.reindex pick).taylor⟩
    have begins (a : ν) : (B.test (pick a)).geometry.commonStart ≤ ((served.reindex pick).actual.test a).geometry.commonStart :=
      (sweepStart (pick a)).trans ((reserved.actual.test (pick a)).commonStart_le_weakenCut fit)
    obtain ⟨H, price, common, price0, pay⟩ := exists_quiet_reads_on_paired_trials_withEarlier law on native erased
      (served.reindex pick) D angular held shape (fun a => floor (pick a)) δ0 B pick (fun a => sweepPath (pick a))
      begins jet taylor tuned box equation atlas contextRoom context request (source ∘ pick) (fun a => paths (pick a)) (column ∘ pick) commonPrior K0 prior serve.rateGapOnly_rates replyOn
    exact ⟨H, price, common, price0, fun i ready past below' point' good' =>
      pay i ready past (distance (pick i)).1 (sameColumn (pick i)) good' rfl rfl rfl
        (positive (pick i)) below' point' (below (pick i)) (sheet (pick i)) (input (pick i))⟩
  have each (k : Option (Fin m)) : ∃ (H : RateThreshold m) (price : ℝ), CommonFar A' H ∧ 0 < price ∧
      ∀ i, group k i → H.Ready (A'.test i).path (X.point i).re → good i → quiet i price := by
    cases k with
    | none =>
      let D := (SideRejoinedTrialData.unchanged (served.actual.reindex (id : κ → κ))).toRejoinedTrialData
      have angular : D.family.InAngularRooms :=
        serve.angular.elim fun p h => ⟨p, h.1, fun i => h.2 i⟩
      let old := reserved.rateGapOnly.actual.reindex (id : κ → κ)
      have held : V.carrier.Carries old :=
        ⟨carriedLong.tuned, carriedLong.side_power, carriedLong.references, carriedLong.taylor⟩
      let Dold := (SideRejoinedTrialData.unchanged old).toRejoinedTrialData
      have ang : Dold.family.InAngularRooms :=
        reserved.angular.elim fun p h => ⟨p, h.1, fun i => h.2 i⟩
      have sameFamily : D.family = Dold.family.weaken fit rfl := rfl
      have original : law.RepliesOnTrials a (Dold.family.weaken fit rfl) :=
        oldReply Dold.family ang (Dold.carries V.carrier held)
      have paid : law.RepliesOnTrials a D.family := by
        rw [← congrArg (law.RepliesOnTrials a) sameFamily] at original
        exact @original
      obtain ⟨H, price, common, price0, pay⟩ := pay id D angular paid
      refine ⟨H, price, common, price0, fun i eq ready good' => pay i ready ?_ (serve.usable i) (Or.inl eq) good'⟩
      change (serve.actual.test i).geometry.commonStart + 3 * W.safeIntervalLength + 3 < (X.point i).re
      rw [start]
      linarith
    | some j =>
      let ν := {i : κ // group (some j) i}
      let pick : ν → κ := Subtype.val
      rcases isEmpty_or_nonempty ν with empty | ⟨⟨a₀⟩⟩
      · exact ⟨⟨[]⟩, 1, CommonFar.nil, one_pos, fun i group _ _ => (empty.false ⟨i, group⟩).elim⟩
      let Sν := reserved.reindex pick
      have freeJ : j ∈ range F.freeNode := by
        have h : prev a₀.val ∈ range F.freeNode := free a₀.val
        rwa [a₀.property.1] at h
      have entered (i : ν) := (point i.val).resolve_left i.property.2
      obtain ⟨H, common, ξ, choose, D, ang, ⟨old, angOld, actual⟩, early, cover⟩ := Sν.exists_reserved_entering_column_reads
        (nonnegative := nonnegative) fit (fun a => before a.val) shape (fun a => floorLong a.val) (A₀ := (A.reindex source).reindex pick)
        (fun a => (paths a.val).symm) j freeJ (positiveAngle j) (ceilings j) (fun a => startLong a.val) long (fun a => positive a.val)
        (fun a => a.property.1) (fun a => setAngle a.val j) (fun a => column a.val)
        (fun a => past a.val) (fun a => (distance a.val).2) (fun a => sides a.val) windowConstant
        (fun a => background a.val) (fun a => by
          obtain ⟨_, active, collar, window⟩ := entered a
          have eq : prev a.val = j := a.property.1
          refine ⟨?_, active, ?_⟩
          · exact Eq.mp (congrArg (fun p => X.point a.val ∈ ((A.test (source a.val)).geometry.room (X.sign a.val) p).collar) eq) collar
          · exact Eq.mp (congrArg (fun p =>
              |(A.test (source a.val)).path.referenceLog p (X.point a.val).re -
                (A.test (source a.val)).path.referenceLog p (column a.val)| ≤
              Q.collarWindowConstant * Real.log (2 + (A.test (source a.val)).path.enteringExceptional (X.band a.val))) eq) window)
      let data : RejoinedTrialData (served.actual.reindex (pick ∘ choose)) := D.toRejoinedTrialData
      have held : V.carrier.Carries ((Sν.rateGapOnly.actual).reindex choose) :=
        ⟨fun i => carriedLong.tuned (pick (choose i)), fun i => carriedLong.side_power (pick (choose i)),
          fun i => carriedLong.references (pick (choose i)), (Sν.rateGapOnly.reindex choose).taylor⟩
      have original : law.RepliesOnTrials a (old.family.weaken fit rfl) :=
        oldReply old.family angOld (old.toRejoinedTrialData.carries V.carrier held)
      have paid : law.RepliesOnTrials a data.family := by
        rw [← congrArg (law.RepliesOnTrials a) actual] at original
        exact @original
      obtain ⟨H', price, common', price0, read⟩ := pay (pick ∘ choose) data ang paid
      refine ⟨⟨H.comparisons ++ H'.comparisons⟩, price, common.append common', price0, fun i group ready good' => ?_⟩
      obtain ⟨enter, reply⟩ := (RateThreshold.ready_append H H').mp ready
      let a : ν := ⟨i, group⟩
      obtain ⟨x, hit, room, point⟩ := cover a (by
        change H.Ready (A.test (source i)).path (X.point i).re
        rwa [← paths i])
      have pickEq : (pick ∘ choose) x = i := congrArg pick hit
      have reads := read x (by rwa [pickEq]) (early x) (by rwa [pickEq]) (by rwa [pickEq]) (by rwa [pickEq])
      rwa [pickEq] at reads
  choose Hs price common positivePrice read using each
  obtain ⟨H, commonH, ready⟩ := exists_common_threshold_of_finite A' Hs common
  let priceAll : ℝ := 1 + ∑ j, |price j|
  have price0 : 0 < priceAll := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have dominates (j : Option (Fin m)) : price j ≤ priceAll :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |price j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one))
  refine ⟨H, priceAll, commonH, price0, fun i atI good' s => ?_⟩
  by_cases eq : (X.point i).re = column i
  · exact (read none i eq (ready atI none) good' s).mono (below i) (dominates none)
  · exact (read (some (prev i)) i ⟨rfl, eq⟩ (ready atI _) good' s).mono (below i) (dominates _)


/-- Split the paired reads by the predecessor of their entering
window and take the common price of the actual old replies. -/
theorem exists_quiet_reads_of_column_groups_reserved (on : law.On a univ)
    (native : WindowSheetService G V mark branch J ρ (law.working a).controls A (d + 1))
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (fit : (law.working a).controls.Refines (reserveRequest law a nonnegative))
    (reserved : WindowFrameServing V.chart V.mark V.power (reserveRequest law a nonnegative) X)
    (before : ∀ i, (reserved.actual.test i).workingAnchor - (law.working a).controls.backstep < (X.point i).re)
    (carriedLong : V.carrier.Carries reserved.actual)
    (oldReply : ∀ {ν : Type} (E : ControlledPacketTests F (Fin.append b u) (reserveRequest law a nonnegative) ν),
      E.InAngularRooms → V.carrier.Carries E → law.RepliesOnTrials a (E.weaken fit rfl))
    (shape : LeftSlack.BlockShape F) (floorLong : FloorAfterStarts reserved.actual)
    {δ : ℝ} (δ0 : 0 < δ)
    (jet : (law.good a).sweeps.order ≤ (law.working a).controls.jetOrder)
    (taylor : (law.good a).sweeps.order ≤ (law.working a).controls.taylorOrder)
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
          (mark (A.test (source i)).path.freeLog) t d c price (X.sign i) (X.band i) (X.point i) :=
  exists_quiet_reads_of_column_groups_reserved_withEarlier law on native erased nonnegative fit reserved before carriedLong
    oldReply shape floorLong δ0 reserved.actual (fun _ => rfl) (fun _ => le_rfl) jet taylor
    (fun i => (carriedLong.tuned i).tuned) box equation atlas contextRoom context request source paths column commonPrior
    K0 prior startLong long sides angles positiveAngle setAngle ceilings windowConstant past distance sameColumn background
    positive free below point sheet input

#print axioms exists_column_groups_withEarlier
#print axioms exists_quiet_reads_of_column_groups_reserved_withEarlier
#print axioms exists_quiet_reads_of_column_groups_reserved

end Hilbert16.CleanRoom.Series
