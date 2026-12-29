import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.LowerOrderWindowSheetService
import Hilbert16.CleanRoom.Calculus.PreparedColumnRoom
import Hilbert16.CleanRoom.Calculus.PreparedMemberTrialReserveClass
import Hilbert16.CleanRoom.Calculus.SelectedColumnAnswer
/-! # The sheet and paired trials of a selected old answer -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

section Paired

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Set Metric
open scoped ContDiff

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}

/-- The selected higher primary trial and the paired column geometry use
one probe around the compact caller. The primary trial has literal
readings at the earlier, higher-order and original working cuts.
Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:42–77,101–127,795–869`. -/
theorem _root_.Hilbert16.CleanRoom.SheetGraph.exists_selected_member_trials_atCompactCaller_atTrialPower
    (Gx : SheetGraph Xw L weight) (oldMark : Gx.old = V.mark)
    (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (σ : Gx.SheetRoom)
    {U : Set (Space n)} {order J jetsBranch broad d : ℕ} {ρ branchRadius : ℝ}
    (branch : Xw.square.BranchTestJetsIn Gx.room Gx.wide (J + 2) U jetsBranch branchRadius)
    (orders : order + 3 ≤ J) (rootOrder : broad < J + 3) (orderLarge : m + 6 ≤ order)
    {depth : RayDepth V.chart}
    (cleanupOrder : ℕ) {trialPower : ℝ} (less : trialPower < V.power) :
    ∃ (κ : ℝ) (curveRoom : Set (Space n)), 0 < κ ∧ IsOpen curveRoom ∧ b ∈ curveRoom ∧
      κ = (Gx.exists_prepared_columnProbe_aroundCaller (C₁ := Gx.wideChartCore) one anchors σ order).choose ∧
      curveRoom = (Gx.exists_prepared_columnProbe_aroundCaller (C₁ := Gx.wideChartCore) one anchors σ order).choose_spec.choose ∧
      ∀ {near : Set (ComplexSpace (n + q))} {jets : ℕ} {frameLead : ℝ}
        {ambient : Set (ComplexSpace (n + q))}, IsOpen ambient → Convex ℝ ambient →
      ∀ {step oldReserve reserve : ℝ}, 0 ≤ step → frameLead ≤ step →
        ∀ (old0 : 0 ≤ oldReserve) (nonnegative : 0 ≤ reserve),
          step + oldReserve + 4 ≤ reserve → 4 ≤ reserve →
      ∀ (a : SelectedColumnAnswer (V.restrict frameCut) old g) (sideFloor : ℝ) {side : ℝ},
        let W := a.working.controls
        let HighReq := W.forSweepOrder cleanupOrder
        let EarlierReq := (HighReq.raiseSideWeight sideFloor).withBackstep
          (W.backstep + oldReserve) (le_add_of_nonneg_right old0)
        ∀ fitBack : HighReq.Refines EarlierReq,
        WindowServesRoomsAt V.chart V.mark order V.power near depth jets EarlierReq side frameLead →
        ambient ⊆ ((near ∩ W.ordinary.larger) ∩ ball (Blueprint.complexify (Fin.append b u)) ρ) ∩
          {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} →
      ∀ {R : PacketRequest m n k b},
        closure R.ordinary.larger ⊆
          ball (Blueprint.complexify b) κ ∩ (L.complexDomain ∩ L.complexInput ⁻¹' ambient) →
        (∀ x : Space n, Blueprint.complexify x ∈ R.ordinary.larger → x ∈ curveRoom) →
        ∃ probe : OrdinaryRoom (n + q) (Fin.append b u), closure probe.larger ⊆ ambient ∧
          ∀ {ι : Type} (A : ControlledPacketTests F b R ι)
            (D : PreparedReferenceData A reserve nonnegative)
            (reads : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative))),
            (∀ i, A.test i = (D.reference.test i).weaken reads) →
            ∀ {callerNear : Set (ComplexSpace n)},
            TrialControls Gx.graph callerNear W side
              (max (order + 4) (max jets (max jetsBranch (J + 2)))) R →
            Gx.RoomFamily σ A → Gx.RoomBox σ R U → FrameReferences Gx.wideChartCore A →
            D.reference.InAngularRooms → (∀ i, (D.reference.test i).geometry.sidePower ≤ trialPower) →
            ∀ {C p broadRadius : ℝ}, 0 ≤ C →
            RoomFamilySheets S σ.realDomain V.chart Gx.room Gx.wide Gx.centre Gx.old Gx.tag U A
              weight Gx.sidePower (J + 3) broad (d + 1) ρ broadRadius C p 0 →
            ∃ (Y : WindowSheetService Gx.graph V (fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
                Gx.wide.value (limitJacobian P) ρ W A (d + 1))
              (Z : WindowFrameTrials V.chart ambient order (D.reference.reindex Y.member))
              (long : WindowFrameServing V.chart V.mark V.power EarlierReq Z)
              (H : RateThreshold m) (B : ℝ),
              FloorAfterStarts long.actual ∧
              (∀ i, Y.serving.actual.test i = (long.actual.test i).weaken
                ((W.refines_forSweepOrder cleanupOrder).trans fitBack)) ∧
              Y.serving.actual.threshold = long.actual.threshold ∧
              (∀ i, Z.sign i = Y.trials.sign i ∧ Z.band i = Y.trials.band i ∧ Z.point i = Y.trials.point i) ∧
              Z.box ⊆ closure probe.larger ∧
              (∀ i, (long.actual.test i).geometry.commonStart = (Y.serving.actual.test i).geometry.commonStart - oldReserve) ∧
              (∀ i, ExplicitRulesTo (long.actual.test i).path ((long.actual.test i).workingAnchor - (W.backstep + oldReserve))) ∧
              CommonFar A H ∧ 0 ≤ B ∧
              (∀ i (z : ℂ) sign j, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
                H.Ready (A.test i).path z.re →
                Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
                  (Gx.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ probe.smaller) ∧
              ∀ i (z v : ℝ), (A.test i).geometry.commonStart < z → (A.test i).geometry.commonStart < v →
                H.Ready (A.test i).path z → |v - z| ≤ 1 → ∀ t ∈ uIcc z v, ∀ j : Fin (n + q),
                  ContDiffAt ℝ (order + 4 : ℕ) (fun s => compositeOldReference (A.test i) Gx.wide.value s j) t ∧
                  ‖realJet (order + 4) (fun s => (compositeOldReference (A.test i) Gx.wide.value s j : ℂ)) t‖ ≤ B := by
  have shape := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  have probe := Gx.exists_prepared_columnProbe_aroundCaller (C₁ := Gx.wideChartCore) one anchors σ order
  let κ := probe.choose
  let curveRoom := probe.choose_spec.choose
  obtain ⟨κ0, openCurve, inCurve, pick⟩ := probe.choose_spec.choose_spec
  refine ⟨κ, curveRoom, κ0, openCurve, inCurve, rfl, rfl, ?_⟩
  intro near jets frameLead ambient opened convex step oldReserve reserve step0 stepMain old0 nonnegative reserveMain enough
  intro a sideFloor side
  dsimp only
  intro fitBack service ambientFit R callerFit fitCurve
  obtain ⟨probe, probeFit, geometry⟩ := pick opened convex (R := R) callerFit fitCurve
  refine ⟨probe, probeFit, ?_⟩
  let W := a.working.controls
  let HighReq := W.forSweepOrder cleanupOrder
  let jPrimary := max (max jetsBranch (J + 2)) jets
  intro ι A D reads literal callerNear controls fam fits references angular powers C p broadRadius C0 sheets
  have paths (i : ι) : (D.reference.test i).path = (A.test i).path := by
    rw [literal i]
    rfl
  obtain ⟨H, B, common, B0, atCentre, curve⟩ :=
    geometry A fam fits ((le_max_left _ _).trans controls.jets_le) references enough D paths shape
  have fitsPrimary : jPrimary ≤ max (order + 4) (max jets (max jetsBranch (J + 2))) := by
    dsimp [jPrimary]
    exact max_le ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _))
  have primaryControls : TrialControls Gx.graph callerNear HighReq side jPrimary R :=
    { controls with
      jets_le := fitsPrimary.trans controls.jets_le
      taylor_le := fitsPrimary.trans controls.taylor_le }
  have mainRoom : closure probe.larger ⊆
      ((ambient ∩ near) ∩ (HighReq.ordinary.larger ∩ ball (Blueprint.complexify (Fin.append b u)) ρ)) ∩
        {z : ComplexSpace (n + q) | (fun j => (z j).re) ∈ V.chart.ordinaryDomain} := by
    intro z h
    have inside := probeFit h
    have fit := ambientFit inside
    exact ⟨⟨⟨inside, fit.1.1.1⟩, ⟨fit.1.1.2, fit.1.2⟩⟩, fit.2⟩
  obtain ⟨Yhigh, Z, long, floor, family, points, inProbe, starts, explicit⟩ :=
    Gx.exists_reserved_sheetService_onProbe (room := ambient) (near := near) (depth := depth) (jets := jets)
      (ρ := ρ) (M := d + 1) oldMark σ anchors branch shape (show order ≤ J by omega) orderLarge less rootOrder probe
      step0 old0 nonnegative reserveMain fitBack service stepMain mainRoom A D reads literal
      primaryControls fam ⟨H, common, atCentre⟩ angular powers C0 sheets
  have lowOrder : W.taylorOrder ≤ HighReq.jetOrder := (le_max_right _ _).trans (le_max_right _ _)
  have late (i : Yhigh.Index) : (Yhigh.serving.actual.test i).workingAnchor - W.backstep < (Yhigh.trials.point i).re := by
    have h := Yhigh.serving.before i
    rw [(Yhigh.serving.actual.test i).geometry_backstep] at h
    exact h
  let Y := Yhigh.atLowerOrderCut (W.refines_forSweepOrder cleanupOrder) rfl lowOrder late
  have literalRead (i : Y.Index) : Y.serving.actual.test i =
      (long.actual.test i).weaken ((W.refines_forSweepOrder cleanupOrder).trans fitBack) := by
    change (Yhigh.serving.actual.test i).weaken (W.refines_forSweepOrder cleanupOrder) = _
    rw [congrArg (fun E => E.test i) family]
    exact (long.actual.test i).weaken_trans (W.refines_forSweepOrder cleanupOrder) fitBack
  have threshold : Y.serving.actual.threshold = long.actual.threshold :=
    congrArg ControlledPacketTests.threshold family
  have starts' (i : Y.Index) :
      (long.actual.test i).geometry.commonStart = (Y.serving.actual.test i).geometry.commonStart - oldReserve := by
    have same : (Y.serving.actual.test i).geometry.commonStart = (Yhigh.serving.actual.test i).geometry.commonStart := by
      rw [(Y.serving.actual.test i).geometry_backstep, (Yhigh.serving.actual.test i).geometry_backstep]
      rfl
    rw [same, starts i]
  exact ⟨Y, Z, long, H, B, floor, literalRead, threshold,
    fun i => ⟨(points i).1, (points i).2.1, (points i).2.2.1⟩, inProbe, starts', explicit, common, B0,
    fun i z sign j usable high ready => (atCentre i sign j z usable high ready).2.2, curve⟩

end Paired

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : ListAnswers (V.restrict frameCut) old g) (a : law.Answer)

end Hilbert16.CleanRoom.Series
