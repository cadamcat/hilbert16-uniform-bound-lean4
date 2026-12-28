import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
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
import Hilbert16.CleanRoom.Calculus.AngularReadLeads
import Hilbert16.CleanRoom.Calculus.BranchJets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartGrowth
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.GraphGrowth
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.PatchedDetermination
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PulledTagValue
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.RoomTaylorClause
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.SheetSeams
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TaylorJetGap
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TubeRootWith
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # The vertical jets of the solved determinations over a sheet room

At every far upward point of a usable band of a family over a sheet room the solved determination is defined and its
vertical jets follow the Taylor polynomial of the real reference of the member, with one bound for all points, as over
the room of the graph: the real points of the first band are read by the recorded real sheets of the wide room at the
tag of the graph.
Source: `04-calculus.tex:46–77,95–127,663–709,795–869,927–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- A far real point of the first band, whose real input is in the room of the graph and at whose graph input the
chart has representatives at the mark of the path, which is the real determination there, lies in the domain of the
solved determination. Source: `04-calculus.tex:93–122,233–241,675–687,905–922`. -/
theorem roomColumn_mem (σ : G.SheetRoom) {Q : PacketRequest m n k b} {V : Set (Space n)} (fit : RoomBox σ Q V) (T : PacketTest F n b Q)
    {sign : Bool} {j : Fin m} {z : ℂ} (cut : T.workingAnchor - Q.backstep < z.re)
    (inside : packetRealSourcePath T z.re ∈ σ.realDomain) (zero : j.val = 0)
    (column : (∀ sign', G.old T.path.freeLog sign' W.chart.firstBand =
        W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re)))) ∧
      ∀ l, ∃ r : (W.chart.background sign j l).Representative,
        (W.chart.background sign j l).tag r = G.old T.path.freeLog sign j ∧
        Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re))) ∈ (W.chart.background sign j l).domain r) :
    ((z.re : ℝ) : ℂ) ∈ (solvedDetermination G T sign j).domain := by
  classical
  obtain ⟨marks, reps⟩ := column
  have first : j = S.context.firstBand := Fin.ext (zero.trans S.context.firstBand_zero.symm)
  subst first
  set t := z.re with ht
  set y := packetRealSourcePath T t with hy
  have common : T.geometry.commonStart < t := by rw [T.geometry_backstep]; exact cut
  have startRoom : (T.geometry.room sign S.context.firstBand).start < t :=
    (T.geometry.common_start sign _).trans_lt common
  have rayIn : ((t : ℝ) : ℂ) ∈ (T.geometry.room sign S.context.firstBand).domain :=
    T.geometry.root_ray _ S.context.firstBand_zero sign t startRoom
  have ordIn : ((t : ℝ) : ℂ) ∈ T.ordinary.domain := PacketTest.real_mem_domain _ cut
  have pathIn : ((t : ℝ) : ℂ) ∈ T.path.domain := T.geometry.path_domain sign _ rayIn
  have range := T.room_ordinary_range rayIn
  have realOrd : T.ordinary.value (t : ℂ) = Blueprint.complexify (T.ordinary.real_reference t) := by
    rw [T.ordinary.real_agreement t ordIn]
    rfl
  have boxIn : T.ordinary.real_reference t ∈ V ∩ σ.ordinary := fit _ (by rw [← realOrd]; exact range.2)
  have late : T.path.start < t := T.path_backstep.trans_lt cut
  have inputReal : T.input (t : ℂ) = Blueprint.complexify y := by
    funext l
    refine Fin.addCases (fun a => ?_) (fun a => ?_) l
    · simp only [PacketTest.input, Fin.append_left, hy, packetRealSourcePath, Blueprint.complexify]
      rw [T.ordinary.real_agreement t ordIn]
    · simp only [PacketTest.input, Fin.append_right, hy, packetRealSourcePath, Blueprint.complexify]
      apply Complex.ext
      · simp
      · simp [Complex.exp_im, T.path.freeLog_real t late a]
  have ordEq : packetOrdinaryInput y = T.ordinary.real_reference t := by
    funext l
    simp only [hy, packetOrdinaryInput, packetRealSourcePath, Fin.append_left]
  have hOrd : packetOrdinaryInput y ∈ σ.ordinary := by rw [ordEq]; exact boxIn.2
  have hFree : packetFreeInput y ∈ farFree F G.level := inside.2.2
  obtain ⟨sheet, selected, value⟩ := G.wideReal sign y (σ.ordinary_box hOrd) hFree
  obtain ⟨rep, repValue⟩ := recordedGraph_representative (unique := G.scheme.unique) (R := G.actual)
    (B := G.branch) (L := L) (products := G.products) (real := G.real) sheet selected
  have rv : (G.graph.atDepth sign S.context.firstBand.castSucc).value rep.representative = sheet.graph := repValue
  have fb : W.chart.firstBand = S.context.firstBand :=
    Fin.ext (W.chart.firstBand_zero.trans S.context.firstBand_zero.symm)
  have oldEq : G.old T.path.freeLog sign S.context.firstBand = G.tag := by
    rw [← fb, marks sign]
    exact σ.tagged y inside
  have markEq : pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand =
      ((G.tag, none) : PathLift Tag k) := by
    simp [pathMark, oldEq]
  show ((t : ℝ) : ℂ) ∈ (T.ordinary.domain ∩ T.path.domain) ∩ T.input ⁻¹'
      (⋂ l, liftedTagDomain (solvedBackgrounds G sign S.context.firstBand l)
        (pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand))
  refine ⟨⟨ordIn, pathIn⟩, mem_preimage.mpr (mem_iInter.mpr fun l => ?_)⟩
  obtain ⟨r, tag, mem⟩ := reps l
  let ρ : GraphPullbackRepresentative G.graph.erase (G.graph.atDepth sign S.context.firstBand.castSucc)
      (W.chart.background sign S.context.firstBand l) :=
    ⟨rep.representative, r, tag.trans (oldEq.trans (congrArg G.graph.erase rep.same_lift).symm)⟩
  show ∃ ρ : (solvedBackgrounds G sign S.context.firstBand l).Representative,
    (solvedBackgrounds G sign S.context.firstBand l).tag ρ =
      pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand ∧
    T.input (t : ℂ) ∈ (solvedBackgrounds G sign S.context.firstBand l).domain ρ
  refine ⟨ρ, ?_, ?_⟩
  · show (G.graph.atDepth sign S.context.firstBand.castSucc).tag rep.representative = _
    refine rep.same_lift.trans ?_
    rw [markEq]
  · show T.input (t : ℂ) ∈ (G.graph.atDepth sign S.context.firstBand.castSucc).domain rep.representative ∩
      (G.graph.atDepth sign S.context.firstBand.castSucc).graphInput rep.representative ⁻¹'
        (W.chart.background sign S.context.firstBand l).domain r
    rw [inputReal]
    refine ⟨rep.contains, ?_⟩
    rw [mem_preimage]
    show ordinaryGraphInput (Blueprint.complexify y)
      ((G.graph.atDepth sign S.context.firstBand.castSucc).value rep.representative (Blueprint.complexify y)) ∈
        (W.chart.background sign S.context.firstBand l).domain r
    rw [rv, value, ordinaryGraphInput_complexify]
    exact mem

/-- At a far real point of the first band where the chart has logarithm representatives at the mark of the path,
with the values of a determination over the same free logarithms whose backgrounds are those of the chart there, the
solved logarithms are covered and are the logarithms of the solved determination.
Source: `04-calculus.tex:93–122,233–241,675–687,905–922`. -/
theorem roomColumn_logs (σ : G.SheetRoom) {Q : PacketRequest m n k b} {V : Set (Space n)} (fit : RoomBox σ Q V) (T : PacketTest F n b Q)
    {sign : Bool} {j : Fin m} {z : ℂ} (cut : T.workingAnchor - Q.backstep < z.re)
    (inside : packetRealSourcePath T z.re ∈ σ.realDomain) (zero : j.val = 0)
    (column : (∀ sign', G.old T.path.freeLog sign' W.chart.firstBand =
        W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re)))) ∧
      (∀ l, ∃ r : (W.chart.background sign j l).Representative,
        (W.chart.background sign j l).tag r = G.old T.path.freeLog sign j ∧
        Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re))) ∈ (W.chart.background sign j l).domain r) ∧
      ∃ (P' : FreePath F) (D : BandDetermination P'), P'.freeLog = T.path.freeLog ∧ ((z.re : ℝ) : ℂ) ∈ D.domain ∧
        (∀ l (r : (W.chart.background sign j l).Representative),
          (W.chart.background sign j l).tag r = G.old T.path.freeLog sign j →
          Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re))) ∈ (W.chart.background sign j l).domain r →
          (W.chart.background sign j l).value r (Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re)))) = D.background ((z.re : ℝ) : ℂ) l) ∧
        ∀ l, ∃ r : (W.chart.logarithm sign j l).Representative,
          (W.chart.logarithm sign j l).tag r = G.old T.path.freeLog sign j ∧
          Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re))) ∈ (W.chart.logarithm sign j l).domain r ∧
          (W.chart.logarithm sign j l).value r (Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath T z.re)
          (G.wide.value (packetRealSourcePath T z.re)))) = D.logarithm l ((z.re : ℝ) : ℂ)) :
    ∀ l, T.input ((z.re : ℝ) : ℂ) ∈ liftedTagDomain (solvedLogarithms G sign j l)
        (pathMark G.old S.context.firstBand T.path.freeLog sign j) ∧
      liftedTagValue (solvedLogarithms G sign j l) (pathMark G.old S.context.firstBand T.path.freeLog sign j)
          (T.input ((z.re : ℝ) : ℂ)) =
        (solvedDetermination G T sign j).logarithm l ((z.re : ℝ) : ℂ) := by
  classical
  have inSolved : ((z.re : ℝ) : ℂ) ∈ (solvedDetermination G T sign j).domain :=
    G.roomColumn_mem σ fit T cut inside zero ⟨column.1, column.2.1⟩
  have first : j = S.context.firstBand := Fin.ext (zero.trans S.context.firstBand_zero.symm)
  subst first
  obtain ⟨marks, reps, P', D, free', dom', bgv, logv⟩ := column
  set t := z.re with ht
  set y := packetRealSourcePath T t with hy
  have ordIn : ((t : ℝ) : ℂ) ∈ T.ordinary.domain := PacketTest.real_mem_domain _ cut
  have common : T.geometry.commonStart < t := by rw [T.geometry_backstep]; exact cut
  have startRoom : (T.geometry.room sign S.context.firstBand).start < t :=
    (T.geometry.common_start sign _).trans_lt common
  have rayIn : ((t : ℝ) : ℂ) ∈ (T.geometry.room sign S.context.firstBand).domain :=
    T.geometry.root_ray _ S.context.firstBand_zero sign t startRoom
  have range := T.room_ordinary_range rayIn
  have realOrd : T.ordinary.value (t : ℂ) = Blueprint.complexify (T.ordinary.real_reference t) := by
    rw [T.ordinary.real_agreement t ordIn]
    rfl
  have boxIn : T.ordinary.real_reference t ∈ V ∩ σ.ordinary := fit _ (by rw [← realOrd]; exact range.2)
  have late : T.path.start < t := T.path_backstep.trans_lt cut
  have inputReal : T.input (t : ℂ) = Blueprint.complexify y := by
    funext l
    refine Fin.addCases (fun a => ?_) (fun a => ?_) l
    · simp only [PacketTest.input, Fin.append_left, hy, packetRealSourcePath, Blueprint.complexify]
      rw [T.ordinary.real_agreement t ordIn]
    · simp only [PacketTest.input, Fin.append_right, hy, packetRealSourcePath, Blueprint.complexify]
      apply Complex.ext
      · simp
      · simp [Complex.exp_im, T.path.freeLog_real t late a]
  have ordEq : packetOrdinaryInput y = T.ordinary.real_reference t := by
    funext l
    simp only [hy, packetOrdinaryInput, packetRealSourcePath, Fin.append_left]
  have hOrd : packetOrdinaryInput y ∈ σ.ordinary := by rw [ordEq]; exact boxIn.2
  have hFree : packetFreeInput y ∈ farFree F G.level := inside.2.2
  obtain ⟨sheet, selected, value⟩ := G.wideReal sign y (σ.ordinary_box hOrd) hFree
  obtain ⟨rep, repValue⟩ := recordedGraph_representative (unique := G.scheme.unique) (R := G.actual)
    (B := G.branch) (L := L) (products := G.products) (real := G.real) sheet selected
  have rv : (G.graph.atDepth sign S.context.firstBand.castSucc).value rep.representative = sheet.graph := repValue
  have fb : W.chart.firstBand = S.context.firstBand :=
    Fin.ext (W.chart.firstBand_zero.trans S.context.firstBand_zero.symm)
  have oldEq : G.old T.path.freeLog sign S.context.firstBand = G.tag := by
    rw [← fb, marks sign]
    exact σ.tagged y inside
  have markEq : pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand =
      ((G.tag, none) : PathLift Tag k) := by
    simp [pathMark, oldEq]
  have repTag : (G.graph.atDepth sign S.context.firstBand.castSucc).tag rep.representative =
      pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand := by
    refine rep.same_lift.trans ?_
    rw [markEq]
  have repIn : T.input (t : ℂ) ∈ (G.graph.atDepth sign S.context.firstBand.castSucc).domain rep.representative := by
    rw [inputReal]
    exact rep.contains
  have graphAt : (G.graph.atDepth sign S.context.firstBand.castSucc).graphInput rep.representative (T.input (t : ℂ)) =
      Blueprint.complexify (realOrdinaryGraphInput y (G.wide.value y)) := by
    rw [inputReal]
    show ordinaryGraphInput (Blueprint.complexify y)
      ((G.graph.atDepth sign S.context.firstBand.castSucc).value rep.representative (Blueprint.complexify y)) = _
    rw [rv, value, ordinaryGraphInput_complexify]
  have bgAt (i : Fin m) : D.background ((t : ℝ) : ℂ) i =
      (solvedDetermination G T sign S.context.firstBand).background ((t : ℝ) : ℂ) i := by
    obtain ⟨r, tag, mem⟩ := reps i
    let ρ : GraphPullbackRepresentative G.graph.erase (G.graph.atDepth sign S.context.firstBand.castSucc)
        (W.chart.background sign S.context.firstBand i) :=
      ⟨rep.representative, r, tag.trans (oldEq.trans (congrArg G.graph.erase rep.same_lift).symm)⟩
    have inρ : T.input (t : ℂ) ∈ (solvedBackgrounds G sign S.context.firstBand i).domain ρ := by
      refine ⟨repIn, ?_⟩
      rw [mem_preimage]
      show (G.graph.atDepth sign S.context.firstBand.castSucc).graphInput rep.representative (T.input (t : ℂ)) ∈
        (W.chart.background sign S.context.firstBand i).domain r
      rw [graphAt]
      exact mem
    show _ = liftedTagValue (solvedBackgrounds G sign S.context.firstBand i)
      (pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand) (T.input (t : ℂ))
    rw [liftedTagValue_actual _ repTag inρ]
    change _ = (W.chart.background sign S.context.firstBand i).value r
      ((G.graph.atDepth sign S.context.firstBand.castSucc).graphInput rep.representative (T.input (t : ℂ)))
    rw [graphAt]
    exact (bgv i r tag mem).symm
  intro l
  obtain ⟨r, tag, mem, val⟩ := logv l
  let ρ : GraphPullbackRepresentative G.graph.erase (G.graph.atDepth sign S.context.firstBand.castSucc)
      (W.chart.logarithm sign S.context.firstBand l) :=
    ⟨rep.representative, r, tag.trans (oldEq.trans (congrArg G.graph.erase rep.same_lift).symm)⟩
  have inρ : T.input (t : ℂ) ∈ (solvedLogarithms G sign S.context.firstBand l).domain ρ := by
    refine ⟨repIn, ?_⟩
    rw [mem_preimage]
    show (G.graph.atDepth sign S.context.firstBand.castSucc).graphInput rep.representative (T.input (t : ℂ)) ∈
      (W.chart.logarithm sign S.context.firstBand l).domain r
    rw [graphAt]
    exact mem
  refine ⟨⟨ρ, repTag, inρ⟩, ?_⟩
  rw [liftedTagValue_actual _ repTag inρ]
  change (W.chart.logarithm sign S.context.firstBand l).value r
    ((G.graph.atDepth sign S.context.firstBand.castSucc).graphInput rep.representative (T.input (t : ℂ))) = _
  rw [graphAt, val]
  exact logarithm_eq_of_background dom' inSolved (congrFun free' _) (fun i _ => bgAt i) l le_rfl

/-- The solved determinations of the families which the graph serves over real points of `V`, at their far upward band
points, with vertical jets following the Taylor polynomial of the real reference, after the side weight, the joins,
the orders and the backstep of the family.
Source: `04-calculus.tex:46–77,95–127,663–709,795–869,927–1004`. -/
def RoomSolvedJetsIn (σ : G.SheetRoom) (Qold : PacketRequest m (n + q) k (Fin.append b u)) (keep K : ℕ) (β : ℝ)
    (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) (lead : ℝ) : Prop :=
      ∀ {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι),
        side ≤ Q.minimumSideWeight → (∀ j, Q.maximumJoinEpsilon j ≤ join j) →
        (∀ j, 4 * Q.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j) → jets ≤ Q.jetOrder → jets ≤ Q.taylorOrder →
        Q.backstep ≤ β → Q.backstep < Qold.backstep → G.RoomFamily σ A → SlowForward A →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - Q.backstep)) →
        (∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u) →
        RoomBox σ Q V →
        (∃ D : ℝ, 0 ≤ D ∧ ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → ∀ e, 0 < e → e ≤ K → ∀ l,
          ‖realJet e (fun w : ℝ => (A.test i).ordinary.value ((z.re : ℂ) + Complex.I * w) l) z.im -
            realJet e (realTaylor (higherOrder keep K) (fun t => ((A.test i).ordinary.real_reference t l : ℂ)) z.re)
              z.im‖ ≤ D * |z.im| ^ (higherPower keep K + 1)) →
        ∃ (far : RateThreshold m) (bound Kg : ℝ), CommonFar A far ∧ 0 < Kg ∧
          ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            ChartTarget σ.oldFree A far i z → (A.test i).workingAnchor - Q.backstep + lead ≤ z.re →
            BranchColumn W.chart G.room G.wide V (A.test i) z.re →
            packetRealSourcePath (A.test i) z.re ∈ σ.realDomain →
            z ∈ (solvedDetermination G (A.test i) sign j).domain ∧
              (j.val = 0 → ((z.re : ℝ) : ℂ) ∈ (solvedDetermination G (A.test i) sign j).domain ∧
                (∀ s₁ s₂ : Bool, G.old (A.test i).path.freeLog s₁ S.context.firstBand =
                  G.old (A.test i).path.freeLog s₂ S.context.firstBand) ∧
                ∀ l, (A.test i).input ((z.re : ℝ) : ℂ) ∈ liftedTagDomain (solvedLogarithms G sign j l)
                    (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ∧
                  liftedTagValue (solvedLogarithms G sign j l)
                      (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j)
                      ((A.test i).input ((z.re : ℝ) : ℂ)) =
                    (solvedDetermination G (A.test i) sign j).logarithm l ((z.re : ℝ) : ℂ)) ∧
              (∀ l, ∀ p ≤ min K Qold.taylorOrder,
                ‖realJet p (fun w : ℝ => (solvedDetermination G (A.test i) sign j).background
                    ((z.re : ℂ) + Complex.I * w) l) z.im -
                  realJet p (realTaylor Qold.taylorOrder (fun t => ((A.test i).path.referenceBackground t l : ℂ))
                    z.re) z.im‖ ≤ bound * |z.im| ^ (Qold.taylorOrder + 1 - p)) ∧
              (∀ l, (A.test i).input z ∈ liftedTagDomain (solvedLogarithms G sign j l)
                  (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ∧
                liftedTagValue (solvedLogarithms G sign j l)
                    (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z) =
                  (solvedDetermination G (A.test i) sign j).logarithm l z) ∧
              (j.val = 0 → ∀ s₁ : Bool, G.old (A.test i).path.freeLog s₁ S.context.firstBand = G.tag) ∧
              ∀ r : RepresentativeAt (solvedLogarithms G sign j j)
                  (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z),
                GrowthAt F ((solvedLogarithms G sign j j).value r.representative) ((A.test i).input z) j Kg
                  ((A.test i).path.referenceLog j z.re)

/-- The solved jets of the families from their recorded sheets and the Taylor controlled jets of the backgrounds of
the wide chart. Source: `04-calculus.tex:46–77,95–127,663–709,795–869,927–1004`. -/
theorem exists_roomSolvedJets_at (σ : G.SheetRoom) (Qold : PacketRequest m (n + q) k (Fin.append b u)) (keep K : ℕ)
    (β : ℝ) {broad N : ℕ} (hbroad : broad = G.order + 3)
    (hN : N = higherOrder keep K + 3 + broad + G.centre.broad + K + 1) {V₁ : Set (Space n)} {side₁ : ℝ}
    {join₁ : Fin m → ℝ} {jets₁ : ℕ} {ρ lead₁ : ℝ}
    (families : RoomFamilySheetsIn X G.room G.wide G.centre G.old σ.realDomain G.tag weight G.sidePower G.outer β N
      broad N ρ V₁ side₁ join₁ jets₁ lead₁)
    {V₂ : Set (Space n)} {side₂ : ℝ} {jets₂ : ℕ} {lead₂ : ℝ}
    (branchJets : BranchJetsIn X G.room G.wide G.old G.power Qold keep K V₂ side₂ jets₂ lead₂) :
    G.RoomSolvedJetsIn σ Qold keep K β (V₁ ∩ V₂) (max side₁ side₂) join₁ (max (max jets₁ jets₂) N) (max lead₁ lead₂) := by
  classical
  let anchors := S.contextData.regime
  set J := higherOrder keep K with hJ
  have hJK : J = higherPower keep K + K := by rw [hJ]; rfl
  have lowPower : 2 ≤ G.sidePower := (G.outer_large.trans G.outer_side).le
  intro Q ι A sideQ joinQ joinOld jetQ taylorQ backQ shorter fam slowA explicit floor fit ordinaryJets
  have jetsOf {x : ℕ} (h : max (max jets₁ jets₂) N ≤ x) : jets₁ ≤ x ∧ jets₂ ≤ x ∧ N ≤ x :=
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans h, ((le_max_right _ _).trans (le_max_left _ _)).trans h,
      (le_max_right _ _).trans h⟩
  have fit₁ : RoomBox σ Q V₁ := fun x hx => ⟨(fit x hx).1.1, (fit x hx).2⟩
  obtain ⟨broadRadius, C, p₀, broad0, C0, p0, sheets⟩ := families A ((le_max_left _ _).trans sideQ) joinQ
    (jetsOf jetQ).1 (jetsOf taylorQ).1 backQ fam.angular fam.tuned explicit slowA floor fam.taylor fam.powers
  obtain ⟨D, far₂, D0, common₂, clause⟩ := fam.taylorClause fit₁ sheets C0 (r := K) (by omega) le_rfl
    (jetsOf jetQ).2.2 (jetsOf taylorQ).2.2
  obtain ⟨far₃, common₃, root⟩ := sheets.root
  obtain ⟨farS, commonS, boundsAt⟩ := sheets.bounds 0 1 one_pos
  -- the heights of the band points are at most one from a clock on
  let c₀ := A.commonBound
  have shrink : Tendsto (fun t : ℝ => c₀ ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (c₀ ^ 2)
  obtain ⟨U, low⟩ := eventually_atTop.mp (shrink.eventually (eventually_le_nhds one_pos))
  obtain ⟨farU, commonU, late⟩ := exists_commonFar_clock A U
  -- the constant of the closeness of the sheets to the Taylor polynomials of the branch
  let gapC : ℝ := ((N - 1 - J : ℕ) : ℝ) * C
  have gapC0 : 0 ≤ gapC := by positivity
  let E : ℝ := D + gapC
  have E0 : 0 ≤ E := by positivity
  obtain ⟨far₄, bound, Kg, common₄, Kg0, jetsAt⟩ := branchJets A ((le_max_right _ _).trans sideQ) joinOld
    (jetsOf jetQ).2.1 (jetsOf taylorQ).2.1 shorter fam.angular fam.tuned explicit fam.taylor slowA floor G.outer
    G.outer_power fam.powers
    ordinaryJets E E0
  let far : RateThreshold m :=
    ⟨far₂.comparisons ++ (far₃.comparisons ++ (far₄.comparisons ++ (farU.comparisons ++ farS.comparisons)))⟩
  have common : CommonFar A far := common₂.append (common₃.append (common₄.append (commonU.append commonS)))
  refine ⟨far, bound, Kg * (1 + 2 * C * (n + k)), common, by positivity,
    fun i sign j z usable upward target farther column inside => ?_⟩
  have farther₂ : (A.test i).workingAnchor - Q.backstep + lead₁ ≤ z.re :=
    (add_le_add le_rfl (le_max_left _ _)).trans farther
  have farther₄ : (A.test i).workingAnchor - Q.backstep + lead₂ ≤ z.re :=
    (add_le_add le_rfl (le_max_right _ _)).trans farther
  have farther₃ : (A.test i).workingAnchor - Q.backstep + lead₁ ≤ z.re := farther₂
  have fartherS : (A.test i).workingAnchor - Q.backstep + lead₁ ≤ z.re := farther₂
  have ready := target.1.2.2
  obtain ⟨ready₂, ready'⟩ := (RateThreshold.ready_append far₂
    ⟨far₃.comparisons ++ (far₄.comparisons ++ (farU.comparisons ++ farS.comparisons))⟩).mp ready
  obtain ⟨ready₃, ready''⟩ := (RateThreshold.ready_append far₃
    ⟨far₄.comparisons ++ (farU.comparisons ++ farS.comparisons)⟩).mp ready'
  obtain ⟨ready₄, ready'''⟩ := (RateThreshold.ready_append far₄ ⟨farU.comparisons ++ farS.comparisons⟩).mp ready''
  obtain ⟨readyU, readyS⟩ := (RateThreshold.ready_append farU farS).mp ready'''
  have target₂ : ChartTarget σ.oldFree A far₂ i z :=
    chartTarget_weaken target fun e he => List.mem_append_left _ he
  have column₁ : BranchColumn W.chart G.room G.wide V₁ (A.test i) z.re :=
    ⟨column.near.1, column.source, column.frame⟩
  have column₂ : BranchColumn W.chart G.room G.wide V₂ (A.test i) z.re :=
    ⟨column.near.2, column.source, column.frame⟩
  have point : RoomSheetPoint σ.realDomain W.chart G.room G.wide V₁ A far₃ lead₁ i sign j z :=
    ⟨usable, upward, ready₃, farther₃, column₁, inside⟩
  obtain ⟨-, branchBound, sheet, selected, -⟩ := root i sign j z point
  -- the graph representative at the mark of the member
  obtain ⟨rep, repValue⟩ := recordedGraph_representative (unique := G.scheme.unique) (R := G.actual)
    (B := G.branch) (L := L) (products := G.products) (real := G.real) sheet selected
  have cut : (A.test i).workingAnchor - Q.backstep < z.re := (A.test i).cut_lt_re_of_mem_room usable.1
  have height : |z.im| ≤ 1 := (roomHeight_le A usable.1).trans (low _ (late i z.re cut readyU))
  have ordinaryAt : z ∈ (A.test i).ordinary.domain := ((A.test i).room_ordinary_range usable.1).1
  have pathAt : z ∈ (A.test i).path.domain := (A.test i).geometry.path_domain sign j usable.1
  let levels := G.graph.atDepth sign j.castSucc
  let φ : ℂ → ComplexSpace q := fun w => levels.value rep.representative ((A.test i).input w)
  have line : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ => (z.re : ℂ) + Complex.I * (w : ℂ)) :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have lineAt : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := vertical_line_eq z
  have inputAt : ContDiffAt ℝ (⊤ : ℕ∞) (A.test i).input z :=
    ((Hilbert16.PacketCalculus.PacketTest.input_analyticAt (A.test i) ordinaryAt pathAt).contDiffAt).restrict_scalars ℝ
  have repAt : ContDiffAt ℝ (⊤ : ℕ∞) (levels.value rep.representative) ((A.test i).input z) :=
    (levels.smooth rep.representative _ rep.contains).contDiffAt
      ((levels.domain_open rep.representative).mem_nhds rep.contains)
  have φAt : ContDiffAt ℝ (⊤ : ℕ∞) φ z := repAt.comp z inputAt
  have φLine : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ => φ ((z.re : ℂ) + Complex.I * (w : ℂ))) z.im := by
    have h : ContDiffAt ℝ (⊤ : ℕ∞) φ ((z.re : ℂ) + Complex.I * (z.im : ℂ)) := by
      rw [lineAt]
      exact φAt
    exact ContDiffAt.comp (g := φ) (f := fun w : ℝ => (z.re : ℂ) + Complex.I * (w : ℂ)) z.im h line.contDiffAt
  -- the vertical closeness of the sheet to the Taylor polynomials of the branch
  have branchSame : (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) : Space q)) =ᶠ[𝓝 z.re]
      fun s => G.wide.value (packetRealSourcePath (A.test i) s) := Eventually.of_forall fun _ => rfl
  have coord (l : Fin q) : (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) =ᶠ[𝓝 z.re]
      fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ) := by
    filter_upwards [branchSame] with s hs
    rw [hs]
  have taylorSame (M : ℕ) (l : Fin q) :
      realTaylor M (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re =
        realTaylor M (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re :=
    realTaylor_congr_nhds (coord l) M
  have clauseAt (a : ℕ) (ha : a ≤ K) (l : Fin q) :
      ‖realJet a (fun w : ℝ => φ ((z.re : ℂ) + Complex.I * (w : ℂ)) l) z.im -
        realJet a (realTaylor (N - 1) (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re) z.im‖ ≤
        D * |z.im| ^ (N - a) := by
    have h := clause i sign j z usable upward target₂ farther₂ rep a ha l
    have left : (fun s : ℝ => sheetCoordinate rep l ((A.test i).input ((z.re : ℂ) + (s : ℂ) * Complex.I))) =
        fun w : ℝ => φ ((z.re : ℂ) + Complex.I * (w : ℂ)) l := by
      funext w
      rw [mul_comm]
      rfl
    have right : (fun s : ℝ => branchTaylor G.wide.value (A.test i) (N - 1) ((z.re : ℂ) + (s : ℂ) * Complex.I) l) =
        realTaylor (N - 1) (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re := by
      funext w
      rw [mul_comm, branchTaylor_vertical, taylorSame]
    rw [← left, ← right, Hilbert16.FlagPaths.realJet_eq_iteratedDeriv, Hilbert16.FlagPaths.realJet_eq_iteratedDeriv]
    exact h
  have wideJets (l : Fin q) (e : ℕ) (he : e ≤ N) :
      ‖realJet e (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re‖ ≤ C := by
    have h := branchBound e he l
    rwa [Hilbert16.OneRateLayers.PathSupply.realJet_congr_nhds (coord l) e] at h
  have orderGap (l : Fin q) (a lo : ℕ) (ha : a ≤ lo) (hlo : lo ≤ N - 1) :
      ‖realJet a (realTaylor (N - 1) (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re) z.im -
        realJet a (realTaylor lo (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re) z.im‖ ≤
        ((N - 1 - lo : ℕ) : ℝ) * C * |z.im| ^ (lo + 1 - a) :=
    realJet_realTaylor_gap _ z.re ha hlo height C0.le fun e _ high => wideJets l e (by omega)
  have countLe (lo : ℕ) (hlo : J ≤ lo) : ((N - 1 - lo : ℕ) : ℝ) * C ≤ gapC := by
    refine mul_le_mul_of_nonneg_right ?_ C0.le
    exact_mod_cast (by omega : N - 1 - lo ≤ N - 1 - J)
  have powLe {x y : ℕ} (hxy : y ≤ x) : |z.im| ^ x ≤ |z.im| ^ y := pow_le_pow_of_le_one (abs_nonneg _) height hxy
  have valueClose : ‖φ z - branchTaylor G.wide.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg E0 (pow_nonneg (abs_nonneg _) _))).mpr fun l => ?_
    have h₀ := clauseAt 0 (Nat.zero_le _) l
    have g₀ := orderGap l 0 (J + 2) (Nat.zero_le _) (by omega)
    have atPoint : φ z l = realJet 0 (fun w : ℝ => φ ((z.re : ℂ) + Complex.I * (w : ℂ)) l) z.im := by
      simp only [realJet, Function.iterate_zero, id]
      rw [lineAt]
    have taylorPoint : branchTaylor G.wide.value (A.test i) (J + 2) z l =
        realJet 0 (realTaylor (J + 2) (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re) z.im := by
      simp only [realJet, Function.iterate_zero, id]
      rw [← branchTaylor_vertical G.wide.value (A.test i) (J + 2) z.re z.im l, lineAt]
    rw [Pi.sub_apply, atPoint, taylorPoint]
    have via : ∀ a b c : ℂ, a - c = (a - b) + (b - c) := fun a b c => by ring
    rw [via _ (realJet 0 (realTaylor (N - 1) (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re)
      z.im)]
    refine (norm_add_le _ _).trans ?_
    have first : D * |z.im| ^ (N - 0) ≤ D * |z.im| ^ (J + 3) := mul_le_mul_of_nonneg_left (powLe (by omega)) D0.le
    have second : ((N - 1 - (J + 2) : ℕ) : ℝ) * C * |z.im| ^ (J + 2 + 1 - 0) ≤ gapC * |z.im| ^ (J + 3) :=
      mul_le_mul (countLe (J + 2) (by omega)) (le_of_eq (by rw [show J + 2 + 1 - 0 = J + 3 by omega]))
        (by positivity) gapC0
    calc _ ≤ D * |z.im| ^ (N - 0) + ((N - 1 - (J + 2) : ℕ) : ℝ) * C * |z.im| ^ (J + 2 + 1 - 0) :=
          add_le_add h₀ g₀
      _ ≤ D * |z.im| ^ (J + 3) + gapC * |z.im| ^ (J + 3) := add_le_add first second
      _ = E * |z.im| ^ (J + 3) := by ring
  have jetsClose : ∀ e, 0 < e → e ≤ K → ∀ l, ‖realJet e (fun w : ℝ => φ ((z.re : ℂ) + Complex.I * w) l) z.im -
      realJet e (fun w : ℝ => branchTaylor G.wide.value (A.test i) J ((z.re : ℂ) + Complex.I * w) l) z.im‖ ≤
        E * |z.im| ^ (higherPower keep K + 1) := by
    intro e _ eK l
    have h₁ := clauseAt e eK l
    have g₁ := orderGap l e J (by omega) (by omega)
    have vertical : (fun w : ℝ => branchTaylor G.wide.value (A.test i) J ((z.re : ℂ) + Complex.I * w) l) =
        realTaylor J (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re := by
      funext w
      exact branchTaylor_vertical _ (A.test i) J z.re w l
    rw [vertical]
    have via : ∀ a b c : ℂ, a - c = (a - b) + (b - c) := fun a b c => by ring
    rw [via _ (realJet e (realTaylor (N - 1) (fun s => (G.wide.value (packetRealSourcePath (A.test i) s) l : ℂ)) z.re)
      z.im)]
    refine (norm_add_le _ _).trans ?_
    have first : D * |z.im| ^ (N - e) ≤ D * |z.im| ^ (higherPower keep K + 1) :=
      mul_le_mul_of_nonneg_left (powLe (by omega)) D0.le
    have second : ((N - 1 - J : ℕ) : ℝ) * C * |z.im| ^ (J + 1 - e) ≤ gapC * |z.im| ^ (higherPower keep K + 1) :=
      mul_le_mul (countLe J le_rfl) (powLe (by omega)) (by positivity) gapC0
    calc _ ≤ D * |z.im| ^ (N - e) + ((N - 1 - J : ℕ) : ℝ) * C * |z.im| ^ (J + 1 - e) := add_le_add h₁ g₁
      _ ≤ D * |z.im| ^ (higherPower keep K + 1) + gapC * |z.im| ^ (higherPower keep K + 1) :=
          add_le_add first second
      _ = E * |z.im| ^ (higherPower keep K + 1) := by ring
  have φLineK : ContDiffAt ℝ K (fun w : ℝ => φ ((z.re : ℂ) + Complex.I * w) ) z.im :=
    φLine.of_le (by exact_mod_cast le_top)
  have jetsAll := jetsAt i sign j z usable upward ready₄ farther₄ column₂ φ φLineK valueClose jetsClose
  have reads := jetsAll.2.2.1
  have logPart := jetsAll.2.2.2
  -- the solved determination at the point
  have each (l : Fin m) : ∃ r : (W.chart.background sign j l).Representative,
      (W.chart.background sign j l).tag r = G.old (A.test i).path.freeLog sign j ∧
      ordinaryGraphInput ((A.test i).input z) (φ z) ∈ (W.chart.background sign j l).domain r ∧
      ∀ p ≤ min K Qold.taylorOrder,
        ‖realJet p (fun w : ℝ => (W.chart.background sign j l).value r
            (ordinaryGraphInput ((A.test i).input ((z.re : ℂ) + Complex.I * w)) (φ ((z.re : ℂ) + Complex.I * w)))) z.im -
          realJet p (realTaylor Qold.taylorOrder (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re) z.im‖ ≤
          bound * |z.im| ^ (Qold.taylorOrder + 1 - p) := reads l
  choose r tagged covered close using each
  have mark : G.graph.erase (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) = G.old (A.test i).path.freeLog sign j :=
    rfl
  have pulled (l : Fin m) := pullback_tagValue_eventually levels G.graph.erase (W.chart.background sign j l)
    rep.same_lift ((tagged l).trans mark.symm) rep.contains (covered l)
  have solvedIn : z ∈ (solvedDetermination G (A.test i) sign j).domain := by
    show z ∈ ((A.test i).ordinary.domain ∩ (A.test i).path.domain) ∩ (A.test i).input ⁻¹'
      (⋂ l, liftedTagDomain (solvedBackgrounds G sign j l)
        (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j))
    exact ⟨⟨ordinaryAt, pathAt⟩, mem_iInter.mpr fun l => (pulled l).1⟩
  -- the growth of the solved logarithm at the input
  have pointS : RoomSheetPoint σ.realDomain W.chart G.room G.wide V₁ A farS lead₁ i sign j z :=
    ⟨usable, upward, readyS, fartherS, column₁, inside⟩
  have sb := (boundsAt i sign j z pointS sheet selected).1
  have growthSolved : ∀ r : RepresentativeAt (solvedLogarithms G sign j j)
      (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z),
      GrowthAt F ((solvedLogarithms G sign j j).value r.representative) ((A.test i).input z) j
        (Kg * (1 + 2 * C * (n + k))) ((A.test i).path.referenceLog j z.re) := by
    intro r
    let g := r.representative.graph
    let sc := r.representative.scalar
    have gtag : levels.tag g = pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j := r.same_lift
    have inG : (A.test i).input z ∈ levels.domain g := r.contains.1
    have inS : levels.graphInput g ((A.test i).input z) ∈ (W.chart.logarithm sign j j).domain sc := r.contains.2
    have nearSheet : levels.value g =ᶠ[𝓝 ((A.test i).input z)] sheet.graph := by
      have tags : levels.tag g = levels.tag rep.representative := gtag.trans rep.same_lift.symm
      filter_upwards [(levels.domain_open g).mem_nhds inG,
        (levels.domain_open rep.representative).mem_nhds rep.contains] with y hg hr
      rw [levels.overlap g rep.representative tags ⟨hg, hr⟩]
      exact congrFun repValue y
    have atZ : levels.value g ((A.test i).input z) = φ z :=
      nearSheet.self_of_nhds.trans (congrFun repValue _).symm
    have inS' : ordinaryGraphInput ((A.test i).input z) (φ z) ∈ (W.chart.logarithm sign j j).domain sc := by
      rw [← atZ]
      exact inS
    have old := jetsAll.1 ⟨sc, inS', r.representative.same_lift.trans (congrArg G.graph.erase gtag)⟩
    have old' : GrowthAt F ((W.chart.logarithm sign j j).value sc)
        (ordinaryGraphInput ((A.test i).input z) (levels.value g ((A.test i).input z))) j Kg
        ((A.test i).path.referenceLog j z.re) := by
      rw [atZ]
      exact old
    have hφ : DifferentiableAt ℝ (levels.value g) ((A.test i).input z) :=
      ((levels.smooth g _ inG).contDiffAt ((levels.domain_open g).mem_nhds inG)).differentiableAt (by simp)
    have single (c : Fin (n + k)) (imaginary : Bool) :
        complexVectorJet [(c, imaginary)] (levels.value g) ((A.test i).input z) =
          complexVectorJet [(c, imaginary)] sheet.graph ((A.test i).input z) := by
      funext l
      have e : (fun x => levels.value g x l) =ᶠ[𝓝 ((A.test i).input z)] fun x => sheet.graph x l :=
        nearSheet.mono fun x hx => congrFun hx l
      simp only [complexVectorJet, complexIndependentJet]
      rw [e.fderiv_eq]
    have f0 : 0 ≤ (A.test i).path.referenceLog j z.re :=
      zero_le_one.trans ((A.test i).geometry.reference_positive sign j j z.re usable.1.1).le
    exact old'.graph Kg0.le f0 C0.le hφ
      (fun c imaginary => by rw [single]; exact sb.jets _ (by simp; omega))
      (fun l imaginary hl => by
        rw [single]
        exact sb.early _ (by simp; omega) l ⟨(Fin.natAdd n l, imaginary), List.mem_singleton_self _, rfl⟩ hl)
  refine ⟨solvedIn, fun zero => ?_, fun l p hp => ?_, fun l => ?_, fun zero s₁ => ?_, growthSolved⟩
  · refine ⟨G.roomColumn_mem σ fit (A.test i) cut inside zero ⟨(jetsAll.2.1 zero).1, (jetsAll.2.1 zero).2.1⟩,
      fun s₁ s₂ => ?_, G.roomColumn_logs σ fit (A.test i) cut inside zero (jetsAll.2.1 zero)⟩
    have fb : W.chart.firstBand = S.context.firstBand :=
      Fin.ext (W.chart.firstBand_zero.trans S.context.firstBand_zero.symm)
    rw [← fb]
    exact ((jetsAll.2.1 zero).1 s₁).trans ((jetsAll.2.1 zero).1 s₂).symm
  rotate_left
  · obtain ⟨P', D, free', inD, bgEq, logEq⟩ := logPart
    obtain ⟨r', tag', mem', val'⟩ := logEq l
    have pulledLog := pullback_tagValue_eventually levels G.graph.erase (W.chart.logarithm sign j l)
      rep.same_lift (tag'.trans mark.symm) rep.contains mem'
    refine ⟨pulledLog.1, ?_⟩
    have sameBg : ∀ i', l ≤ i' → D.background z i' = (solvedDetermination G (A.test i) sign j).background z i' := by
      intro i' _
      rw [← bgEq i' (r i') (tagged i') (covered i')]
      exact ((pulled i').2.self_of_nhds).symm
    have logs := logarithm_eq_of_background inD solvedIn (congrFun free' z) sameBg l le_rfl
    exact (pulledLog.2.self_of_nhds).trans (val'.trans logs)
  · have fbW : W.chart.firstBand = S.context.firstBand :=
      Fin.ext (W.chart.firstBand_zero.trans S.context.firstBand_zero.symm)
    rw [← fbW, (jetsAll.2.1 zero).1 s₁]
    exact σ.tagged _ inside
  have continuous : ContinuousAt (fun w : ℝ => (A.test i).input ((z.re : ℂ) + Complex.I * (w : ℂ))) z.im := by
    have h : ContinuousAt (A.test i).input ((z.re : ℂ) + Complex.I * (z.im : ℂ)) := by
      rw [lineAt]
      exact inputAt.continuousAt
    exact ContinuousAt.comp (g := (A.test i).input) (f := fun w : ℝ => (z.re : ℂ) + Complex.I * (w : ℂ)) (x := z.im)
      h line.continuous.continuousAt
  have germ : (fun w : ℝ => (solvedDetermination G (A.test i) sign j).background ((z.re : ℂ) + Complex.I * w) l) =ᶠ[𝓝 z.im]
      fun w : ℝ => (W.chart.background sign j l).value (r l)
        (ordinaryGraphInput ((A.test i).input ((z.re : ℂ) + Complex.I * w)) (φ ((z.re : ℂ) + Complex.I * w))) := by
    have h : liftedTagValue (solvedBackgrounds G sign j l)
        (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) =ᶠ[𝓝 ((A.test i).input
          ((z.re : ℂ) + Complex.I * (z.im : ℂ)))]
        fun y' => (W.chart.background sign j l).value (r l) (levels.graphInput rep.representative y') := by
      rw [lineAt]
      exact (pulled l).2
    filter_upwards [continuous.preimage_mem_nhds h] with w hw
    exact hw
  rw [Hilbert16.OneRateLayers.PathSupply.realJet_congr_nhds germ p]
  exact close l p hp

/-- The solved determinations of a family which the graph serves are defined at its far upward band points, and
their vertical jets follow the Taylor polynomial of the real reference, with one bound, and with one lead for every
request of the class of an old request with angles at most its own, every backstep and every join ceilings below a cap.
Source: `03-separation.tex:191–204`; `04-calculus.tex:46–77,95–127,663–709,795–869,927–1004`. -/
theorem exists_roomSolvedJets (σ : G.SheetRoom) (weight0 : 0 ≤ weight) (leads : ∀ c, ChartReadLeads (S.tuple.core c) W.chart G.power G.old)
    (grow : FrameGrowth W.chart G.old G.order G.power)
    (keep K : ℕ) (held : Finset (Fin m)) :
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧ ∀ (Qold : PacketRequest m (n + q) k (Fin.append b u)) {ord : ℕ},
    G.order ≤ ord → Qold.jetOrder ≤ ord → Qold.taylorOrder ≤ ord → ord ≤ keep + 1 →
    (∀ j, Qold.maximumJoinEpsilon j ≤ G.serve.ceiling ord j) →
    ∃ lead : ℝ, 0 ≤ lead ∧ ∀ Q : PacketRequest m (n + q) k (Fin.append b u), Qold.SameBeforeCeiling Q →
    (∀ j, Q.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j) →
    ∀ (β : ℝ) {ceiling : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j), (∀ j, 4 * ceiling j ≤ cap j) →
    ∃ (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
      (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧
      G.RoomSolvedJetsIn σ Q keep K β V side join jets lead := by
  classical
  let anchors := S.contextData.regime
  obtain ⟨broad, hbroad⟩ : ∃ x : ℕ, x = G.order + 3 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ x : ℕ, x = higherOrder keep K + 3 + broad + G.centre.broad + K + 1 := ⟨_, rfl⟩
  have lowPower : 2 ≤ G.sidePower := (G.outer_large.trans G.outer_side).le
  obtain ⟨cap, cap0, familiesAll⟩ := exists_roomFamilySheets X leads anchors
    G.room G.wide G.serve (J := G.order) le_rfl G.scheme G.exponent G.fine G.centred
    (broad := broad) (N := N) (by omega) (by omega) (by omega) G.sharp weight0 G.outer_side G.side_top lowPower
    G.outer_power (M := N) (by omega) held σ.realDomain σ.tagged
  obtain ⟨lead₁, lead₁0, familiesLed⟩ := familiesAll
  refine ⟨cap, cap0, fun Qold {ord} raised jetOld taylorOld orders cappedQ => ?_⟩
  -- one lead of the branch jets for the class of the old request
  obtain ⟨lead₂, lead₂0, branchAll⟩ := exists_branchJets X anchors G.room G.wide Qold
    ((G.serve.at ord Qold jetOld taylorOld cappedQ).raise raised) taylorOld keep K orders
  refine ⟨max lead₁ lead₂, le_max_of_le_left lead₁0, fun Q same below β ceiling ceiling0 capped => ?_⟩
  obtain ⟨V₁, side₁, join₁, jets₁, ρ, openV₁, inV₁, join0₁, ρ0, families⟩ := familiesLed β ceiling0 capped
  obtain ⟨V₂, side₂, jets₂, openV₂, inV₂, branchJets⟩ := branchAll Q same below
  exact ⟨V₁ ∩ V₂, max side₁ side₂, join₁, _, openV₁.inter openV₂, ⟨inV₁, inV₂⟩, join0₁,
    (G.exists_roomSolvedJets_at σ Q keep K β hbroad hN families branchJets)⟩

/-- Over a square read in one room up to each order, an old chart which serves every request in one neighbourhood with
the starts of the trials, and angular laws of one room, the solved jets of the families which the graph serves hold
below one cap of the join ceilings fixed before the orders and a floor of the ceilings of the service: for each bound
of the orders in one neighbourhood for every old request whose ordinary room contains a fixed room, every higher order
up to the bound, with one lead for every request of the class of an old request with angles at most its own and every
backstep.
Source: `03-separation.tex:191–204`; `04-calculus.tex:46–77,95–127,663–709,795–869,927–1004`. -/
theorem exists_oneRoomSolvedJets (σ : G.SheetRoom) (weight0 : 0 ≤ weight) (oneRoom : X.square.OneRoomReads)
    {near₀ : Set (ComplexSpace (n + q))}
    (serves : OrderJetCeilings (JointGrowth.ServesStartsLed W.chart G.old G.order G.power near₀))
    (opened₀ : IsOpen near₀)
    (inside₀ : complexify (Fin.append b u) ∈ near₀) (leads : ∀ c, RoomReadLeads (S.tuple.core c) W.chart G.power G.old)
    {roomC : Set (ComplexSpace (n + q))} (openRoom : IsOpen roomC) (inRoom : complexify (Fin.append b u) ∈ roomC)
    (held : Finset (Fin m)) {floor : Fin m → ℝ} (floor0 : ∀ j, 0 < floor j)
    (floorServes : ∀ T : ℕ, ∃ jets : ℕ, ∀ Wf : PacketRequest m (n + q) k (Fin.append b u), Wf.jetOrder ≤ T →
      Wf.taylorOrder ≤ T → (∀ j, Wf.maximumJoinEpsilon j ≤ floor j) →
      JointGrowth.ServesStartsLed W.chart G.old G.order G.power near₀ jets Wf) :
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧
    ∀ T : ℕ, ∃ V : Set (Space n), IsOpen V ∧ b ∈ V ∧ ∀ keep K : ℕ, keep ≤ T → K ≤ T →
      ∀ {ord : ℕ}, G.order ≤ ord → ord ≤ keep + 1 → ∃ jets : ℕ,
      ∀ Qold : PacketRequest m (n + q) k (Fin.append b u), roomC ⊆ Qold.ordinary.larger → Qold.jetOrder ≤ ord →
      (∀ j, Qold.maximumJoinEpsilon j ≤ floor j) →
      Qold.taylorOrder ≤ ord → ∃ lead : ℝ, 0 ≤ lead ∧ ∀ Q : PacketRequest m (n + q) k (Fin.append b u),
      Qold.SameBeforeCeiling Q → (∀ j, Q.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j) →
      ∀ (β : ℝ) {ceiling : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j), (∀ j, 4 * ceiling j ≤ cap j) →
      ∃ (side : ℝ) (join : Fin m → ℝ),
      (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧ G.RoomSolvedJetsIn σ Q keep K β V side join jets lead := by
  classical
  let anchors := S.contextData.regime
  have lowPower : 2 ≤ G.sidePower := (G.outer_large.trans G.outer_side).le
  obtain ⟨ρ, ρ0, cap, cap0, familiesAll⟩ := exists_oneRoomFamilySheets X oneRoom anchors G.room G.wide serves
    opened₀ inside₀ leads (J := G.order) le_rfl G.scheme G.exponent G.fine G.centred (broad := G.order + 3) le_rfl
    G.sharp weight0 G.outer_side G.side_top lowPower G.outer_power held σ.realDomain σ.tagged floor0 floorServes
  refine ⟨cap, cap0, fun T => ?_⟩
  obtain ⟨top, htop⟩ : ∃ x : ℕ, x = higherOrder T T + 3 + (G.order + 3) + G.centre.broad + T + 1 := ⟨_, rfl⟩
  obtain ⟨V₁, openV₁, inV₁, familiesT⟩ := familiesAll (top + 1)
  obtain ⟨V₂, openV₂, inV₂, jetsAll⟩ := exists_roomBranchJets X oneRoom anchors G.room G.wide floorServes opened₀ inside₀
    openRoom inRoom (higherOrder T T + 2)
  refine ⟨V₁ ∩ V₂, openV₁.inter openV₂, ⟨inV₁, inV₂⟩,
    fun keep K keepT KT => ?_⟩
  have higher : higherOrder keep K ≤ higherOrder T T := by
    unfold higherOrder higherPower
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) KT
  obtain ⟨jets₁, familiesN⟩ :=
    familiesT (N := higherOrder keep K + 3 + (G.order + 3) + G.centre.broad + K + 1)
      (M := higherOrder keep K + 3 + (G.order + 3) + G.centre.broad + K + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  obtain ⟨lead₁, lead₁0, familiesLed⟩ := familiesN
  refine fun {ord} raised orders => ?_
  obtain ⟨jets₂, branchAll⟩ := jetsAll raised keep K orders (by omega)
  refine ⟨max (max jets₁ jets₂) (higherOrder keep K + 3 + (G.order + 3) + G.centre.broad + K + 1),
    fun Qold inside jetOld cappedQ taylorOld => ?_⟩
  -- one lead of the branch jets for the class of the old request
  obtain ⟨lead₂, lead₂0, branchLed⟩ := branchAll Qold inside jetOld cappedQ taylorOld
  refine ⟨max lead₁ lead₂, le_max_of_le_left lead₁0, fun Q same below β ceiling ceiling0 capped => ?_⟩
  obtain ⟨side₁, join₁, join0₁, families⟩ := familiesLed β ceiling0 capped
  obtain ⟨side₂, branchJets⟩ := branchLed Q same below
  exact ⟨max side₁ side₂, join₁, join0₁, G.exists_roomSolvedJets_at σ Q keep K β rfl rfl families branchJets⟩
end SheetGraph

#print axioms SheetGraph.roomColumn_mem
#print axioms SheetGraph.roomColumn_logs
#print axioms SheetGraph.exists_roomSolvedJets_at
#print axioms SheetGraph.exists_roomSolvedJets
#print axioms SheetGraph.exists_oneRoomSolvedJets

end Hilbert16.CleanRoom
