import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.PreparedServedColumnTrials
import Hilbert16.CleanRoom.Calculus.PreparedSheetColumnSelection
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SheetWindowTargets
import Hilbert16.CleanRoom.Calculus.SolvedColumnMarks
import Hilbert16.CleanRoom.Calculus.SolvedSheetPlacement
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The prepared targets of the actual column sheets

The high Taylor ball of the recorded roots gives the trial targets.
Keep the targets at the actual marked sheet inputs so the old
safe-column reply can read the same germs there.
Source: `03-separation.tex:91–124,149–172`;
`04-calculus.tex:101–127,795–855,905–977,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart S.context} {X : WideSquare S V.toWideChart}
  {L : OrdinaryImplicitLimit P} {weight : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {U : Set (Space n)} {order J branchJets broad d : ℕ}
  {ρ ρT ρ₀ broadRadius C p : ℝ}

/-- Select the actual marked roots with real centres in the prescribed
ordinary set. The same ordinary curve and Taylor jets may be used for
any matched old column through these targets.
Source: `04-calculus.tex:42–77,795–855,889–977`. -/
theorem SheetGraph.exists_prepared_native_column_targets_on (G : SheetGraph X L weight)
    (anchors : PacketRegimeWitness C₀)
    (branch : X.square.BranchTestJetsIn G.room G.wide (J + 2) U branchJets ρ₀)
    (σ : G.SheetRoom) (fam : G.RoomFamily σ A) (fit : RoomBox σ R U)
    {branchValue : Space (n + k) → Space q}
    (native : WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      branchValue (limitJacobian P) ρT O A (d + 1))
    (sheets : RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag U A
      weight G.sidePower (J + 3) broad (d + 1) ρ broadRadius C p 0) (orderRoot : broad < J + 3) (C0 : 0 ≤ C)
    (marked : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → H.Ready (A.test i).path z.re →
        Nonempty (MarkedColumnSheet native i sign j z))
    (jet : max branchJets (J + 2) ≤ R.jetOrder) (taylor : max branchJets (J + 2) ≤ R.taylorOrder)
    {centres : Set (ComplexSpace (n + q))} {Hwide : RateThreshold m} (commonWide : CommonFar A Hwide)
    (readRoom : ∀ i (z : ℂ) sign j, z ∈ usablePacketBand (A.test i) sign j →
      0 < signedHeight sign z → Hwide.Ready (A.test i).path z.re →
      Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
        (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ centres) :
    ∃ M E : ℝ, 0 < M ∧ 0 ≤ E ∧
      ∀ height : ℝ, 0 < height → ∀ more : RateThreshold m, CommonFar A more →
      ∃ (H : RateThreshold m) (κ : Type) (data : TargetData V.chart (order + 3) J M E
        {y | Blueprint.complexify y ∈ centres} A κ)
        (sheet : ∀ a, MarkedColumnSheet native (data.member a) (data.sign a) (data.band a) (data.point a)),
        CommonFar A H ∧ data.Slow ∧ (∀ a, |(data.point a).im| ≤ height) ∧
        (∀ a, more.Ready (A.test (data.member a)).path (data.point a).re) ∧
        (∀ a t, data.curve a t = compositeOldReference (A.test (data.member a)) G.wide.value t) ∧
        (∀ a, Fin.append (data.target a) (fun l => Complex.exp ((A.test (data.member a)).path.freeLog (data.point a) l)) =
          (G.graph.atDepth (data.sign a) (data.band a).castSucc).graphInput (sheet a).sheet.representative
            ((A.test (data.member a)).input (data.point a))) ∧
        ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → H.Ready (A.test i).path z.re →
          ∃ a : κ, data.member a = i ∧ data.sign a = sign ∧ data.band a = j ∧ data.point a = z := by
  classical
  obtain ⟨Hsheet, commonSheet, atSheet⟩ := marked
  obtain ⟨Hroom, commonRoom, roomAt⟩ := fam.exists_points fit
  obtain ⟨Hroot, commonRoot, makeRoot⟩ := G.exists_read_native_sheet sheets orderRoot C0
  obtain ⟨_, rfl, select⟩ := exists_sheetWindowTrialTargets_with_curve (order := order + 3) X anchors G.room G.wide branch
  let allowed : Set (Space (n + q)) := {y | Blueprint.complexify y ∈ centres}
  obtain ⟨M, E, M0, E0, prepare⟩ := select (N₂ := allowed) A jet taylor fam.tuned fam.taylor C C0
  refine ⟨M, E, M0, E0, fun height height0 more commonMore => ?_⟩
  let extra : RateThreshold m := ⟨more.comparisons ++ Hsheet.comparisons ++ Hroom.comparisons ++ Hroot.comparisons ++ Hwide.comparisons⟩
  have commonExtra : CommonFar A extra := (((commonMore.append commonSheet).append commonRoom).append commonRoot).append commonWide
  obtain ⟨H, κ, data, _, common, slow, low, ready, _, curves, targets⟩ :=
    prepare height height0 extra commonExtra
  let ζ := {a : κ // ∃ rep : MarkedColumnSheet native (data.member a) (data.sign a) (data.band a) (data.point a),
    Fin.append (data.target a) (fun l => Complex.exp ((A.test (data.member a)).path.freeLog (data.point a) l)) =
      (G.graph.atDepth (data.sign a) (data.band a).castSucc).graphInput rep.sheet.representative
        ((A.test (data.member a)).input (data.point a))}
  let chosen (a : ζ) := a.property.choose
  let read := data.reindex (Subtype.val : ζ → κ)
  refine ⟨⟨H.comparisons ++ extra.comparisons⟩, ζ, read, chosen, common.append commonExtra,
    slow.reindex _, fun a => low a.val, ?_, fun a t => curves a.val t, fun a => a.property.choose_spec, ?_⟩
  · intro a e he
    exact ready a.val e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))))
  · intro i sign j z usable high far
    obtain ⟨h, extra'⟩ := (RateThreshold.ready_append H extra).mp far
    obtain ⟨rest, wide⟩ := (RateThreshold.ready_append ⟨more.comparisons ++ Hsheet.comparisons ++ Hroom.comparisons ++ Hroot.comparisons⟩ Hwide).mp extra'
    obtain ⟨rest, root⟩ := (RateThreshold.ready_append ⟨more.comparisons ++ Hsheet.comparisons ++ Hroom.comparisons⟩ Hroot).mp rest
    obtain ⟨rest, room⟩ := (RateThreshold.ready_append ⟨more.comparisons ++ Hsheet.comparisons⟩ Hroom).mp rest
    obtain ⟨_, nativeReady⟩ := (RateThreshold.ready_append more Hsheet).mp rest
    have cut := (A.test i).cut_lt_re_of_mem_room usable.1
    have ray := (A.test i).root_ray_of_cut_lt S.context.firstBand S.context.firstBand_zero sign cut
    obtain ⟨rayDom, range⟩ := (A.test i).room_ordinary_range ray
    rw [(A.test i).ordinary.real_agreement z.re rayDom] at range
    have point := roomAt Hroot 0 i sign j z usable high room root (by simpa using cut.le) range
    obtain ⟨rep, _, close, _, _⟩ := makeRoot i sign j z point
    obtain ⟨recorded⟩ := atSheet i sign j z usable high nativeReady
    let x := (G.graph.atDepth sign j.castSucc).value rep.representative ((A.test i).input z)
    have small : ‖x - branchTaylor G.wide.value (A.test i) (J + 2) z‖ ≤ C * |z.im| ^ (J + 3) := by
      simpa only [Nat.succ_sub_one] using close
    obtain ⟨a, member, side, band, pt, target, _⟩ :=
      targets i sign j z usable high h point.column (readRoom i z sign j usable high wide) x x small small
    have same : (G.graph.atDepth sign j.castSucc).value recorded.sheet.representative ((A.test i).input z) = x :=
      (G.graph.atDepth sign j.castSucc).overlap recorded.sheet.representative rep.representative
        (recorded.sheet.same_lift.trans rep.same_lift.symm) ⟨recorded.sheet.contains, rep.contains⟩
    have refers : a ∈ {a : κ | ∃ s : MarkedColumnSheet native (data.member a) (data.sign a) (data.band a) (data.point a),
        Fin.append (data.target a) (fun l => Complex.exp ((A.test (data.member a)).path.freeLog (data.point a) l)) =
          (G.graph.atDepth (data.sign a) (data.band a).castSucc).graphInput s.sheet.representative
            ((A.test (data.member a)).input (data.point a))} := by
      change ∃ _, _
      rw [target, member, side, band, pt]
      refine ⟨recorded, ?_⟩
      change _ = ordinaryGraphInput ((A.test i).input z)
        ((G.graph.atDepth sign j.castSucc).value recorded.sheet.representative ((A.test i).input z))
      rw [same]
      simp only [ordinaryGraphInput, PacketTest.input, Fin.append_left, Fin.append_right]
    exact ⟨⟨a, refers⟩, member, side, band, pt⟩

/-- Select the actual marked roots from their common Taylor ball.
The same ordinary curve and Taylor jets may be used for any
matched old column through one of these targets. -/
theorem SheetGraph.exists_prepared_native_column_targets (G : SheetGraph X L weight)
    (anchors : PacketRegimeWitness C₀)
    (branch : X.square.BranchTestJetsIn G.room G.wide (J + 2) U branchJets ρ₀)
    (σ : G.SheetRoom) (fam : G.RoomFamily σ A) (fit : RoomBox σ R U)
    {branchValue : Space (n + k) → Space q}
    (native : WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      branchValue (limitJacobian P) ρT O A (d + 1))
    (sheets : RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag U A
      weight G.sidePower (J + 3) broad (d + 1) ρ broadRadius C p 0) (orderRoot : broad < J + 3) (C0 : 0 ≤ C)
    (marked : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → H.Ready (A.test i).path z.re →
        Nonempty (MarkedColumnSheet native i sign j z))
    (jet : max branchJets (J + 2) ≤ R.jetOrder) (taylor : max branchJets (J + 2) ≤ R.taylorOrder)
    {radius : ℝ} {Hwide : RateThreshold m} (commonWide : CommonFar A Hwide)
    (readRoom : ∀ i (z : ℂ) sign j, z ∈ usablePacketBand (A.test i) sign j →
      0 < signedHeight sign z → Hwide.Ready (A.test i).path z.re →
      Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
        (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ ball (Blueprint.complexify (Fin.append b u)) (radius / 3)) :
    ∃ M E : ℝ, 0 < M ∧ 0 ≤ E ∧
      ∀ height : ℝ, 0 < height → ∀ more : RateThreshold m, CommonFar A more →
      ∃ (H : RateThreshold m) (κ : Type) (data : TargetData V.chart (order + 3) J M E
        {y | Blueprint.complexify y ∈ ball (Blueprint.complexify (Fin.append b u)) (radius / 3)} A κ)
        (sheet : ∀ a, MarkedColumnSheet native (data.member a) (data.sign a) (data.band a) (data.point a)),
        CommonFar A H ∧ data.Slow ∧ (∀ a, |(data.point a).im| ≤ height) ∧
        (∀ a, more.Ready (A.test (data.member a)).path (data.point a).re) ∧
        (∀ a t, data.curve a t = compositeOldReference (A.test (data.member a)) G.wide.value t) ∧
        (∀ a, Fin.append (data.target a) (fun l => Complex.exp ((A.test (data.member a)).path.freeLog (data.point a) l)) =
          (G.graph.atDepth (data.sign a) (data.band a).castSucc).graphInput (sheet a).sheet.representative
            ((A.test (data.member a)).input (data.point a))) ∧
        ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → H.Ready (A.test i).path z.re →
          ∃ a : κ, data.member a = i ∧ data.sign a = sign ∧ data.band a = j ∧ data.point a = z :=
  G.exists_prepared_native_column_targets_on anchors branch σ fam fit native sheets orderRoot C0 marked
    jet taylor commonWide readRoom

#print axioms SheetGraph.exists_prepared_native_column_targets_on
#print axioms SheetGraph.exists_prepared_native_column_targets

end Hilbert16.CleanRoom
