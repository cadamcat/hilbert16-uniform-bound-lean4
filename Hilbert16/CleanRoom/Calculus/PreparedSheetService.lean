import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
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
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedSheetAssembly
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
/-! # The solved sheet service from one literal preparation

The recorded roots on the reading interval give the inputs of
the served ordinary sheet and segment trials. Their thresholds
are read on the same free paths.
Source: `03-separation.tex:91–147`;
`04-calculus.tex:34–77,795–855,889–977,1060–1084`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {X : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {R : PacketRequest m n k b} {ι κ : Type} {A : ControlledPacketTests F b R ι}
  {U : Set (Space n)}
  {J broad M : ℕ} {ρ broadRadius C p radius : ℝ}

/-- At the shorter cut, the native sheet service reads the trials
using their actual ordinary centre set. The same set is used to locate
the real column and to cover the complex Taylor targets.
Source: `04-calculus.tex:42–77,795–855,889–977`. -/
def SheetGraph.sheetServiceAtCutOn (G : SheetGraph X L weight) (old : G.old = V.mark)
    (σ : G.SheetRoom)
    (sheets : RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag U A
      weight G.sidePower (J + 3) broad M ρ broadRadius C p 0) (order : broad < J + 3) (C0 : 0 ≤ C)
    (member : κ → ι) {O : PacketRequest m (n + q) k (Fin.append b u)}
    {room : Set (ComplexSpace (n + q))} {order' : ℕ} (orderLarge : m + 6 ≤ order')
    (trials : WindowFrameTrials V.chart room order' (A.reindex member))
    (serve : WindowFrameServing V.chart V.mark V.power O trials)
    (box : trials.box ⊆ ball (Blueprint.complexify (Fin.append b u)) ρ)
    {branch : Space (n + k) → Space q} (column : ∀ a, trials.tests.reference a (trials.point a).re =
      Fin.append ((A.test (member a)).ordinary.real_reference (trials.point a).re)
        (branch (packetRealSourcePath (A.test (member a)) (trials.point a).re)))
    {centres : Set (ComplexSpace (n + q))} {Hroom : RateThreshold m} (commonRoom : CommonFar A Hroom)
    (roomAt : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → Hroom.Ready (A.test i).path z.re →
        BranchColumn V.chart G.room G.wide U (A.test i) z.re ∧ packetRealSourcePath (A.test i) z.re ∈ σ.realDomain ∧
        Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
          (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ centres)
    (targets : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → H.Ready (A.test i).path z.re →
        BranchColumn V.chart G.room G.wide U (A.test i) z.re →
        Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
          (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ centres →
        ∀ v : ComplexSpace q, ‖v - branchTaylor G.wide.value (A.test i) (J + 2) z‖ ≤ C * |z.im| ^ (J + 3) →
          ∃ a, member a = i ∧ trials.sign a = sign ∧ trials.band a = j ∧ trials.point a = z ∧
            trials.input a = ordinaryGraphInput ((A.test i).input z) v) :
    WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      branch (limitJacobian P) ρ O A M := by
  refine G.sheetServiceNative V old sheets order C0 member orderLarge trials serve box column ?_ ?_
  · intro H common
    refine ⟨⟨H.comparisons ++ Hroom.comparisons⟩, common.append commonRoom, ?_⟩
    intro i sign j z usable high ready
    obtain ⟨root, room⟩ := (RateThreshold.ready_append H Hroom).mp ready
    obtain ⟨col, source, _⟩ := roomAt i sign j z usable high room
    exact ⟨usable, high, root, by simpa using (A.test i).cut_le_re_of_mem_room usable.1, col, source⟩
  · obtain ⟨H, common, cover⟩ := targets
    refine ⟨⟨H.comparisons ++ Hroom.comparisons⟩, common.append commonRoom, ?_⟩
    intro i sign j z usable high ready v small
    obtain ⟨trial, room⟩ := (RateThreshold.ready_append H Hroom).mp ready
    obtain ⟨col, _, centre⟩ := roomAt i sign j z usable high room
    exact cover i sign j z usable high trial col centre v (by simpa only [Nat.succ_sub_one] using small)

/-- The shorter reading interval has the native sheets and one
ordinary family of trials through them and their segments. -/
def SheetGraph.sheetServiceAtCut (G : SheetGraph X L weight) (old : G.old = V.mark)
    (σ : G.SheetRoom)
    (sheets : RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag U A
      weight G.sidePower (J + 3) broad M ρ broadRadius C p 0) (order : broad < J + 3) (C0 : 0 ≤ C)
    (member : κ → ι) {O : PacketRequest m (n + q) k (Fin.append b u)}
    {room : Set (ComplexSpace (n + q))} {order' : ℕ} (orderLarge : m + 6 ≤ order')
    (trials : WindowFrameTrials V.chart room order' (A.reindex member))
    (serve : WindowFrameServing V.chart V.mark V.power O trials)
    (box : trials.box ⊆ ball (Blueprint.complexify (Fin.append b u)) ρ)
    {branch : Space (n + k) → Space q} (column : ∀ a, trials.tests.reference a (trials.point a).re =
      Fin.append ((A.test (member a)).ordinary.real_reference (trials.point a).re)
        (branch (packetRealSourcePath (A.test (member a)) (trials.point a).re)))
    {Hroom : RateThreshold m} (commonRoom : CommonFar A Hroom)
    (roomAt : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → Hroom.Ready (A.test i).path z.re →
        BranchColumn V.chart G.room G.wide U (A.test i) z.re ∧ packetRealSourcePath (A.test i) z.re ∈ σ.realDomain ∧
        Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
          (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ ball (Blueprint.complexify (Fin.append b u)) (radius / 3))
    (targets : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → H.Ready (A.test i).path z.re →
        BranchColumn V.chart G.room G.wide U (A.test i) z.re →
        Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
          (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ ball (Blueprint.complexify (Fin.append b u)) (radius / 3) →
        ∀ v : ComplexSpace q, ‖v - branchTaylor G.wide.value (A.test i) (J + 2) z‖ ≤ C * |z.im| ^ (J + 3) →
          ∃ a, member a = i ∧ trials.sign a = sign ∧ trials.band a = j ∧ trials.point a = z ∧
            trials.input a = ordinaryGraphInput ((A.test i).input z) v) :
    WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      branch (limitJacobian P) ρ O A M :=
  G.sheetServiceAtCutOn old σ sheets order C0 member orderLarge trials serve box column commonRoom roomAt targets

#print axioms SheetGraph.sheetServiceAtCutOn

/-- Existence of the sheet service read at the prescribed cut. -/
theorem SheetGraph.sheetService_of_cut_trials (G : SheetGraph X L weight) (old : G.old = V.mark)
    (σ : G.SheetRoom) (oldFree : σ.oldFree ⊆ S.context.freeDomain)
    (sheets : RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag U A
      weight G.sidePower (J + 3) broad M ρ broadRadius C p 0) (order : broad < J + 3) (C0 : 0 ≤ C)
    (member : κ → ι) {O : PacketRequest m (n + q) k (Fin.append b u)}
    {room : Set (ComplexSpace (n + q))} {order' : ℕ} (orderLarge : m + 6 ≤ order')
    (trials : WindowFrameTrials V.chart room order' (A.reindex member))
    (serve : WindowFrameServing V.chart V.mark V.power O trials)
    (box : trials.box ⊆ ball (Blueprint.complexify (Fin.append b u)) ρ)
    (column : ∀ a, trials.tests.reference a (trials.point a).re =
      Fin.append ((A.test (member a)).ordinary.real_reference (trials.point a).re)
        (G.wide.value (packetRealSourcePath (A.test (member a)) (trials.point a).re)))
    {Hroom : RateThreshold m} (commonRoom : CommonFar A Hroom)
    (trialAt : ∀ a, trials.point a ∈ usablePacketBand (A.test (member a)) (trials.sign a) (trials.band a) ∧
      0 < signedHeight (trials.sign a) (trials.point a) ∧ Hroom.Ready (A.test (member a)).path (trials.point a).re)
    (roomAt : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → Hroom.Ready (A.test i).path z.re →
        BranchColumn V.chart G.room G.wide U (A.test i) z.re ∧ packetRealSourcePath (A.test i) z.re ∈ σ.realDomain ∧
        Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
          (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ ball (Blueprint.complexify (Fin.append b u)) (radius / 3))
    (targets : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → H.Ready (A.test i).path z.re →
        BranchColumn V.chart G.room G.wide U (A.test i) z.re →
        Blueprint.complexify (Fin.append ((A.test i).ordinary.real_reference z.re)
          (G.wide.value (packetRealSourcePath (A.test i) z.re))) ∈ ball (Blueprint.complexify (Fin.append b u)) (radius / 3) →
        ∀ v : ComplexSpace q, ‖v - branchTaylor G.wide.value (A.test i) (J + 2) z‖ ≤ C * |z.im| ^ (J + 3) →
          ∃ a, member a = i ∧ trials.sign a = sign ∧ trials.band a = j ∧ trials.point a = z ∧
            trials.input a = ordinaryGraphInput ((A.test i).input z) v) :
    Nonempty (WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      G.branch.value (limitJacobian P) ρ O A M) := by
  refine ⟨G.sheetServiceAtCut old σ sheets order C0 member orderLarge trials serve box ?_
    commonRoom roomAt targets⟩
  intro a
  obtain ⟨usable, high, ready⟩ := trialAt a
  obtain ⟨_, inside, _⟩ := roomAt (member a) _ _ _ usable high ready
  have source : packetRealSourcePath (A.test (member a)) (trials.point a).re ∈ G.actual.problem.sourceDomain := by
    rw [G.source]
    exact ⟨σ.ordinary_box inside.1, oldFree inside.2.1, inside.2.2⟩
  rw [G.same _ source]
  exact column a

#print axioms SheetGraph.sheetServiceAtCut
#print axioms SheetGraph.sheetService_of_cut_trials

end Hilbert16.CleanRoom
