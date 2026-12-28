import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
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
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.NativeSheetSegments
import Hilbert16.CleanRoom.Calculus.PreparedSheetServing
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SegmentTrials
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedSheetPlacement
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The served sheet and segment trials of a square

The native roots give the marked graph functions at the requested
points. One family of ordinary trials through their Taylor ball
also reaches the interpolation segments of consecutive sheets.
Source: `04-calculus.tex:795–855,889–977,1060–1084`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {Q : PacketRequest m n k b} {ι κ : Type} {A : ControlledPacketTests F b Q ι}
  {U : Set (Space n)} {near : Set (Space (n + k))}
  {N broad M : ℕ} {ρ broadRadius C p lead : ℝ}

/-- Assemble the sheet reader from the native roots and one served
family through the Taylor-ball targets. -/
def SheetGraph.sheetServiceNative (G : SheetGraph X L weight)
    (V : ServedChart S.context) (old : G.old = V.mark)
    (sheets : RoomFamilySheets S near W.chart G.room G.wide G.centre G.old G.tag U A
      weight G.sidePower N broad M ρ broadRadius C p lead) (order : broad < N) (C0 : 0 ≤ C)
    (member : κ → ι) {O : PacketRequest m (n + q) k (Fin.append b u)}
    {room : Set (ComplexSpace (n + q))} {order' : ℕ} (orderLarge : m + 6 ≤ order')
    (trials : WindowFrameTrials V.chart room order' (A.reindex member))
    (serve : WindowFrameServing V.chart V.mark V.power O trials)
    (box : trials.box ⊆ ball (Blueprint.complexify (Fin.append b u)) ρ)
    {branch : Space (n + k) → Space q} (column : ∀ a, trials.tests.reference a (trials.point a).re =
      Fin.append ((A.test (member a)).ordinary.real_reference (trials.point a).re)
        (branch (packetRealSourcePath (A.test (member a)) (trials.point a).re)))
    (admit : ∀ H, CommonFar A H →
      ∃ H', CommonFar A H' ∧ ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
        H'.Ready (A.test i).path z.re → RoomSheetPoint near W.chart G.room G.wide U A H lead i sign j z)
    (targets : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
        H.Ready (A.test i).path z.re → ∀ v : ComplexSpace q,
          ‖v - branchTaylor G.wide.value (A.test i) (N - 1) z‖ ≤ C * |z.im| ^ N →
          ∃ a, member a = i ∧ trials.sign a = sign ∧ trials.band a = j ∧ trials.point a = z ∧
            trials.input a = ordinaryGraphInput ((A.test i).input z) v) :
    WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      branch (limitJacobian P) ρ O A M := by
  let initial := G.exists_read_native_sheet sheets order C0
  let H₁ := initial.choose
  have c₁ := initial.choose_spec.1
  have root := initial.choose_spec.2
  let admitted := admit H₁ c₁
  let H₂ := admitted.choose
  have c₂ := admitted.choose_spec.1
  have point := admitted.choose_spec.2
  let H₃ := targets.choose
  have c₃ := targets.choose_spec.1
  have trial := targets.choose_spec.2
  let gate : RateThreshold m := ⟨H₂.comparisons ++ H₃.comparisons⟩
  have split (i : ι) (z : ℂ) (h : gate.Ready (A.test i).path z.re) :=
    (RateThreshold.ready_append H₂ H₃).mp h
  have native i sign j z usable above (h : gate.Ready (A.test i).path z.re) :=
    root i sign j z (point i sign j z usable above (split i z h).1)
  have covers i sign j z usable above (h : gate.Ready (A.test i).path z.re) :=
    trial i sign j z usable above (split i z h).2
  refine ⟨κ, member, room, order', orderLarge, trials, box, serve, column, gate, c₂.append c₃, C, ?_, ?_⟩
  · intro i sign j z usable high ready
    obtain ⟨s, jets, small, within, close⟩ := native i sign j z usable high ready
    refine ⟨s, jets, ?_, covers i sign j z usable high ready _ small⟩
    rw [← old]
    exact close _ within
  · intro i sign j deep z fringe ready s s' t between
    let j' : Fin m := ⟨j.val + 1, deep⟩
    have usable : z ∈ usablePacketBand (A.test i) sign j := ⟨fringe.1, fringe.2.2⟩
    have usable' : z ∈ usablePacketBand (A.test i) sign j' := usablePacketBand_next (A.test i) usable fringe.2.1 deep
    have high : 0 < signedHeight sign z := by
      have start := fringe.1.1
      have collar := ((A.test i).geometry.room sign j).collar_small z.re start
      have width := ((A.test i).geometry.room sign j).collar_positive z.re start
      linarith [fringe.2.1]
    obtain ⟨r, _, small, within, _⟩ := native i sign j z usable high ready
    obtain ⟨r', _, small', within', close'⟩ := native i sign j' z usable' high ready
    have eq (a : Fin m) (r₁ r₂ : VectorRepresentativeAt (G.graph.atDepth sign a.castSucc)
        (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign a) ((A.test i).input z)) :
        (G.graph.atDepth sign a.castSucc).value r₁.representative ((A.test i).input z) =
          (G.graph.atDepth sign a.castSucc).value r₂.representative ((A.test i).input z) :=
      (G.graph.atDepth sign a.castSucc).overlap r₁.representative r₂.representative
        (r₁.same_lift.trans r₂.same_lift.symm) ⟨r₁.contains, r₂.contains⟩
    rw [eq j r s] at small within
    rw [eq j' r' s'] at small' within'
    obtain ⟨bound, close⟩ := read_native_sheet_segment small small' within within' close' between
    refine ⟨?_, ?_⟩
    · rw [← old]
      exact close
    · simpa only [LiftedVectorFunction.graphInput, ordinaryGraphInput_segment] using
        covers i sign j z usable high ready _ bound

/-- Existence of the sheet service on the exact native trials. -/
theorem SheetGraph.sheetService_of_native_trials (G : SheetGraph X L weight)
    (V : ServedChart S.context) (old : G.old = V.mark)
    (sheets : RoomFamilySheets S near W.chart G.room G.wide G.centre G.old G.tag U A
      weight G.sidePower N broad M ρ broadRadius C p lead) (order : broad < N) (C0 : 0 ≤ C)
    (member : κ → ι) {O : PacketRequest m (n + q) k (Fin.append b u)}
    {room : Set (ComplexSpace (n + q))} {order' : ℕ} (orderLarge : m + 6 ≤ order')
    (trials : WindowFrameTrials V.chart room order' (A.reindex member))
    (serve : WindowFrameServing V.chart V.mark V.power O trials)
    (box : trials.box ⊆ ball (Blueprint.complexify (Fin.append b u)) ρ)
    (column : ∀ a, trials.tests.reference a (trials.point a).re =
      Fin.append ((A.test (member a)).ordinary.real_reference (trials.point a).re)
        (G.branch.value (packetRealSourcePath (A.test (member a)) (trials.point a).re)))
    (admit : ∀ H, CommonFar A H →
      ∃ H', CommonFar A H' ∧ ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
        H'.Ready (A.test i).path z.re → RoomSheetPoint near W.chart G.room G.wide U A H lead i sign j z)
    (targets : ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
        H.Ready (A.test i).path z.re → ∀ v : ComplexSpace q,
          ‖v - branchTaylor G.wide.value (A.test i) (N - 1) z‖ ≤ C * |z.im| ^ N →
          ∃ a, member a = i ∧ trials.sign a = sign ∧ trials.band a = j ∧ trials.point a = z ∧
            trials.input a = ordinaryGraphInput ((A.test i).input z) v) :
    Nonempty (WindowSheetService G.graph V (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
      G.branch.value (limitJacobian P) ρ O A M) :=
  ⟨G.sheetServiceNative V old sheets order C0 member orderLarge trials serve box column admit targets⟩

#print axioms SheetGraph.sheetServiceNative
#print axioms SheetGraph.sheetService_of_native_trials

end Hilbert16.CleanRoom
