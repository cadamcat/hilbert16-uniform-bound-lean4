import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchJets
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.GapJets
import Hilbert16.CleanRoom.Calculus.GraphGrowth
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.PatchedDetermination
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PulledTagValue
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.SheetClauses
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
/-! # The vertical jets of the solved determinations at the band points of a family

The backgrounds of the chart pulled back along the band sheets of the graph of recorded sheets are the backgrounds of
the solved chart. At the mark of a member, their values along the test of the member are the background of a
determination of its path. At every far upward point of a usable band of a family which the graph serves, this
determination is defined, and its vertical jets follow the Taylor polynomial of the real reference of the member,
with one bound for all points.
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

/-- The backgrounds of the solved chart: those of the chart pulled back along the band sheets of the graph. -/
def solvedBackgrounds (G : SheetGraph X L weight) (sign : Bool) (j l : Fin m) : LiftedFunction G.graph.Lift (n + k) :=
  (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (W.chart.background sign j l)

/-- The logarithms of the solved chart: those of the chart pulled back along the band sheets of the graph. -/
def solvedLogarithms (G : SheetGraph X L weight) (sign : Bool) (j l : Fin m) : LiftedFunction G.graph.Lift (n + k) :=
  (G.graph.atDepth sign j.castSucc).pullback G.graph.erase (W.chart.logarithm sign j l)

/-- The solved determination of a band along a test: the values of the solved backgrounds at the mark of the path. -/
def solvedDetermination (G : SheetGraph X L weight) {Q : PacketRequest m n k b} (T : PacketTest F n b Q)
    (sign : Bool) (j : Fin m) : BandDetermination T.path :=
  tagDetermination T (solvedBackgrounds G sign j) (pathMark G.old S.context.firstBand T.path.freeLog sign j)

theorem realTaylor_congr_nhds {f₁ f₂ : ℝ → ℂ} {t : ℝ} (h : f₁ =ᶠ[𝓝 t] f₂) (N : ℕ) :
    realTaylor N f₁ t = realTaylor N f₂ t := by
  funext v
  unfold realTaylor
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Hilbert16.OneRateLayers.PathSupply.realJet_congr_nhds h e]

theorem branchTaylor_vertical {Q : PacketRequest m n k b} (branch : Space (n + k) → Space q) (T : PacketTest F n b Q)
    (N : ℕ) (t w : ℝ) (l : Fin q) :
    branchTaylor branch T N ((t : ℂ) + Complex.I * (w : ℂ)) l =
      realTaylor N (fun s => (branch (packetRealSourcePath T s) l : ℂ)) t w := by
  simp [branchTaylor, packetRealSourcePath]

theorem vertical_line_eq (z : ℂ) : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
  rw [mul_comm]
  exact Complex.re_add_im z

namespace SheetGraph

variable (G : SheetGraph X L weight)

theorem chartTarget_weaken {oldFree : Set (Space k)} {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b Q ι} {far far' : RateThreshold m} {i : ι} {z : ℂ}
    (h : ChartTarget oldFree A far i z) (sub : ∀ e ∈ far'.comparisons, e ∈ far.comparisons) :
    ChartTarget oldFree A far' i z :=
  ⟨⟨h.1.1, h.1.2.1, fun e he => h.1.2.2 e (sub e he)⟩, h.2.1, h.2.2⟩

/-- A far real point of the first band, whose real input is in the room of the graph and at whose graph input the
chart has representatives at the mark of the path, which is the real determination there, lies in the domain of the
solved determination. Source: `04-calculus.tex:93–122,233–241,675–687,905–922`. -/
theorem realColumn_mem {Q : PacketRequest m n k b} {V : Set (Space n)} (fit : G.InBox Q V) (T : PacketTest F n b Q)
    {sign : Bool} {j : Fin m} {z : ℂ} (cut : T.workingAnchor - Q.backstep < z.re)
    (inside : packetRealSourcePath T z.re ∈ G.actual.problem.sourceDomain) (zero : j.val = 0)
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
  have boxIn : T.ordinary.real_reference t ∈ V ∩ G.products.ordinary := fit _ (by rw [← realOrd]; exact range.2)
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
  have hOrd : packetOrdinaryInput y ∈ G.products.ordinary := by rw [ordEq]; exact boxIn.2
  have hFree : packetFreeInput y ∈ G.products.free := by
    have h := inside
    rw [G.source] at h
    rw [G.free]
    exact h.2
  obtain ⟨sheet, selected, value⟩ := G.real sign y hOrd hFree
  obtain ⟨rep, repValue⟩ := recordedGraph_representative (unique := G.scheme.unique) (R := G.actual)
    (B := G.branch) (L := L) (products := G.products) (real := G.real) sheet selected
  have rv : (G.graph.atDepth sign S.context.firstBand.castSucc).value rep.representative = sheet.graph := repValue
  have inS : realOrdinaryGraphInput y (G.branch.value y) ∈ S.context.realDomain :=
    G.actual.context_room y inside _ (G.actual.root_room G.branch inside)
  have sameV : G.branch.value y = G.wide.value y := G.same y inside
  have fb : W.chart.firstBand = S.context.firstBand :=
    Fin.ext (W.chart.firstBand_zero.trans S.context.firstBand_zero.symm)
  have oldEq : G.old T.path.freeLog sign S.context.firstBand =
      S.context.realLift (realOrdinaryGraphInput y (G.branch.value y)) := by
    rw [← fb, marks sign, ← sameV]
    exact W.lift _ inS
  have markEq : pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand =
      ((S.context.realLift (realOrdinaryGraphInput y (G.branch.value y)), none) : PathLift Tag k) := by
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
    rw [rv, value, ordinaryGraphInput_complexify, sameV]
    exact mem

/-- At a far real point of the first band where the chart has logarithm representatives at the mark of the path,
with the values of a determination over the same free logarithms whose backgrounds are those of the chart there, the
solved logarithms are covered and are the logarithms of the solved determination.
Source: `04-calculus.tex:93–122,233–241,675–687,905–922`. -/
theorem realColumn_logs {Q : PacketRequest m n k b} {V : Set (Space n)} (fit : G.InBox Q V) (T : PacketTest F n b Q)
    {sign : Bool} {j : Fin m} {z : ℂ} (cut : T.workingAnchor - Q.backstep < z.re)
    (inside : packetRealSourcePath T z.re ∈ G.actual.problem.sourceDomain) (zero : j.val = 0)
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
    G.realColumn_mem fit T cut inside zero ⟨column.1, column.2.1⟩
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
  have boxIn : T.ordinary.real_reference t ∈ V ∩ G.products.ordinary := fit _ (by rw [← realOrd]; exact range.2)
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
  have hOrd : packetOrdinaryInput y ∈ G.products.ordinary := by rw [ordEq]; exact boxIn.2
  have hFree : packetFreeInput y ∈ G.products.free := by
    have h := inside
    rw [G.source] at h
    rw [G.free]
    exact h.2
  obtain ⟨sheet, selected, value⟩ := G.real sign y hOrd hFree
  obtain ⟨rep, repValue⟩ := recordedGraph_representative (unique := G.scheme.unique) (R := G.actual)
    (B := G.branch) (L := L) (products := G.products) (real := G.real) sheet selected
  have rv : (G.graph.atDepth sign S.context.firstBand.castSucc).value rep.representative = sheet.graph := repValue
  have inS : realOrdinaryGraphInput y (G.branch.value y) ∈ S.context.realDomain :=
    G.actual.context_room y inside _ (G.actual.root_room G.branch inside)
  have sameV : G.branch.value y = G.wide.value y := G.same y inside
  have fb : W.chart.firstBand = S.context.firstBand :=
    Fin.ext (W.chart.firstBand_zero.trans S.context.firstBand_zero.symm)
  have oldEq : G.old T.path.freeLog sign S.context.firstBand =
      S.context.realLift (realOrdinaryGraphInput y (G.branch.value y)) := by
    rw [← fb, marks sign, ← sameV]
    exact W.lift _ inS
  have markEq : pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand =
      ((S.context.realLift (realOrdinaryGraphInput y (G.branch.value y)), none) : PathLift Tag k) := by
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
    rw [rv, value, ordinaryGraphInput_complexify, sameV]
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

end SheetGraph

end Hilbert16.CleanRoom
