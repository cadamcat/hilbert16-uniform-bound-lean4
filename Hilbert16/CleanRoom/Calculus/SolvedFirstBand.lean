import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.FirstBandSigns
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PathRoots
import Hilbert16.CleanRoom.Calculus.PulledTagValue
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # The solved first band of the two signs

Recorded first-band sheets of the two signs at one mark without a path are roots of the central equations, so they
agree. The first-band backgrounds of the chart of the two signs agree at one tag. Hence, where the solved
first-band determinations of both signs are defined and their marks agree, their backgrounds agree near the point.
Source: `04-calculus.tex:93–122,141–158,233–241,675–687,905–922`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- Two first-band representatives of the graph of the two signs at one mark without a path agree near a common
input. -/
theorem firstBand_sheets_agree {sign sign' : Bool} {j : Fin m} {t : Tag} {y : ComplexSpace (n + k)}
    (g : VectorRepresentativeAt (G.graph.atDepth sign j.castSucc) ((t, none) : PathLift Tag k) y)
    (g' : VectorRepresentativeAt (G.graph.atDepth sign' j.castSucc) ((t, none) : PathLift Tag k) y) :
    (G.graph.atDepth sign j.castSucc).value g.representative =ᶠ[𝓝 y]
      (G.graph.atDepth sign' j.castSucc).value g'.representative := by
  obtain ⟨sheet, selected, value⟩ := recordedGraph_selected (unique := G.scheme.unique) (R := G.actual)
    (B := G.branch) (L := L) (products := G.products) (real := G.real) g
  obtain ⟨sheet', selected', value'⟩ := recordedGraph_selected (unique := G.scheme.unique) (R := G.actual)
    (B := G.branch) (L := L) (products := G.products) (real := G.real) g'
  have hv : ∀ w, (G.graph.atDepth sign j.castSucc).value g.representative w = sheet.graph w := fun w =>
    congrFun value w
  have hv' : ∀ w, (G.graph.atDepth sign' j.castSucc).value g'.representative w = sheet'.graph w := fun w =>
    congrFun value' w
  filter_upwards [sheet.domain_open.mem_nhds sheet.contains, sheet'.domain_open.mem_nhds sheet'.contains] with w hw hw'
  rw [hv, hv']
  exact G.scheme.unique.1 t w _ _ (selected.recorded w hw) (selected'.recorded w hw')

/-- Where the solved first-band determinations of both signs are defined and their marks agree, their backgrounds
agree near the point. -/
theorem solvedFirstBand_eventually {Q : PacketRequest m n k b} (T : PacketTest F n b Q) (l : Fin m)
    {sign sign' : Bool}
    (sameMark : G.old T.path.freeLog sign S.context.firstBand = G.old T.path.freeLog sign' S.context.firstBand)
    {z : ℂ} (hz : z ∈ (solvedDetermination G T sign S.context.firstBand).domain)
    (hz' : z ∈ (solvedDetermination G T sign' S.context.firstBand).domain) :
    (fun w => (solvedDetermination G T sign S.context.firstBand).background w l) =ᶠ[𝓝 z]
      fun w => (solvedDetermination G T sign' S.context.firstBand).background w l := by
  have zero : S.context.firstBand.val = 0 := S.context.firstBand_zero
  have mark : pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand =
      ((G.old T.path.freeLog sign S.context.firstBand, none) : PathLift Tag k) := by
    simp [pathMark]
  have mark' : pathMark G.old S.context.firstBand T.path.freeLog sign' S.context.firstBand =
      ((G.old T.path.freeLog sign S.context.firstBand, none) : PathLift Tag k) := by
    simp [pathMark, sameMark]
  have hz0 : z ∈ tagRoom T (solvedBackgrounds G sign S.context.firstBand)
      (pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand) := hz
  have hz0' : z ∈ tagRoom T (solvedBackgrounds G sign' S.context.firstBand)
      (pathMark G.old S.context.firstBand T.path.freeLog sign' S.context.firstBand) := hz'
  have room : T.input z ∈ liftedTagDomain (solvedBackgrounds G sign S.context.firstBand l)
      (pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand) :=
    mem_iInter.mp (mem_preimage.mp hz0.2) l
  have room' : T.input z ∈ liftedTagDomain (solvedBackgrounds G sign' S.context.firstBand l)
      (pathMark G.old S.context.firstBand T.path.freeLog sign' S.context.firstBand) :=
    mem_iInter.mp (mem_preimage.mp hz0'.2) l
  obtain ⟨ρ, tagρ, inGraph, inScalar⟩ : ∃ r : GraphPullbackRepresentative G.graph.erase
      (G.graph.atDepth sign S.context.firstBand.castSucc) (W.chart.background sign S.context.firstBand l),
      (G.graph.atDepth sign S.context.firstBand.castSucc).tag r.graph =
        pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand ∧
      T.input z ∈ (G.graph.atDepth sign S.context.firstBand.castSucc).domain r.graph ∧
      (G.graph.atDepth sign S.context.firstBand.castSucc).graphInput r.graph (T.input z) ∈
        (W.chart.background sign S.context.firstBand l).domain r.scalar := room
  obtain ⟨ρ', tagρ', inGraph', inScalar'⟩ : ∃ r : GraphPullbackRepresentative G.graph.erase
      (G.graph.atDepth sign' S.context.firstBand.castSucc) (W.chart.background sign' S.context.firstBand l),
      (G.graph.atDepth sign' S.context.firstBand.castSucc).tag r.graph =
        pathMark G.old S.context.firstBand T.path.freeLog sign' S.context.firstBand ∧
      T.input z ∈ (G.graph.atDepth sign' S.context.firstBand.castSucc).domain r.graph ∧
      (G.graph.atDepth sign' S.context.firstBand.castSucc).graphInput r.graph (T.input z) ∈
        (W.chart.background sign' S.context.firstBand l).domain r.scalar := room'
  have pulled := pullback_tagValue_eventually (G.graph.atDepth sign S.context.firstBand.castSucc) G.graph.erase
    (W.chart.background sign S.context.firstBand l) tagρ (ρ.same_lift.trans (congrArg G.graph.erase tagρ))
    inGraph inScalar
  have pulled' := pullback_tagValue_eventually (G.graph.atDepth sign' S.context.firstBand.castSucc) G.graph.erase
    (W.chart.background sign' S.context.firstBand l) tagρ' (ρ'.same_lift.trans (congrArg G.graph.erase tagρ'))
    inGraph' inScalar'
  have sheets := G.firstBand_sheets_agree (j := S.context.firstBand)
    (t := G.old T.path.freeLog sign S.context.firstBand) (y := T.input z)
    ⟨ρ.graph, inGraph, tagρ.trans mark⟩ ⟨ρ'.graph, inGraph', tagρ'.trans mark'⟩
  have scalarTag : (W.chart.background sign S.context.firstBand l).tag ρ.scalar =
      G.old T.path.freeLog sign S.context.firstBand :=
    ρ.same_lift.trans (congrArg G.graph.erase (tagρ.trans mark))
  have scalarTag' : (W.chart.background sign' S.context.firstBand l).tag ρ'.scalar =
      G.old T.path.freeLog sign S.context.firstBand :=
    ρ'.same_lift.trans (congrArg G.graph.erase (tagρ'.trans mark'))
  have openScalar : IsOpen ((G.graph.atDepth sign S.context.firstBand.castSucc).domain ρ.graph ∩
      (G.graph.atDepth sign S.context.firstBand.castSucc).graphInput ρ.graph ⁻¹'
        (W.chart.background sign S.context.firstBand l).domain ρ.scalar) :=
    ((G.graph.atDepth sign S.context.firstBand.castSucc).pullback G.graph.erase
      (W.chart.background sign S.context.firstBand l)).domain_open ρ
  have openScalar' : IsOpen ((G.graph.atDepth sign' S.context.firstBand.castSucc).domain ρ'.graph ∩
      (G.graph.atDepth sign' S.context.firstBand.castSucc).graphInput ρ'.graph ⁻¹'
        (W.chart.background sign' S.context.firstBand l).domain ρ'.scalar) :=
    ((G.graph.atDepth sign' S.context.firstBand.castSucc).pullback G.graph.erase
      (W.chart.background sign' S.context.firstBand l)).domain_open ρ'
  have values : liftedTagValue ((G.graph.atDepth sign S.context.firstBand.castSucc).pullback G.graph.erase
        (W.chart.background sign S.context.firstBand l))
        (pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand) =ᶠ[𝓝 (T.input z)]
      liftedTagValue ((G.graph.atDepth sign' S.context.firstBand.castSucc).pullback G.graph.erase
        (W.chart.background sign' S.context.firstBand l))
        (pathMark G.old S.context.firstBand T.path.freeLog sign' S.context.firstBand) := by
    filter_upwards [pulled.2, pulled'.2, sheets, openScalar.mem_nhds ⟨inGraph, inScalar⟩,
      openScalar'.mem_nhds ⟨inGraph', inScalar'⟩] with y hy hy' same inside inside'
    rw [hy, hy']
    have inF := inside.2
    have inF' := inside'.2
    simp only [mem_preimage, LiftedVectorFunction.graphInput] at inF inF' ⊢
    rw [← same] at inF' ⊢
    exact firstBand_background_agree W.chart zero l (scalarTag.trans scalarTag'.symm) inF inF'
  have continuous : ContinuousAt T.input z :=
    (Hilbert16.PacketCalculus.PacketTest.input_analyticAt T hz0.1.1 hz0.1.2).continuousAt
  exact values.comp_tendsto continuous

end SheetGraph

end Hilbert16.CleanRoom
