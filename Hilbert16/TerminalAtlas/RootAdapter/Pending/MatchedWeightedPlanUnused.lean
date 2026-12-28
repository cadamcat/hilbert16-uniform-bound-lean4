import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedMixedGeometryNodes
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedMixedUnusedRows
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedMixedFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedRawFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.WeightedPlanUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.WeightedRetestSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.WeightedUnusedSlotExponents
/-! # Unused transitions of a retested weighted primitive

Matched clock geometry retains the three cuts of the actual weighted
chart. Its mixed charge presentation keeps the appropriate retained
row support. The terminal comparison supplies the remaining formal
support condition.
Source: `04-calculus.tex:1107–1137`, `08-mixed.tex:1138–1225,1381–1423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.CleanRoom Hilbert16.CleanRoom.Refinement Hilbert16.EliminationCharts

variable {Tag : Type} {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)}
  {spec : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K spec}
  {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed spec C) D} {A' : PrimitiveFlagMap (.mixed spec C) D'}

/-- A retested weighted chart with its actual charge exponents and
terminal comparison supplies every unused seam of its fitted plan. -/
theorem MixedWeightedChart.unused_on_retested_plan (X : MixedWeightedChart word A')
    (R : PrimitiveRetest A A') (sameNode : R.oldNode = S.oldNode)
    (d : Fin 2) (oldGeometry : MixedUnbalancedGeometry A d) (geometry : MixedUnbalancedGeometry A' d)
    (lead : X.lead = geometry.leadingNode d) (binNode : X.binNode = geometry.ratioNode)
    (binLimit : X.binLimit = geometry.retirementNode.val + 1)
    {E' : FlagChartExtension D'} (Y : MixedChartData A' E')
    (exponents : (∃ (ω : ℝ) (positive : 0 < ω), ∀ ν (hν : 0 ≤ ν),
        range (X.basePres ν hν).exponent = range (fastBasePres geometry Y positive ν hν).exponent) ∨
      (∀ ν (hν : 0 ≤ ν),
        range (X.basePres ν hν).exponent = range (smallBasePres geometry Y ν hν).exponent))
    (old : PacketAtlas Tag F n b) (terminal : Terminal S old ((X.jet X.array).toCore X.nodes_pos).toPacketAtlas)
    (frame : RootFrame D' ((X.jet X.array).toCore X.nodes_pos))
    (request : PacketRequest S.scaleCount S.ordinaryCount S.freeCount S.flag.ordinaryLimit)
    {test : PacketTest S.signature S.ordinaryCount S.flag.ordinaryLimit (X.plan X.array request).working}
    (Ev : PacketEvaluation ((X.jet X.array).toCore X.nodes_pos) test) : Unused S.oldNode Ev := by
  have dependent (i : Fin m) (oldDep : i ∉ range F.freeNode) : R.oldNode i ∉ range S.signature.freeNode := by
    rw [sameNode]
    exact S.old_dependent i oldDep
  obtain ⟨leads, ratio, retirement⟩ := retest_unbalanced_geometry_nodes R d oldGeometry geometry dependent
  have exponentUnused (j : Fin S.scaleCount) (inserted : j ∉ range S.oldNode)
      (ν : ℝ) (hν : 0 ≤ ν) (i : Fin (X.basePres ν hν).count) : (X.basePres ν hν).exponent i j = 0 := by
    have outside : j ∉ range R.oldNode := sameNode.symm ▸ inserted
    obtain ⟨clocks, rows, ratioRow⟩ := retest_unbalanced_unused_rows R oldGeometry geometry ratio j outside
    have member : (X.basePres ν hν).exponent i ∈ range (X.basePres ν hν).exponent := ⟨i, rfl⟩
    rcases exponents with ⟨ω, positive, fast⟩ | small
    · rw [fast ν hν] at member
      obtain ⟨t, eq⟩ := member
      exact (congrFun eq j).symm.trans (fastBasePres_exponent_unused geometry Y positive ν hν j clocks rows ratioRow t)
    · rw [small ν hν] at member
      obtain ⟨t, eq⟩ := member
      exact (congrFun eq j).symm.trans (smallBasePres_exponent_unused geometry Y ν hν j clocks rows ratioRow t)
  apply X.unused_on_plan S.oldNode geometry.retirementNode _ _ _ binLimit _ exponentUnused request Ev frame
  · rw [lead, leads d, sameNode]
    exact mem_range_self _
  · rw [binNode, ratio, sameNode]
    exact mem_range_self _
  · rw [retirement, sameNode]
    exact mem_range_self _
  · intro j inserted
    exact X.retest_support_unused X.array old terminal j inserted (exponentUnused j inserted)

/-- The raw functions of a retested weighted chart do not use an inserted
node. Source: `08-mixed.tex:1138–1225,1366–1423`, `04-calculus.tex:95–109,1107–1137`. -/
theorem MixedWeightedChart.unusedFamily_on_retest (X : MixedWeightedChart word A')
    (R : PrimitiveRetest A A') (sameNode : R.oldNode = S.oldNode)
    (d : Fin 2) (oldGeometry : MixedUnbalancedGeometry A d) (geometry : MixedUnbalancedGeometry A' d)
    (lead : X.lead = geometry.leadingNode d) (binNode : X.binNode = geometry.ratioNode)
    (binLimit : X.binLimit = geometry.retirementNode.val + 1)
    {E' : FlagChartExtension D'} (Y : MixedChartData A' E')
    (exponents : (∃ (ω : ℝ) (positive : 0 < ω), ∀ ν (hν : 0 ≤ ν),
        range (X.basePres ν hν).exponent = range (fastBasePres geometry Y positive ν hν).exponent) ∨
      (∀ ν (hν : 0 ≤ ν),
        range (X.basePres ν hν).exponent = range (smallBasePres geometry Y ν hν).exponent))
    (old : PacketAtlas Tag F n b) (terminal : Terminal S old ((X.jet X.array).toCore X.nodes_pos).toPacketAtlas)
    (j : Fin S.scaleCount) (inserted : j ∉ range S.oldNode) :
    PacketCalculus.UnusedFamily ((X.jet X.array).toCore X.nodes_pos).coefficientFamily X.boxRoom j := by
  have dependent (i : Fin m) (oldDep : i ∉ range F.freeNode) : R.oldNode i ∉ range S.signature.freeNode := by
    rw [sameNode]
    exact S.old_dependent i oldDep
  obtain ⟨leads, ratio, retirement⟩ := retest_unbalanced_geometry_nodes R d oldGeometry geometry dependent
  have outside : j ∉ range R.oldNode := sameNode.symm ▸ inserted
  have exponentUnused (ν : ℝ) (hν : 0 ≤ ν) (i : Fin (X.basePres ν hν).count) : (X.basePres ν hν).exponent i j = 0 := by
    obtain ⟨clocks, rows, ratioRow⟩ := retest_unbalanced_unused_rows R oldGeometry geometry ratio j outside
    have member : (X.basePres ν hν).exponent i ∈ range (X.basePres ν hν).exponent := ⟨i, rfl⟩
    rcases exponents with ⟨ω, positive, fast⟩ | small
    · rw [fast ν hν] at member
      obtain ⟨t, eq⟩ := member
      exact (congrFun eq j).symm.trans (fastBasePres_exponent_unused geometry Y positive ν hν j clocks rows ratioRow t)
    · rw [small ν hν] at member
      obtain ⟨t, eq⟩ := member
      exact (congrFun eq j).symm.trans (smallBasePres_exponent_unused geometry Y ν hν j clocks rows ratioRow t)
  refine X.unusedFamily geometry.retirementNode (fun same => outside ?_) (fun same => outside ?_)
    (fun same => outside ?_) binLimit
    (X.retest_support_unused X.array old terminal j inserted exponentUnused) exponentUnused
  · rw [same, lead, leads d]
    exact mem_range_self _
  · rw [same, binNode, ratio]
    exact mem_range_self _
  · rw [same, retirement]
    exact mem_range_self _

#print axioms MixedWeightedChart.unused_on_retested_plan
#print axioms MixedWeightedChart.unusedFamily_on_retest

end Hilbert16.MixedLayers
