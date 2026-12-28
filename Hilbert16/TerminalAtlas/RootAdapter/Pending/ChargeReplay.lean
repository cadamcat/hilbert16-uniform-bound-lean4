import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.LocalElimination.Source.MixedForwardRoom
import Hilbert16.LocalElimination.Source.PassiveRooms
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableInstance
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.MixedClockPrimary
import Hilbert16.MixedLayers.Pending.RetestMixedRegime
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedInstance
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.OneRateLayers.Pending.RetestScaleRow
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ChargeUnusedSeams
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ChargeUnusedSlots
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PresentationIgnoredSlots
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SourceChargeCharts
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedMixedFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.WeightedReplay
/-! # The replay of a mixed primitive with comparable clocks

The passive relation keeps the comparable regime. The refined chart has its
own charge chart, from proportional or from separated clocks. An inserted node
is not used by a clock or by the logarithm row of a node of a clock, so the
charge values do not read it.
Source: `08-mixed.tex:209–517,1366–1423`, `04-calculus.tex:1107–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.RawPackets Hilbert16.MixedLayers

variable {a : ℕ} {K : ScalarKernel a} {spec : MixedSpec} {cert : MixedCertificate K spec}

/-- An inserted node of a passive retest is not used by the clocks.
Source: `05-elimination.tex:100–182`, `08-mixed.tex:1395–1408`. -/
theorem retest_clocks_unused {m n k M N L : ℕ} {F : FlagSignature m k} {F' : FlagSignature M L}
    {b : Space n} {b' : Space N} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
    {A : PrimitiveFlagMap (.mixed spec cert) D} {A' : PrimitiveFlagMap (.mixed spec cert) D'}
    (R : PrimitiveRetest A A') (j : Fin M) (inserted : j ∉ range R.oldNode) : MixedClocksUnusedAt A' j := by
  have clock (c : Fin 2) : ∃ r r', A.clockExpression c = .primary r ∧ A'.clockExpression c = .primary r' ∧
      (A'.primary r').coefficient = exponentCoordinates M (R.insertion.map
        (exponentOfCoordinates m (A.primary r).coefficient)) := by
    obtain ⟨r,old⟩ := mixed_clock_primary A c
    obtain ⟨r',new⟩ := mixed_clock_primary A' c
    exact ⟨r,r',old,new,(retest_primary_clock R c old new).1⟩
  constructor
  · intro c
    obtain ⟨r,r',_,new,eq⟩ := clock c
    rw [new]
    exact (congrFun eq j).trans (R.exponent_zero_elsewhere _ j inserted)
  · intro c l active
    obtain ⟨r,r',_,new,eq⟩ := clock c
    rw [new] at active
    change (A'.primary r').coefficient l ≠ 0 at active
    have kept : l ∈ range R.oldNode := by
      by_contra outside
      exact active ((congrFun eq l).trans (R.exponent_zero_elsewhere _ l outside))
    obtain ⟨i,rfl⟩ := kept
    have same : (A'.primary r').coefficient (R.oldNode i) = (A.primary r).coefficient i :=
      (congrFun eq _).trans (R.exponent_coordinates _ i)
    have row := (retest_scale_row R.toRetestCoordinates i
      ((A.primary r).primary_logs i fun zero => active (same.trans zero))
      ((A'.primary r').primary_logs _ active)).1
    exact (congrFun row j).trans (R.exponent_zero_elsewhere (F.coefficient i) j inserted)

/-- The two constructions of a charge chart do not read an unused node.
Source: `08-mixed.tex:209–517`. -/
theorem _root_.Hilbert16.MixedLayers.MixedChargeChart.Source.value_unused {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} {A : PrimitiveFlagMap (.mixed spec cert) D}
    {G : MixedTreeCoefficients spec} {c₀ : ℝ} {word : List (Fin a)} {X : MixedChargeChart G c₀ word A}
    (source : X.Source) {j : Fin m} (unused : MixedClocksUnusedAt A j) (ν : ℝ) (hν : 0 ≤ ν) :
    (X.pres ν hν).ValueUnusedAt j := by
  cases source with
  | proportional compatible X => exact unused.proportional X compatible ν hν
  | separated compatible X => exact unused.separated X compatible ν hν

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- A primitive with comparable clocks is replayed by the charge construction.
Source: `08-mixed.tex:209–517,1366–1423`, `04-calculus.tex:1107–1144`. -/
theorem chargeReplay (G : MixedTreeCoefficients spec) (Q : MixedClusterCalculus)
    (compatible : (mixedTreeSize G).Compatible cert) (A : PrimitiveFlagMap (.mixed spec cert) C)
    (word : List (Fin a)) (order : (mixedRegime A).order = .eq) : PrimitiveReplay A word := by
  intro P B S free eligible D maps scales sub strict references A' arguments
  obtain ⟨R,node,_⟩ := exists_passiveRetest_on_chart eligible maps scales sub strict references arguments
  have order' : (mixedRegime A').order = .eq :=
    (congrArg MixedRegime.order (retest_mixedRegime R (mixed_clock_primary A) (mixed_clock_primary A'))).trans order
  obtain ⟨X',source⟩ := exists_charge_source G Q compatible word A' order'
  have unused (j : Fin S.scaleCount) (inserted : j ∉ range S.oldNode) : MixedClocksUnusedAt A' j :=
    retest_clocks_unused R j (node.symm ▸ inserted)
  exact ⟨_,_,X'.dispersal X'.array rfl,
    ⟨.charge X' compatible,chargeMixed_forwardFreeSet X',
      fun parent => PrimitiveRooms.comparable_slice X'.passage (X'.baseData.restrict X'.radius X'.radius_pos)
        (passive_of_projected arguments) X'.reference parent,
      charge_chartFramed_with_cohortPlanTrace X'⟩,
    fun W T Ev => X'.unused_on_plan S.oldNode
      (by_contra fun outside => (unused _ outside).ne_lead rfl)
      (fun j inserted => source.value_unused (unused j inserted)) W Ev
      ⟨rfl,X'.extension,flagChartRegular X'.extension,HEq.rfl,HEq.rfl,fun _ _ => HEq.rfl⟩,
    ⟨X'.boxRoom,X'.boxRoom_open,X'.germ_mem_boxRoom,fun j inserted => X'.unusedFamily (unused j inserted).ne_lead
      (source.value_unused (unused j inserted))⟩⟩

#print axioms retest_clocks_unused
#print axioms chargeReplay

end Hilbert16.CleanRoom.Refinement
