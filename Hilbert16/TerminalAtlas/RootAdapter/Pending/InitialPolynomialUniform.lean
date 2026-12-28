import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.Tools.RefinedInitialUniform
import Hilbert16.FramePolynomial.ChartRoomContinuationStatement
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.ForwardReceipts
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.PolynomialMapSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Supply
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ExplicitPolynomialContinuation
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OrdinaryDerivativeTaylor
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveAngularForwardDatum
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedResponsePath
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedPolynomialSeams
/-! # Uniform data for a polynomial on the initial chart

The polynomial continuation and numerical replies use the same initial
chart data and the actual local transport of each finite operand. On a refined
chart the transitions at the inserted nodes are identities.
Source: `04-calculus.tex:95–122,223–241,245–313,1107–1137`, `11-counting.tex:864–894`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply Hilbert16.TerminalAtlas Hilbert16.TerminalAtlas.InitialChartData
open Hilbert16.FramePolynomial Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
open Hilbert16.CleanRoom.Refinement Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

open private numericalReplies_of_testRooms from Hilbert16.TerminalAtlas.RootAdapter.Pending.OrdinaryDerivativeTaylor

variable {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)

local notation "Context" => initialChartCore C hm E C.freeDomain C.free_open Set.Subset.rfl

/-- The polynomial datum on the chart admits numerical replies with which it is
uniform. Source: `04-calculus.tex:46–77,95–122,223–241,245–313`. -/
theorem initialPolynomial_uniform (lifts : InitialChartRoomLifts C hm E)
    (A : PacketTuple Context s) (maps : ∀ i, LooseEvaluationMap Context (A.core i))
    (p : PacketPolynomial s) (reads : ∀ i, PreparationReadsWords (maps i).prepare)
    (transport : ∀ i, MapSampleTransport (maps i)) :
    ∃ replies : NumericalPlannedReplies (polyOrdinaryPacketData A maps p (initialChartRoomData C hm E) reads),
      UniformDatumOn (packetDataOfNumericalReplies _ replies) := by
  obtain ⟨_,starts,rebases,growth,_⟩ := initialChart_uniformOn_of_roomLifts C hm E lifts
  let base : ExplicitSource.SourceDatum Context :=
    ⟨initialChartRoomData C hm E,initialChart_pathSupply_of_roomLifts C hm E lifts,starts,rebases,growth⟩
  let datum := ExplicitSource.datum A maps p base reads
  let localTransport := ExplicitSource.RawSampleTransport.ofMap A maps p base
    (polynomialMapSamples A maps p transport)
  let supply := ExplicitSource.continuation A maps p base reads localTransport
  have rates : ∀ R, PlanRateGap (datum.plan R).toQuantitativePacketPlan := by
    intro R e member
    change e ∈ ([] : List (RateExpression m)) at member
    exact (List.not_mem_nil member).elim
  let replies := numericalReplies_of_testRooms datum rates
    (fun _ _ tests => ∀ i, ChartTestRooms E (tests i)) (fun _ _ _ => Iff.rfl)
  let numerical := packetDataOfNumericalReplies datum replies
  have continued : Nonempty (RoomComplexPathSupply (polyOrdinaryTerminalCore A p) numerical) :=
    RoomComplexPathSupply.of_same_controls (D := datum) (E := numerical) rfl rfl HEq.rfl rfl supply
  obtain ⟨startLaw,rebaseLaw,growthLaw⟩ :=
    Hilbert16.InversePackets.DatumEstimates.polynomialData_forwardReceipts A maps p base.data reads starts rebases growth
  exact ⟨replies,continued,startLaw,rebaseLaw,growthLaw,
    fullForwardData_of_numericalReplies datum rates replies⟩

/-- The polynomial packet on the chart has the complex test laws.
Source: `04-calculus.tex:46–77,95–122,223–241,245–313`. -/
theorem initialPolynomial_uniformDatumLaw (lifts : InitialChartRoomLifts C hm E)
    (A : PacketTuple Context s) (maps : ∀ i, LooseEvaluationMap Context (A.core i))
    (p : PacketPolynomial s) (reads : ∀ i, PreparationReadsWords (maps i).prepare)
    (transport : ∀ i, MapSampleTransport (maps i)) :
    UniformDatumLaw (polyOrdinaryTerminalCore A p) := by
  obtain ⟨replies,uniform⟩ := initialPolynomial_uniform C hm E lifts A maps p reads transport
  exact ⟨_,uniform⟩

/-- When the operands do not use the inserted nodes, the uniform datum of the
polynomial has identity transitions there, on its histories and its replies.
Source: `04-calculus.tex:46–77,95–122,245–313,1107–1137`. -/
theorem initialPolynomial_uniform_unused (lifts : InitialChartRoomLifts C hm E)
    (A : PacketTuple Context s) (maps : ∀ i, LooseEvaluationMap Context (A.core i))
    (p : PacketPolynomial s) (reads : ∀ i, PreparationReadsWords (maps i).prepare)
    (transport : ∀ i, MapSampleTransport (maps i))
    {m₀ : ℕ} (node : Fin m₀ ↪o Fin m) {ρ : ℝ} (small : E.domain ⊆ Metric.ball (complexify b) ρ)
    (operands : ∀ i, RawUnused node (A.core i).coefficientFamily (Metric.ball (complexify b) ρ)) :
    ∃ datum : PacketData (polyOrdinaryTerminalCore A p), UniformDatumOn datum ∧
      (∀ h, Unused node ((datum.availability.state h).evaluation ())) ∧
      ∀ R (T : PacketTest F n b (datum.plan R).working)
        (Ev : PacketEvaluation (polyOrdinaryTerminalCore A p) T), Unused node Ev := by
  obtain ⟨replies,uniform⟩ := initialPolynomial_uniform C hm E lifts A maps p reads transport
  obtain ⟨histories,planned⟩ := polyOrdinaryPacketData_unused A maps p (initialChartRoomData C hm E) reads node
    (D := C) (E := E) (reg := flagChartRegular E)
    ⟨rfl,E,flagChartRegular E,HEq.rfl,HEq.rfl,fun _ _ => HEq.rfl⟩ HEq.rfl small operands
  exact ⟨_,uniform,histories,planned⟩

#print axioms initialPolynomial_uniform
#print axioms initialPolynomial_uniformDatumLaw
#print axioms initialPolynomial_uniform_unused

end Hilbert16.CleanRoom
