import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Base
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameSource
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.FramePolynomial.Pending.CanonicalFramePolyPath.Design.ConstructedTransportInputs
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ConcreteRawRetagging
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ContextualChartSupply
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortFrameSelectionDomains
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFramePacketConstruction
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFrameAdmission
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.RootAdapter.JointInput
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FixedFrameOccurrenceMetadata
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OrdinaryDerivativeTaylor
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveAngularForwardDatum
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedResponsePath
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
/-! # Uniform data for the original atomic frame

The original joint frame has the chart rooms and raw representatives of
its base. Its registered response provides a continuation, and the same
controlled test families give its numerical replies.
Source: `04-calculus.tex:46–77,95–127,223–241`, `11-counting.tex:838–871`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom Hilbert16.LocalElimination
open Hilbert16.RawPackets Hilbert16.RawPacketCovers Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates

open private numericalReplies_of_testRooms from Hilbert16.TerminalAtlas.RootAdapter.Pending.OrdinaryDerivativeTaylor

variable {a n m extra : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
  {A : TerminalAtomicPresentation T} {H : AtomicFrameChart A} {X : AtomicFrameContext H}

private theorem original_context_law (P : AtomicFrameCohort X)
    (sources : AtomicFrameCohortConcretePlanSources P) (registered : X.RegisteredForward)
    (starts : CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors)
    (rebases : CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors) :
    UniformDatumLaw X.field.core := by
  letI : Finite P.Index := P.finite
  have admission := jointFrame_familyRooms_iff_chartRooms P.base P.baseSource P.original X.packet
    P.joint_core P.plan_provenance
  have rates : ∀ R, PlanRateGap (X.packet.data.plan R).toQuantitativePacketPlan := by
    intro R e member
    change e ∈ (X.packet.data.plan R).comparisons at member
    rw [X.comparisons] at member
    exact (List.not_mem_nil member).elim
  let numerical := numericalReplies_of_testRooms X.packet.data rates
    (fun _ _ tests => ∀ i, ChartTestRooms X.extension (tests i)) admission
  let datum := packetDataOfNumericalReplies X.packet.data numerical
  let path := (chartFramePacket_contextualPathSupply X.packet admission registered.responseStartRestrictions
    X.plannedResponse sources.raw_representative_copies).val
  have continued : Nonempty (RoomComplexPathSupply X.packet.core datum) :=
    RoomComplexPathSupply.of_same_controls (D := X.packet.data) (E := datum) rfl rfl HEq.rfl rfl path
  exact ⟨datum,continued,starts,rebases,registered.growth,
    fullForwardData_of_numericalReplies X.packet.data rates numerical⟩

private theorem uniform_of_context_field_metadata
    {Tag₁ Tag₂ : Type} {m₁ m₂ n₁ n₂ k₁ k₂ : ℕ}
    {F₁ : FlagSignature m₁ k₁} {F₂ : FlagSignature m₂ k₂}
    {b₁ : Space n₁} {b₂ : Space n₂}
    {C : RealPacketField Tag₁ F₁ n₁ b₁} {D : RealPacketField Tag₂ F₂ n₂ b₂}
    (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
    (hF : HEq F₁ F₂) (hb : HEq b₁ b₂) (tag : Tag₁ = Tag₂) (field : HEq C D)
    (law : UniformDatumLaw D.core) : UniformDatumLaw C.core := by
  subst hm hk hn tag
  have signature := eq_of_heq hF
  have point := eq_of_heq hb
  subst signature point
  rwa [eq_of_heq field]

/-- The context of the original compiled frame has uniform data on its
literal core. -/
theorem LargeFrame.uniform_original_context {raw : ChartFramedRawData T} (large : LargeFrame H raw) :
    UniformDatumLaw raw.packet.context.core := by
  obtain ⟨_,⟨D,X,compiled,registered,construction,same⟩,_⟩ := large
  obtain ⟨_,starts,rebases,_,P,sources,_,_,_,_,_,_,_,_,_,_,_,stored⟩ := construction
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hm,hk,hn,hF,hb,_,tag,context,_⟩ := stored
  rw [same]
  exact uniform_of_context_field_metadata hm hk hn hF hb tag context
    (original_context_law P sources registered starts rebases)

#print axioms LargeFrame.uniform_original_context

end Hilbert16.TerminalAtlas.RootAdapter
