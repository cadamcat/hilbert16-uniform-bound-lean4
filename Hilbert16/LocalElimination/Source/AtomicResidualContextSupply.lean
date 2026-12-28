import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.EliminationCenterPackages.Pending.JointFrameRegisteredData
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.AtomicCohortRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ConcreteRawRetagging
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ContextualChartSupply
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RegisteredChartAnchors
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Context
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
import Hilbert16.RawPackets.AtomicResidualRawCompilation
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.Pending.FieldPropertyTransport
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
/-! # Complex test laws of the residual packet context -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets
  Hilbert16.RawPacketCovers Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.InversePackets.DatumEstimates Hilbert16.TerminalModels.TerminalRecipe

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A}

/-- The actual anchor families of the residual chart are in its selected
path rooms, with the admitted global background evaluations on the
same registered histories. Source: 03-separation.tex:91–112,1211–1287;
04-calculus.tex:34–77,95–122; 11-counting.tex:864–871. -/
theorem atomicFrameContext_contextualAnchors (X : AtomicFrameContext H)
    (P : AtomicFrameCohort X) (registered : X.RegisteredForward)
    (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (targets : PacketTargets X.packet.core (X.packet.data.plan R).working) :
    let D := chartFramePacket_contextualData X.packet (atomicFrameCohort_testwiseRooms P).family_iff
    ∃ I : IndependentAnchorTests targets (D.plan R).comparisons,
      D.familyRooms R ℕ I.family ∧
      (∀ q, ChartFrameBackgroundEvaluation X.extension X.packet.regular (I.evaluation q)) ∧
      ∃ bounds : DifferentiatedPacketBounds I.family I.evaluation,
        ∃ history : ℕ → D.availability.History, ∀ q,
          D.availability.state (history q) = chartMemberState I.family I.evaluation bounds q := by
  obtain ⟨_, _, receipt⟩ := registered.registration
  obtain ⟨I, bounds, _, _, _, rooms, backgrounds, _, history, state⟩ :=
    chart_anchors_of_registered_data X.packet.regular X.packet.data receipt R targets
  exact ⟨I, ((atomicFrameCohort_testwiseRooms P).family_iff R ℕ I.family).2 rooms,
    backgrounds, bounds, history, state⟩

/-- The residual chart's context has the complex datum law on the
actual cohort, using the exact installed response and the original
availability. Source: 03-separation.tex:91–112,1211–1287;
04-calculus.tex:34–77,95–122; 11-counting.tex:864–871. -/
theorem atomicFrameContext_fieldTestLaws (X : AtomicFrameContext H)
    (P : AtomicFrameCohort X) (sources : AtomicFrameCohortConcretePlanSources P)
    (registered : X.RegisteredForward)
    (starts : CertifiedFamilyStartRestrictions X.packet.data.uniform_forward_anchors)
    (rebase : CertifiedFamilyRebaseDomains X.packet.data.uniform_forward_anchors) :
    FieldTestLaws X.field := by
  let rooms := (atomicFrameCohort_testwiseRooms P).family_iff
  exact ⟨registered.forward, chartFramePacket_contextualData X.packet rooms,
    ⟨(chartFramePacket_contextualPathSupply X.packet rooms registered.responseStartRestrictions
      X.plannedResponse sources.raw_representative_copies).val⟩, starts, rebase, registered.growth⟩

/-- The context of the compiled residuals has the selected chart test laws
on the same field as the compiled residual tuple.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–354;
11-counting.tex:864–879. -/
theorem atomicResidualRawCompilation_with_nativeAnchorLaws_exists (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (libraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (large : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ D : TerminalFrameAtomicPacketData A,
      (FieldTestLaws D.context ∧
        CertifiedFamilyStartRestrictions D.context.data.uniform_forward_anchors ∧
        CertifiedFamilyRebaseDomains D.context.data.uniform_forward_anchors) ∧
      AtomicResidualRawCompilation D ∧
      ∃ X : AtomicFrameContext H, X.RegisteredForward ∧ AtomicFramePacketConstructionAt H D X := by
  obtain ⟨D, _, compiled, X, registered, construction⟩ :=
    atomicResidualRawCompilation_with_registeredForward_exists H parentRoom parentForward libraries large
  have details := construction
  obtain ⟨_, starts, rebase, _, P, sources, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, scale, free, ordinary, sig, point, _, tag, field, _⟩ :=
    details
  let HasLaws : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n},
      RealPacketField Tag F n b → Prop := fun P => FieldTestLaws P ∧
        CertifiedFamilyStartRestrictions P.data.uniform_forward_anchors ∧
        CertifiedFamilyRebaseDomains P.data.uniform_forward_anchors
  have laws : HasLaws X.field :=
    ⟨atomicFrameContext_fieldTestLaws X P sources registered starts rebase, starts, rebase⟩
  exact ⟨D, realPacketField_property_of_metadata (@HasLaws) scale free ordinary sig point tag field laws,
    compiled, X, registered, construction⟩

/-- Keep the actual compiled residual context and its complex test laws.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–354;
11-counting.tex:864–871. -/
theorem atomicResidualRawCompilation_with_contextLaws_exists (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (libraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (large : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ D : TerminalFrameAtomicPacketData A,
      FieldTestLaws D.context ∧ AtomicResidualRawCompilation D ∧
      ∃ X : AtomicFrameContext H, X.RegisteredForward ∧ AtomicFramePacketConstructionAt H D X := by
  obtain ⟨D, laws, compilation, context⟩ :=
    atomicResidualRawCompilation_with_nativeAnchorLaws_exists H parentRoom parentForward libraries large
  exact ⟨D, laws.1, compilation, context⟩

#print axioms atomicResidualRawCompilation_with_nativeAnchorLaws_exists
#print axioms atomicFrameContext_contextualAnchors
#print axioms atomicFrameContext_fieldTestLaws
#print axioms atomicResidualRawCompilation_with_contextLaws_exists

end Hilbert16.LocalElimination
