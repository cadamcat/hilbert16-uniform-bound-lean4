import Hilbert16.Blueprint.Controls
import Hilbert16.RawPackets.Pending.FieldPropertyTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.EliminationCenterPackages.Pending.JointFrameRegisteredData
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ConcreteRawRetagging
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ContextualChartSupply
import Hilbert16.RawPackets.AtomicResidualRawCompilation
/-! # Complex test laws of the residual packet context -/

noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets
  Hilbert16.RawPacketCovers Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.InversePackets.DatumEstimates Hilbert16.TerminalModels.TerminalRecipe

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A}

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

end Hilbert16.LocalElimination
