import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ChartRoomContinuation.CohortSelectedLiteralCollection
import Hilbert16.EliminationCenterPackages.Pending.JointFrameRegisteredData
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortFrameContextSources
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicMapPreparationSources
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.FrameCharts
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # Concrete plan sources of all selected atomic fields

Source: `11-counting.tex:838–879`; `04-calculus.tex:90–158,245–354,623–652`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.LocalElimination
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPacketCovers
open Hilbert16.TerminalModels.TerminalRecipe

/-- Choose the actual context and all atoms with their construction witnesses
on the same retained cohort. Mapped alternatives keep their original whole
fields and maps; each large-clock alternative keeps its actual cohort member.
Source: `11-counting.tex:838–879`; `04-calculus.tex:90–158,245–354,623–652`. -/
abbrev AtomicFrameCohortMappedSelection
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (RoomLaw : AtomicFrameContext H → Prop) : Prop :=
    ∃ X : AtomicFrameContext H, RoomLaw X ∧
      (∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
        OrdinaryRoomFits X.packet.core
          (PacketRequest.empty (X.packet.data.plan R).working.ordinary)
          { (X.packet.data.plan R).working with ordinaryDomainRequirements := [] }) ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∃ Y : ∀ i : Fin A.count, AtomicFrameCohortAtom P (A.atom i),
          AtomicPreparationSelection sources Y ∧
          ∀ i, Hilbert16.FramePolynomial.ChartRoomAssembly.RetainedCohortOperand P (Y i).field.core

theorem atomicFrameCohortSelection_with_preparationDomains_of_context
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (RoomLaw : AtomicFrameContext H → Prop)
    (select : ∃ X : AtomicFrameContext H, RoomLaw X ∧
      (∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
        OrdinaryRoomFits X.packet.core
          (PacketRequest.empty (X.packet.data.plan R).working.ordinary)
          { (X.packet.data.plan R).working with ordinaryDomainRequirements := [] }) ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field) :
    AtomicFrameCohortMappedSelection H RoomLaw := by
  obtain ⟨X, room, hown, hcut, hrebase, hXsource, P, sources, hrooms, hjoint, hlargeSource⟩ :=
    select
  obtain ⟨Y, prepared, recipes⟩ :=
    Hilbert16.FramePolynomial.ChartRoomAssembly.exists_selectedCohortAtoms_with_recipes sources hlargeSource
  exact ⟨X, room, hown, hcut, hrebase, hXsource, P, sources, hrooms, hjoint, Y, prepared, recipes⟩

theorem atomicFrameCohortSelection_with_preparationDomains_and_ownRoomFits_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryConcretePlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H,
      (∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
        OrdinaryRoomFits X.packet.core
          (PacketRequest.empty (X.packet.data.plan R).working.ordinary)
          { (X.packet.data.plan R).working with ordinaryDomainRequirements := [] }) ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∃ Y : ∀ i : Fin A.count, AtomicFrameCohortAtom P (A.atom i),
          AtomicPreparationSelection sources Y ∧
          ∀ i, Hilbert16.FramePolynomial.ChartRoomAssembly.RetainedCohortOperand P (Y i).field.core := by
  obtain ⟨X, _, ready⟩ := atomicFrameCohortSelection_with_preparationDomains_of_context H (fun _ => True) (by
    obtain ⟨X, ready⟩ := atomicFrameCohortBase_with_concretePlanSources_and_ownRoomFits_exists H sourceLibraries hlarge
    exact ⟨X, trivial, ready⟩)
  exact ⟨X, ready⟩

/-- Forward room and native anchor data on the chart selected for the
atomic fields. The registration and growth refer to its installed datum.
Source: 03-separation.tex:91–112,1211–1287; 11-counting.tex:864–871. -/
structure AtomicFrameContext.RegisteredForward
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    {H : AtomicFrameChart A} (X : AtomicFrameContext H) : Prop where
  forward : RootForwardFreeRoom X.field.core
  growth : AvailabilityLabelGrowth X.field.data.availability
    X.field.data.uniform_forward_anchors.growthBound
  registration : ∃ (ι : Type) (member : ι → PacketCore
      (OneRateLayers.FlagLift H.signature) H.signature H.ordinaryCount H.point),
    Hilbert16.EliminationCenterPackages.JointFrameRegisteredData
      X.extension X.field.data ι member
  responseStartRestrictions : PlannedResponseStartRestrictions X.field.data

/-- Select the mapped atoms on the forward chart with its native state
registration and growth. All mapped sources are built on this chart.
Source: 03-separation.tex:91–112,1211–1287; 11-counting.tex:864–871. -/
theorem atomicFrameCohortSelection_with_registeredForward_preparationDomains_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    AtomicFrameCohortMappedSelection H AtomicFrameContext.RegisteredForward := by
  apply atomicFrameCohortSelection_with_preparationDomains_of_context
  obtain ⟨X, forward, hown, hcut, hrebase, growth, restriction, construction, P, sources, registration,
      ready⟩ := atomicFrameCohortBase_with_registeredForwardPlanSources_exists
        H parentRoom parentForward sourceLibraries hlarge
  exact ⟨X, ⟨forward, growth, ⟨P.Index, _, registration⟩, restriction⟩, hown, hcut, hrebase,
    construction, P, sources, ready⟩

theorem atomicFrameCohortSelection_with_forward_preparationDomains_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    AtomicFrameCohortMappedSelection H (fun X => RootForwardFreeRoom X.field.core) := by
  obtain ⟨X, registered, ready⟩ :=
    atomicFrameCohortSelection_with_registeredForward_preparationDomains_exists
      H parentRoom parentForward sourceLibraries hlarge
  exact ⟨X, registered.forward, ready⟩

end Hilbert16.RawPackets
