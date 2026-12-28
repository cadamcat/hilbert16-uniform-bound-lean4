import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameRealized
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryPlannedSeeds
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.EliminationCenterPackages.Pending.JointFrameRegisteredData
import Hilbert16.EliminationCenterPackages.Pending.NativeRetainedResponseStates
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketMetadata
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketPlanTrace
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketSources
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartSourceResponses
import Hilbert16.LocalElimination.Source.ForwardConcreteCohort
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.PassiveRooms
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OrdinaryPacketPackages.Pending.CommonChartExtensionComplex
import Hilbert16.OrdinaryPacketPackages.Pending.ConcreteChartFixedRoomExists
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortFrameContext
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.ConcreteChartDispersalFixedRooms
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.FrameCohortResponseInstallation
import Hilbert16.RawPackets.JointCohortFramePacket
import Hilbert16.RawPackets.JointFrameAdmission
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # Primitive constructions of a concrete atomic cohort

The same joint context and its original packets retain their complete
primitive constructions beside the original dispersals and plan traces.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.RawPacketCovers
open Hilbert16.OneRateLayers Hilbert16.LocalElimination
open scoped Topology

open private exists_largeClockInput chartFramePacket_real chartFramePacket_value
  chartFramePacket_mem_realDomain chartFramePacket_flag chartFramePacket_frameAtom
  LargeClockAtom from Hilbert16.RawPackets.AtomicConcreteCohortFrameContext

/-- Project the original primitive construction of this same whole field,
using the array identity of its retained raw-jet restriction. -/
def AtomicCallConcretePlanSource.toPrimitiveConstruction
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    {H : AtomicFrameChart A} {E : OneRateLayers.FlagChartExtension H.coordinates}
    {V : Set (Space H.freeCount)} (Q : AtomicCallConcretePlanSource H E V) :
    PrimitiveChartFieldConstruction H.coordinates Q.field :=
  PrimitiveChartFieldConstruction.ofPacket (T.call Q.call).primitive.library Q.input Q.word
    E V Q.packet Q.real (by
      rw [Q.trace.core]
      exact Q.trace.shrink.jet.tree_array)

/-- Select the original concrete dispersals and their fixed plan rooms before
the common chart and free room, then retain the same restricted packets through the joint
context, its cohort and the whole real fields of the large-clock atoms.
The sources belong to the libraries of the actual calls.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
theorem atomicFrameCohortBase_with_concretePlanSources_and_registeredStates_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryConcretePlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H,
      AvailabilityLabelGrowth X.field.data.availability X.field.data.uniform_forward_anchors.growthBound ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      PlannedResponseStartRestrictions X.field.data ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        (∀ ib, OneRateLayers.ChartDispersal.RetainedChartPacketSourceMetadata
          (sources.original ib).dispersal (sources.original ib).trace.shrink
          (sources.original ib).packet) ∧
        Hilbert16.EliminationCenterPackages.JointFrameRegisteredData X.extension X.field.data
          P.Index (fun ib => (sources.original ib).packet.core) ∧
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  classical
  have hβ : ∀ ib : LargeClockAtom H, ∃ j word,
      A.atom ib.1 = .primitive j word ∧ ¬ (H.input j).IsOrdinary := fun ib => ib.2
  choose jOf wordOf hOf using hβ
  have hin : ∀ ib : LargeClockAtom H,
      ∃ input : PrimitiveFlagMap (T.call (jOf ib)).primitive.model H.coordinates,
        ∀ x ∈ H.coordinates.domain, input.arguments x = (T.call (jOf ib)).arguments (H.map x) :=
    fun ib => exists_largeClockInput (H.input (jOf ib)) (hOf ib).2
  choose inputOf hinputOf using hin
  have hfr := fun ib : LargeClockAtom H =>
    sourceLibraries (jOf ib) (hOf ib).2 _ _ _ _ _ H.coordinates (inputOf ib) (wordOf ib)
  dsimp only [ChartFramedWithConcretePlanSource] at hfr
  choose E₀ X₀ hOrigin hpack using hfr
  choose O hOfixed hOopen hOgerm using
    fun ib => (hOrigin ib).exists_fixedRoom
  let V₀ := fun ib => (X₀ ib).freeDomain
  have hV₀ := fun ib => (X₀ ib).freeDomain_open
  have hV₀tail := fun ib => (X₀ ib).reference_free
  obtain ⟨i₀, j₀, w₀, h₀, hn₀⟩ := hlarge
  let ib₀ : LargeClockAtom H := ⟨i₀, j₀, w₀, h₀, hn₀⟩
  have : Nonempty (LargeClockAtom H) := ⟨ib₀⟩
  obtain ⟨E, hEin, hEball, hEfixed⟩ :=
    flagChartExtension_inside_finite_complex E₀ O hOopen hOgerm
      H.roomOrdinary_open H.roomOrdinary_contains
  obtain ⟨V, hVopen, hVtail, hVsub, hVroom⟩ : ∃ V : Set (Space H.freeCount), IsOpen V ∧
      (∀ᶠ q in atTop, (fun j => H.coordinates.reference q (Fin.natAdd H.ordinaryCount j)) ∈ V) ∧
      (∀ ib, V ⊆ V₀ ib) ∧ V ⊆ H.roomFree :=
    ⟨H.roomFree ∩ ⋂ ib, V₀ ib, H.roomFree_open.inter (isOpen_iInter_of_finite hV₀),
      (H.covered.and (Filter.eventually_all.2 hV₀tail)).mono fun _ hq =>
        ⟨hq.1.2, Set.mem_iInter.2 hq.2⟩,
      fun ib => Set.inter_subset_right.trans (Set.iInter_subset _ ib), Set.inter_subset_left⟩
  let shrink : ∀ ib : LargeClockAtom H, (X₀ ib).toFlagRawJet.ChartShrink E := fun ib =>
    { inside := hEin ib, free := V, free_open := hVopen,
      free_subset := hVsub ib, free_reference := hVtail }
  have retainedPackets : ∀ ib : LargeClockAtom H,
      ∃ Q : ChartFramePacket (inputOf ib) (wordOf ib) E V,
        ∃ trace : ChartFrameCohortPlanTrace (X₀ ib) Q, trace.shrink = shrink ib ∧
          OneRateLayers.ChartDispersal.RetainedChartPacketSourceMetadata (X₀ ib) (shrink ib) Q :=
    fun ib => (hOrigin ib).retainedPacketTraceProduction (shrink ib)
  choose Q trace hshrink metadata using retainedPackets
  have hQprops : ∀ ib : LargeClockAtom H,
      (Q ib).core.tree.array =
        ((T.call (jOf ib)).primitive.library.packet _ _ _ _ _
          H.coordinates (inputOf ib) (wordOf ib)).core.tree.array ∧
      (∀ t, (Q ib).core.transitionDomains t = []) ∧
      (∀ x, (Q ib).core.labelDomains x = []) ∧
      (∀ u, (Q ib).core.useDomains u = []) ∧
      RetainedChartFrameCohortResponses (Q ib).regular (Q ib).core
        (Q ib).data.plan (Q ib).data.familyRooms (Q ib).growthBound := by
    intro ib
    obtain ⟨Y, _, _, _, _, _, _, _, _, _, _, _, harray, ht, hl, hu,
      _, _, _, _, _, _, _, frames, _⟩ := metadata ib
    exact ⟨harray, ht, hl, hu, frames⟩
  let hQarr := fun ib => (hQprops ib).1
  let hQtrans := fun ib => (hQprops ib).2.1
  let hQlabels := fun ib => (hQprops ib).2.2.1
  let hQuses := fun ib => (hQprops ib).2.2.2.1
  let hQframes := fun ib => (hQprops ib).2.2.2.2
  let hQsource := fun ib => (trace ib).source
  let Y : LargeClockAtom H → FrameAtom (Q ib₀).core := fun ib =>
    chartFramePacket_frameAtom (Q ib) (Q ib₀)
  have hY : ∀ ib, ChartFrameRealized E V (Y ib).core := fun ib =>
    ⟨_, _, _, inputOf ib, wordOf ib, Q ib, rfl, (Q ib).comparisons, hQtrans ib, hQlabels ib, hQuses ib⟩
  obtain ⟨Q', hcut, hrebase, hcore, hQ'comp, hQ'states, hQ'eval, hplan, hjoint,
      ⟨members, hmembers, _, hresponse⟩, hrestriction, hgrowth, hregistered⟩ :=
    jointChartFramePacket_of_retainedSource_with_stateRegistration (Q ib₀) (hQsource ib₀)
      (hQframes ib₀)
      (Q ib₀).comparisons (Q ib₀).states Y hY (fun ib => (hQsource ib).rawSource)
  let X : AtomicFrameContext H := {
      extension := E
      freeRoom := V
      arity := (T.call (jOf ib₀)).argumentCount
      kernel := (T.call (jOf ib₀)).primitive.kernel
      model := (T.call (jOf ib₀)).primitive.model
      flagMap := inputOf ib₀
      word := wordOf ib₀
      packet := Q'
      comparisons := hQ'comp
      states := hQ'states
      plannedAdmission := jointFrame_admits_chartRooms (Q ib₀) (hQsource ib₀)
        (fun ib => (Y ib).core) Q' hcore hplan
      plannedResponse := hresponse.context
      real := chartFramePacket_real Q'
      flag := chartFramePacket_flag Q'
      room := by
        intro x hx
        have hx' := (chartFramePacket_mem_realDomain Q' x).1 hx
        exact ⟨hEball (Metric.ball_subset_closedBall hx'.1), hVroom hx'.2⟩ }
  let P : AtomicFrameCohort X := {
    Index := LargeClockAtom H
    finite := inferInstance
    base := Q ib₀
    baseArray := (T.call (jOf ib₀)).primitive.library.packet _ _ _ _ _
      H.coordinates (inputOf ib₀) (wordOf ib₀) |>.core.tree.array
    base_array := hQarr ib₀
    baseSource := hQsource ib₀
    original := fun ib => (Y ib).core
    originalArray := fun ib => (T.call (jOf ib)).primitive.library.packet _ _ _ _ _
      H.coordinates (inputOf ib) (wordOf ib) |>.core.tree.array
    original_array := hQarr
    rawSource := fun ib => (hQsource ib).rawSource
    member := members
    member_core := hmembers
    joint_core := hcore
    plan_provenance := hplan
    realized := fun ib => by rw [hmembers ib]; exact hY ib
    history := fun h ib => by rw [hmembers ib]; exact hQ'eval h ib
    response := hresponse }
  let sources : AtomicFrameCohortConcretePlanSources P := {
    original := fun ib => {
      call := jOf ib
      input := inputOf ib
      input_identity := hinputOf ib
      word := wordOf ib
      originalExtension := E₀ ib
      dispersal := X₀ ib
      origin := hOrigin ib
      packet := Q ib
      trace := trace ib
      real := chartFramePacket_real (Q ib) }
    original_core := fun _ => rfl
    original_array := fun _ => rfl
    base_index := ib₀
    base_packet := HEq.rfl
    base_core_data := rfl
    base_array := rfl }
  let rooms : AtomicFrameCohortConcretePlanFixedRooms sources := {
    room := O
    fixed := hOfixed
    chart_inside := hEfixed }
  have hXsource : Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) := by
    refine ⟨?_⟩
    apply PrimitiveChartFieldConstruction.ofPacket
      (T.call (jOf ib₀)).primitive.library (inputOf ib₀) (wordOf ib₀) E V Q'
      (chartFramePacket_real Q')
    exact (congrArg (fun core => core.tree.array) hcore).trans (hQarr ib₀)
  have hsources : ∀ ib, OneRateLayers.ChartDispersal.RetainedChartPacketSourceMetadata
      (sources.original ib).dispersal (sources.original ib).trace.shrink
      (sources.original ib).packet := by
    intro ib
    change OneRateLayers.ChartDispersal.RetainedChartPacketSourceMetadata
      (X₀ ib) (trace ib).shrink (Q ib)
    rw [hshrink ib]
    exact metadata ib
  refine ⟨X, hgrowth, hcut, hrebase, hrestriction, hXsource, P, sources, hsources, hregistered, ⟨rooms⟩, hjoint, ?_⟩
  intro i j word hi hni
  let ib : LargeClockAtom H := ⟨i, j, word, hi, hni⟩
  have hib : A.atom i = .primitive (jOf ib) (wordOf ib) := (hOf ib).1
  rw [hib]
  have hdom : ∀ x ∈ Q'.core.realDomain, x ∈ (Q ib).core.realDomain := fun x hx =>
    (chartFramePacket_mem_realDomain (Q ib) x).2 ((chartFramePacket_mem_realDomain Q' x).1 hx)
  exact ⟨{
    toAtomicFrameAtom := {
      field :=
        Elimination.RealPacketField.ofCore (Q ib).core (Q ib).data (chartFramePacket_real (Q ib))
      flag := chartFramePacket_flag (Q ib)
      cutoff_values := (Q ib).cutoff_values
      backgroundAtlas := (chartFramePacket_frameAtom (Q ib) Q').backgroundAtlas_frame
      background := (chartFramePacket_frameAtom (Q ib) Q').background_frame
      logarithm := (chartFramePacket_frameAtom (Q ib) Q').logarithm_frame
      lift := (chartFramePacket_frameAtom (Q ib) Q').realLift_frame
      free_domain := (chartFramePacket_frameAtom (Q ib) Q').freeDomain_frame
      input_room := hdom
      value := by
        intro x hx _
        refine (chartFramePacket_value (Q ib) (hdom x hx)).trans ?_
        exact congrArg (independentJet (wordOf ib) (T.call (jOf ib)).primitive.kernel.transfer)
          (hinputOf ib x ((Q ib).chart_domain (hdom x hx)))
      source := Sum.inl (PLift.up ⟨hY ib, (fun h => hQ'eval h ib), by
        change ChartFramePlannedResponse Q'.regular Q'.data (fun _ : Unit => (Q ib).core)
        have hmember := hresponse.reindex (fun _ : Unit => ib)
        simpa only [hmembers ib, Y, chartFramePacket_frameAtom] using hmember⟩) }
    chart_member := by
      intro _ _
      exact ⟨ib, hmembers ib⟩ }, ib, rfl, rfl⟩


theorem atomicFrameCohortBase_with_concretePlanSources_and_stateGrowth_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryConcretePlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H,
      AvailabilityLabelGrowth X.field.data.availability X.field.data.uniform_forward_anchors.growthBound ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      PlannedResponseStartRestrictions X.field.data ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        (∀ ib, OneRateLayers.ChartDispersal.RetainedChartPacketSourceMetadata
          (sources.original ib).dispersal (sources.original ib).trace.shrink
          (sources.original ib).packet) ∧
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  obtain ⟨X, growth, cuts, rebase, restriction, construction, P, sources,
      metadata, _, rooms, joint, atoms⟩ :=
    atomicFrameCohortBase_with_concretePlanSources_and_registeredStates_exists H sourceLibraries hlarge
  exact ⟨X, growth, cuts, rebase, restriction, construction, P, sources,
    metadata, rooms, joint, atoms⟩


theorem atomicFrameCohortBase_with_concretePlanSources_and_retainedResponses_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryConcretePlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H,
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      PlannedResponseStartRestrictions X.field.data ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        (∀ ib, OneRateLayers.ChartDispersal.RetainedChartPacketSourceMetadata
          (sources.original ib).dispersal (sources.original ib).trace.shrink
          (sources.original ib).packet) ∧
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  obtain ⟨X, _, cuts, rebase, restriction, construction, P, sources,
      metadata, rooms, joint, atoms⟩ :=
    atomicFrameCohortBase_with_concretePlanSources_and_stateGrowth_exists H sourceLibraries hlarge
  exact ⟨X, cuts, rebase, restriction, construction, P, sources,
    metadata, rooms, joint, atoms⟩


/-- Select the original concrete dispersals and their fixed plan rooms before
the common chart and free room, then retain the same restricted packets through the joint
context, its cohort and the whole real fields of the large-clock atoms.
The sources belong to the libraries of the actual calls.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
private theorem atomicFrameCohortBase_with_planRoomLaw {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (RoomLaw : Set (Space H.freeCount) → Prop)
    (intersection : ∀ V : LargeClockAtom H → Set (Space H.freeCount),
      (∀ i, RoomLaw (V i)) → RoomLaw (H.roomFree ∩ ⋂ i, V i))
    (sourceLibraries : ∀ (j) (_ : ¬ (H.input j).IsOrdinary)
      (input : PrimitiveFlagMap (T.call j).primitive.model H.coordinates)
      (word : List (Fin (T.call j).argumentCount)),
      ∃ (E : FlagChartExtension H.coordinates)
        (Y : ChartDispersal input word
          ((T.call j).primitive.library.packet _ _ _ _ _ H.coordinates input word).core.tree.array E),
        ConcreteChartDispersalOrigin Y ∧ ChartFramedWithCohortPlanTrace Y ∧ RoomLaw Y.freeDomain)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H, RoomLaw X.freeRoom ∧
      (∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
        OrdinaryRoomFits X.packet.core
          (PacketRequest.empty (X.packet.data.plan R).working.ordinary)
          { (X.packet.data.plan R).working with ordinaryDomainRequirements := [] }) ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      (∀ (h : X.field.data.availability.History)
        (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point),
        R.Refines (X.field.data.availability.state h).request →
          PacketLabelGrowth (X.field.data.availability.state h).family
            (X.field.data.availability.state h).evaluation R
            (X.field.data.uniform_forward_anchors.growthBound R)) ∧
      PlannedResponseStartRestrictions X.field.data ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        Hilbert16.EliminationCenterPackages.JointFrameRegisteredData X.extension X.field.data
          P.Index (fun ib => (sources.original ib).packet.core) ∧
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  classical
  have hβ : ∀ ib : LargeClockAtom H, ∃ j word,
      A.atom ib.1 = .primitive j word ∧ ¬ (H.input j).IsOrdinary := fun ib => ib.2
  choose jOf wordOf hOf using hβ
  have hin : ∀ ib : LargeClockAtom H,
      ∃ input : PrimitiveFlagMap (T.call (jOf ib)).primitive.model H.coordinates,
        ∀ x ∈ H.coordinates.domain, input.arguments x = (T.call (jOf ib)).arguments (H.map x) :=
    fun ib => exists_largeClockInput (H.input (jOf ib)) (hOf ib).2
  choose inputOf hinputOf using hin
  have hfr := fun ib : LargeClockAtom H =>
    sourceLibraries (jOf ib) (hOf ib).2 (inputOf ib) (wordOf ib)
  choose E₀ X₀ hOrigin _ hfreeLaw using hfr
  choose O hOfixed hOopen hOgerm using
    fun ib => (hOrigin ib).exists_fixedRoom
  let V₀ := fun ib => (X₀ ib).freeDomain
  have hV₀ := fun ib => (X₀ ib).freeDomain_open
  have hV₀tail := fun ib => (X₀ ib).reference_free
  obtain ⟨i₀, j₀, w₀, h₀, hn₀⟩ := hlarge
  let ib₀ : LargeClockAtom H := ⟨i₀, j₀, w₀, h₀, hn₀⟩
  have : Nonempty (LargeClockAtom H) := ⟨ib₀⟩
  obtain ⟨E, hEin, hEball, hEfixed⟩ :=
    flagChartExtension_inside_finite_complex E₀ O hOopen hOgerm
      H.roomOrdinary_open H.roomOrdinary_contains
  obtain ⟨V, hVopen, hVtail, hVsub, hVroom, hVlaw⟩ : ∃ V : Set (Space H.freeCount), IsOpen V ∧
      (∀ᶠ q in atTop, (fun j => H.coordinates.reference q (Fin.natAdd H.ordinaryCount j)) ∈ V) ∧
      (∀ ib, V ⊆ V₀ ib) ∧ V ⊆ H.roomFree ∧ RoomLaw V :=
    ⟨H.roomFree ∩ ⋂ ib, V₀ ib, H.roomFree_open.inter (isOpen_iInter_of_finite hV₀),
      (H.covered.and (Filter.eventually_all.2 hV₀tail)).mono fun _ hq =>
        ⟨hq.1.2, Set.mem_iInter.2 hq.2⟩,
      fun ib => Set.inter_subset_right.trans (Set.iInter_subset _ ib), Set.inter_subset_left,
      intersection V₀ hfreeLaw⟩
  let shrink : ∀ ib : LargeClockAtom H, (X₀ ib).toFlagRawJet.ChartShrink E := fun ib =>
    { inside := hEin ib, free := V, free_open := hVopen,
      free_subset := hVsub ib, free_reference := hVtail }
  have retainedPackets : ∀ ib : LargeClockAtom H,
      ∃ Q : ChartFramePacket (inputOf ib) (wordOf ib) E V,
        ∃ trace : ChartFrameCohortPlanTrace (X₀ ib) Q, trace.shrink = shrink ib ∧
          OneRateLayers.ChartDispersal.RetainedChartPacketSourceMetadata (X₀ ib) (shrink ib) Q :=
    fun ib => (hOrigin ib).retainedPacketTraceProduction (shrink ib)
  choose Q trace _ metadata using retainedPackets
  have properties (ib : LargeClockAtom H) :
      (Q ib).core.tree.array =
        ((T.call (jOf ib)).primitive.library.packet _ _ _ _ _
          H.coordinates (inputOf ib) (wordOf ib)).core.tree.array ∧
      (∀ t, (Q ib).core.transitionDomains t = []) ∧
      (∀ x, (Q ib).core.labelDomains x = []) ∧
      (∀ u, (Q ib).core.useDomains u = []) ∧
      RetainedChartFrameCohortResponses (Q ib).regular (Q ib).core
        (Q ib).data.plan (Q ib).data.familyRooms (Q ib).growthBound := by
    obtain ⟨Y, _, _, _, _, _, _, _, _, _, _, _, array, trans, labels, uses,
      _, _, _, _, _, _, _, frames, _⟩ := metadata ib
    exact ⟨array, trans, labels, uses, frames⟩
  let hQsource := fun ib => (trace ib).source
  let Y : LargeClockAtom H → FrameAtom (Q ib₀).core := fun ib =>
    chartFramePacket_frameAtom (Q ib) (Q ib₀)
  have hY : ∀ ib, ChartFrameRealized E V (Y ib).core := fun ib =>
    ⟨_, _, _, inputOf ib, wordOf ib, Q ib, rfl, (Q ib).comparisons, (properties ib).2.1, (properties ib).2.2.1, (properties ib).2.2.2.1⟩
  obtain ⟨Q', hown, hcut, hrebase, hXhistory, hcore, hQ'comp, hQ'states, hQ'eval, hplan, hjoint,
      ⟨members, hmembers, _, hresponse⟩, registered, restriction⟩ :=
    jointChartFramePacket_of_retainedSource_with_registeredHistory (Q ib₀) (hQsource ib₀)
      (properties ib₀).2.2.2.2
      (Q ib₀).comparisons (Q ib₀).states Y hY (fun ib => (hQsource ib).rawSource)
  let X : AtomicFrameContext H := {
      extension := E
      freeRoom := V
      arity := (T.call (jOf ib₀)).argumentCount
      kernel := (T.call (jOf ib₀)).primitive.kernel
      model := (T.call (jOf ib₀)).primitive.model
      flagMap := inputOf ib₀
      word := wordOf ib₀
      packet := Q'
      comparisons := hQ'comp
      states := hQ'states
      plannedAdmission := jointFrame_admits_chartRooms (Q ib₀) (hQsource ib₀)
        (fun ib => (Y ib).core) Q' hcore hplan
      plannedResponse := hresponse.context
      real := chartFramePacket_real Q'
      flag := chartFramePacket_flag Q'
      room := by
        intro x hx
        have hx' := (chartFramePacket_mem_realDomain Q' x).1 hx
        exact ⟨hEball (Metric.ball_subset_closedBall hx'.1), hVroom hx'.2⟩ }
  let P : AtomicFrameCohort X := {
    Index := LargeClockAtom H
    finite := inferInstance
    base := Q ib₀
    baseArray := (T.call (jOf ib₀)).primitive.library.packet _ _ _ _ _
      H.coordinates (inputOf ib₀) (wordOf ib₀) |>.core.tree.array
    base_array := (properties ib₀).1
    baseSource := hQsource ib₀
    original := fun ib => (Y ib).core
    originalArray := fun ib => (T.call (jOf ib)).primitive.library.packet _ _ _ _ _
      H.coordinates (inputOf ib) (wordOf ib) |>.core.tree.array
    original_array := fun ib => (properties ib).1
    rawSource := fun ib => (hQsource ib).rawSource
    member := members
    member_core := hmembers
    joint_core := hcore
    plan_provenance := hplan
    realized := fun ib => by rw [hmembers ib]; exact hY ib
    history := fun h ib => by rw [hmembers ib]; exact hQ'eval h ib
    response := hresponse }
  let sources : AtomicFrameCohortConcretePlanSources P := {
    original := fun ib => {
      call := jOf ib
      input := inputOf ib
      input_identity := hinputOf ib
      word := wordOf ib
      originalExtension := E₀ ib
      dispersal := X₀ ib
      origin := hOrigin ib
      packet := Q ib
      trace := trace ib
      real := chartFramePacket_real (Q ib) }
    original_core := fun _ => rfl
    original_array := fun _ => rfl
    base_index := ib₀
    base_packet := HEq.rfl
    base_core_data := rfl
    base_array := rfl }
  let rooms : AtomicFrameCohortConcretePlanFixedRooms sources := {
    room := O
    fixed := hOfixed
    chart_inside := hEfixed }
  have hXsource : Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) := by
    refine ⟨?_⟩
    apply PrimitiveChartFieldConstruction.ofPacket
      (T.call (jOf ib₀)).primitive.library (inputOf ib₀) (wordOf ib₀) E V Q'
      (chartFramePacket_real Q')
    exact (congrArg (fun core => core.tree.array) hcore).trans ((properties ib₀).1)
  refine ⟨X, hVlaw, hown, hcut, hrebase, hXhistory, restriction, hXsource, P, sources, registered, ⟨rooms⟩, hjoint, ?_⟩
  intro i j word hi hni
  let ib : LargeClockAtom H := ⟨i, j, word, hi, hni⟩
  have hib : A.atom i = .primitive (jOf ib) (wordOf ib) := (hOf ib).1
  rw [hib]
  have hdom : ∀ x ∈ Q'.core.realDomain, x ∈ (Q ib).core.realDomain := fun x hx =>
    (chartFramePacket_mem_realDomain (Q ib) x).2 ((chartFramePacket_mem_realDomain Q' x).1 hx)
  exact ⟨{
    toAtomicFrameAtom := {
      field :=
        Elimination.RealPacketField.ofCore (Q ib).core (Q ib).data (chartFramePacket_real (Q ib))
      flag := chartFramePacket_flag (Q ib)
      cutoff_values := (Q ib).cutoff_values
      backgroundAtlas := (chartFramePacket_frameAtom (Q ib) Q').backgroundAtlas_frame
      background := (chartFramePacket_frameAtom (Q ib) Q').background_frame
      logarithm := (chartFramePacket_frameAtom (Q ib) Q').logarithm_frame
      lift := (chartFramePacket_frameAtom (Q ib) Q').realLift_frame
      free_domain := (chartFramePacket_frameAtom (Q ib) Q').freeDomain_frame
      input_room := hdom
      value := by
        intro x hx _
        refine (chartFramePacket_value (Q ib) (hdom x hx)).trans ?_
        exact congrArg (independentJet (wordOf ib) (T.call (jOf ib)).primitive.kernel.transfer)
          (hinputOf ib x ((Q ib).chart_domain (hdom x hx)))
      source := Sum.inl (PLift.up ⟨hY ib, (fun h => hQ'eval h ib), by
        change ChartFramePlannedResponse Q'.regular Q'.data (fun _ : Unit => (Q ib).core)
        have hmember := hresponse.reindex (fun _ : Unit => ib)
        simpa only [hmembers ib, Y, chartFramePacket_frameAtom] using hmember⟩) }
    chart_member := by
      intro _ _
      exact ⟨ib, hmembers ib⟩ }, ib, rfl, rfl⟩

/-- Select the exact chart cohort with its original plan rooms. -/
theorem atomicFrameCohortBase_with_concretePlanSources_and_ownRoomFits_and_historyGrowth_exists {a n m extra : ℕ} {S : OpenSystem a n m}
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
      (∀ (h : X.field.data.availability.History)
        (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point),
        R.Refines (X.field.data.availability.state h).request →
          PacketLabelGrowth (X.field.data.availability.state h).family
            (X.field.data.availability.state h).evaluation R
            (X.field.data.uniform_forward_anchors.growthBound R)) ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  obtain ⟨X, _, own, cut, rebase, growth, _, construction, P, sources, _, rest⟩ :=
    atomicFrameCohortBase_with_planRoomLaw H (fun _ => True)
    (fun _ _ => trivial) (fun j ordinary input word => by
      obtain ⟨E, Y, origin, trace⟩ :=
        sourceLibraries j ordinary _ _ _ _ _ H.coordinates input word
      exact ⟨E, Y, origin, trace, trivial⟩) hlarge
  exact ⟨X, own, cut, rebase, growth, construction, P, sources, rest⟩

/-- The same finite collection of original dispersals supplies both the forward
free room and the concrete plan provenance of its selected packets. -/
theorem atomicFrameCohortBase_with_registeredForwardPlanSources_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H, RootForwardFreeRoom X.field.core ∧
      (∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
        OrdinaryRoomFits X.packet.core
          (PacketRequest.empty (X.packet.data.plan R).working.ordinary)
          { (X.packet.data.plan R).working with ordinaryDomainRequirements := [] }) ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      (∀ (h : X.field.data.availability.History)
        (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point),
        R.Refines (X.field.data.availability.state h).request →
          PacketLabelGrowth (X.field.data.availability.state h).family
            (X.field.data.availability.state h).evaluation R
            (X.field.data.uniform_forward_anchors.growthBound R)) ∧
      PlannedResponseStartRestrictions X.field.data ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        Hilbert16.EliminationCenterPackages.JointFrameRegisteredData X.extension X.field.data
          P.Index (fun ib => (sources.original ib).packet.core) ∧
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  classical
  letI : Fintype (LargeClockAtom H) := Fintype.ofFinite _
  have originalForward : ForwardFreeSet H.signature H.point H.coordinates.freeDomain :=
    parentRoom ▸ parentForward
  obtain ⟨X, forward, ready⟩ := atomicFrameCohortBase_with_planRoomLaw H
    (ForwardFreeSet H.signature H.point) (fun _ laws => parentForward.inter_iInter laws)
    (fun j ordinary input word => by
      obtain ⟨E, Y, origin, member, _, trace⟩ :=
        sourceLibraries j ordinary _ _ _ _ _ H.coordinates input word
      exact ⟨E, Y, origin, trace, member originalForward⟩) hlarge
  refine ⟨X, ?_, ready⟩
  change ForwardFreeSet H.signature H.point X.field.core.freeDomain
  rw [show X.field.core.freeDomain = X.freeRoom from X.packet.freeDomain_frame]
  exact forward

/-- Forget the state registration while keeping the same forward room,
fitting plans and history growth. -/
theorem atomicFrameCohortBase_with_forwardPlanSources_and_ownRoomFits_and_historyGrowth_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H, RootForwardFreeRoom X.field.core ∧
      (∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
        OrdinaryRoomFits X.packet.core
          (PacketRequest.empty (X.packet.data.plan R).working.ordinary)
          { (X.packet.data.plan R).working with ordinaryDomainRequirements := [] }) ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      (∀ (h : X.field.data.availability.History)
        (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point),
        R.Refines (X.field.data.availability.state h).request →
          PacketLabelGrowth (X.field.data.availability.state h).family
            (X.field.data.availability.state h).evaluation R
            (X.field.data.uniform_forward_anchors.growthBound R)) ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  obtain ⟨X, forward, own, cut, rebase, growth, _, construction, P, sources, _, rest⟩ :=
    atomicFrameCohortBase_with_registeredForwardPlanSources_exists
      H parentRoom parentForward sourceLibraries hlarge
  exact ⟨X, forward, own, cut, rebase, growth, construction, P, sources, rest⟩

#print axioms atomicFrameCohortBase_with_registeredForwardPlanSources_exists
#print axioms atomicFrameCohortBase_with_forwardPlanSources_and_ownRoomFits_and_historyGrowth_exists

/-- Keep the original selected fields and their frame provenance.
Source: 04-calculus.tex:90–158; 11-counting.tex:838–879. -/
theorem atomicFrameCohortBase_with_concretePlanSources_and_ownRoomFits_exists {a n m extra : ℕ} {S : OpenSystem a n m}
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
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  obtain ⟨X, hown, hcut, hrebase, _, hrest⟩ :=
    atomicFrameCohortBase_with_concretePlanSources_and_ownRoomFits_and_historyGrowth_exists H sourceLibraries hlarge
  exact ⟨X, hown, hcut, hrebase, hrest⟩

theorem atomicFrameCohortBase_with_concretePlanSources_and_jointRooms_and_sourceRetention_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryConcretePlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H,
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  obtain ⟨X, hcut, hrebase, _, hXsource, P, sources, _, hrooms, hjoint, h⟩ :=
    atomicFrameCohortBase_with_concretePlanSources_and_retainedResponses_exists H sourceLibraries hlarge
  exact ⟨X, hcut, hrebase, hXsource, P, sources, hrooms, hjoint, h⟩

theorem atomicFrameCohortBase_with_concretePlanSources_and_jointRooms_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryConcretePlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H,
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  obtain ⟨X, _, _, _, hXsource, P, sources, _, hrooms, hjoint, h⟩ :=
    atomicFrameCohortBase_with_concretePlanSources_and_retainedResponses_exists H sourceLibraries hlarge
  exact ⟨X, hXsource, P, sources, hrooms, hjoint, h⟩

/-- Select the original concrete dispersals and their fixed plan rooms before
the common chart and free room, then retain the same restricted packets through the joint
context, its cohort and the whole real fields of the large-clock atoms.
The sources belong to the libraries of the actual calls.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
theorem atomicFrameCohortBase_with_concretePlanSources_and_fixedRooms_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryConcretePlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H,
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  obtain ⟨X, hXsource, P, sources, hrooms, _, h⟩ :=
    atomicFrameCohortBase_with_concretePlanSources_and_jointRooms_exists H sourceLibraries hlarge
  exact ⟨X, hXsource, P, sources, hrooms, h⟩

/-- Select the original concrete dispersals before the common chart and
free room, then retain the same restricted packets through the joint
context, its cohort and the whole real fields of the large-clock atoms.
The sources belong to the libraries of the actual calls.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
theorem atomicFrameCohortBase_with_concretePlanSources_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryConcretePlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H,
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ P : AtomicFrameCohort X, ∃ sources : AtomicFrameCohortConcretePlanSources P,
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  obtain ⟨X, hXsource, P, sources, _, h⟩ :=
    atomicFrameCohortBase_with_concretePlanSources_and_fixedRooms_exists H sourceLibraries hlarge
  exact ⟨X, hXsource, P, sources, h⟩

end Hilbert16.RawPackets
