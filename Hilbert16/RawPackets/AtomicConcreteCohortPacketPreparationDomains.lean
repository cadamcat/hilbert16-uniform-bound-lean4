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
import Hilbert16.FramePolynomial.PreparationDomainPullbacks
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicCohortFrameLibrary
import Hilbert16.RawPackets.AtomicConcreteCohortLiteralFrameLibrary
import Hilbert16.RawPackets.AtomicConcreteCohortSourcePreparationDomains
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicMapPreparationSources
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
/-! # Atomic packet data retaining the complete preparation domains

Source: `11-counting.tex:838–871`; `04-calculus.tex:90–158,245–354,623–652`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.LocalElimination
open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.RawPacketCovers
open Hilbert16.TerminalModels.TerminalRecipe

/-- Install a previously selected cohort library and its preparation in one
atomic packet datum, retaining the original context, atom fields, source
choices, the initial preparation domains, the domains of every installed
mapped source, and a packet index for the context itself.
Source: `11-counting.tex:838–871`; `04-calculus.tex:90–158,245–354,623–652`. -/
theorem atomicFramePacketsOfConcreteCohortAtoms_with_givenLibrary_and_preparationDomains_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (X : AtomicFrameContext H) (P : AtomicFrameCohort X)
    (Z : ∀ i : Fin A.count, AtomicFrameCohortAtom P (A.atom i))
    (source : ∀ i : Fin A.count,
      {c : Option P.Index //
        (Option.elim c (FrameAtom.context X.packet.core) P.member).core = (Z i).field.core} ⊕
      ScaledEvaluationMap X.field.core (Z i).field.core)
    (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
      PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (refines : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
      R.Refines (prepare R))
    (L : FrameLibraryData X.packet.data
      (fun o : Option P.Index => chartFrameSource X.extension X.packet.regular
        (Option.elim o (FrameAtom.context X.packet.core) P.member)) prepare refines
      (fun o : Option P.Index => Option.elim o (FrameAtom.context X.packet.core) P.member))
    (prepareDomains : Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core prepare)
    (sourceDomains : ∀ i (M : ScaledEvaluationMap X.field.core (Z i).field.core),
      source i = Sum.inr M →
        Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core M.val.prepare) :
    ∃ D : TerminalFrameAtomicPacketData A,
      D.scaleCount = H.scaleCount ∧ D.freeCount = H.freeCount ∧
      D.ordinaryCount = H.ordinaryCount ∧ HEq D.signature H.signature ∧
      HEq D.point H.point ∧ HEq D.coordinates H.coordinates ∧
      D.Tag = OneRateLayers.FlagLift H.signature ∧
      HEq D.context X.field ∧
      (∀ i : Fin A.count, HEq (D.atomic i) (Z i).field) ∧
      D.baseIndex = Option P.Index ∧
      HEq D.base (fun o : Option P.Index => chartFrameSource X.extension X.packet.regular
        (Option.elim o (FrameAtom.context X.packet.core) P.member)) ∧
      HEq D.prepare prepare ∧ HEq D.refines refines ∧
      D.libraryIndex = Option P.Index ∧
      HEq D.libraryPacket (fun o : Option P.Index =>
        Option.elim o (FrameAtom.context X.packet.core) P.member) ∧
      HEq D.library L ∧ HEq D.atomic_source source ∧
      (∀ i (M : ScaledEvaluationMap D.context.core (D.atomic i).core),
        D.atomic_source i = Sum.inr M →
          Hilbert16.FramePolynomial.PreparationDomainPullbacks D.context.core M.val.prepare) ∧
      Hilbert16.FramePolynomial.PreparationDomainPullbacks D.context.core D.prepare ∧
      (∃ c : D.libraryIndex, (D.libraryPacket c).core = D.context.core) := by
  classical
  let Y : ∀ i, AtomicFrameAtom X (A.atom i) := fun i => (Z i).toAtomicFrameAtom
  let Src : Option P.Index → SeededFrameAtom X.packet.core := fun o =>
    chartFrameSource X.extension X.packet.regular
      (Option.elim o (FrameAtom.context X.packet.core) P.member)
  exact ⟨{
    scaleCount := H.scaleCount
    freeCount := H.freeCount
    ordinaryCount := H.ordinaryCount
    signature := H.signature
    point := H.point
    coordinates := H.coordinates
    Tag := OneRateLayers.FlagLift H.signature
    context := X.field
    context_flag := X.flag
    atomic := fun i => (Y i).field
    atomic_flag := fun i => (Y i).flag
    atomic_cutoff_values := fun i => (Y i).cutoff_values
    input_room := fun i => (Y i).input_room
    backgroundAtlas := fun i => (Y i).backgroundAtlas
    background := fun i => (Y i).background
    logarithm := fun i => (Y i).logarithm
    lift := fun i => (Y i).lift
    free_domain := fun i => (Y i).free_domain
    hstates := fun h => (X.states h).2.2
    baseIndex := Option P.Index
    base := Src
    prepare := prepare
    refines := refines
    libraryIndex := Option P.Index
    libraryPacket := fun o => (Src o).toFrameAtom
    library := L
    atomic_source := source
    map := H.map
    map_continuous := H.map_continuous
    input := H.input
    atomic_identity := fun i x hx hsel => (Y i).value x hx hsel
    ordinary_arguments := H.ordinary_arguments
    selected := H.selected
    selected_open := H.selected_open
    reference_selected := H.reference_selected
    target_room := fun x hx hsel => H.target_room x (X.room x hx).1 (X.room x hx).2 hsel
    subsequence := H.subsequence
    strictMono := H.strictMono
    hit := H.hit
    retainedFree := H.retainedFree
    recover := H.recover
    free_recovery := fun q => (H.free_recovery q).mono <| by
      intro x hH hx hsel hzero
      refine hH (X.room x hx).1 (X.room x hx).2 hsel ?_
      intro j
      have hval : (fun i => (A.atom i).eval (H.map x)) = fun i => (Y i).field.value x := by
        funext i
        exact ((Y i).value x hx hsel).symm
      rw [hval]
      exact hzero j
  }, rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, HEq.rfl, fun _ => HEq.rfl,
    rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, sourceDomains, prepareDomains, none, rfl⟩

/-- Select the original cohort, its literal library and all atomic packets
once. Each mapped source in the resulting packet datum retains its own
preparation domain certificate. The datum also retains its initial preparation
domains and a packet index for its own context, together with the complete
construction and library metadata.
Source: 03-separation.tex:91–112; 04-calculus.tex:90–158,245–354,623–652;
11-counting.tex:838–879. -/
abbrev AtomicFrameCohortLibrarySelection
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
          ∃ source : ∀ i : Fin A.count,
            {c : Option P.Index //
              (Option.elim c (FrameAtom.context X.packet.core) P.member).core = (Y i).field.core} ⊕
            ScaledEvaluationMap X.field.core (Y i).field.core,
            Nonempty (FiniteFieldRecipe X.field) ∧
            (∀ i : Fin A.count, Nonempty (FiniteFieldRecipe (Y i).field)) ∧
            (∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
              ∃ ib : P.Index, ∃ hcore : (P.member ib).core = (Y i).field.core,
                A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
                  (Y i).field = (sources.original ib).field ∧
                  source i = Sum.inl ⟨some ib, hcore⟩) ∧
            (∀ i (M : ScaledEvaluationMap X.field.core (Y i).field.core),
              source i = Sum.inr M → AtomicMappedSourceCertificate P (Y i) M) ∧
            (∀ i, (∃ M, source i = Sum.inr M) ↔
              ¬ ∃ j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) ∧
            AtomicPreparationSelection sources Y ∧
            (∀ i, Hilbert16.FramePolynomial.ChartRoomAssembly.RetainedCohortOperand P (Y i).field.core) ∧
    ∃ M : ∀ o : Option P.Index, ChartFrameMember X.extension X.packet.regular
        (Option.elim o (FrameAtom.context X.packet.core) P.member).core,
      HEq (M none).data X.packet.data ∧
      (∀ i : P.Index, HEq (M (some i)).data (sources.original i).packet.data) ∧
      ∃ (l : List (Option P.Index))
        (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
          PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
        (refines : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
          R.Refines (prepare R))
        (L : FrameLibraryData X.packet.data
          (fun o : Option P.Index => chartFrameSource X.extension X.packet.regular
            (Option.elim o (FrameAtom.context X.packet.core) P.member)) prepare refines
          (fun o : Option P.Index => Option.elim o (FrameAtom.context X.packet.core) P.member)),
        (∀ o : Option P.Index, o ∈ l) ∧
        (∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
          prepare R = l.foldr
            (fun o acc => Hilbert16.OwningSymbols.unionReq
              ((M o).data.plan R).working acc) R) ∧
        (∀ o R, ((M o).data.plan R).working.Refines (prepare R)) ∧
        (∀ o, L.recipe o = SeedRecipe.base
          (fun o : Option P.Index => chartFrameSource X.extension X.packet.regular
            (Option.elim o (FrameAtom.context X.packet.core) P.member)) prepare refines o) ∧
        L.contextSource = none ∧
        (∀ o, L.growthBound o = (M o).growthBound) ∧
        L.contextGrowthBound = (M none).growthBound ∧
    ∃ D : TerminalFrameAtomicPacketData A,
      D.scaleCount = H.scaleCount ∧ D.freeCount = H.freeCount ∧
      D.ordinaryCount = H.ordinaryCount ∧ HEq D.signature H.signature ∧
      HEq D.point H.point ∧ HEq D.coordinates H.coordinates ∧
      D.Tag = OneRateLayers.FlagLift H.signature ∧
      HEq D.context X.field ∧
      (∀ i : Fin A.count, HEq (D.atomic i) (Y i).field) ∧
      D.baseIndex = Option P.Index ∧
      HEq D.base (fun o : Option P.Index => chartFrameSource X.extension X.packet.regular
        (Option.elim o (FrameAtom.context X.packet.core) P.member)) ∧
      HEq D.prepare prepare ∧ HEq D.refines refines ∧
      D.libraryIndex = Option P.Index ∧
      HEq D.libraryPacket (fun o : Option P.Index =>
        Option.elim o (FrameAtom.context X.packet.core) P.member) ∧
      HEq D.library L ∧ HEq D.atomic_source source ∧
      (∀ i (M : ScaledEvaluationMap D.context.core (D.atomic i).core),
        D.atomic_source i = Sum.inr M →
          Hilbert16.FramePolynomial.PreparationDomainPullbacks D.context.core M.val.prepare) ∧
      Hilbert16.FramePolynomial.PreparationDomainPullbacks D.context.core D.prepare ∧
      (∃ c : D.libraryIndex, (D.libraryPacket c).core = D.context.core)

theorem atomicFramePackets_with_literalLibrary_of_selection
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (RoomLaw : AtomicFrameContext H → Prop)
    (select : AtomicFrameCohortSourceSelection H RoomLaw) :
    AtomicFrameCohortLibrarySelection H RoomLaw := by
  obtain ⟨X, room, hown, hcut, hrebase, hXsource, P, sources, hrooms, hjoint, Y, source,
      hXrecipe, hYrecipe, hretain, hmaps, hcoverage, hselected, hrecipes⟩ :=
    select
  obtain ⟨M, hdata0, hdata, l, prepare, refines, L, hcover, hliteral, hprepare,
      hrecipe, hcontext, hgrowth, hcontextGrowth⟩ := sources.exists_library_with_literalPreparation
  obtain ⟨D, hD⟩ :=
    atomicFramePacketsOfConcreteCohortAtoms_with_givenLibrary_and_preparationDomains_exists
      H X P Y source prepare refines L
        (Hilbert16.FramePolynomial.preparationDomainPullbacks_literalCohort
          sources M hdata0 hdata l prepare hliteral)
        (fun i M hi => (hmaps i M hi).1)
  exact ⟨X, room, hown, hcut, hrebase, hXsource, P, sources, hrooms, hjoint, Y, source,
    hXrecipe, hYrecipe, hretain, hmaps, hcoverage, hselected, hrecipes,
    M, hdata0, hdata, l, prepare, refines, L, hcover, hliteral, hprepare,
    hrecipe, hcontext, hgrowth, hcontextGrowth, D, hD⟩

theorem atomicFramePackets_with_literalLibrary_and_preparationDomains_exists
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
          ∃ source : ∀ i : Fin A.count,
            {c : Option P.Index //
              (Option.elim c (FrameAtom.context X.packet.core) P.member).core = (Y i).field.core} ⊕
            ScaledEvaluationMap X.field.core (Y i).field.core,
            Nonempty (FiniteFieldRecipe X.field) ∧
            (∀ i : Fin A.count, Nonempty (FiniteFieldRecipe (Y i).field)) ∧
            (∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
              ∃ ib : P.Index, ∃ hcore : (P.member ib).core = (Y i).field.core,
                A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
                  (Y i).field = (sources.original ib).field ∧
                  source i = Sum.inl ⟨some ib, hcore⟩) ∧
            (∀ i (M : ScaledEvaluationMap X.field.core (Y i).field.core),
              source i = Sum.inr M → AtomicMappedSourceCertificate P (Y i) M) ∧
            (∀ i, (∃ M, source i = Sum.inr M) ↔
              ¬ ∃ j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) ∧
            AtomicPreparationSelection sources Y ∧
            (∀ i, Hilbert16.FramePolynomial.ChartRoomAssembly.RetainedCohortOperand P (Y i).field.core) ∧
    ∃ M : ∀ o : Option P.Index, ChartFrameMember X.extension X.packet.regular
        (Option.elim o (FrameAtom.context X.packet.core) P.member).core,
      HEq (M none).data X.packet.data ∧
      (∀ i : P.Index, HEq (M (some i)).data (sources.original i).packet.data) ∧
      ∃ (l : List (Option P.Index))
        (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
          PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
        (refines : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
          R.Refines (prepare R))
        (L : FrameLibraryData X.packet.data
          (fun o : Option P.Index => chartFrameSource X.extension X.packet.regular
            (Option.elim o (FrameAtom.context X.packet.core) P.member)) prepare refines
          (fun o : Option P.Index => Option.elim o (FrameAtom.context X.packet.core) P.member)),
        (∀ o : Option P.Index, o ∈ l) ∧
        (∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
          prepare R = l.foldr
            (fun o acc => Hilbert16.OwningSymbols.unionReq
              ((M o).data.plan R).working acc) R) ∧
        (∀ o R, ((M o).data.plan R).working.Refines (prepare R)) ∧
        (∀ o, L.recipe o = SeedRecipe.base
          (fun o : Option P.Index => chartFrameSource X.extension X.packet.regular
            (Option.elim o (FrameAtom.context X.packet.core) P.member)) prepare refines o) ∧
        L.contextSource = none ∧
        (∀ o, L.growthBound o = (M o).growthBound) ∧
        L.contextGrowthBound = (M none).growthBound ∧
    ∃ D : TerminalFrameAtomicPacketData A,
      D.scaleCount = H.scaleCount ∧ D.freeCount = H.freeCount ∧
      D.ordinaryCount = H.ordinaryCount ∧ HEq D.signature H.signature ∧
      HEq D.point H.point ∧ HEq D.coordinates H.coordinates ∧
      D.Tag = OneRateLayers.FlagLift H.signature ∧
      HEq D.context X.field ∧
      (∀ i : Fin A.count, HEq (D.atomic i) (Y i).field) ∧
      D.baseIndex = Option P.Index ∧
      HEq D.base (fun o : Option P.Index => chartFrameSource X.extension X.packet.regular
        (Option.elim o (FrameAtom.context X.packet.core) P.member)) ∧
      HEq D.prepare prepare ∧ HEq D.refines refines ∧
      D.libraryIndex = Option P.Index ∧
      HEq D.libraryPacket (fun o : Option P.Index =>
        Option.elim o (FrameAtom.context X.packet.core) P.member) ∧
      HEq D.library L ∧ HEq D.atomic_source source ∧
      (∀ i (M : ScaledEvaluationMap D.context.core (D.atomic i).core),
        D.atomic_source i = Sum.inr M →
          Hilbert16.FramePolynomial.PreparationDomainPullbacks D.context.core M.val.prepare) ∧
      Hilbert16.FramePolynomial.PreparationDomainPullbacks D.context.core D.prepare ∧
      (∃ c : D.libraryIndex, (D.libraryPacket c).core = D.context.core) := by
  obtain ⟨X, _, ready⟩ := atomicFramePackets_with_literalLibrary_of_selection H (fun _ => True) (by
    obtain ⟨X, ready⟩ := atomicFrameCohortSelection_with_sourcePreparationDomains_and_ownRoomFits_exists H sourceLibraries hlarge
    exact ⟨X, trivial, ready⟩)
  exact ⟨X, ready⟩

theorem atomicFramePackets_with_literalLibrary_and_forwardRoom_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    AtomicFrameCohortLibrarySelection H (fun X => RootForwardFreeRoom X.field.core) :=
  atomicFramePackets_with_literalLibrary_of_selection H (fun X => RootForwardFreeRoom X.field.core)
    (atomicFrameCohortSelection_with_forward_sourcePreparationDomains_exists H parentRoom parentForward sourceLibraries hlarge)

#print axioms atomicFramePackets_with_literalLibrary_and_forwardRoom_exists

end Hilbert16.RawPackets
