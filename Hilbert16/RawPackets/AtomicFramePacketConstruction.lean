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
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortFrameSelectionDomains
import Hilbert16.RawPackets.AtomicConcreteCohortPacketPreparationDomains
import Hilbert16.RawPackets.AtomicConcreteCohortSourcePreparationDomains
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.Pending.FieldPropertyTransport
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
/-! # Retained construction of one concrete atomic packet frame

Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,245–354,623–652;
11-counting.tex:838–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.LocalElimination Hilbert16.Blueprint.Elimination
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers
open Hilbert16.TerminalModels.TerminalRecipe
variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}

/-- The original whole construction on the specified context and packet
datum. All cohort, member, literal preparation, source and library
choices are retained; no complete residual packet data is assumed.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,245–354,623–652;
11-counting.tex:838–879. -/
abbrev AtomicFramePacketConstructionAt (H : AtomicFrameChart A)
    (D : TerminalFrameAtomicPacketData A) (X : AtomicFrameContext H) : Prop :=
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

/-- The original whole construction of the specified atomic packet datum. -/
def AtomicFramePacketConstruction (H : AtomicFrameChart A)
    (D : TerminalFrameAtomicPacketData A) : Prop :=
  ∃ X : AtomicFrameContext H, AtomicFramePacketConstructionAt H D X

/-- Keep the original construction as a certificate on the same selected
packet datum. The original chart inputs supply every part of it internally.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,245–354,623–652;
11-counting.tex:838–879. -/
theorem atomicFramePackets_with_construction_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryConcretePlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ D : TerminalFrameAtomicPacketData A, AtomicFramePacketConstruction H D := by
  obtain ⟨X, hown, hcut, hrebase, hXsource, P, sources, hrooms, hjoint, Y, source,
      hXrecipe, hYrecipe, hretain, hmaps, hcoverage, hselected, hrecipes,
      M, hdata0, hdata, l, prepare, refines, L, hcover, hliteral, hprepare,
      hrecipe, hcontext, hgrowth, hcontextGrowth,
      D, hscale, hfree, hord, hsig, hpoint, hcoords, htag, hctx, hatoms,
      hbaseIndex, hbase, hprep, href, hlibIndex, hlibPacket, hlib, hsrc, hdomainsD,
      hprepareD, hcontextD⟩ :=
    atomicFramePackets_with_literalLibrary_and_preparationDomains_exists H sourceLibraries hlarge
  exact ⟨D, X, hown, hcut, hrebase, hXsource, P, sources, hrooms, hjoint, Y, source,
    hXrecipe, hYrecipe, hretain, hmaps, hcoverage, hselected, hrecipes,
    M, hdata0, hdata, l, prepare, refines, L, hcover, hliteral, hprepare,
    hrecipe, hcontext, hgrowth, hcontextGrowth,
    hscale, hfree, hord, hsig, hpoint, hcoords, htag, hctx, hatoms,
    hbaseIndex, hbase, hprep, href, hlibIndex, hlibPacket, hlib, hsrc, hdomainsD,
    hprepareD, hcontextD⟩


/-- Construct the atomic packets on the same forward chart that supplies
the registered state and growth witnesses.
Source: 03-separation.tex:91–112,1211–1287; 11-counting.tex:864–871. -/
theorem atomicFramePackets_with_registeredForward_construction_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ D : TerminalFrameAtomicPacketData A,
      RootForwardFreeRoom D.context.core ∧ ∃ X : AtomicFrameContext H,
        X.RegisteredForward ∧ AtomicFramePacketConstructionAt H D X := by
  obtain ⟨X, registered, hown, hcut, hrebase, hXsource, P, sources, hrooms, hjoint, Y, source,
      hXrecipe, hYrecipe, hretain, hmaps, hcoverage, hselected, hrecipes,
      M, hdata0, hdata, l, prepare, refines, L, hcover, hliteral, hprepare,
      hrecipe, hcontext, hgrowth, hcontextGrowth,
      D, hscale, hfree, hord, hsig, hpoint, hcoords, htag, hctx, hatoms,
      hbaseIndex, hbase, hprep, href, hlibIndex, hlibPacket, hlib, hsrc, hdomainsD,
      hprepareD, hcontextD⟩ :=
    atomicFramePackets_with_literalLibrary_of_selection H AtomicFrameContext.RegisteredForward
      (atomicFrameCohortSelection_with_sourcePreparationDomains_of_selection H _
        (atomicFrameCohortSelection_with_registeredForward_preparationDomains_exists
          H parentRoom parentForward sourceLibraries hlarge))
  let HasForward : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n},
      RealPacketField Tag F n b → Prop := fun P => RootForwardFreeRoom P.core
  have hforward : HasForward D.context :=
    realPacketField_property_of_metadata (@HasForward) hscale hfree hord hsig hpoint htag hctx
      registered.forward
  exact ⟨D, hforward, X, registered, hown, hcut, hrebase, hXsource, P, sources, hrooms,
    hjoint, Y, source,
    hXrecipe, hYrecipe, hretain, hmaps, hcoverage, hselected, hrecipes,
    M, hdata0, hdata, l, prepare, refines, L, hcover, hliteral, hprepare,
    hrecipe, hcontext, hgrowth, hcontextGrowth,
    hscale, hfree, hord, hsig, hpoint, hcoords, htag, hctx, hatoms,
    hbaseIndex, hbase, hprep, href, hlibIndex, hlibPacket, hlib, hsrc, hdomainsD,
    hprepareD, hcontextD⟩

theorem atomicFramePackets_with_forward_construction_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ D : TerminalFrameAtomicPacketData A,
      RootForwardFreeRoom D.context.core ∧ AtomicFramePacketConstruction H D := by
  obtain ⟨D, forward, X, _, construction⟩ :=
    atomicFramePackets_with_registeredForward_construction_exists H parentRoom parentForward
      sourceLibraries hlarge
  exact ⟨D, forward, X, construction⟩

#print axioms atomicFramePackets_with_registeredForward_construction_exists
#print axioms atomicFramePackets_with_forward_construction_exists

end Hilbert16.RawPackets
