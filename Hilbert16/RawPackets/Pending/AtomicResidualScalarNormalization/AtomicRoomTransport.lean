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
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.NativeRetention
import Hilbert16.FramePolynomial.PreparationDomainPullbacks
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortLiteralRequirements
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFramePacketConstruction
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.NativeRoomTransport
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.RoomTransportDef
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
/-! # Room transport on a retained atomic preparation

Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,245–354;
11-counting.tex:838–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.ResidualNormalization
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPacketCovers Hilbert16.FramePolynomial
open Hilbert16.FramePolynomial.NativeFiniteRooms

private theorem roomTransport_heq
    {Tag Tag' : Type} {m n k m' n' k' : ℕ}
    {F : FlagSignature m k} {F' : FlagSignature m' k'} {b : Space n} {b' : Space n'}
    {P : RealPacketField Tag F n b} {P' : RealPacketField Tag' F' n' b'}
    {f : PacketRequest m n k b → PacketRequest m n k b}
    {f' : PacketRequest m' n' k' b' → PacketRequest m' n' k' b'}
    (hm : m = m') (hk : k = k') (hn : n = n') (hsig : HEq F F')
    (hb : HEq b b') (htag : Tag = Tag') (hP : HEq P P') (hf : HEq f f') :
    RoomTransport P'.core f' → RoomTransport P.core f := by
  cases hm
  cases hk
  cases hn
  cases eq_of_heq hsig
  cases eq_of_heq hb
  cases htag
  cases eq_of_heq hP
  cases eq_of_heq hf
  exact id

/-- The original literal native construction supplies the initial guarded
transport on the exact atomic datum, before any residuals are selected. -/
theorem atomicPreparation_transport_and_domains
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (D : TerminalFrameAtomicPacketData A)
    (construction : AtomicFramePacketConstruction H D) :
    RoomTransport D.context.core D.prepare ∧
      (∀ i (M : ScaledEvaluationMap D.context.core (D.atomic i).core),
        D.atomic_source i = Sum.inr M → PreparationDomainPullbacks D.context.core M.val.prepare) ∧
      PreparationDomainPullbacks D.context.core D.prepare := by
  obtain ⟨X, hown, hcut, hrebase, hXsource, P, sources, ⟨rooms⟩, hjoint, Y, source,
    hXrecipe, hYrecipe, hretain, hmaps, hcoverage, hselected, _recipes,
    M, hdata0, hdata, l, prepare, refines, L, hcover, hliteral, hprepare,
    hrecipe, hcontext, hgrowth, hcontextGrowth,
    hscale, hfree, hord, hsig, hpoint, hcoords, htag, hctx, hatoms,
    hbaseIndex, hbase, hprep, href, hlibIndex, hlibPacket, hlib, hsrc, hdomainsD,
    hprepareD, hcontextD⟩ := construction
  have hroom : RoomTransport X.field.core prepare := roomTransport_of_keeps prepare
    (preparationDomainPullbacks_literalCohort sources M hdata0 hdata l prepare hliteral)
    (native_keepsRooms sources rooms hjoint hown M hdata0 hdata l prepare hliteral hprepare)
    (sources.literalPreparation_requirements M hdata0 hdata l prepare hliteral)
  exact ⟨roomTransport_heq hscale hfree hord hsig hpoint htag hctx hprep hroom, hdomainsD, hprepareD⟩

end Hilbert16.RawPackets.ResidualNormalization
