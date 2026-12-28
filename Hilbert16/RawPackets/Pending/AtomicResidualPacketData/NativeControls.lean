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
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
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
import Hilbert16.FrameMaps.FiniteMapDomainPreparation
import Hilbert16.FramePolynomial.FinitePayloadLibraryData
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.NativeRetention
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.RoomRetention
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
import Hilbert16.RawPackets.ConcreteFramePlanWords
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
/-! # Native preparation controls on the retained atomic datum

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127;
11-counting.tex:838–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AtomicResidualPacketData
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPacketCovers Hilbert16.FramePolynomial

private theorem transport_controls
    {m₀ m₁ n₀ n₁ k₀ k₁ : ℕ}
    {F₀ : FlagSignature m₀ k₀} {F₁ : FlagSignature m₁ k₁}
    {b₀ : Space n₀} {b₁ : Space n₁} {Tag₀ Tag₁ : Type}
    (C₀ : RealPacketField Tag₀ F₀ n₀ b₀) (C₁ : RealPacketField Tag₁ F₁ n₁ b₁)
    (prepare₀ : PacketRequest m₀ n₀ k₀ b₀ → PacketRequest m₀ n₀ k₀ b₀)
    (prepare₁ : PacketRequest m₁ n₁ k₁ b₁ → PacketRequest m₁ n₁ k₁ b₁)
    (hm : m₀ = m₁) (hk : k₀ = k₁) (hn : n₀ = n₁)
    (hF : HEq F₀ F₁) (hb : HEq b₀ b₁) (hTag : Tag₀ = Tag₁)
    (hC : HEq C₀ C₁) (hprepare : HEq prepare₀ prepare₁)
    (keeps : NativeFiniteRooms.KeepsRooms C₁.core prepare₁)
    (requirements : ∀ R U, U ∈ (prepare₁ R).ordinaryDomainRequirements ↔
      U ∈ R.ordinaryDomainRequirements) :
    NativeFiniteRooms.KeepsRooms C₀.core prepare₀ ∧
      ∀ R U, U ∈ (prepare₀ R).ordinaryDomainRequirements ↔
        U ∈ R.ordinaryDomainRequirements := by
  cases hm
  cases hk
  cases hn
  have hF' : F₀ = F₁ := eq_of_heq hF
  cases hF'
  have hb' : b₀ = b₁ := eq_of_heq hb
  cases hb'
  cases hTag
  have hC' : C₀ = C₁ := eq_of_heq hC
  cases hC'
  have hprepare' : prepare₀ = prepare₁ := eq_of_heq hprepare
  cases hprepare'
  exact ⟨keeps, requirements⟩

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}

/-- The same captured native preparation retains rooms and its original
explicit requirements. All original member data and the joint room criterion
come from the retained construction, before any mapped extension is chosen.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127;
11-counting.tex:838–879. -/
theorem construction_native_controls
    (H : AtomicFrameChart A) (D : TerminalFrameAtomicPacketData A)
    (construction : AtomicFramePacketConstruction H D) :
    NativeFiniteRooms.KeepsRooms D.context.core D.prepare ∧
      ∀ R U, U ∈ (D.prepare R).ordinaryDomainRequirements ↔
        U ∈ R.ordinaryDomainRequirements := by
  classical
  obtain ⟨X, hown, hcut, hrebase, hXsource, P, sources, hrooms, hjoint, Y, source,
      hXrecipe, hYrecipe, hretain, hmaps, hcoverage, hselected, _recipes,
      nativeM, hdata0, hdata, l, prepare, refines, L, hcover, hliteral, hprepare,
      hrecipe, hcontext, hgrowth, hcontextGrowth,
      hscale, hfree, hord, hsig, hpoint, hcoords, htag, hctx, hatoms,
      hbaseIndex, hbase, hprep, href, hlibIndex, hlibPacket, hlib, hsrc, hdomainsD,
      hprepareD, hcontextD⟩ := construction
  let fixed := Classical.choice hrooms
  have hkeeps : NativeFiniteRooms.KeepsRooms X.packet.core prepare :=
    NativeFiniteRooms.native_keepsRooms sources fixed hjoint hown
      nativeM hdata0 hdata l prepare hliteral hprepare
  have hrequirements : ∀ R U, U ∈ (prepare R).ordinaryDomainRequirements ↔
      U ∈ R.ordinaryDomainRequirements :=
    sources.literalPreparation_requirements nativeM hdata0 hdata l prepare hliteral
  exact transport_controls D.context X.field D.prepare prepare
    hscale hfree hord hsig hpoint htag hctx hprep hkeeps hrequirements

private theorem transport_wordProof
    {m₀ m₁ n₀ n₁ k₀ k₁ : ℕ} {b₀ : Space n₀} {b₁ : Space n₁}
    {prepare₀ : PacketRequest m₀ n₀ k₀ b₀ → PacketRequest m₀ n₀ k₀ b₀}
    {prepare₁ : PacketRequest m₁ n₁ k₁ b₁ → PacketRequest m₁ n₁ k₁ b₁}
    (hm : m₀ = m₁) (hn : n₀ = n₁) (hk : k₀ = k₁) (hb : HEq b₀ b₁)
    (same : HEq prepare₀ prepare₁) (words : PreparationReadsWords prepare₁) :
    PreparationReadsWords prepare₀ := by
  cases hm
  cases hn
  cases hk
  cases eq_of_heq hb
  cases eq_of_heq same
  exact words

/-- The selected native library retains the words of the literal
preparation of its original atomic cohort. -/
theorem construction_native_readsWords
    (H : AtomicFrameChart A) (D : TerminalFrameAtomicPacketData A)
    (construction : AtomicFramePacketConstruction H D) :
    PreparationReadsWords D.prepare := by
  obtain ⟨X, hown, hcut, hrebase, hXsource, P, sources, hrooms, hjoint, Y, source,
      hXrecipe, hYrecipe, hretain, hmaps, hcoverage, hselected, _recipes,
      nativeM, hdata0, hdata, l, prepare, refines, L, hcover, hliteral, hprepare,
      hrecipe, hcontext, hgrowth, hcontextGrowth,
      hscale, hfree, hord, hsig, hpoint, hcoords, htag, hctx, hatoms,
      hbaseIndex, hbase, hprep, href, hlibIndex, hlibPacket, hlib, hsrc, hdomainsD,
      hprepareD, hcontextD⟩ := construction
  have exactWords :=
    sources.literalPreparation_derivatives nativeM hdata0 hdata l prepare hliteral
  apply transport_wordProof hscale hord hfree hpoint hprep
  intro R Q subset
  rw [exactWords R, exactWords Q]
  exact subset

open Hilbert16.TerminalModels.TerminalRecipe in
/-- The selected residual preparation inherits the word proof through its literal map and polynomial extensions. -/
theorem atomicResidualPreparation_readsWords
    (D : TerminalFrameAtomicPacketData A) (nativeWords : PreparationReadsWords D.prepare)
    (c : D.libraryIndex) (r : ℕ) (enum : Fin r ≃ {i : Fin A.count // (D.atomic_source i).isRight})
    {prepare₁ prepare₂ : PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point →
      PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point}
    (literal₁ : prepare₁ = Hilbert16.FrameMaps.frameFiniteMapLibraryPreparation r D.prepare (fun _ => D.context.core)
      (fun x => (D.atomic (enum x).val).core)
      (fun x => ((D.atomic_source (enum x).val).getRight (enum x).property).val)
      (fun _ => D.library.growthBound c))
    (growth : Fin A.count → PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point → ℝ)
    (growth₀ : PacketRequest D.scaleCount D.ordinaryCount D.freeCount D.point → ℝ)
    (literal₂ : prepare₂ = frameFinitePolynomialLibraryPreparation
      (frameLiteralTuple D.leaf) T.equationCount prepare₁
      (fun j => (A.polynomial j).complex) growth growth₀) :
    PreparationReadsWords prepare₂ := by
  have words₁ : PreparationReadsWords prepare₁ := by
    rw [literal₁]
    exact Hilbert16.FrameMaps.frameFiniteMapLibraryPreparation_readsWords r nativeWords (fun _ => D.context.core)
      (fun x => (D.atomic (enum x).val).core)
      (fun x => ((D.atomic_source (enum x).val).getRight (enum x).property).val)
      (fun _ => D.library.growthBound c)
  rw [literal₂]
  exact frameFinitePolynomialLibraryPreparation_readsWords (frameLiteralTuple D.leaf)
    T.equationCount words₁ growth growth₀ (fun j => (A.polynomial j).complex)

end Hilbert16.RawPackets.AtomicResidualPacketData
