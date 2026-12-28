import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Base
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameSource
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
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
import Hilbert16.FrameMaps.Pending.LibraryCoverDomains
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.PayloadCommonProduction
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.RoomRetention
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFramePacketConstruction
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.AtomicResidualPacketLibraries
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.FiniteMappedControls
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.LibraryAssembly
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.MappedRooms
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.NativeControls
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.PreparationFits
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.ResidualData
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
/-! # Complete residual packets from the retained actual atomic construction

Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:46–77,95–127,245–313;
11-counting.tex:838–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.RawPacketCovers
open Hilbert16.FrameMaps Hilbert16.FramePolynomial
open AtomicResidualPacketData
open Hilbert16.TerminalModels.TerminalRecipe
variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}

/-- The actual concrete atomic construction supplies complete data and
paths on one chosen residual payload family, in the same joined library.
All original library choices and both literal preparations are retained.
Source: 03-separation.tex:91–112,1335–1354; 04-calculus.tex:46–77,95–127,245–313;
11-counting.tex:838–879. -/
/- Unpack the retained actual construction once. Cover its actual mapped
atoms with their stored maps and choose native guards together with the
residual data and paths. Use request-wise room cuts and memberwise returns;
no arbitrary-Q endpoint fit or common return time is available. Assemble
complete residual packets before the final library extension, retaining
those same cores and payloads rather than equating independent choices. -/
theorem atomicResidualPacketLibrary_exists
    (H : AtomicFrameChart A) (D : TerminalFrameAtomicPacketData A)
    (construction : AtomicFramePacketConstruction H D) :
    AtomicResidualPacketLibrary D := by
  classical
  obtain ⟨hNativeKeeps, hRequirements⟩ := construction_native_controls H D construction
  have nativeWords := construction_native_readsWords H D construction
  obtain ⟨X, hown, hcut, hrebase, hXsource, P, sources, hrooms, hjoint, Y, source,
      hXrecipe, hYrecipe, hretain, hmaps, hcoverage, hselected, _recipes,
      nativeM, hdata0, hdata, l, prepare, refines, L, hcover, hliteral, hprepare,
      hrecipe, hcontext, hgrowth, hcontextGrowth,
      hscale, hfree, hord, hsig, hpoint, hcoords, htag, hctx, hatoms,
      hbaseIndex, hbase, hprep, href, hlibIndex, hlibPacket, hlib, hsrc, hdomainsD,
      hprepareD, hcontextD⟩ := construction
  obtain ⟨c, hc⟩ := hcontextD
  obtain ⟨r, enum, prepare₁, refines₁, hdomains₁, hliteral₁, href₁,
      L₁, hcontext₁, hgrowth₁, hseeds₁, hold₁, hrecipes₁, index, hindex⟩ :=
    frameLibraryData_cover_with_literalPreparation_and_domainPullbacks_and_recipes
      D.library c hc hprepareD (fun i => (D.leaf i).atom) D.atomic_source
      hdomainsD D.atomic_cutoff_values
  let maps := fun x : Fin r =>
    ((D.atomic_source (enum x).val).getRight (enum x).property).val
  have hmapDomains : ∀ x, PreparationDomainPullbacks D.context.core (maps x).prepare := by
    intro x
    exact hdomainsD (enum x).val
      ((D.atomic_source (enum x).val).getRight (enum x).property)
      (Sum.eq_right_iff_getRight_eq.mpr ⟨(enum x).property, rfl⟩)
  have hbaseFits := GuardedPreparationFits.of_pullbacks D.context.core D.prepare hprepareD
    (fun R U hU => (hRequirements R U).mp hU)
  have hcontrols := finiteMappedPreparation_controls D.context.core D.prepare D.refines
    hprepareD hbaseFits hNativeKeeps r (fun x => (D.atomic (enum x).val).core) maps
    (fun _ => D.library.growthBound c) hmapDomains
  have hfits₁ : GuardedPreparationFits D.context.core prepare₁ := by
    rw [hliteral₁]
    exact hcontrols.1
  have hkeeps₁ : NativeFiniteRooms.KeepsRooms D.context.core prepare₁ := by
    rw [hliteral₁]
    exact hcontrols.2
  have words₁ : PreparationReadsWords prepare₁ := by
    rw [hliteral₁]
    exact Hilbert16.FrameMaps.frameFiniteMapLibraryPreparation_readsWords r nativeWords
      (fun _ => D.context.core) (fun x => (D.atomic (enum x).val).core) maps
      (fun _ => D.library.growthBound c)
  have hindex' : ∀ i, (Sum.elim D.libraryPacket
      (fun x => (D.leaf (enum x).val).atom) (index i)).core =
      (frameLiteralTuple D.leaf).core i := hindex
  apply atomicResidualPacketLibrary_of_cover_and_data D c hc r enum prepare₁ refines₁
    hdomains₁ hliteral₁ href₁ L₁ hcontext₁ hgrowth₁ hseeds₁ hold₁ hrecipes₁ index hindex
  choose Z data hregime hcapture using fun j : Fin T.equationCount =>
    guardedResidualData_exists D.context.data D.hstates D.base prepare₁ refines₁
      (Sum.elim D.libraryPacket (fun x => (D.leaf (enum x).val).atom)) L₁ words₁
      hdomains₁ hfits₁ hkeeps₁ (frameLiteralTuple D.leaf) index hindex'
      (A.polynomial j).complex
  refine ⟨Z, data, hregime, ?_⟩
  intro j K N U Q hU
  exact hcapture j K N U hU

end Hilbert16.RawPackets
