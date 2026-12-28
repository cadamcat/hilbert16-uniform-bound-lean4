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
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicConcreteCohortFrameContextSources
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFramePacketConstruction
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicMapPreparationSources
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.Pending.FieldPropertyTransport
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Recipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Raw residuals retaining their concrete chart constructions

Source: 04-calculus.tex:90–158,245–313; 11-counting.tex:838–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPacketCovers
open Hilbert16.TerminalAtlas Hilbert16.TerminalModels.TerminalRecipe
variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a+n+extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}

/-- Recover chart-framed recipes from the exact primitive, ordinary and
polynomial source alternatives of the retained construction. The context
and atomic fields are transported whole, including their packet data.
Source: 04-calculus.tex:90–158,245–313; 11-counting.tex:838–879. -/
theorem chartFramedRecipes_of_atomicFrameConstruction
    (H : AtomicFrameChart A) (D : TerminalFrameAtomicPacketData A)
    (construction : AtomicFramePacketConstruction H D) :
    Nonempty (ChartFramedFieldRecipe D.context) ∧
      ∀ i, Nonempty (ChartFramedFieldRecipe (D.atomic i)) := by
  classical
  obtain ⟨X, hown, hcut, hrebase, ⟨hXsource⟩, P, sources, hrooms, hjoint, Y, source,
    hXrecipe, hYrecipe, hretain, hmaps, hcoverage, hselected, _recipes,
    M, hdata0, hdata, l, prepare, refines, L, hcover, hliteral, hprepare,
    hrecipe, hcontext, hgrowth, hcontextGrowth,
    hm, hk, hn, hF, hb, hcoords, hTag, hX, hY,
    hbaseIndex, hbase, hprep, href, hlibIndex, hlibPacket, hlib, hsrc,
    hdomainsD, hprepareD, hcontextD⟩ := construction
  let context : ChartFramedFieldRecipe X.field := .primitive hXsource
  have atomic : ∀ i, Nonempty (ChartFramedFieldRecipe (Y i).field) := by
    intro i
    rcases (hselected i).1.1 with hprimitive | hordinary | hpolynomial
    · obtain ⟨ib, _, hfield⟩ := hprimitive
      rw [hfield]
      exact ⟨.primitive (sources.original ib).toPrimitiveConstruction⟩
    · obtain ⟨U, Gc, g, hg, hordinary⟩ := hordinary
      exact ⟨.functionSource context hordinary⟩
    · obtain ⟨s, leaf, p, ⟨hrecipe⟩, hleaf⟩ := hpolynomial
      have leafRecipe : ∀ j, Nonempty (ChartFramedFieldRecipe (leaf j).field) := by
        intro j
        rcases hleaf j with hordinary | hmonomial
        · obtain ⟨U, Gc, g, hg, hordinary⟩ := hordinary
          exact ⟨.functionSource context hordinary⟩
        · obtain ⟨γ, N, C, hC⟩ := hmonomial
          rw [← hC]
          exact ⟨.monomial context C⟩
      exact ⟨.realPolynomial context hrecipe (fun j => (leafRecipe j).some)⟩
  let HasRecipe : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n},
      RealPacketField Tag F n b → Prop := fun Q => Nonempty (ChartFramedFieldRecipe Q)
  exact ⟨realPacketField_property_of_metadata (@HasRecipe)
      hm hk hn hF hb hTag hX ⟨context⟩,
    fun i => realPacketField_property_of_metadata (@HasRecipe)
      hm hk hn hF hb hTag (hY i) (atomic i)⟩

end Hilbert16.RawPackets
