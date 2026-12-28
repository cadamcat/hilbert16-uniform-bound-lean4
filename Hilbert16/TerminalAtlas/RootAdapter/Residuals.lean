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
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.LocalElimination.Source.SelectedSquareContextLaw
import Hilbert16.LocalElimination.Source.TerminalScalarParent
import Hilbert16.OneRateLayers.ChartFrame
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
import Hilbert16.RawPackets.ConcreteChartFramedRawSelection
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.MappedAtoms
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.RootAdapter.Assembly
import Hilbert16.TerminalAtlas.RootAdapter.Expressions
import Hilbert16.TerminalAtlas.RootAdapter.Leaves
import Hilbert16.TerminalModels.Pending.TerminalRecipe.AtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Constructed residuals on a single original flag chart

Use the concrete chart packet at a large primitive input. At a bounded
input use the ordinary operation before taking a polynomial. The flag
frame is retained at the same independent coordinates as the operands.
Source: `04-calculus.tex:90–122,185–241,245–354`, `11-counting.tex:838–894`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom Hilbert16.LocalElimination Hilbert16.OneRateLayers
open Hilbert16.TerminalModels.TerminalRecipe Hilbert16.RawPackets Hilbert16.RawPacketCovers

/-- Transport the two frame projections, the real mark and the finite
atom expressions along the whole-field identities of the selected cohort.
Source: `04-calculus.tex:93–109,223–241,839–855`, `11-counting.tex:838–871`. -/
theorem atoms_of_metadata
    {Tag₁ Tag₂ : Type} {m₁ m₂ n₁ n₂ k₁ k₂ r : ℕ}
    {F₁ : FlagSignature m₁ k₁} {F₂ : FlagSignature m₂ k₂}
    {b₁ : Space n₁} {b₂ : Space n₂}
    {C : RealFlagCoordinates F₁ n₁ b₁} {C' : RealFlagCoordinates F₂ n₂ b₂}
    {P : RealPacketField Tag₁ F₁ n₁ b₁} {Q : RealPacketField Tag₂ F₂ n₂ b₂}
    {X : Fin r → RealPacketField Tag₁ F₁ n₁ b₁}
    {Y : Fin r → RealPacketField Tag₂ F₂ n₂ b₂}
    (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
    (hF : HEq F₁ F₂) (hb : HEq b₁ b₂) (hcoords : HEq C C') (hTag : Tag₁ = Tag₂)
    (hfield : HEq P Q) (hY : ∀ i, HEq (X i) (Y i))
    (frame : RootFrame C' Q.core) (forms : ∀ i, ∃ f : RootExpression C', f.realizes (Y i)) :
    RootFrame C P.core ∧ ∃ fs : Fin r → RootExpression C, ∀ i, (fs i).realizes (X i) := by
  subst hm hk hn hTag
  have eqF := eq_of_heq hF
  have eqb := eq_of_heq hb
  subst eqF eqb
  have eqC := eq_of_heq hcoords
  have eqP := eq_of_heq hfield
  subst eqC eqP
  choose fs realized using forms
  exact ⟨frame, fs, fun i => (eq_of_heq (hY i)).symm ▸ realized i⟩

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}

/-- The concrete large-clock cohort presents its actual finite atomic
library on one initial chart. Each residual uses those precise operands.
Source: `04-calculus.tex:90–122,245–354`, `11-counting.tex:838–871`. -/
theorem frame_residuals (H : AtomicFrameChart A) (D : TerminalFrameAtomicPacketData A)
    (construction : AtomicFramePacketConstruction H D) (compiled : FrameAtomicRawCompilation D) :
    Residuals compiled.toRawData := by
  obtain ⟨X, _, _, _, ⟨context⟩, P, sources, _, _, Y, source,
    _, _, _, _, _, selected, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hm, hk, hn, hF, hb, hcoords, hTag, hX, hY, _⟩ := construction
  have built (i) : ∃ f : RootExpression H.coordinates, f.realizes (Y i).field := by
    rcases (selected i).1.1 with hprimitive | hordinary | hpolynomial
    · obtain ⟨ib, _, eq⟩ := hprimitive
      rw [eq]
      exact ⟨_, primitive (sources.original ib).toPrimitiveConstruction⟩
    · exact ordinary H.coordinates hordinary
    · obtain ⟨s, leaf, p, ⟨op⟩, inputs⟩ := hpolynomial
      have factors (j) : SelectedAtomicFactor X.field (leaf j).field := inputs j
      choose fs hs using fun j => factor X.flag (factors j)
      exact ⟨_, polynomial op fs hs⟩
  obtain ⟨frame, fs, inputs⟩ := atoms_of_metadata (X := D.atomic) (Y := fun i => (Y i).field)
    hm hk hn hF hb hcoords hTag hX hY (primitive_frame context) built
  exact ⟨frame, fun j => .polynomial (A.polynomial j).complex fs,
    fun j => polynomial (compiled.recipe j) fs inputs⟩

/-- On the bounded chart every literal polynomial is already a finite
expression in the selected mapped atoms. Its chart packet has the
same logarithm and background frame as the original real coordinates.
Source: `04-calculus.tex:95–109,245–354,839–855`, `11-counting.tex:838–871`. -/
theorem mapped_residuals (H : AtomicFrameChart A)
    (bounded : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary)
    (room : H.roomFree = H.coordinates.freeDomain) :
    Residuals (chartFramedAtomSelection H bounded).toRawData.packet := by
  let D := chartFramedAtomSelection H bounded
  let compiled := constructAtomicRawCompilation D.packet
  have sources : ∀ i, SelectedMappedAtom D.context.field (D.atom i).field :=
    (chartFramedAtomSelectionWithSources H bounded).property
  choose fs inputs using fun i => mapped D.context.flag (sources i)
  refine ⟨?_, fun j => .polynomial (A.polynomial j).complex fs,
    fun j => polynomial (compiled.recipe j) fs inputs⟩
  change RootFrame H.coordinates D.toRawData.packet.context.core
  rw [mappedChartFramedRaw_contextCore H bounded room]
  let E := D.context.extension
  exact ⟨rfl, E, flagChartRegular E, HEq.rfl, HEq.rfl, fun _ _ => HEq.rfl⟩

end Hilbert16.TerminalAtlas.RootAdapter
