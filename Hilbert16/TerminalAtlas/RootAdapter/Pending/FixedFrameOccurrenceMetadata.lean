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
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.PrimitiveRateThreshold
import Hilbert16.FramePolynomial.Pending.CanonicalFramePolyPath.Design.ConstructedTransportInputs
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortFrameSelectionDomains
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFramePacketConstruction
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.RootAdapter.JointInput
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReplayedFrameSquare
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
/-! # Exact original frame occurrences in the compiled normalization

The original native index or mapped recipe determines each atom's
syntax and occurrence. The recorded field and chart identities carry
those very choices to the compiled raw packets and scalar.
Source: `04-calculus.tex:90–122,185–354`, `11-counting.tex:838–894`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.CleanRoom Hilbert16.EliminationCharts Hilbert16.RawPacketCovers Hilbert16.RawPackets
open Hilbert16.TerminalModels.TerminalRecipe

/-- Put the assembled scalar on the original frame, preserving the
context room and the actual background atlas used by its operands. -/
theorem exact_scalar_on_original_frame
    {Tag₁ Tag₂ : Type} {m₁ m₂ n₁ n₂ k₁ k₂ : ℕ}
    {F₁ : FlagSignature m₁ k₁} {F₂ : FlagSignature m₂ k₂}
    {b₁ : Space n₁} {b₂ : Space n₂}
    {C : RealFlagCoordinates F₁ n₁ b₁} {C' : RealFlagCoordinates F₂ n₂ b₂}
    {P Q : RealPacketField Tag₁ F₁ n₁ b₁} {X : RealPacketField Tag₂ F₂ n₂ b₂}
    (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
    (hF : HEq F₁ F₂) (hb : HEq b₁ b₂) (hcoords : HEq C C') (hTag : Tag₁ = Tag₂)
    (context : HEq P X) (flag : FieldFlagIdentity Q C) (frame : RootFrame C Q.core)
    (room : Q.core.realDomain ⊆ P.core.realDomain) (atlas : P.core.backgroundAtlas = Q.core.backgroundAtlas) :
    ∃ old : RealPacketField Tag₂ F₂ n₂ b₂, HEq Q old ∧ FieldFlagIdentity old C' ∧ RootFrame C' old.core ∧
      old.core.realDomain ⊆ X.core.realDomain ∧ X.core.backgroundAtlas = old.core.backgroundAtlas := by
  subst hm hk hn hTag
  have signature := eq_of_heq hF
  have base := eq_of_heq hb
  subst signature base
  have chart := eq_of_heq hcoords
  have field := eq_of_heq context
  subst C' X
  exact ⟨Q,HEq.rfl,flag,frame,room,atlas⟩

/-- The identities of the old chart and fields transport the actual
occurrence tuple, together with the original independent reads. -/
theorem exact_atoms_of_metadata
    {Tag₁ Tag₂ : Type} {m₁ m₂ n₁ n₂ k₁ k₂ r : ℕ}
    {F₁ : FlagSignature m₁ k₁} {F₂ : FlagSignature m₂ k₂}
    {b₁ : Space n₁} {b₂ : Space n₂}
    {C : RealFlagCoordinates F₁ n₁ b₁} {C' : RealFlagCoordinates F₂ n₂ b₂}
    {X : Fin r → RealPacketField Tag₁ F₁ n₁ b₁} {Y : Fin r → RealPacketField Tag₂ F₂ n₂ b₂}
    (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
    (hF : HEq F₁ F₂) (hb : HEq b₁ b₂) (hcoords : HEq C C') (hTag : Tag₁ = Tag₂)
    (fields : ∀ i, HEq (X i) (Y i))
    (f : Fin r → RootExpression C') (occ : ∀ i, Joint.Occurrences Tag₂ (f i))
    (real : ∀ i, (f i).realizes (Y i)) (actual : ∀ i, Joint.RealizesAt (f i) (occ i) (Y i).core) :
    ∃ (g : Fin r → RootExpression C) (w : ∀ i, Joint.Occurrences Tag₁ (g i)),
      HEq g f ∧ HEq w occ ∧ (∀ i, (g i).realizes (X i)) ∧ ∀ i, Joint.RealizesAt (g i) (w i) (X i).core := by
  subst hm hk hn hTag
  have signature := eq_of_heq hF
  have base := eq_of_heq hb
  subst signature base
  have chart := eq_of_heq hcoords
  have packets := funext fun i => eq_of_heq (fields i)
  subst C' Y
  exact ⟨f,occ,HEq.rfl,HEq.rfl,real,actual⟩

/-- Carry the fixed normalization and its actual atomic tuple along
the identities of the common chart and the scalar field. -/
theorem exact_frame_square_of_metadata
    {Tag₁ Tag₂ : Type} {m₁ m₂ n₁ n₂ k₁ k₂ r s : ℕ}
    {F₁ : FlagSignature m₁ k₁} {F₂ : FlagSignature m₂ k₂}
    {b₁ : Space n₁} {b₂ : Space n₂}
    {C : RealFlagCoordinates F₁ n₁ b₁} {C' : RealFlagCoordinates F₂ n₂ b₂}
    {P : RealPacketField Tag₁ F₁ n₁ b₁} {Q : RealPacketField Tag₂ F₂ n₂ b₂}
    {p : Fin s → RawPacketCovers.RealPacketPolynomial r}
    (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
    (hF : HEq F₁ F₂) (hb : HEq b₁ b₂) (hcoords : HEq C C') (hTag : Tag₁ = Tag₂)
    (field : HEq P Q) (fixed : Joint.FixedFrameSquare C P p) :
    ∃ replay : Joint.FixedFrameSquare C' Q p,
      HEq replay.expression fixed.expression ∧ HEq replay.atoms fixed.atoms ∧
      HEq replay.atom_occurrences fixed.atom_occurrences ∧ HEq replay.weights fixed.weights ∧
      HEq replay.occurrence fixed.occurrence := by
  subst hm hk hn hTag
  have signature := eq_of_heq hF
  have base := eq_of_heq hb
  subst signature base
  have chart := eq_of_heq hcoords
  have scalar := eq_of_heq field
  subst C' Q
  exact ⟨fixed,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

variable {a n m extra : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
  {A : TerminalAtomicPresentation T} {H : AtomicFrameChart A} {X : AtomicFrameContext H}
  {P : AtomicFrameCohort X}

/-- Read the original indexed atom choices from the stored frame
construction of the actual raw compilation. -/
theorem LargeFrame.exists_original_sources {raw : ChartFramedRawData T} (large : LargeFrame H raw) :
    ∃ (D : TerminalFrameAtomicPacketData A) (X : AtomicFrameContext H)
      (C : FrameAtomicRawCompilation D) (P : AtomicFrameCohort X)
      (sources : AtomicFrameCohortConcretePlanSources P)
      (Y : ∀ i : Fin A.count, AtomicFrameCohortAtom P (A.atom i)),
      raw.packet = C.toRawData ∧ AtomicPreparationSelection sources Y ∧
      D.scaleCount = H.scaleCount ∧ D.freeCount = H.freeCount ∧ D.ordinaryCount = H.ordinaryCount ∧
      HEq D.signature H.signature ∧ HEq D.point H.point ∧ HEq D.coordinates H.coordinates ∧
      D.Tag = FlagLift H.signature ∧ HEq D.context X.field ∧ ∀ i, HEq (D.atomic i) (Y i).field := by
  obtain ⟨_,⟨D,X,C,_,construction,same⟩,_⟩ := large
  obtain ⟨_,_,_,_,P,sources,_,_,Y,_,_,_,_,_,_,selection,_retained,stored⟩ := construction
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hm,hk,hn,hF,hb,hcoords,htag,ctx,fields,_⟩ := stored
  exact ⟨D,X,C,P,sources,Y,same,selection,hm,hk,hn,hF,hb,hcoords,htag,ctx,fields⟩

#print axioms exact_scalar_on_original_frame
#print axioms exact_atoms_of_metadata
#print axioms exact_frame_square_of_metadata
#print axioms LargeFrame.exists_original_sources
end Hilbert16.TerminalAtlas.RootAdapter
