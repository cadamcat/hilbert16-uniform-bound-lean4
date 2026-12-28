import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicConcreteCohortFrameContextSources
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicMapPreparationSources
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.MappedAtoms
import Hilbert16.TerminalAtlas.RootAdapter.Leaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.AtomicNativeOccurrence
import Hilbert16.TerminalAtlas.RootAdapter.Pending.AtomicNativeReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedMappedRecipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Exact atom recipes with native retests

The atomic preparation fixes the operand core before any refined
chart is selected. Primitive operands keep their original table;
ordinary expressions and their monomial factors have no primitive
occurrences. Source: `04-calculus.tex:90–122,185–354,1107–1137`,
`11-counting.tex:838–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.RawPacketCovers Hilbert16.RawPackets
open Hilbert16.TerminalAtlas Refinement

/-- A mapped expression is built from ordinary functions and monomials. -/
theorem SelectedMappedRecipe.noPrimitiveLeaves
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {P Y : RealPacketField Tag F n b}
    {f : RootExpression C} {w : Occurrences Tag f} (recipe : SelectedMappedRecipe P Y f w) :
    IsEmpty (PrimitiveLeaves f) := by
  induction recipe with
  | analytic => exact inferInstanceAs (IsEmpty Empty)
  | monomial => exact inferInstanceAs (IsEmpty Empty)
  | polynomial X p source f w children ih =>
    exact ⟨fun address => (ih address.1).false address.2⟩

variable {a n m extra : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
  {A : TerminalAtomicPresentation T} {H : AtomicFrameChart A} {X : AtomicFrameContext H}
  {P : AtomicFrameCohort X}

/-- Each selected original atom has its own occurrence data and all of
its primitive addresses replay from the original native sources. -/
theorem exists_nativeAtomRecipe
    (sources : AtomicFrameCohortConcretePlanSources P)
    (Y : ∀ i : Fin A.count, AtomicFrameCohortAtom P (A.atom i))
    (selection : AtomicPreparationSelection sources Y)
    (forward : ∀ j, PrimitiveLibraryForwardPlanSources (T.call j).primitive.library) (i : Fin A.count) :
    ∃ (f : RootExpression H.coordinates) (w : Occurrences (FlagLift H.signature) f),
      f.realizes (Y i).field ∧ RealizesAt f w (Y i).field.core ∧
        ∀ j : PrimitiveLeaves f,
          let leaf := primitiveLeaf f (Y i).field.core w j
          NativeRecipeReplay leaf.occurrence ∧ ∃ x : P.Index, (sources.original x).packet.core = leaf.core := by
  have mapped {f : RootExpression H.coordinates} {w : Occurrences (FlagLift H.signature) f}
      (recipe : SelectedMappedRecipe X.field (Y i).field f w) :
      f.realizes (Y i).field ∧ RealizesAt f w (Y i).field.core ∧
        ∀ j : PrimitiveLeaves f,
          let leaf := primitiveLeaf f (Y i).field.core w j
          NativeRecipeReplay leaf.occurrence ∧ ∃ x : P.Index, (sources.original x).packet.core = leaf.core := by
    obtain ⟨realizes, actual⟩ := recipe.realizes X.flag
    exact ⟨realizes, actual, fun j => (recipe.noPrimitiveLeaves.false j).elim⟩
  rcases (selection i).1.1 with h | h | h
  · obtain ⟨j, _, field⟩ := h
    let Q := sources.original j
    rw [field]
    refine ⟨.primitive (T.call Q.call).primitive.model Q.input Q.word, Q.completeOccurrence, ?_, ?_, ?_⟩
    · exact RootAdapter.primitive Q.toPrimitiveConstruction
    · exact Q.completeOccurrence_realizes
    · intro _
      exact ⟨Q.completeOccurrence_replay (forward Q.call), j, rfl⟩
  · obtain ⟨f, w, ⟨recipe⟩⟩ := exists_selectedMappedOrdinary H.coordinates h
    exact ⟨f, w, mapped recipe⟩
  · obtain ⟨r, leaf, p, recipe, factors⟩ := h
    obtain ⟨f, w, ⟨choice⟩⟩ := exists_selectedMappedRecipe H.coordinates
      (P := X.field) (Y := (Y i).field) (.inr ⟨r, fun j => (leaf j).field, p.complex, recipe, factors⟩)
    exact ⟨f, w, mapped choice⟩

#print axioms exists_nativeAtomRecipe

end Hilbert16.CleanRoom.Joint
