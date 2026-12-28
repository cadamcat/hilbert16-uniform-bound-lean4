import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.Scalar
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.RootAdapter.JointInput
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ConstructedScalarOccurrences
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ExactAssemblyTail
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FixedFrameOccurrenceMetadata
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeAtomRecipes
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeTerminalRetests
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReplayedFrameSquare
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReplayedNormalizationRetention
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarAssemblyRecipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
/-! # The original native addresses of the stored scalar

The residual and square operations retain the original selected
primitive indices. Their whole occurrences remain available when the
recipe is started on a smaller common chart.
Source: `04-calculus.tex:95–127,245–354,1107–1137`, `11-counting.tex:838–925`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom
open Hilbert16.LocalElimination Hilbert16.OneRateLayers Hilbert16.RawPackets
open Hilbert16.RawPacketCovers Hilbert16.TerminalModels.TerminalRecipe
open Hilbert16.CleanRoom.Refinement Hilbert16.CleanRoom.Joint

private theorem property_of_shifted_primitive
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b}
    (property : PrimitiveLeaf Tag C → Prop) (f : RootExpression C) (γ : Option (Space m))
    (Q : PacketCore Tag F n b) (w : Occurrences Tag (f.shift γ))
    (read : ∀ j : PrimitiveLeaves f,
      property (primitiveLeaf f (residualCoreOfShift Q γ w) (residualOccurrencesOfShift γ w) j)) :
    ∀ j : PrimitiveLeaves (f.shift γ), property (primitiveLeaf (f.shift γ) Q w j) := by
  cases γ with
  | none => exact read
  | some γ =>
    intro address
    change (Σ i : Fin 2, PrimitiveLeaves (![f, .monomial γ] i)) at address
    obtain ⟨i, address⟩ := address
    fin_cases i
    · exact read address
    · exact Empty.elim address

/-- Each primitive of the whole square is at an address of one of
the original atoms. The normalization monomials add no address. -/
theorem _root_.Hilbert16.CleanRoom.Joint.FixedFrameSquare.read_primitive
    {Tag : Type} {m n k r s : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {P : RealPacketField Tag F n b}
    {p : Fin s → RawPacketCovers.RealPacketPolynomial r}
    (fixed : Joint.FixedFrameSquare C P p) (property : PrimitiveLeaf Tag C → Prop)
    (read : ∀ i (j : PrimitiveLeaves (fixed.expression i)),
      property (primitiveLeaf _ (fixed.atoms i) (fixed.atom_occurrences i) j)) :
    ∀ j : PrimitiveLeaves (RootExpression.assemble
      (fun i => .polynomial (p i).complex fixed.expression) fixed.weights),
      property (primitiveLeaf _ P.core fixed.occurrence j) := by
  intro address
  change (Σ i, PrimitiveLeaves ((RootExpression.polynomial (p i).complex fixed.expression).shift
    (fixed.weights i))) at address
  obtain ⟨i, address⟩ := address
  refine property_of_shifted_primitive property _ (fixed.weights i) (fixed.occurrence.1 i)
    (fixed.occurrence.2 i) ?_ address
  intro address
  change (Σ j, PrimitiveLeaves (fixed.expression j)) at address
  obtain ⟨j, leaf⟩ := address
  rw [fixed.raw_occurrences i]
  exact read j leaf

private theorem data_on_same_frame
    {Tag₁ Tag₂ : Type} {m₁ m₂ n₁ n₂ k₁ k₂ : ℕ}
    {F₁ : FlagSignature m₁ k₁} {F₂ : FlagSignature m₂ k₂}
    {b₁ : Space n₁} {b₂ : Space n₂}
    {L P : RealPacketField Tag₁ F₁ n₁ b₁} {K Q : RealPacketField Tag₂ F₂ n₂ b₂}
    (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
    (hF : HEq F₁ F₂) (hb : HEq b₁ b₂) (tag : Tag₁ = Tag₂)
    (context : HEq L K) (scalar : HEq P Q) :
    (PacketRestriction L.core P.core → PacketRestriction K.core Q.core) ∧
      (RootForwardFreeRoom L.core → RootForwardFreeRoom K.core) ∧
      (UniformRootLaws P.core → UniformRootLaws Q.core) := by
  subst hm hk hn tag
  have signature := eq_of_heq hF
  have point := eq_of_heq hb
  subst signature point
  have sameContext := eq_of_heq context
  have sameScalar := eq_of_heq scalar
  subst K Q
  exact ⟨id, id, id⟩

variable {a n m extra : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
  {A : TerminalAtomicPresentation T} {H : AtomicFrameChart A}

/-- The fixed scalar has a native replay and an index for each of its
original primitive addresses, on the frame of the selected cohort. -/
theorem LargeFrame.exists_indexedNativeSquare
    {raw : ChartFramedRawData T} (large : LargeFrame H raw)
    (N : ScalarNormalizationSourceData raw.packet raw.packet.raw_source)
    (D : ScalarAssemblyRecipeData raw.packet N.normalization)
    (s : ℕ → ℕ) (anchors : HEq D.system.anchors.point (fun q => raw.packet.coordinates.reference (s q)))
    (frame : RootFrame raw.packet.coordinates N.normalization.scalar.core)
    (forward : ∀ j, PrimitiveLibraryForwardPlanSources (T.call j).primitive.library) :
    ∃ (X : AtomicFrameContext H) (P : AtomicFrameCohort X)
      (sources : AtomicFrameCohortConcretePlanSources P)
      (old : RealPacketField (FlagLift H.signature) H.signature H.ordinaryCount H.point)
      (V : PacketRegimeWitness old.core) (fixed : Joint.FixedFrameSquare H.coordinates old A.polynomial),
      HEq D.system.scalar old ∧ HEq D.system.anchors V ∧ (∀ q, V.point q = H.coordinates.reference (s q)) ∧
      FieldFlagIdentity old H.coordinates ∧ PacketRestriction X.field.core old.core ∧
      (RootForwardFreeRoom raw.packet.context.core → RootForwardFreeRoom X.field.core) ∧
      (UniformRootLaws D.system.scalar.core → UniformRootLaws old.core) ∧
      ∀ j : PrimitiveLeaves (RootExpression.assemble
        (fun i => .polynomial (A.polynomial i).complex fixed.expression) fixed.weights),
        let leaf := primitiveLeaf _ old.core fixed.occurrence j
        NativeRecipeReplay leaf.occurrence ∧ ∃ x : P.Index, (sources.original x).packet.core = leaf.core := by
  obtain ⟨rawFrame, X, compiled, P, sources, Y, rawEq, selection, hm, hk, hn, hF, hb, hcoords, tag, context, fields⟩ :=
    large.exists_original_sources
  choose f w real realizes replay using Joint.exists_nativeAtomRecipe sources Y selection forward
  obtain ⟨old, V, fixed, scalar, regime, points, flag, _, _, _, atoms, expression, occurrences⟩ :=
    fixed_square_on_original_tail N D s anchors frame compiled Y rawEq hm hk hn hF hb hcoords tag context fields
      f w real realizes
  subst f
  have same := eq_of_heq occurrences
  subst w
  have rawMetadata : raw.packet.scaleCount = H.scaleCount ∧ raw.packet.freeCount = H.freeCount ∧
      raw.packet.ordinaryCount = H.ordinaryCount ∧ HEq raw.packet.signature H.signature ∧
      HEq raw.packet.point H.point ∧ raw.packet.Tag = FlagLift H.signature ∧ HEq raw.packet.context X.field := by
    rw [rawEq]
    exact ⟨hm, hk, hn, hF, hb, tag, context⟩
  obtain ⟨rm, rk, rn, rF, rb, rt, rContext⟩ := rawMetadata
  obtain ⟨copyCut, copyForward, _⟩ :=
    data_on_same_frame rm rk rn rF rb rt rContext (D.scalar.symm.trans scalar)
  have oldLaws := (data_on_same_frame (D.scaleCount.trans rm) (D.freeCount.trans rk) (D.ordinaryCount.trans rn)
    (D.signature.trans rF) (D.point.trans rb) (D.tag.trans rt) (D.context_eq.trans rContext) scalar).2.2
  refine ⟨X, P, sources, old, V, fixed, scalar, regime, points, flag,
    copyCut N.recipe.squares.realization.actual.restriction, copyForward, oldLaws, ?_⟩
  refine fixed.read_primitive (fun leaf =>
    NativeRecipeReplay leaf.occurrence ∧ ∃ x : P.Index, (sources.original x).packet.core = leaf.core) ?_
  intro i j
  rw [← atoms i]
  exact replay i j

#print axioms Joint.FixedFrameSquare.read_primitive
#print axioms LargeFrame.exists_indexedNativeSquare

end Hilbert16.TerminalAtlas.RootAdapter
