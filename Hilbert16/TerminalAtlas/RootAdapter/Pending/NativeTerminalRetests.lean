import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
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
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.Scalar
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.MappedAtoms
import Hilbert16.TerminalAtlas.RootAdapter.JointInput
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ConstructedScalarOccurrences
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ExactAssemblyTail
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FixedFrameOccurrenceMetadata
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeAtomRecipes
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeAssembly
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReplayedFrameSquare
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReplayedNormalizationRetention
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedMappedRecipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.AtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarAssemblyRecipe
/-! # Recorded retests of the selected terminal scalar

The original primitive replays follow the operand addresses that were
stored by the raw compilation and normalization. Those same addresses
supply the retests of the assembled scalar on its prescribed tail.
Source: `04-calculus.tex:245–354,1107–1137`, `11-counting.tex:838–925`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom
open Hilbert16.LocalElimination Hilbert16.OneRateLayers Hilbert16.RawPackets
open Hilbert16.RawPacketCovers Hilbert16.TerminalModels.TerminalRecipe
open Hilbert16.CleanRoom.Refinement Hilbert16.CleanRoom.Joint

/-- The selected occurrences of the atoms give the recorded retests of
every residual and of the literal normalized square. -/
theorem _root_.Hilbert16.CleanRoom.Joint.FixedFrameSquare.recordedCertificate
    {m n k r s : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {P : RealPacketField (FlagLift F) F n b}
    {V : PacketRegimeWitness P.core} {p : Fin s → RawPacketCovers.RealPacketPolynomial r}
    (fixed : Joint.FixedFrameSquare C P p)
    (flag : FieldFlagIdentity P C) (frame : RootFrame C P.core)
    (index : ℕ → ℕ) (strict : StrictMono index) (points : ∀ q, V.point q = C.reference (index q))
    (uniform : UniformRootLaws P.core)
    (replay : ∀ (i : Fin r) (j : PrimitiveLeaves (fixed.expression i)),
      NativeRecipeReplay (primitiveLeaf _ (fixed.atoms i) (fixed.atom_occurrences i) j).occurrence) :
    ∃ source : RootCertificate P V, RecordedRetests source.prepared := by
  apply recordedCertificate_assembledNativeRecipe
    (fun j => .polynomial (p j).complex fixed.expression) fixed.weights fixed.occurrence fixed.realizes
      fixed.reads flag frame index strict points uniform
  intro i address
  change (Σ j, PrimitiveLeaves (fixed.expression j)) at address
  obtain ⟨j, leaf⟩ := address
  rw [fixed.raw_occurrences i]
  exact replay j leaf

private theorem certificate_on_same_tail
    {m₁ m₂ n₁ n₂ k₁ k₂ : ℕ} {F₁ : FlagSignature m₁ k₁} {F₂ : FlagSignature m₂ k₂}
    {b₁ : Space n₁} {b₂ : Space n₂} {Tag : Type}
    {P : RealPacketField Tag F₁ n₁ b₁} {Q : RealPacketField (FlagLift F₂) F₂ n₂ b₂}
    {B : PacketRegimeWitness P.core} {V : PacketRegimeWitness Q.core}
    (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
    (hF : HEq F₁ F₂) (hb : HEq b₁ b₂) (tag : Tag = FlagLift F₂)
    (field : HEq P Q) (regime : HEq B V)
    (uniform : UniformRootLaws P.core)
    (certify : UniformRootLaws Q.core → ∃ source : RootCertificate Q V, RecordedRetests source.prepared) :
    ∃ source : RootCertificate P B, RecordedRetests source.prepared := by
  subst hm hk hn tag
  have signature := eq_of_heq hF
  have point := eq_of_heq hb
  subst signature point
  have same := eq_of_heq field
  subst Q
  have sameRegime := eq_of_heq regime
  subst V
  exact certify uniform

variable {a n m extra : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
  {A : TerminalAtomicPresentation T} {H : AtomicFrameChart A}

/-- The large-frame terminal compilation has recorded retests for the
actual normalized common scalar, on the same anchors as its assembly. -/
theorem LargeFrame.recordedCertificate
    {raw : ChartFramedRawData T} (large : LargeFrame H raw)
    (N : ScalarNormalizationSourceData raw.packet raw.packet.raw_source)
    (D : ScalarAssemblyRecipeData raw.packet N.normalization)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (anchors : HEq D.system.anchors.point (fun q => raw.packet.coordinates.reference (s q)))
    (frame : RootFrame raw.packet.coordinates N.normalization.scalar.core)
    (uniform : UniformRootLaws D.system.scalar.core)
    (forward : ∀ j, PrimitiveLibraryForwardPlanSources (T.call j).primitive.library) :
    ∃ source : RootCertificate D.system.scalar D.system.anchors, RecordedRetests source.prepared := by
  obtain ⟨rawFrame, X, compiled, P, sources, Y, rawEq, selection, hm, hk, hn, hF, hb, hcoords, tag, context, fields⟩ :=
    large.exists_original_sources
  choose f w real realizes replay using Joint.exists_nativeAtomRecipe sources Y selection forward
  obtain ⟨old, V, fixed, field, regime, points, flag, oldFrame, _, _, atoms, expression, occurrences⟩ :=
    fixed_square_on_original_tail N D s anchors frame compiled Y rawEq hm hk hn hF hb hcoords tag context fields
      f w real realizes
  subst f
  have same := eq_of_heq occurrences
  subst w
  have rawMetadata : raw.packet.scaleCount = H.scaleCount ∧ raw.packet.freeCount = H.freeCount ∧
      raw.packet.ordinaryCount = H.ordinaryCount ∧ HEq raw.packet.signature H.signature ∧
      HEq raw.packet.point H.point ∧ raw.packet.Tag = FlagLift H.signature := by
    rw [rawEq]
    exact ⟨hm, hk, hn, hF, hb, tag⟩
  obtain ⟨rm, rk, rn, rF, rb, rt⟩ := rawMetadata
  apply certificate_on_same_tail (D.scaleCount.trans rm) (D.freeCount.trans rk) (D.ordinaryCount.trans rn)
    (D.signature.trans rF) (D.point.trans rb) (D.tag.trans rt) field regime uniform
  intro oldUniform
  refine fixed.recordedCertificate flag oldFrame s strict points oldUniform ?_
  intro i j
  rw [← atoms i]
  exact (replay i j).1

/-- The selected bounded-clock terminal assembly has recorded retests
on its literal scalar and anchors. Its mapped operands have only
ordinary and monomial leaves. -/
theorem _root_.Hilbert16.TerminalAtlas.ChartFramedAtomSelection.recordedCertificate
    (selected : ChartFramedAtomSelection H)
    (source : ∀ i, SelectedMappedAtom selected.context.field (selected.atom i).field)
    (N : ScalarNormalizationSourceData selected.toRawData.packet selected.toRawData.packet.raw_source)
    (D : ScalarAssemblyRecipeData selected.toRawData.packet N.normalization)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (anchors : HEq D.system.anchors.point (fun q => H.coordinates.reference (s q)))
    (frame : RootFrame H.coordinates N.normalization.scalar.core)
    (uniform : UniformRootLaws D.system.scalar.core) :
    ∃ choice : RootCertificate D.system.scalar D.system.anchors, RecordedRetests choice.prepared := by
  choose f w recipes using fun i => exists_selectedMappedRecipe H.coordinates (source i)
  let recipe := fun i => (recipes i).some
  have real i := (recipe i).realizes selected.context.flag
  let compiled := constructAtomicRawCompilation selected.packet
  obtain ⟨fixed, expression, _, _⟩ :=
    exists_fixedFrameSquare_of_constructed_source selected.toRawData.packet N
      (fun i => (selected.atom i).field) A.polynomial compiled.recipe f w
      (fun i => (real i).1) (fun i => (real i).2)
  obtain ⟨B, regime, points⟩ := regime_of_scalar_metadata D.system.anchors H.coordinates s
    D.scaleCount D.freeCount D.ordinaryCount D.signature D.point D.tag D.scalar anchors
  apply certificate_on_same_tail D.scaleCount D.freeCount D.ordinaryCount D.signature D.point D.tag
    D.scalar regime uniform
  intro oldUniform
  refine fixed.recordedCertificate N.normalization.scalar_flag frame s strict points oldUniform ?_
  intro i address
  have empty := (recipe i).noPrimitiveLeaves
  have same := congrFun expression i
  exact (empty.false (same ▸ address)).elim

#print axioms Joint.FixedFrameSquare.recordedCertificate
#print axioms LargeFrame.recordedCertificate
#print axioms ChartFramedAtomSelection.recordedCertificate

end Hilbert16.TerminalAtlas.RootAdapter
