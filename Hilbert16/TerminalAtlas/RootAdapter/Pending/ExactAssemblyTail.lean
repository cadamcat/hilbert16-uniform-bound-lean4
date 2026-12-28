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
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Scalar
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FixedFrameOccurrenceMetadata
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReplayedFrameSquare
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarAssemblyRecipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
/-! # The prescribed tails of the selected scalar recipes

The recorded scalar assembly uses the same normalized field as the
original frame. Its actual regime and reference tail carry back to that
frame, where the original primitive indices or bounded sources specify
the formula.
Source: `04-calculus.tex:1107–1137`, `11-counting.tex:864–894,911–925`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom Hilbert16.EliminationCharts
open Hilbert16.LocalElimination Hilbert16.OneRateLayers Hilbert16.RawPackets Hilbert16.RawPacketCovers
open Hilbert16.TerminalModels.TerminalRecipe

private theorem reference_tail_of_chart_metadata
    {m₁ m₂ n₁ n₂ k₁ k₂ : ℕ} {F₁ : FlagSignature m₁ k₁} {F₂ : FlagSignature m₂ k₂}
    {b₁ : Space n₁} {b₂ : Space n₂}
    {C : RealFlagCoordinates F₁ n₁ b₁} {D : RealFlagCoordinates F₂ n₂ b₂}
    (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
    (hF : HEq F₁ F₂) (hb : HEq b₁ b₂) (chart : HEq C D) (s : ℕ → ℕ) :
    HEq (fun q => C.reference (s q)) (fun q => D.reference (s q)) := by
  subst hm hk hn
  have signature := eq_of_heq hF
  have point := eq_of_heq hb
  subst signature point
  have same := eq_of_heq chart
  subst D
  rfl

/-- The literal scalar identity transports its regime and reference tail. -/
theorem regime_of_scalar_metadata
    {Tag₁ Tag₂ : Type} {m₁ m₂ n₁ n₂ k₁ k₂ : ℕ}
    {F₁ : FlagSignature m₁ k₁} {F₂ : FlagSignature m₂ k₂}
    {b₁ : Space n₁} {b₂ : Space n₂}
    {P : RealPacketField Tag₁ F₁ n₁ b₁} {Q : RealPacketField Tag₂ F₂ n₂ b₂}
    (B : PacketRegimeWitness P.core) (D : RealFlagCoordinates F₂ n₂ b₂) (s : ℕ → ℕ)
    (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
    (hF : HEq F₁ F₂) (hb : HEq b₁ b₂) (tag : Tag₁ = Tag₂) (scalar : HEq P Q)
    (points : HEq B.point (fun q => D.reference (s q))) :
    ∃ V : PacketRegimeWitness Q.core, HEq B V ∧ ∀ q, V.point q = D.reference (s q) := by
  subst hm hk hn tag
  have signature := eq_of_heq hF
  have point := eq_of_heq hb
  subst signature point
  have same := eq_of_heq scalar
  subst Q
  exact ⟨B,HEq.rfl,congrFun (eq_of_heq points)⟩

private theorem core_family_on_original_chart
    {Tag₁ Tag₂ : Type} {m₁ m₂ n₁ n₂ k₁ k₂ r : ℕ}
    {F₁ : FlagSignature m₁ k₁} {F₂ : FlagSignature m₂ k₂}
    {b₁ : Space n₁} {b₂ : Space n₂}
    {X : Fin r → RealPacketField Tag₁ F₁ n₁ b₁} {Y : Fin r → RealPacketField Tag₂ F₂ n₂ b₂}
    (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
    (hF : HEq F₁ F₂) (hb : HEq b₁ b₂) (tag : Tag₁ = Tag₂)
    (fields : ∀ i, HEq (X i) (Y i)) : HEq (fun i => (X i).core) (fun i => (Y i).core) := by
  subst hm hk hn tag
  have signature := eq_of_heq hF
  have point := eq_of_heq hb
  subst signature point
  exact heq_of_eq (funext fun i => congrArg RealPacketField.core (eq_of_heq (fields i)))

variable {a n m extra : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
  {A : TerminalAtomicPresentation T} {H : AtomicFrameChart A}

/-- Put the exact original finite recipe on the prescribed normalization
tail. The atom realizations and choices of occurrences are fixed on the
original chart before any eligible flag extension is considered. -/
theorem fixed_square_on_original_tail
    {raw : ChartFramedRawData T}
    (N : ScalarNormalizationSourceData raw.packet raw.packet.raw_source)
    (D : ScalarAssemblyRecipeData raw.packet N.normalization)
    (s : ℕ → ℕ) (anchors : HEq D.system.anchors.point (fun q => raw.packet.coordinates.reference (s q)))
    (frame : RootFrame raw.packet.coordinates N.normalization.scalar.core)
    {rawFrame : TerminalFrameAtomicPacketData A} {X : AtomicFrameContext H}
    (compiled : FrameAtomicRawCompilation rawFrame) {P : AtomicFrameCohort X}
    (Y : ∀ i : Fin A.count, AtomicFrameCohortAtom P (A.atom i))
    (rawEq : raw.packet = compiled.toRawData)
    (hm : rawFrame.scaleCount = H.scaleCount) (hk : rawFrame.freeCount = H.freeCount)
    (hn : rawFrame.ordinaryCount = H.ordinaryCount) (hF : HEq rawFrame.signature H.signature)
    (hb : HEq rawFrame.point H.point) (hcoords : HEq rawFrame.coordinates H.coordinates)
    (tag : rawFrame.Tag = FlagLift H.signature) (context : HEq rawFrame.context X.field)
    (fields : ∀ i, HEq (rawFrame.atomic i) (Y i).field)
    (f : Fin A.count → RootExpression H.coordinates)
    (w : ∀ i, Joint.Occurrences (FlagLift H.signature) (f i))
    (real : ∀ i, (f i).realizes (Y i).field)
    (realizes : ∀ i, Joint.RealizesAt (f i) (w i) (Y i).field.core) :
    ∃ (old : RealPacketField (FlagLift H.signature) H.signature H.ordinaryCount H.point)
      (V : PacketRegimeWitness old.core) (fixed : Joint.FixedFrameSquare H.coordinates old A.polynomial),
      HEq D.system.scalar old ∧ HEq D.system.anchors V ∧ (∀ q, V.point q = H.coordinates.reference (s q)) ∧
      FieldFlagIdentity old H.coordinates ∧ RootFrame H.coordinates old.core ∧
      X.field.core.backgroundAtlas = old.core.backgroundAtlas ∧
      (∀ i, old.core.realDomain ⊆ (Y i).field.core.realDomain) ∧
      (∀ i, (Y i).field.core = fixed.atoms i) ∧
      fixed.expression = f ∧ HEq fixed.atom_occurrences w := by
  have rawMetadata (R : TerminalRawPacketData T) (eq : R = compiled.toRawData) :
      R.scaleCount = H.scaleCount ∧ R.freeCount = H.freeCount ∧ R.ordinaryCount = H.ordinaryCount ∧
      HEq R.signature H.signature ∧ HEq R.point H.point ∧ HEq R.coordinates H.coordinates ∧
      R.Tag = FlagLift H.signature ∧ HEq R.context X.field := by
    subst R
    exact ⟨hm,hk,hn,hF,hb,hcoords,tag,context⟩
  obtain ⟨rm,rk,rn,rF,rb,rcoords,rtag,rcontext⟩ := rawMetadata raw.packet rawEq
  obtain ⟨g,occ,same,sameOccurrence,read,actual⟩ :=
    exact_atoms_of_metadata hm hk hn hF hb hcoords tag fields f w real realizes
  have original (R : TerminalRawPacketData T) (eq : R = compiled.toRawData)
      (N₀ : ScalarNormalizationSourceData R R.raw_source) :
      ∃ fixed : Joint.FixedFrameSquare R.coordinates N₀.normalization.scalar A.polynomial,
        HEq fixed.expression f ∧ HEq fixed.atom_occurrences w ∧
        HEq fixed.atoms (fun i => (rawFrame.atomic i).core) := by
    subst R
    obtain ⟨fixed,expression,occurrences,atoms⟩ := Joint.exists_fixedFrameSquare_of_constructed_source
      compiled.toRawData N₀ rawFrame.atomic A.polynomial compiled.recipe g occ read actual
    exact ⟨fixed,(heq_of_eq expression).trans same,occurrences.trans sameOccurrence,heq_of_eq atoms⟩
  obtain ⟨fixed₀,expression,occurrences,atoms⟩ := original raw.packet rawEq N
  let restriction := N.recipe.squares.realization.actual.restriction
  obtain ⟨old,field,flag,frame,room,atlas⟩ :=
    exact_scalar_on_original_frame rm rk rn rF rb rcoords rtag rcontext N.normalization.scalar_flag frame
      restriction.real_subset restriction.backgroundAtlas.symm
  obtain ⟨fixed,fixedExpr,fixedAtoms,fixedOccurrence,_,_⟩ :=
    exact_frame_square_of_metadata rm rk rn rF rb rcoords rtag field fixed₀
  have members := core_family_on_original_chart hm hk hn hF hb tag fields
  have atomEq := eq_of_heq ((fixedAtoms.trans atoms).trans members)
  have expressionEq := eq_of_heq (fixedExpr.trans expression)
  have scalar := D.scalar.trans field
  have points := anchors.trans (reference_tail_of_chart_metadata rm rk rn rF rb rcoords s)
  obtain ⟨V,regime,atReference⟩ := regime_of_scalar_metadata D.system.anchors H.coordinates s
    (D.scaleCount.trans rm) (D.freeCount.trans rk) (D.ordinaryCount.trans rn)
    (D.signature.trans rF) (D.point.trans rb) (D.tag.trans rtag) scalar points
  exact ⟨old,V,fixed,scalar,regime,atReference,flag,frame,atlas,
    fun i => room.trans (Y i).input_room,fun i => (congrFun atomEq i).symm,expressionEq,fixedOccurrence.trans occurrences⟩

#print axioms fixed_square_on_original_tail

end Hilbert16.TerminalAtlas.RootAdapter
