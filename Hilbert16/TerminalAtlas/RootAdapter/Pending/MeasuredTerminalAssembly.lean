import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.Calculus.InitialChartTraceList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptMember
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Scalar
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.MappedAtoms
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ExactAssemblyTail
import Hilbert16.TerminalAtlas.RootAdapter.Pending.IndexedNativeSquare
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredPreparedStart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeAtomRecipes
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativePreparedStart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeTerminalRoute
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReplayedFrameSquare
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedMappedRecipe
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayBounds
import Hilbert16.TerminalModels.Pending.TerminalRecipe.AtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarAssemblyRecipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
/-! # The measured initial record of a bounded terminal assembly -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom
open Hilbert16.LocalElimination Hilbert16.OneRateLayers Hilbert16.RawPackets
open Hilbert16.RawPacketCovers Hilbert16.TerminalModels.TerminalRecipe
open Hilbert16.CleanRoom.Refinement Hilbert16.CleanRoom.Joint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.TerminalAtlas.InitialChartData

/-- A literal whole-field identity transports the prepared initial record and its anchor tail. -/
theorem measuredStart_on_same_tail
    {m₁ m₂ n₁ n₂ k₁ k₂ : ℕ} {F₁ : FlagSignature m₁ k₁} {F₂ : FlagSignature m₂ k₂}
    {b₁ : Space n₁} {b₂ : Space n₂} {Tag : Type}
    {P : RealPacketField Tag F₁ n₁ b₁} {Q : RealPacketField (FlagLift F₂) F₂ n₂ b₂}
    {B : PacketRegimeWitness P.core} {V : PacketRegimeWitness Q.core}
    (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
    (hF : HEq F₁ F₂) (hb : HEq b₁ b₂) (tag : Tag = FlagLift F₂)
    (field : HEq P Q) (regime : HEq B V) (positive : P.Positive) (laws : UniformRootLaws P.core)
    (start : Q.Positive → UniformRootLaws Q.core → HasPreparedNativeStartWith Q V (measuredStartLists F₂ b₂).receipt) :
    HasPreparedNativeStartWith P B (measuredStartLists F₁ b₁).receipt := by
  subst hm hk hn tag
  have signature := eq_of_heq hF
  have point := eq_of_heq hb
  subst signature point
  have same := eq_of_heq field
  subst Q
  have sameRegime := eq_of_heq regime
  subst V
  exact start positive laws

variable {a n m extra : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
  {A : TerminalAtomicPresentation T} {H : AtomicFrameChart A}

/-- The selected bounded-clock terminal scalar starts over the
constant chart retained by its mapped atom construction. The native
record at the output is kept on the scalar of the same selected tail.
Source: `04-calculus.tex:95–127,185–241,662–673`;
`11-counting.tex:838–879`. -/
theorem measuredStart_bounded
    (small : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary)
    (N : ScalarNormalizationSourceData (chartFramedAtomSelection H small).toRawData.packet
      (chartFramedAtomSelection H small).toRawData.packet.raw_source)
    (D : ScalarAssemblyRecipeData (chartFramedAtomSelection H small).toRawData.packet N.normalization)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (anchors : HEq D.system.anchors.point (fun q => H.coordinates.reference (s q)))
    (positive : D.system.scalar.Positive) (laws : UniformRootLaws D.system.scalar.core)
    (contextForward : RootForwardFreeRoom (chartFramedAtomSelection H small).context.field.core) :
    HasPreparedNativeStartWith D.system.scalar D.system.anchors (measuredStartLists _ _).receipt := by
  let selected := chartFramedAtomSelection H small
  have sources i := (chartFramedAtomSelectionWithSources H small).property i
  choose f w recipes using fun i => exists_selectedMappedRecipe H.coordinates (sources i)
  let recipe := fun i => (recipes i).some
  have real i := (recipe i).realizes selected.context.flag
  let compiled := constructAtomicRawCompilation selected.packet
  obtain ⟨fixed, expression, _, _⟩ :=
    exists_fixedFrameSquare_of_constructed_source selected.toRawData.packet N
      (fun i => (selected.atom i).field) A.polynomial compiled.recipe f w
      (fun i => (real i).1) (fun i => (real i).2)
  obtain ⟨B,regime,points⟩ := regime_of_scalar_metadata D.system.anchors H.coordinates s
    D.scaleCount D.freeCount D.ordinaryCount D.signature D.point D.tag D.scalar anchors
  apply measuredStart_on_same_tail D.scaleCount D.freeCount D.ordinaryCount D.signature D.point D.tag
    D.scalar regime positive laws
  intro pos oldLaws
  let hm := (H.signature.freeNode H.retainedFree).pos
  let E := selected.context.extension
  let L := initialChartCore H.coordinates hm E H.roomFree H.roomFree_open H.roomFree_subset
  have context : selected.context.field.core = L := rfl
  have onChart : RootFrame H.coordinates L := ⟨rfl,E,flagChartRegular E,HEq.rfl,HEq.rfl,fun _ _ => HEq.rfl⟩
  obtain ⟨_,A₀,_⟩ := initialChartTrace_regime hm H.roomFree_open H.roomFree_subset (E := E)
    (H.covered.mono fun _ h => h.2)
  obtain ⟨chart, near, measured⟩ := measuredSweptList_initialChart onChart A₀
  have list : (measuredStartLists _ _).law L (fun _ : Fin 1 => FrameAtom.context L) :=
    ⟨chart, near, 0, measured⟩
  have restriction : PacketRestriction L N.normalization.scalar.core :=
    context ▸ N.recipe.squares.realization.actual.restriction
  have impossible j : False := fixed.read_primitive (fun _ => False) (fun i address =>
    (recipe i).noPrimitiveLeaves.false (congrFun expression i ▸ address)) j
  exact nativeRoutePreparedStartWith_on_commonFrame (measuredStartLists _ _) pos oldLaws N.normalization.scalar_flag s strict points
    onChart (context ▸ contextForward) (fun _ _ => rfl) restriction.backgroundAtlas.symm
    restriction.background.symm restriction.logarithm.symm restriction.lift.symm
    (fun _ => FrameAtom.context L) list (fun _ => Subset.rfl) _ fixed.weights fixed.occurrence
    fixed.realizes fixed.reads (fun j => (impossible j).elim) (fun j => (impossible j).elim)

#print axioms measuredStart_on_same_tail
#print axioms measuredStart_bounded

end Hilbert16.TerminalAtlas.RootAdapter
