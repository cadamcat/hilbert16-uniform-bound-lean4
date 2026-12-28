import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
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
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.Calculus.InitialChartTraceList
import Hilbert16.CleanRoom.Calculus.StartCertificate
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.LocalElimination.Source.TerminalScalarParent
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.FieldPropertyTransport
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.Scalar
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.RootAdapter.JointInput
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FixedFrameOccurrenceMetadata
import Hilbert16.TerminalAtlas.RootAdapter.Pending.IndexedNativeSquare
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredLibrary
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredOriginalList
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredPreparedStart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredTerminalAssembly
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativePreparedStart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeTerminalRoute
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReplayedFrameSquare
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicScalarCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarAssemblyRecipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
/-! # The measured initial record on the common chart of all terminal calls -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom
open Hilbert16.LocalElimination Hilbert16.OneRateLayers Hilbert16.RawPackets
open Hilbert16.RawPacketCovers Hilbert16.TerminalModels.TerminalRecipe
open Hilbert16.CleanRoom.Refinement Hilbert16.CleanRoom.Joint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.TerminalAtlas.InitialChartData

variable {a n m extra : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
  {A : TerminalAtomicPresentation T} {H : AtomicFrameChart A}

/-- The large-frame terminal scalar has a prepared start on the
common chart of its exact native operands. The working labels and
orders of the finite library determine the precision before choosing
the angles. Source: `04-calculus.tex:34–77,95–127,223–241`. -/
theorem LargeFrame.hasMeasuredNativeStart
    {raw : ChartFramedRawData T} (large : LargeFrame H raw)
    (N : ScalarNormalizationSourceData raw.packet raw.packet.raw_source)
    (D : ScalarAssemblyRecipeData raw.packet N.normalization)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (anchors : HEq D.system.anchors.point (fun q => raw.packet.coordinates.reference (s q)))
    (frame : RootFrame raw.packet.coordinates N.normalization.scalar.core)
    (positive : D.system.scalar.Positive) (laws : UniformRootLaws D.system.scalar.core)
    (contextForward : RootForwardFreeRoom raw.packet.context.core)
    (forward : ∀ j, PrimitiveLibraryForwardPlanSources (T.call j).primitive.library) :
    HasPreparedNativeStartWith D.system.scalar D.system.anchors (measuredStartLists _ _).receipt := by
  obtain ⟨X,P,sources,old,V,fixed,field,regime,points,flag,restriction,copyForward,_,address⟩ :=
    large.exists_indexedNativeSquare N D s anchors frame forward
  obtain ⟨_,_,compiled,_,_,_,rawEq,_,hm,hk,hn,hF,hb,_,tag,_,_⟩ := large.exists_original_sources
  have rawMetadata : raw.packet.scaleCount = H.scaleCount ∧ raw.packet.freeCount = H.freeCount ∧
      raw.packet.ordinaryCount = H.ordinaryCount ∧ HEq raw.packet.signature H.signature ∧
      HEq raw.packet.point H.point ∧ raw.packet.Tag = FlagLift H.signature := by
    rw [rawEq]
    exact ⟨hm,hk,hn,hF,hb,tag⟩
  obtain ⟨rm,rk,rn,rF,rb,rt⟩ := rawMetadata
  apply measuredStart_on_same_tail (D.scaleCount.trans rm) (D.freeCount.trans rk) (D.ordinaryCount.trans rn)
    (D.signature.trans rF) (D.point.trans rb) (D.tag.trans rt) field regime positive laws
  intro pos oldLaws
  let hm : 0 < H.scaleCount := (Nat.zero_le _).trans_lt X.packet.core.firstBand.isLt
  have opened : IsOpen X.freeRoom := X.packet.freeDomain_frame ▸ X.packet.core.freeDomain_open
  have free : X.freeRoom ⊆ H.coordinates.freeDomain :=
    X.packet.freeDomain_frame ▸ free_subset_of_fieldFlag X.flag
  let L := initialChartCore H.coordinates hm X.extension X.freeRoom opened free
  let Q := initialChartAtom hm opened free X.packet
  have forwardL : RootForwardFreeRoom L := RootForwardFreeRoom.of_freeDomain_eq Q.freeDomain_frame.symm (copyForward contextForward)
  have tail : ∀ᶠ q in atTop, packetFreeInput (H.coordinates.reference q) ∈ X.freeRoom :=
    X.packet.reference_covered.mono fun _ h => X.packet.freeDomain_frame ▸ ((X.packet.core.real_domain_product _).1 h).2
  let : Finite P.Index := P.finite
  let : Fintype P.Index := Fintype.ofFinite P.Index
  let enum := Fintype.equivFin P.Index
  obtain ⟨Z,slot,list,room,core⟩ :=
    measuredListed_originalCalls hm opened free (fun i => sources.original (enum.symm i)) X.packet.regular tail
  have slots j : ∃ i, (Z i).core = (primitiveLeaf _ old.core fixed.occurrence j).core := by
    obtain ⟨i, atCore⟩ := (address j).2
    have sameIndex : enum.symm (enum i) = i := enum.symm_apply_apply i
    have sameCore := congrArg (fun j => (sources.original j).packet.core) sameIndex
    exact ⟨slot (enum i), (core (enum i)).trans (sameCore.trans atCore)⟩
  have onChart : RootFrame H.coordinates L := ⟨rfl,X.extension,X.packet.regular,HEq.rfl,HEq.rfl,fun _ _ => HEq.rfl⟩
  exact nativeRoutePreparedStartWith_on_commonFrame (measuredStartLists _ _) pos oldLaws flag s strict points onChart forwardL (fun _ _ => rfl)
    (Q.backgroundAtlas_frame.symm.trans restriction.backgroundAtlas.symm)
    (Q.background_frame.symm.trans restriction.background.symm)
    (Q.logarithm_frame.symm.trans restriction.logarithm.symm)
    (Q.realLift_frame.symm.trans restriction.lift.symm)
    Z list (fun i => (room i).symm.le) _ fixed.weights fixed.occurrence fixed.realizes fixed.reads
    slots (fun j => (address j).1)

/-- The selected terminal assembly supplies the prepared start in
either clock case. -/
theorem Candidate.hasMeasuredNativeStart
    {zero : ∀ q, sequence q ∈ G.zeros} {raw : ChartFramedRawData T}
    {N : ScalarNormalizationSourceData raw.packet raw.packet.raw_source}
    (candidate : Candidate H zero raw N) (room : H.roomFree = H.coordinates.freeDomain)
    (D : ScalarAssemblyRecipeData raw.packet N.normalization)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (anchors : HEq D.system.anchors.point (fun q => raw.packet.coordinates.reference (s q)))
    (positive : D.system.scalar.Positive) (laws : UniformRootLaws D.system.scalar.core)
    (forward : ∀ j, PrimitiveLibraryForwardPlanSources (T.call j).primitive.library) :
    HasPreparedNativeStartWith D.system.scalar D.system.anchors (measuredStartLists _ _).receipt := by
  have contextForward := candidate.1
  have frame := (candidate.residuals room).1.of_restriction N.recipe.squares.realization.actual.restriction
  rcases candidate.2.2 with large | ⟨small, chosen, normal⟩
  · exact large.hasMeasuredNativeStart N D s strict anchors frame positive laws contextForward forward
  · subst raw
    obtain rfl := eq_of_heq normal
    exact measuredStart_bounded small _ D s strict anchors positive laws contextForward

#print axioms LargeFrame.hasMeasuredNativeStart
#print axioms Candidate.hasMeasuredNativeStart

end Hilbert16.TerminalAtlas.RootAdapter

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.Refinement Hilbert16.CleanRoom.InductionCases Hilbert16.CleanRoom.StackCases
open Hilbert16.LocalElimination Hilbert16.TerminalModels.TerminalRecipe

variable {a n m extra : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
  {A : Hilbert16.RawPacketCovers.TerminalAtomicPresentation T}
  {H : Hilbert16.RawPackets.AtomicFrameChart A}
  {zero : ∀ q, sequence q ∈ G.zeros}
  {rawData : Hilbert16.TerminalAtlas.ChartFramedRawData T}
  {N : ScalarNormalizationSourceData rawData.packet rawData.packet.raw_source}

/-- A terminal assembly produces its prepared start from the selected
normalization and the forward library sources. -/
theorem terminalRecipe_hasMeasuredNativeStart
    (candidate : Hilbert16.TerminalAtlas.RootAdapter.Candidate H zero rawData N)
    (room : H.roomFree = H.coordinates.freeDomain)
    (D : ScalarAssemblyRecipeData rawData.packet N.normalization)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (anchors : HEq D.system.anchors.point (fun q => rawData.packet.coordinates.reference (s q)))
    (uniform : UniformDatumLaw N.normalization.scalar.core)
    (forward : ∀ j, Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources (T.call j).primitive.library) :
    HasPreparedNativeStartWith D.system.scalar D.system.anchors (measuredStartLists _ _).receipt := by
  let HasDatum : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n},
      RealPacketField Tag F n b → Prop :=
    fun P => UniformDatumLaw P.core
  have laws : UniformRootLaws D.system.scalar.core :=
    ⟨terminalCommonScalar_forwardFreeRoom (rawData.constructCommonSystem ⟨N, D⟩) candidate.1,
      Hilbert16.RawPackets.realPacketField_property_of_metadata (@HasDatum)
        D.scaleCount D.freeCount D.ordinaryCount D.signature D.point D.tag D.scalar uniform⟩
  exact candidate.hasMeasuredNativeStart room D s strict anchors D.system.scalar_positive laws forward

#print axioms terminalRecipe_hasMeasuredNativeStart

end Hilbert16.CleanRoom.Route
