import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.FreeRecovery
import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.ExactChartPullback
import Hilbert16.CleanRoom.Tools.JointLawLiveFormation
import Hilbert16.CleanRoom.Tools.LocalExactZeroRoute
import Hilbert16.CleanRoom.Tools.OrphanServedLists
import Hilbert16.CleanRoom.Tools.RawAngular
import Hilbert16.LocalElimination.Source.TerminalScalarParent
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.FieldPropertyTransport
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.Scalar
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.RootAdapter.JointInput
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRouteStart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeTerminalStart
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicScalarCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarAssemblyRecipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
/-! # The exact zero chart from the recorded terminal start

The terminal recipe supplies the record and retests of the scalar used
by the route. An exact zero chart of this scalar gives one of the
stored scalar by the anchored identity on the common room.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:618–626,687–705,1098–1125`,
`11-counting.tex:838–925`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement.HasRecordedStart

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}

/-- The chosen recorded scalar on the original anchor tail. -/
def selectedField (start : HasRecordedStart P A) : RealPacketField (FlagLift F) F n b :=
  start.choose

/-- The selected scalar's regime. -/
def selectedRegime (start : HasRecordedStart P A) : PacketRegimeWitness start.selectedField.core :=
  start.choose_spec.choose

/-- The certificate of that same selected scalar. -/
def selectedSource (start : HasRecordedStart P A) : RootCertificate start.selectedField start.selectedRegime :=
  start.choose_spec.choose_spec.choose

end Hilbert16.CleanRoom.Refinement.HasRecordedStart

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.Refinement Hilbert16.CleanRoom.InductionCases Hilbert16.CleanRoom.StackCases
open Hilbert16.LocalElimination Hilbert16.TerminalModels.TerminalRecipe

/-- The inputs of the formula calculus still used by the route at its
selected source. -/
structure RemainingRouteInputs {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} (source : RootCertificate P A) : Prop where
  formation : ∀ {Tag' : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d + 1) → RealPacketField Tag' G N c} {V : PacketRegimeWitness (Y 0).core},
    RawStack source.prepared.prepared Y V → PacketFormula.OtherFormation Y V
  servedLists : ∀ {Tag' : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {u : Space q}
    {Y : Fin (d + 1) → RealPacketField Tag' G (N + q) (Fin.append c u)}
    {V : PacketRegimeWitness (Y 0).core} (H : StageHistory source.prepared.prepared Y V), H.ServedLists
  solves : SolvesEverySquare
  rawServed : RawServedLists source.prepared.prepared
  raw : RawAngular source.prepared.prepared

/-- The record and retests of the selected start pay the root premises
of the exact chart route. -/
theorem local_exact_zero_chart_of_recordedStart
    {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core)
    (zeros : ∀ q, P.value (A.point q) = 0) (start : HasRecordedStart P A)
    (laws : RemainingRouteInputs start.selectedSource) :
    Nonempty (ExactZeroChart P A) := by
  let X := start.selectedField
  let B := start.selectedRegime
  let source := start.selectedSource
  obtain ⟨pos,record,retests,room,value,scale,shift,tail⟩ := start.choose_spec.choose_spec.choose_spec
  have zeroX q : X.value (B.point q) = 0 := by
    calc
      X.value (B.point q) = P.value (B.point q) := value (B.admissible q)
      _ = P.value (A.point (q + shift)) := congrArg P.value (tail q)
      _ = 0 := zeros (q + shift)
  obtain ⟨chart⟩ := local_exact_zero_chart_of_route X pos B source zeroX record retests
    laws.formation laws.servedLists laws.solves laws.rawServed laws.raw
  exact ⟨ExactZeroChart.ofStart room value scale shift tail chart⟩

variable {a n m extra : ℕ} {Sys : OpenSystem a n m} {G : OpenSystem.Generated Sys extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
  {A : Hilbert16.RawPacketCovers.TerminalAtomicPresentation T}
  {H : Hilbert16.RawPackets.AtomicFrameChart A}
  {zero : ∀ q, sequence q ∈ G.zeros}
  {rawData : Hilbert16.TerminalAtlas.ChartFramedRawData T}
  {N : ScalarNormalizationSourceData rawData.packet rawData.packet.raw_source}

/-- A terminal assembly produces its recorded start from the selected
normalization and the forward library sources. -/
theorem terminalRecipe_hasRecordedStart
    (candidate : Hilbert16.TerminalAtlas.RootAdapter.Candidate H zero rawData N)
    (room : H.roomFree = H.coordinates.freeDomain)
    (D : ScalarAssemblyRecipeData rawData.packet N.normalization)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (anchors : HEq D.system.anchors.point (fun q => rawData.packet.coordinates.reference (s q)))
    (uniform : UniformDatumLaw N.normalization.scalar.core)
    (forward : ∀ j, Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources (T.call j).primitive.library) :
    HasRecordedStart D.system.scalar D.system.anchors := by
  let HasDatum : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n},
      RealPacketField Tag F n b → Prop :=
    fun P => UniformDatumLaw P.core
  have laws : UniformRootLaws D.system.scalar.core :=
    ⟨terminalCommonScalar_forwardFreeRoom (rawData.constructCommonSystem ⟨N, D⟩) candidate.1,
      Hilbert16.RawPackets.realPacketField_property_of_metadata (@HasDatum)
        D.scaleCount D.freeCount D.ordinaryCount D.signature D.point D.tag D.scalar uniform⟩
  exact candidate.hasRecordedStart room D s strict anchors D.system.scalar_positive laws forward

/-- The selected terminal assembly supplies the two root-record
premises of the exact chart route. -/
theorem local_exact_zero_chart_of_terminal_recipe
    (candidate : Hilbert16.TerminalAtlas.RootAdapter.Candidate H zero rawData N)
    (room : H.roomFree = H.coordinates.freeDomain)
    (D : ScalarAssemblyRecipeData rawData.packet N.normalization)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (anchors : HEq D.system.anchors.point (fun q => rawData.packet.coordinates.reference (s q)))
    (uniform : UniformDatumLaw N.normalization.scalar.core)
    (forward : ∀ j, Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (laws : RemainingRouteInputs (terminalRecipe_hasRecordedStart candidate room D s strict anchors uniform forward).selectedSource) :
    Nonempty (ExactZeroChart D.system.scalar D.system.anchors) :=
  local_exact_zero_chart_of_recordedStart D.system.scalar D.system.anchors (D.system.anchors_zero zero)
    (terminalRecipe_hasRecordedStart candidate room D s strict anchors uniform forward) laws

#print axioms local_exact_zero_chart_of_recordedStart
#print axioms terminalRecipe_hasRecordedStart
#print axioms local_exact_zero_chart_of_terminal_recipe

end Hilbert16.CleanRoom.Route
