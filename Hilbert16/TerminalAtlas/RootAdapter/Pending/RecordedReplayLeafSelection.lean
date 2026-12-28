import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OrdinaryPacketPackages.Pending.CommonChartExtensionComplex
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalAtlas.RootAdapter.Leaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.TracedLeafRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.WeightedReplay
/-! # Selecting the chart packet of a primitive replay

A replay dispersal and the selected library have the same array on the
retained free slice. Restrict its trace into a ball where the unused
transitions are identities. This retains the library table of the old
occurrence and prepares the inputs of a polynomial retest.
Source: `04-calculus.tex:95–122,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.PacketCalculus Hilbert16.RawPackets
open Hilbert16.TerminalAtlas.RootAdapter Joint JointGrowth

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {input : PrimitiveFlagMap model C} {replay : PrimitiveFlagMap model D} {word : List (Fin a)}
  {old : PacketCore (FlagLift F) F n b}

/-- The selected room, native trace and four fields of the occurrence on that
room. The trace supplies the native inputs for recording the selected core.
The outer ordinary room lets the finite recipe keep its other germs on the
same chart. -/
def SelectedPrimitiveLeafRetest (w : PrimitiveOccurrence model input word)
    (old : PacketCore (FlagLift F) F n b) (free : Fin k ↪o Fin S.freeCount)
    (replay : PrimitiveFlagMap model D) : Prop :=
  ∀ (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain C.domain)
    (scales : ∀ x ∈ D.domain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    (arguments : replay.arguments = input.arguments ∘ project S free)
    (sliced : PrimitiveRooms.slice D free (fun _ => 1) D.freeDomain)
    {O : Set (ComplexSpace S.ordinaryCount)} (openO : IsOpen O)
    (center : complexify S.flag.ordinaryLimit ∈ O),
    ∃ (ρ : ℝ) (E : FlagChartExtension D) (V : Set (Space S.freeCount)) (Q : ChartFramePacket replay word E V)
      (E₀ : FlagChartExtension D) (array : PairedArray S.scaleCount S.ordinaryCount S.flag.ordinaryLimit)
      (X : ChartDispersal replay word array E₀),
      0 < ρ ∧ Metric.ball (complexify S.flag.ordinaryLimit) ρ ⊆ O ∧
      E.domain ⊆ Metric.ball (complexify S.flag.ordinaryLimit) ρ ∧
      PrimitiveRooms.slice D free (fun _ => 1) V ∧ ConcreteChartDispersalOrigin X ∧
      Nonempty (ChartFrameCohortPlanTrace X Q) ∧
      ∀ (joint : ListedJoint) (record : Recorded Q.core (fun _ : Fin 1 => Q.core)),
        ∃ U : ChartFramePacket replay word E V, U.core = Q.core ∧
        let w' := PrimitiveOccurrence.full w.table U
        rebuild D S.oldNode free S.retainedOrdinary (project S free) (project S free) (fun _ _ => none)
          (.primitive model input word) old w Q.core ⟨.primitive model replay word, w'⟩ ∧
        Terminal S old.toPacketAtlas Q.core.toPacketAtlas ∧ w'.Realizes Q.core ∧
        RawUnused S.oldNode Q.core.coefficientFamily (Metric.ball (complexify S.flag.ordinaryLimit) ρ)

/-- On the retained slice the chosen replay has the selected library's
array. The trace reads that array on the core of its actual chart packet. -/
theorem selectedReplay_table_entry
    {E E₀ : FlagChartExtension D} {V : Set (Space S.freeCount)}
    {array : PairedArray S.scaleCount S.ordinaryCount S.flag.ordinaryLimit}
    {X : ChartDispersal replay word array E₀} {Q : ChartFramePacket replay word E V}
    (trace : ChartFrameCohortPlanTrace X Q) (rooms : DispersalRooms free X)
    (library : RetestablePrimitiveLibrary model) (source : PrimitiveLibraryForwardPlanSources library)
    (w : PrimitiveOccurrence model input word) (oldTable : w.table = table library)
    (arguments : replay.arguments = input.arguments ∘ project S free)
    (sliced : PrimitiveRooms.slice D free (fun _ => 1) D.freeDomain) :
    Q.core.tree.array =
      w.table S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit D replay word := by
  obtain ⟨_, _, canonical⟩ :=
    (source S.scaleCount S.ordinaryCount S.freeCount S.signature S.flag.ordinaryLimit
      D replay word).rooms (passive_of_projected arguments)
  have arrayQ : Q.core.tree.array = array := by
    rw [trace.core]
    exact trace.shrink.jet.tree_array
  rw [oldTable, arrayQ]
  exact rooms.array_unique canonical sliced

/-- Use the chosen source of the primitive replay on its retained slice. -/
theorem PrimitiveReplay.select_leaf
    (nativeReplay : PrimitiveReplay input word) (library : RetestablePrimitiveLibrary model)
    (source : PrimitiveLibraryForwardPlanSources library)
    (w : PrimitiveOccurrence model input word) (oldReal : w.Realizes old)
    (oldTable : w.table = table library) :
    SelectedPrimitiveLeafRetest (S := S) w old free replay := by
  intro eligible maps scales sub strict references arguments sliced O openO center
  obtain ⟨array, E₀, X, rooms, seams, U, openU, memU, raw⟩ :=
    nativeReplay eligible maps scales sub strict references replay arguments
  obtain ⟨ρ, positive, ball⟩ := Metric.isOpen_iff.mp (openO.inter openU) _ ⟨center, memU⟩
  obtain ⟨E, inside, _, small⟩ :=
    flagChartExtension_inside_finite_complex (fun _ : Unit => E₀)
      (fun _ => Metric.ball (complexify S.flag.ordinaryLimit) ρ)
      (fun _ => Metric.isOpen_ball) (fun _ => Metric.mem_ball_self positive)
      D.ordinary_open D.ordinary_contains
  obtain ⟨Q, _, _, _, _, ⟨trace⟩⟩ :=
    rooms.trace E (inside ()) X.freeDomain X.freeDomain_open subset_rfl X.reference_free
  have entry := selectedReplay_table_entry trace rooms library source w oldTable arguments sliced
  refine ⟨ρ, E, X.freeDomain, Q, E₀, array, X, positive, ball.trans inter_subset_left, small (),
    rooms.slice sliced, rooms.origin, ⟨trace⟩, ?_⟩
  intro joint record
  exact primitiveLeafRetest_of_selected_trace trace rooms.origin joint record w oldReal eligible maps scales sub strict
    references arguments entry (fun W _ Ev => seams W Ev) (raw.mono (ball.trans inter_subset_right))

#print axioms selectedReplay_table_entry
#print axioms PrimitiveReplay.select_leaf

end Hilbert16.CleanRoom.Refinement
