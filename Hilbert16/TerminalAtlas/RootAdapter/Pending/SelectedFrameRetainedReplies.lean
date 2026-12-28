import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryPlannedSeeds
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketSources
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ContextualChartSupply
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedResponsePath
/-! # Continuation from the retained replies of a chart packet

For each admitted family select the response together with its actual
start restriction, bounds and chart backgrounds. The resulting datum
uses the original plan, histories and growth constants.
Source: `03-separation.tex:91–112,142–147`, `04-calculus.tex:46–77,95–109,663–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.OneRateLayers
open Hilbert16.RawPackets Hilbert16.InversePackets.DatumEstimates

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {input : PrimitiveFlagMap model C} {word : List (Fin a)}
  {E : FlagChartExtension C} {V : Set (Space k)}

/-- Choose retained responses for the continuation of the literal frame
datum with its fixed plans and admitted families. -/
theorem selected_frame_path_of_retained_replies (Q : ChartFramePacket input word E V)
    (admission : ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (Q.data.plan R).working ι),
      Q.data.familyRooms R ι A ↔ ∀ i, ChartTestRooms E (A.test i))
    (retained : RetainedChartFrameCohortResponses Q.regular Q.core Q.data.plan Q.data.familyRooms
      Q.data.uniform_forward_anchors.growthBound)
    (copies : ∀ sign α, let g := Q.core.raw sign α
      ∀ (tag : FlagLift F) (r : g.Representative), ∃ q : g.Representative,
        g.tag q = tag ∧ g.domain q = g.domain r ∧ g.value q = g.value r) :
    Nonempty (RoomComplexPathSupply Q.core Q.data) := by
  have replies (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (Q.data.plan R).working ι)
      (covers : A.Covers (Q.data.plan R).comparisons) (room : Q.data.familyRooms R ι A)
      (seed : ∀ i, PacketFlagEvaluation Q.core (A.test i)) :
      ∃ O : FlagPacketResponse A seed, PlannedCuts (Q.data.plan R) O ∧
        (∀ L : PacketRequest m n k b, L.GrowthExtension R →
          PacketLabelGrowth O.family O.evaluation L (Q.data.uniform_forward_anchors.growthBound L)) ∧
        (∃ start anchor : ι → ℝ, ∀ i,
          PacketTestStartRestriction (A.test i) (O.family.test i) (start i) (anchor i)) ∧
        O.CoversSeedWindow ∧ (∀ i, ChartTestRooms E (O.family.test i)) ∧
        (∀ i, ChartFrameBackgroundEvaluation E Q.regular (O.evaluation i)) ∧ O.KeepsJoins := by
    obtain ⟨H,threshold,coverage⟩ := Q.family_coverage R A ((admission R ι A).mp room)
    obtain ⟨O,start,anchor,restriction,window,cut,backgroundCut,growth,inside,background,_,_,keeps⟩ :=
      retained.2.2 Empty (fun _ => Q.core) R ι A covers room seed H threshold coverage
        (fun i => i.elim)
    exact ⟨O,⟨cut,backgroundCut⟩,growth,⟨start,anchor,restriction⟩,window,inside,background,keeps⟩
  let D : PacketData Q.core := { Q.data with
    planned_response := fun R ι A covers room seed => (replies R ι A covers room seed).choose
    planned_transition := fun R ι A covers room seed => (replies R ι A covers room seed).choose_spec.1.1
    planned_background := fun R ι A covers room seed => (replies R ι A covers room seed).choose_spec.1.2
    planned_growth := fun R ι A covers room seed => (replies R ι A covers room seed).choose_spec.2.1 }
  let Q' : ChartFramePacket input word E V :=
    { Q with
      data := D
      planned_keeps := fun R ι A covers room seed =>
        (replies R ι A covers room seed).choose_spec.2.2.2.2.2.2 }
  have restriction : PlannedResponseStartRestrictions D :=
    fun R ι A covers room seed => (replies R ι A covers room seed).choose_spec.2.2.1
  have planned : ChartFramePlannedResponse Q'.regular D (fun _ : Empty => Q.core) := by
    intro R ι A covers room seed
    obtain ⟨window,inside,background,_⟩ := (replies R ι A covers room seed).choose_spec.2.2.2
    exact ⟨window,inside,background,fun i => i.elim⟩
  exact RoomComplexPathSupply.of_same_controls (D := D) (E := Q.data) rfl rfl HEq.rfl rfl
    (chartFramePacket_contextualPathSupply Q' admission restriction planned copies).val

#print axioms selected_frame_path_of_retained_replies

end Hilbert16.CleanRoom
