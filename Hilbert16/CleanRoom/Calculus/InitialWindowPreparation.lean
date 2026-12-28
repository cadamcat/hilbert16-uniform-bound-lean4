import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.RootWideFrame
import Hilbert16.CleanRoom.Calculus.RootWindowFrameData
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowBoundedOrders
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawLocalWindowLift
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
/-! # Bounded first-answer lifts on the initial chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.CleanRoom.JointGrowth

variable {T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {coordinates : RealFlagCoordinates F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {K : PacketCore (FlagLift F) F n b} {V : ServedChart K}

/-- The root chart supplies the bounded point lift in the ordinary box of
the actual selected answer. The common neighbourhood comes from the
root window service and its bounded real background estimates.
Source: `02-flags.tex:288–407,581–697`; `03-separation.tex:91–112,142–172`;
`04-calculus.tex:46–77,141–158,223–241,695–817`. -/
theorem RootFrame.windowPreparation_onChart (frame : RootFrame coordinates V.chart)
    (mark : V.mark = RootFrame.rootMark F) (order : V.order = 7) (power : V.power ≤ 4)
    (anchors : PacketRegimeWitness C₀) :
    ∃ near : Set (ComplexSpace n), RealNeighbourhood V.chart near ∧ WindowBackgroundsIn V.chart near V.order ∧
      ∀ (growth : PacketRequest m n k b → ℝ) (P : OwnAnswers V growth) (a : P.answers.Answer),
        let W := P.answers.working a
        W.ordinary.larger ⊆ near → 10 ≤ W.taylorOrder → WindowTrackedLiftThrough P W.ordinary.larger a := by
  obtain ⟨near, _, realRoom, backgrounds, window⟩ := frame.windowServicesAndBackgrounds anchors
  have bounded := backgrounds V.order
  refine ⟨near, realRoom, bounded, fun growth P a within taylor => ?_⟩
  let W := P.answers.working a
  obtain ⟨lead, lead0, serves⟩ := window V.power V.room.le power W
  obtain ⟨side, paid⟩ := serves W (PacketRequest.SameBeforeCeiling.refl W) (fun _ => le_rfl)
  rw [← mark, ← order] at paid
  exact windowTrackedLiftThrough_of_localFrameService P a anchors
    paid lead0 bounded within realRoom taylor

/-- The initial list and the bounded window estimates can use the same
served chart and ordinary room. The window service supplies its own depth
and augments the requested jet orders.
Source: `02-flags.tex:352–364,581–634`; `04-calculus.tex:46–77,141–158,223–241,663–694,795–855`. -/
theorem RootFrame.roomService_withWindows (frame : RootFrame coordinates K)
    (anchors : PacketRegimeWitness C₀) :
    ∃ (V : ServedChart K) (near : Set (ComplexSpace n)),
      RoomService V near ∧ OneCeilingRooms V near ∧
      ((∀ sign α t t' y, SameGermAt (K.raw sign α) t t' y) →
        ∀ chart : FamilyCarrier K, ReadsAtMarks chart V.mark K) ∧
      WindowBackgroundsIn V.chart near V.order ∧
      ∃ depth : RayDepth V.chart, ∀ Q : PacketRequest m n k b,
        WindowServesRoomsWith V.chart V.mark V.order V.power near depth (9 + Q.jetOrder + Q.taylorOrder) Q := by
  obtain ⟨V, firstRoom, service, one, root, mark, order, power, read⟩ :=
    frame.roomService_frame anchors
  obtain ⟨windowRoom, depth, real, backgrounds, windows⟩ :=
    root.windowServicesAndBackgrounds anchors
  let near := firstRoom ∩ windowRoom
  have opened : IsOpen near := service.neighbourhood.opened.inter real.opened
  have germ : complexify b ∈ near := ⟨service.neighbourhood.contains, real.contains⟩
  refine ⟨V, near, service.mono opened germ inter_subset_left, one.mono inter_subset_left, read,
    (backgrounds V.order).on_subset inter_subset_right, depth, fun Q => ?_⟩
  obtain ⟨lead, lead0, serve⟩ := windows V.power V.room.le power.le Q
  refine ⟨lead, lead0, fun W same angles => ?_⟩
  obtain ⟨side, paid⟩ := serve W same angles
  rw [← eq_of_heq mark, ← order] at paid
  exact ⟨side, paid.raiseLead le_rfl inter_subset_right⟩

/-- The chart chosen by the initial window preparation supplies fixed
reading orders for bounded requests in the same ordinary room.
Source: `02-flags.tex:352–364,581–634`; `04-calculus.tex:42–77,199–202,223–241,795–869`. -/
theorem RootFrame.roomService_withBoundedWindows (frame : RootFrame coordinates K)
    (anchors : PacketRegimeWitness C₀) :
    ∃ (V : ServedChart K) (near : Set (ComplexSpace n)),
      RoomService V near ∧ OneCeilingRooms V near ∧
      ((∀ sign α t t' y, SameGermAt (K.raw sign α) t t' y) →
        ∀ chart : FamilyCarrier K, ReadsAtMarks chart V.mark K) ∧
      WindowBackgroundsIn V.chart near V.order ∧
      ∃ depth : RayDepth V.chart, ∀ B : ℕ, ∀ Q : PacketRequest m n k b,
        Q.jetOrder ≤ B → Q.taylorOrder ≤ B →
        WindowServesRoomsWith V.chart V.mark V.order V.power near depth (9 + B + B) Q := by
  obtain ⟨V, near, service, one, reads, backgrounds, depth, windows⟩ :=
    frame.roomService_withWindows anchors
  refine ⟨V, near, service, one, reads, backgrounds, depth, fun B Q hj ht => ?_⟩
  exact (windows Q).restrict_room_raise_jets subset_rfl (by omega)

#print axioms RootFrame.roomService_withBoundedWindows
#print axioms RootFrame.windowPreparation_onChart
#print axioms RootFrame.roomService_withWindows

end Hilbert16.CleanRoom
