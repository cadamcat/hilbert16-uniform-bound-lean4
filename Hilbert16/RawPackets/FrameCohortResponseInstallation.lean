import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryPlannedSeeds
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
/-! # Cohort evaluations on the installed packet response

The chart and member witnesses belong to the response stored in the selected
packet data. Forgetting that identity gives the original planned-seed clause.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,90–158`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}
  {core : PacketCore (FlagLift F) F n b} {β : Type}

/-- Chart and cohort evaluations of the literal response installed in the data.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,90–158`. -/
abbrev FrameCohortPlannedResponse (hE : FlagChartRegular E) (D : PacketData core)
    (member : β → PacketCore (FlagLift F) F n b) : Prop :=
  ChartFramePlannedResponse hE D member

/-- The installed-response witnesses supply planned seeds on the same family.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,90–158`. -/
theorem FrameCohortPlannedResponse.plannedSeeds {hE : FlagChartRegular E}
    {D : PacketData core} {member : β → PacketCore (FlagLift F) F n b}
    (h : FrameCohortPlannedResponse hE D member) : FrameCohortPlannedSeeds hE D member := by
  intro R ι T hT hr seed
  exact ⟨D.planned_response R ι T hT hr seed, (h R ι T hT hr seed).2⟩

/-- Keep the witnesses through the explicit response factory's plan, room and
response identities. Source: `04-calculus.tex:46–77,90–158`. -/
theorem frameCohortPlannedResponse_of_installed
    (hE : FlagChartRegular E) (D : PacketData core)
    (member : β → PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R)
    (rooms : ∀ (R : PacketRequest m n k b) (ι : Type),
      ControlledPacketTests F b (plan R).working ι → Prop)
    (response : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (plan R).working ι),
      T.Covers (plan R).comparisons → rooms R ι T →
      ∀ seed : ∀ i, PacketFlagEvaluation core (T.test i), FlagPacketResponse T seed)
    (hplan : D.plan = plan) (hrooms : HEq D.familyRooms rooms)
    (hresponse : HEq D.planned_response response)
    (hspec : ∀ R ι T hT hr seed,
      (response R ι T hT hr seed).CoversSeedWindow ∧
      (∀ i, ChartTestRooms E ((response R ι T hT hr seed).family.test i)) ∧
      (∀ i, ChartFrameBackgroundEvaluation E hE ((response R ι T hT hr seed).evaluation i)) ∧
      ∀ c : β, ∃ evaluation : ∀ i,
          PacketEvaluation (member c) ((response R ι T hT hr seed).family.test i),
        (∀ i, ChartFrameBackgroundEvaluation E hE (evaluation i)) ∧
          ∀ i sign j, (evaluation i).lift sign j =
            ((response R ι T hT hr seed).evaluation i).lift sign j) :
    FrameCohortPlannedResponse hE D member := by
  subst plan
  have hr : D.familyRooms = rooms := eq_of_heq hrooms
  subst rooms
  have hresp : D.planned_response = response := eq_of_heq hresponse
  subst response
  exact hspec

end Hilbert16.RawPackets
