import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.RequestRooms.AngularRooms
/-! # The finite jet orders of a window frame

The tests use the given strips and hence stay inside their prescribed
compact box. We can change the request items and ordinary domain,
keeping the numerical orders and the same served paths.
Source: `04-calculus.tex:34–77,199–241,704–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k order n₁ jets : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power side lead : ℝ}
  {near area : Set (ComplexSpace n)} {depth : RayDepth C} {b₁ : Space n₁} {R : PacketRequest m n₁ k b₁}
  {ι : Type} {A : ControlledPacketTests F b₁ R ι} {X : WindowFrameTrials C area order A}
  {W : PacketRequest m n k b}

def frameProfile (template W : PacketRequest m n k b) : PacketRequest m n k b :=
  { template with
    minimumSideWeight := W.minimumSideWeight
    minimumSideWeight_positive := W.minimumSideWeight_positive
    maximumJoinEpsilon := W.maximumJoinEpsilon
    maximumJoinEpsilon_positive := W.maximumJoinEpsilon_positive
    jetOrder := W.jetOrder
    taylorOrder := W.taylorOrder
    backstep := W.backstep
    backstep_positive := W.backstep_positive }

variable {template : PacketRequest m n k b}

def WindowFrameServing.actualFor (S : WindowFrameServing C mark power (frameProfile template W) X)
    (inside : X.box ⊆ W.ordinary.larger) : ControlledPacketTests F b W ι :=
  { S.actual with test := fun i =>
    { S.actual.test i with
      full_ordinary_range := fun sign j z mem _ => by
        have here := ((S.actual.test i).room_ordinary_range mem).1
        refine ⟨here, inside ?_⟩
        rw [S.ordinary i, X.tests.test_domain] at here
        rw [S.ordinary i, X.tests.test_value]
        exact X.range i here } }

def WindowFrameServing.forRequest (S : WindowFrameServing C mark power (frameProfile template W) X)
    (inside : X.box ⊆ W.ordinary.larger) : WindowFrameServing C mark power W X where
  actual := S.actualFor inside
  free_log := S.free_log
  anchor := S.anchor
  marks := S.marks
  free_reference := S.free_reference
  joins := S.joins
  side_power := S.side_power
  buffers := S.buffers
  ordinary := S.ordinary
  started := S.started
  before := S.before
  references := S.references
  logarithm_eq := S.logarithm_eq
  rate_eq := S.rate_eq
  usable := S.usable
  clear := S.clear
  threshold_rateGap := S.threshold_rateGap
  ready := S.ready
  angular := S.angular
  taylor := S.taylor
  seed i := { S.seed i with }
  lifts := S.lifts
  real_lift := S.real_lift
  growth := S.growth
  growth_pos := S.growth_pos
  grows := S.grows

theorem JointGrowth.WindowServesRoomsAt.forRequest
    (h : WindowServesRoomsAt C mark order power near depth jets (frameProfile template W) side lead)
    (room : near ⊆ template.ordinary.larger) :
    WindowServesRoomsAt C mark order power near depth jets W side lead := by
  intro l c Q κ family weight joins jet taylor angular explicit inner less powers window X fits box starts
  obtain ⟨far, common, D, pos, serve⟩ :=
    h family weight joins jet taylor angular explicit inner less powers X fits (fits.trans room) starts
  refine ⟨far, common, D, pos, fun I pick ready => ?_⟩
  obtain ⟨S, bounds, paths, exactStart⟩ := serve I pick ready
  exact ⟨S.forRequest box, ⟨bounds.weight, bounds.buffer, bounds.positive, bounds.first⟩, paths, exactStart⟩

#print axioms WindowFrameServing.forRequest
#print axioms JointGrowth.WindowServesRoomsAt.forRequest

end Hilbert16.CleanRoom
