import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.RequestRooms.AngularRooms
/-! # Window frame service at the items of a selected member

The frame tests use the common numerical controls and ordinary box.
The requests of individual members can put different labels and uses
in that box.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,223–241,795–817`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
  {power : ℝ} {near U : Set (ComplexSpace n)} {order jets : ℕ} {depth : RayDepth K}
  {side lead : ℝ} {W I : PacketRequest m n k b}
  {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
  {A : ControlledPacketTests F b₁ R₁ ι} {X : WindowFrameTrials K U order A}

/-- Read the same served paths and strips at the frame's common request. -/
def _root_.Hilbert16.CleanRoom.WindowFrameServing.removeItems (S : WindowFrameServing K mark power (W.withItems I) X) :
    WindowFrameServing K mark power W X where
  actual := S.actual.withItems W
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

/-- Frame service on a selected member request supplies the same
geometry on the underlying list controls. -/
theorem WindowServesRoomsAt.removeItems
    (serve : WindowServesRoomsAt K mark order power near depth jets (W.withItems I) side lead) :
    WindowServesRoomsAt K mark order power near depth jets W side lead := by
  intro n₁ b₁ R₁ ι A sides angles jet tay rooms explicit inner innerPower powers U X nearFit wideFit start
  obtain ⟨H, common, D, positive, actual⟩ :=
    serve A sides angles jet tay rooms explicit inner innerPower powers X nearFit wideFit start
  refine ⟨H, common, D, positive, fun κ index each => ?_⟩
  obtain ⟨S, bounds, saved, starts⟩ := actual κ index each
  exact ⟨S.removeItems, ⟨bounds.weight, bounds.buffer, bounds.positive, bounds.first⟩, saved, starts⟩

#print axioms WindowServesRoomsAt.removeItems

end Hilbert16.CleanRoom.JointGrowth
