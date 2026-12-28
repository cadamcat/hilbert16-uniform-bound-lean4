import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Room service on trials slow after their starts -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order : ℕ}
  {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
  {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}

/-- The same trial is slow on the windows about the reference anchors. -/
private def FrameTrials.anchorWindow (X : FrameTrials K near order A) :
    WindowFrameTrials K near order A where
  tests := X.tests
  box := X.box
  box_compact := X.box_compact
  box_near := X.box_near
  range := X.range
  sign := X.sign
  band := X.band
  point := X.point
  usable := X.usable
  upward := X.upward
  start := X.start
  start_before := X.start_before
  start_after := X.start_after
  tests_started := X.tests_started
  slow := X.slow.slowAbout _
  real_room := X.real_room
  background_jets := X.background_jets

private theorem FrameTrials.LeadsBy.anchorWindow {X : FrameTrials K near order A}
    {far : RateThreshold m} {step : ℝ} {i : ι} (h : X.LeadsBy far step i) :
    X.anchorWindow.LeadsBy far step i :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.slowAbout _, h.2.2.2.2⟩

private theorem FrameTrials.ServedWith.anchorWindow {X : FrameTrials K near order A}
    {far : RateThreshold m} {lead : ℝ} {i : ι} (h : X.ServedWith far lead i) :
    X.anchorWindow.ServedWith far lead i := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with direct | ⟨step, long, ready⟩
  · exact Or.inl direct
  · exact Or.inr ⟨step, long, ready.anchorWindow⟩

namespace JointGrowth

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power side lead : ℝ}
  {depth : RayDepth K} {jets : ℕ} {W : PacketRequest m n k b}

/-- At the same fitted request, anchor-window service serves trials slow
after their starts. The actual tests, growth and lifts are preserved.
Source: `04-calculus.tex:46–77,199–202,223–241,795–855`. -/
theorem WindowServesRoomsAt.servesRoomsAt
    (service : WindowServesRoomsAt K mark order power near depth jets W side lead) :
    ServesRoomsAt K mark order power near depth jets W side lead := by
  intro n₁ b₁ R₁ ι A weight angles hj ht angular explicit inner low powers near' X fit ordinary cut
  obtain ⟨far, common, D, positive, serve⟩ :=
    service A weight angles hj ht angular explicit inner low powers X.anchorWindow fit ordinary cut
  refine ⟨far, common, D, positive, fun κ index paid => ?_⟩
  obtain ⟨S, bounds, start, exactStart⟩ := serve κ index fun a => (paid a).anchorWindow
  let T : FrameServing K mark power W (X.reindex index) :=
    { actual := S.actual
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
      ready := S.ready
      angular := S.angular
      taylor := S.taylor
      seed := S.seed
      lifts := S.lifts
      real_lift := S.real_lift
      growth := S.growth
      growth_pos := S.growth_pos
      grows := S.grows }
  exact ⟨T, ⟨bounds.weight, bounds.buffer, bounds.positive, bounds.first⟩, start,
    fun step long a ready => exactStart step long a ready.anchorWindow⟩

/-- All the requests in the same angle-capped class keep the reserved lead. -/
theorem WindowServesRoomsWith.servesRoomsWith
    (service : WindowServesRoomsWith K mark order power near depth jets W) :
    ServesRoomsWith K mark order power near depth jets W := by
  obtain ⟨lead, nonnegative, serve⟩ := service
  refine ⟨lead, nonnegative, fun Q same cap => ?_⟩
  obtain ⟨side, paid⟩ := serve Q same cap
  exact ⟨side, paid.servesRoomsAt⟩

/-- Anchor-window background bounds apply on the same room to strips slow
after their starts. Source: `04-calculus.tex:46–57,663–694`. -/
theorem WindowBackgroundsIn.slowBackgroundsIn {J : ℕ}
    (service : WindowBackgroundsIn K near J) : SlowBackgroundsIn K near J := by
  obtain ⟨jets, serve⟩ := service
  refine ⟨jets, ?_⟩
  intro n₁ b₁ R₁ ι A hj ht tuned O box compact fit range slow
  exact serve A hj ht tuned O box compact fit range (slow.slowAbout _)

#print axioms WindowServesRoomsAt.servesRoomsAt
#print axioms WindowServesRoomsWith.servesRoomsWith
#print axioms WindowBackgroundsIn.slowBackgroundsIn

end JointGrowth
end Hilbert16.CleanRoom
