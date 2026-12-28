import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.RootWindowOrderBound
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomCompatibility
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawLocalWindowLift
/-! # The fixed geometry of the chart induction

Fix the ray depth, the angular ceilings and the ordinary neighborhood
with the chart. The number of jets can then depend on the requested
orders. The same geometry serves every smaller side power and every
restriction of the real packet on that chart.
Source: `03-separation.tex:91–112,132–147,191–205`,
`04-calculus.tex:34–77,223–231,795–869,927–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}

namespace JointGrowth

theorem CommonFrameRooms.windows (fixed : CommonFrameRooms V near) : ChartWindowService V := by
  obtain ⟨real, bg, ray, cap, pos, through⟩ := fixed
  refine ⟨fun J => ⟨near, real, bg J⟩, ray, fun _ => cap, fun _ => pos, fun B => ?_⟩
  obtain ⟨jets, serve⟩ := through B
  exact ⟨near, jets, real, serve⟩

theorem CommonFrameRooms.one (fixed : CommonFrameRooms V near) : OneCeilingRooms V near := by
  obtain ⟨_, _, ray, cap, pos, through⟩ := fixed
  refine ⟨ray, cap, pos, fun B => ?_⟩
  obtain ⟨jets, serve⟩ := through B
  exact ⟨jets, fun p low high Q jet taylor angles => (serve p low high Q jet taylor angles).servesRoomsWith⟩

theorem CommonFrameRooms.service (fixed : CommonFrameRooms V near) : RoomService V near :=
  ⟨fixed.1, fun J => (fixed.2.1 J).slowBackgroundsIn, fixed.one⟩

theorem CommonFrameRooms.atPower (fixed : CommonFrameRooms V near)
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power) : CommonFrameRooms (V.atPower p low high) near := by
  obtain ⟨real, bg, ray, cap, pos, through⟩ := fixed
  refine ⟨real, bg, ray, cap, pos, fun B => ?_⟩
  obtain ⟨jets, serve⟩ := through B
  exact ⟨jets, fun r lt le => serve r lt (le.trans high)⟩

theorem CommonFrameRooms.restrict (fixed : CommonFrameRooms V near)
    {D : PacketCore Tag F n b} (cut : PacketRestriction C D) : CommonFrameRooms (V.restrict cut) near :=
  fixed

theorem CommonFrameRooms.mono (fixed : CommonFrameRooms V near)
    {U : Set (ComplexSpace n)} (opened : IsOpen U) (centre : Blueprint.complexify b ∈ U)
    (sub : U ⊆ near) : CommonFrameRooms V U := by
  obtain ⟨real, bg, ray, cap, pos, through⟩ := fixed
  refine ⟨⟨opened, centre, fun x hx => real.real x (sub hx)⟩,
    fun J => (bg J).on_subset sub, ray, cap, pos, fun B => ?_⟩
  obtain ⟨jets, serve⟩ := through B
  refine ⟨jets, fun r lt le Q jet taylor angle => ?_⟩
  obtain ⟨lead, lead0, ready⟩ := serve r lt le Q jet taylor angle
  refine ⟨lead, lead0, fun W same angles => ?_⟩
  obtain ⟨side, paid⟩ := ready W same angles
  exact ⟨side, paid.raiseLead le_rfl sub⟩

end JointGrowth

theorem RootFrame.commonFrameRooms {D : RealFlagCoordinates F n b} {K : PacketCore (FlagLift F) F n b}
    {W : ServedChart K} {K₀ : PacketCore Tag F n₀ b₀}
    (root : RootFrame D W.chart) (marks : W.mark = RootFrame.rootMark F)
    (identifies : W.order = 7) (powerFit : W.power ≤ 4) (anchors : PacketRegimeWitness K₀) :
    ∃ U, CommonFrameRooms W U := by
  obtain ⟨U, ray, real, bg, read⟩ := root.windowServicesAndBackgrounds_upToOrders anchors
  refine ⟨U, real, bg, ray, fun _ => 1, fun _ => one_pos, fun B => ⟨9 + B + B, ?_⟩⟩
  intro p low high Q jet taylor _
  rw [marks, identifies]
  exact read p low.le (high.trans powerFit) B Q jet taylor

#print axioms RootFrame.commonFrameRooms
#print axioms CommonFrameRooms.windows
#print axioms CommonFrameRooms.service
#print axioms CommonFrameRooms.mono

end Hilbert16.CleanRoom
