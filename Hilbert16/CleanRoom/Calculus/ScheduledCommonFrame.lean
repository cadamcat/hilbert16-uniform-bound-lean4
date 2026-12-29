import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
/-! # The fixed geometry of the chart induction

Fix the ray depth, the angular ceilings and the ordinary neighborhood
with the chart. The number of jets can then depend on the requested
orders. The same geometry serves every smaller side power and every
restriction of the real packet on that chart.
Source: `03-separation.tex:91–112,132–147,191–205`,
`04-calculus.tex:34–77,223–231,795–869,927–939`. -/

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

end JointGrowth

end Hilbert16.CleanRoom
