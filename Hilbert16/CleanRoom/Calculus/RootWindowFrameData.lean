import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.RootWindowServed
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawLocalWindowLift
/-! # The initial chart's common ordinary room for bounded window trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : RealFlagCoordinates F n b} {K : PacketCore (FlagLift F) F n b} {K₀ : PacketCore Tag F n₀ b₀}

/-- The initial frame's bounded real-background estimate and its window
service use one ordinary neighbourhood. Its request classes retain their
lead when a backstep is chosen later.
Source: `02-flags.tex:352–364,581–634`; `04-calculus.tex:46–77,223–241,663–694,795–855`. -/
theorem RootFrame.windowServicesAndBackgrounds (h : RootFrame C K) (anchors : PacketRegimeWitness K₀) :
    ∃ (near : Set (ComplexSpace n)) (depth : RayDepth K), RealNeighbourhood K near ∧
      (∀ J, WindowBackgroundsIn K near J) ∧
      ∀ power : ℝ, 2 ≤ power → power ≤ 4 → ∀ R : PacketRequest m n k b,
        WindowServesRoomsWith K (RootFrame.rootMark F) 7 power near depth (9 + R.jetOrder + R.taylorOrder) R := by
  obtain ⟨near₀, room, read⟩ := h.windowBackgrounds_inOneRoom
  obtain ⟨near₁, opened, germ, depth, frames⟩ := h.windowServed_inOneRoomAtPowers anchors
  let near := near₀ ∩ near₁
  have commonRoom : RealNeighbourhood K near :=
    ⟨room.opened.inter opened, ⟨room.contains, germ⟩, fun x hx => room.real x hx.1⟩
  refine ⟨near, depth, commonRoom, fun J => (read J).on_subset inter_subset_left, fun power low high R => ?_⟩
  obtain ⟨lead, lead0, serve⟩ := frames power low high R
  refine ⟨lead, lead0, fun W same angles => ?_⟩
  obtain ⟨side, paid⟩ := serve W same angles
  exact ⟨side, paid.raiseLead le_rfl inter_subset_right⟩

#print axioms RootFrame.windowServicesAndBackgrounds

end Hilbert16.CleanRoom
