import Hilbert16.CleanRoom.Calculus.RootWindowFrameData
import Hilbert16.CleanRoom.Calculus.SelectedOldMemberFrameClasses
/-! # A jet bound for the root's window service -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : RealFlagCoordinates F n b} {K : PacketCore (FlagLift F) F n b} {K₀ : PacketCore Tag F n₀ b₀}

/-- A fixed bound of the orders at the root pays every working class at
one number of reading jets. Both the ordinary room and the admissible
angles can be fixed in advance.
Source: `02-flags.tex:352–364,581–634`; `04-calculus.tex:46–77,199–202,795–855`. -/
theorem RootFrame.windowServicesAndBackgrounds_upToOrders (h : RootFrame C K) (anchors : PacketRegimeWitness K₀) :
    ∃ (near : Set (ComplexSpace n)) (depth : RayDepth K), RealNeighbourhood K near ∧
      (∀ J, WindowBackgroundsIn K near J) ∧
      ∀ power : ℝ, 2 ≤ power → power ≤ 4 → ∀ T : ℕ, ∀ R : PacketRequest m n k b,
        R.jetOrder ≤ T → R.taylorOrder ≤ T →
        WindowServesRoomsWith K (RootFrame.rootMark F) 7 power near depth (9 + T + T) R := by
  obtain ⟨near, depth, real, backgrounds, windows⟩ := h.windowServicesAndBackgrounds anchors
  refine ⟨near, depth, real, backgrounds, fun power low high T R jet taylor => ?_⟩
  obtain ⟨lead, lead0, serve⟩ := windows power low high R
  refine ⟨lead, lead0, fun W same angles => ?_⟩
  obtain ⟨side, paid⟩ := serve W same angles
  exact ⟨side, paid.raiseJets (by omega)⟩

end Hilbert16.CleanRoom
