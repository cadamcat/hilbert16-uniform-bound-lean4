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
import Hilbert16.CleanRoom.Calculus.RootWindowFrameData
import Hilbert16.CleanRoom.Calculus.SelectedOldMemberFrameClasses
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
/-! # A jet bound for the root's window service -/

set_option autoImplicit false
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

/-- An initial chart supplies the same bounded-order frame service as
the selected solved slots at every permitted side power. Source: `02-flags.tex:352–364,581–634`;
`04-calculus.tex:42–77,199–202,795–869`. -/
theorem RootFrame.exists_preparedWindowFrameOrders_on_rootChart_forPowers {V : ServedChart K}
    (root : RootFrame C V.chart) (marks : V.mark = RootFrame.rootMark F)
    (identifies : V.order = 7) (powerFit : V.power ≤ 4) (anchors : PacketRegimeWitness K₀) :
    ∃ (ray : RayDepth V.chart) (cap : ℕ → Fin m → ℝ), (∀ B j, 0 < cap B j) ∧
      ∀ B : ℕ, ∃ (near : Set (ComplexSpace n)) (jets : ℕ),
        IsOpen near ∧ Blueprint.complexify b ∈ near ∧
        ∀ p : ℝ, 2 < p → p ≤ V.power → ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ B → Q.taylorOrder ≤ B →
          (∀ j, Q.maximumJoinEpsilon j ≤ cap B j) →
          WindowServesRoomsWith V.chart V.mark V.order p near ray jets Q := by
  obtain ⟨near, depth, room, _, serve⟩ := root.windowServicesAndBackgrounds_upToOrders anchors
  rw [marks, identifies]
  refine ⟨depth, fun _ _ => 1, fun _ _ => one_pos, fun B => ?_⟩
  exact ⟨near, 9 + B + B, room.opened, room.contains,
    fun p positive below Q jet taylor _ => serve p positive.le (below.trans powerFit) B Q jet taylor⟩

/-- An initial chart supplies the same bounded-order frame service as
the selected solved slots. Source: `02-flags.tex:352–364,581–634`;
`04-calculus.tex:42–77,199–202,795–869`. -/
theorem RootFrame.exists_preparedWindowFrameOrders_on_rootChart {V : ServedChart K}
    (root : RootFrame C V.chart) (marks : V.mark = RootFrame.rootMark F)
    (identifies : V.order = 7) (powerFit : V.power ≤ 4) (anchors : PacketRegimeWitness K₀) :
    ∃ (ray : RayDepth V.chart) (cap : ℕ → Fin m → ℝ), (∀ B j, 0 < cap B j) ∧
      ∀ B : ℕ, ∃ (near : Set (ComplexSpace n)) (jets : ℕ),
        IsOpen near ∧ Blueprint.complexify b ∈ near ∧
        ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ B → Q.taylorOrder ≤ B →
          (∀ j, Q.maximumJoinEpsilon j ≤ cap B j) →
          WindowServesRoomsWith V.chart V.mark V.order V.power near ray jets Q := by
  obtain ⟨depth, cap, positive, serve⟩ :=
    RootFrame.exists_preparedWindowFrameOrders_on_rootChart_forPowers root marks identifies powerFit anchors
  refine ⟨depth, cap, positive, fun B => ?_⟩
  obtain ⟨near, jets, opened, germ, atPower⟩ := serve B
  exact ⟨near, jets, opened, germ, atPower V.power V.room le_rfl⟩

#print axioms RootFrame.exists_preparedWindowFrameOrders_on_rootChart_forPowers
#print axioms RootFrame.exists_preparedWindowFrameOrders_on_rootChart
#print axioms RootFrame.windowServicesAndBackgrounds_upToOrders

end Hilbert16.CleanRoom
