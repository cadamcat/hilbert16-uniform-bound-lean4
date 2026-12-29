import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.MemberControls
/-! # Tests on a geometry of solved determinations

A free path, an ordinary test and an angular geometry of the path whose rooms the test reaches inside the larger box
of a request form a test of the request, with its working anchor at the prescribed backstep after the start of the
geometry. Source: `04-calculus.tex:36–77,705–711,747–786`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The test of a request over a path, an ordinary test and a geometry of the path, with its working anchor at the
backstep after the start of the geometry. Source: `04-calculus.tex:36–77`. -/
def geometryTest (W : PacketRequest m n k b) (path : FreePath F) (O : OrdinaryTest n b W.jetOrder)
    (G : AngularGeometry path) (anchor : path.anchor ≤ G.commonStart + W.backstep)
    (order : W.jetOrder + W.taylorOrder ≤ G.jetOrder) (weight : W.minimumSideWeight ≤ G.sideWeight)
    (epsilon : ∀ j, G.epsilon j ≤ W.maximumJoinEpsilon j)
    (range : ∀ sign j z, z ∈ (G.room sign j).domain → z ∈ O.domain ∧ O.value z ∈ W.ordinary.larger)
    (start : O.start ≤ G.commonStart) : PacketTest F n b W where
  path := path
  ordinary := O
  workingAnchor := G.commonStart + W.backstep
  working_anchor_after_tuning := anchor
  geometry := G
  geometry_order := order
  side_weight_guard := weight
  join_epsilon_guard := epsilon
  full_ordinary_range := fun sign j z hz _ => range sign j z hz
  backstep_room := by rw [add_sub_cancel_right]; exact start
  path_backstep := by rw [add_sub_cancel_right]; exact G.path_start
  geometry_backstep := by rw [add_sub_cancel_right]

section

variable {W : PacketRequest m n k b} {path : FreePath F} {O : OrdinaryTest n b W.jetOrder} {G : AngularGeometry path}
  {anchor : path.anchor ≤ G.commonStart + W.backstep} {order : W.jetOrder + W.taylorOrder ≤ G.jetOrder}
  {weight : W.minimumSideWeight ≤ G.sideWeight} {epsilon : ∀ j, G.epsilon j ≤ W.maximumJoinEpsilon j}
  {range : ∀ sign j z, z ∈ (G.room sign j).domain → z ∈ O.domain ∧ O.value z ∈ W.ordinary.larger}
  {start : O.start ≤ G.commonStart}

end

end Hilbert16.CleanRoom
