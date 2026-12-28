import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.CenteredChainPromotion
import Hilbert16.CleanRoom.Tools.PromotionFinalRowRegimes
import Hilbert16.CleanRoom.Tools.PromotionPhysicalChainData
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFloor
import Hilbert16.CleanRoom.Tools.PromotionSensitivityAssembly
import Hilbert16.CleanRoom.Tools.ResidualGraphOrder
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The chain coefficients and row tests of the physical promotion

The numerical chain determines the terminal index, the exact
first unit coefficient and every ordinary row derivative. These
properties are read in the ambient physical chart before the
transverse coordinate is consumed. Source: `05-elimination.tex:103–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan.ChainShape
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G H : Endpoint source} {R : FloorPlan G} (h : ChainShape R)
  (positive : 0 < G.n) (dim : l+1 = R.extension.ordinaryCount) (sg : Bool)

/-- The selected free residual is an actually fresh free input. -/
theorem physical_free_fresh {j : Fin R.extension.freeCount}
    (eq : (h.physicalPromotion positive dim sg).residual = .free j) : j ∉ range R.free := by
  have fresh := (h.graph.1 j).mpr (h.physicalPromotion_free_terminal positive dim sg eq)
  rintro ⟨i,rfl⟩
  exact fresh ⟨G.F.freeNode i,R.preserves i⟩

/-- A direct bounded residual has unit-modulus affine coefficient. -/
theorem physical_bounded_direct {j : Fin l}
    (eq : (h.physicalPromotion positive dim sg).residual = .bounded j)
    (empty : (residualNodes R.extension.signature (range R.extension.oldNode)).card = 0) :
    |(h.physicalPromotion positive dim sg).remainder j.castSucc| = 1 := by
  have ord := h.physicalPromotion_bounded_terminal positive dim sg eq
  let j' := Fin.cast dim j.castSucc
  have old := h.bounded_direct sg j' (h.residual_bounded ord) empty
  simp only [promotion, Fin.snoc_castSucc] at old
  simpa only [physicalPromotion, Function.comp_apply, j'] using old

/-- No additional affine coefficient competes with the bounded
residual's nonempty logarithmic chain. -/
theorem physical_bounded_indirect {j : Fin l}
    (nonempty : 0 < (residualNodes R.extension.signature (range R.extension.oldNode)).card) :
    (h.physicalPromotion positive dim sg).remainder j.castSucc = 0 := by
  let j' := Fin.cast dim j.castSucc
  have old := h.bounded_indirect sg j' nonempty
  simp only [promotion, Fin.snoc_castSucc] at old
  simpa only [physicalPromotion, Function.comp_apply, j'] using old

#print axioms physical_free_fresh
#print axioms physical_bounded_direct
#print axioms physical_bounded_indirect

end Hilbert16.CleanRoom.FloorPlan.ChainShape
