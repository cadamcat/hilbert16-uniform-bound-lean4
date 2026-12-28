import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.CenteredChainPromotion
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFloor
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # The complete physical numerical promotion

The chosen scalar expansion specifies the whole ambient width
and the actual residual before consuming its last ordinary input.
The same numerical chain supplies its unit coefficients and
terminal index. Source: `05-elimination.tex:103–155,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan.ChainShape
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I : Endpoint source} {R : FloorPlan I} (h : ChainShape R)

private theorem affine_width_cast {d n n' m k : ℕ} (same : n' = n)
    (γ : Space m) (strict : 0 < exponentOfCoordinates m γ) (c : ℝ) (v : Space n) :
    HEq (⟨γ,strict,.logUnit c (v ∘ Fin.cast same)⟩ : Width d n' m k)
      (⟨γ,strict,.logUnit c v⟩ : Width d n m k) := by
  subst n'
  rfl

/-- The selected physical promotion uses the exact original
width, including its whole affine logarithmic unit. -/
theorem physicalPromotion_width (positive : 0 < I.n) (dim : l+1 = R.extension.ordinaryCount)
    (sign : Bool) :
    HEq ((h.physicalPromotion positive dim sign).width (d := I.d+1)) R.width := by
  obtain ⟨c,v,rem,const,coeff⟩ := h.physicalPromotion_remainder positive dim sign
  unfold Promotion.width FloorPlan.width
  rw [const,coeff,rem]
  exact affine_width_cast dim R.exponent R.strict c v

/-- The free terminal of the physical promotion is the terminal
of the original numerical chain. -/
theorem physicalPromotion_free_terminal (positive : 0 < I.n) (dim : l+1 = R.extension.ordinaryCount)
    (sign : Bool) {j : Fin R.extension.freeCount}
    (eq : (h.physicalPromotion positive dim sign).residual = .free j) : h.last = some j := by
  change (match e : h.residual with
    | .free i => (Residual.free i : Residual l R.extension.freeCount)
    | .bounded i => Residual.bounded ⟨i.val,ordinaryFresh_before_transverse positive dim
        (h.ordinaryFresh i (h.bounded_terminal sign i e))⟩) = _ at eq
  split at eq
  · rename_i a ha
    obtain rfl := Residual.free.inj eq
    exact h.free_terminal sign a ha
  · cases eq

/-- The bounded terminal is the same centered ordinary variable
as the original numerical residual, with only the final
transverse coordinate excluded from its index type. -/
theorem physicalPromotion_bounded_terminal (positive : 0 < I.n) (dim : l+1 = R.extension.ordinaryCount)
    (sign : Bool) {j : Fin l}
    (eq : (h.physicalPromotion positive dim sign).residual = .bounded j) :
    h.ordinary = some (Fin.cast dim j.castSucc) := by
  change (match e : h.residual with
    | .free i => (Residual.free i : Residual l R.extension.freeCount)
    | .bounded i => Residual.bounded ⟨i.val,ordinaryFresh_before_transverse positive dim
        (h.ordinaryFresh i (h.bounded_terminal sign i e))⟩) = _ at eq
  split at eq
  · cases eq
  · rename_i a ha
    have read := congrArg Fin.val (Residual.bounded.inj eq)
    have actual : a = Fin.cast dim j.castSucc := Fin.ext read
    rw [← actual]
    exact h.bounded_terminal sign a ha

#print axioms physicalPromotion_width
#print axioms physicalPromotion_free_terminal
#print axioms physicalPromotion_bounded_terminal

end Hilbert16.CleanRoom.FloorPlan.ChainShape
