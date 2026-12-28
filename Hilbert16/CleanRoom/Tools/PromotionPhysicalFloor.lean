import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PromotionPadding
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.CenteredChainPromotion
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # A normalized promotion chosen at the physical reference

The numerical expansion is made with the actual physical transverse
coordinate still present. The new bounded residual, if present, is
in the passive added block before that coordinate. The ambient
logarithmic remainder is the entire affine remainder of this
expansion. Source: `05-elimination.tex:103–117,138–155,388–401,
838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan.ChainShape

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I : Endpoint source} {R : FloorPlan I} (h : ChainShape R)

/-- A new bounded coordinate lies before each retained ordinary
coordinate. In a physical chart it cannot be the last transverse
coordinate. -/
theorem ordinaryFresh_before_transverse (positive : 0 < I.n)
    (dim : l+1 = R.extension.ordinaryCount) {j : Fin R.extension.ordinaryCount}
    (fresh : j ∉ range R.extension.retainedOrdinary) : j.val < l := by
  have below : j.val < R.extension.ordinaryCount - I.n := by
    by_contra! hlarge
    have bound : I.n ≤ R.extension.ordinaryCount := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective R.extension.retainedOrdinary R.extension.retainedOrdinary.injective
    let i : Fin I.n := ⟨j.val - (R.extension.ordinaryCount - I.n),by have := j.isLt; omega⟩
    apply fresh
    refine ⟨i,Fin.ext ?_⟩
    rw [R.retained]
    change R.extension.ordinaryCount-I.n+(j.val-(R.extension.ordinaryCount-I.n)) = j.val
    omega
  omega

/-- The selected chain in a flag expanded at the physical reference
specifies the ambient promotion, using the full affine remainder
on that chart. -/
def physicalPromotion (positive : 0 < I.n) (dim : l+1 = R.extension.ordinaryCount)
    (sign : Bool) : Promotion l R.extension.scaleCount R.extension.freeCount where
  exponent := R.exponent
  strict := R.strict
  sign := sign
  constant := R.remainder.map Prod.fst |>.getD 0
  remainder := (R.remainder.map Prod.snd |>.getD 0) ∘ Fin.cast dim
  residual := match eq : h.residual with
    | .free j => .free j
    | .bounded j => .bounded ⟨j.val,ordinaryFresh_before_transverse positive dim
        (h.ordinaryFresh j (h.bounded_terminal sign j eq))⟩

/-- The physical choice uses precisely the same numerical exponent
and all the ordinary coefficients of the original expansion. -/
theorem physicalPromotion_remainder (positive : 0 < I.n) (dim : l+1 = R.extension.ordinaryCount)
    (sign : Bool) :
    ∃ c v, R.remainder = some (c,v) ∧ (h.physicalPromotion positive dim sign).constant = c ∧
      (h.physicalPromotion positive dim sign).remainder = v ∘ Fin.cast dim := by
  rcases h.scalar with ⟨_,j,c,_,eq⟩ | ⟨_,_,_,_,eq⟩
  · exact ⟨c,Pi.single j 1,eq,by simp [physicalPromotion,eq],by simp [physicalPromotion,eq]⟩
  · exact ⟨0,0,eq,by simp [physicalPromotion,eq],by simp [physicalPromotion,eq]⟩

/-- Each reference value uses the actual physical-coordinate affine
remainder, after reindexing the coefficients to the promotion type. -/
theorem physicalPromotion_value (positive : 0 < I.n) (dim : l+1 = R.extension.ordinaryCount)
    (sign : Bool) (a : ℕ) :
    let p := h.physicalPromotion positive dim sign
    R.value a = Real.exp (-(p.constant + ∑ j : Fin (l+1), p.remainder j *
      R.extension.flag.ordinary a (Fin.cast dim j))) *
      Real.exp (-(∑ i, p.exponent i * R.extension.flag.sequence.scale a i)) := by
  intro p
  obtain ⟨c,v,eq,hc,hv⟩ := h.physicalPromotion_remainder positive dim sign
  have sum : (∑ j : Fin (l+1), p.remainder j * R.extension.flag.ordinary a (Fin.cast dim j)) =
      ∑ j : Fin R.extension.ordinaryCount, v j * R.extension.flag.ordinary a j := by
    rw [hv]
    exact Fintype.sum_equiv (finCongr dim) _ _ (fun j => rfl)
  change R.unit a * Real.exp (-(∑ i, R.exponent i * R.extension.flag.sequence.scale a i)) = _
  rw [hc,sum]
  simp [FloorPlan.unit,eq,p,physicalPromotion]

#print axioms ordinaryFresh_before_transverse
#print axioms physicalPromotion_remainder
#print axioms physicalPromotion_value

end Hilbert16.CleanRoom.FloorPlan.ChainShape
