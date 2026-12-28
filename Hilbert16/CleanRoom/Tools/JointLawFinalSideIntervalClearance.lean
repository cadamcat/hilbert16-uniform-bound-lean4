import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.JointLawFinalSideBarrierSlope
import Hilbert16.CleanRoom.Tools.JointLawFinalSideFromBarrierDrop
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
/-! # Clearance on the last band's side interval -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagContours
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

/-- Half of the earlier side width pays the vertical comparison on the
final band. There is room for the later side interval if its width fits
the other half. The two determinations are read only at points belonging
to both rooms.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:91–112,142–147,191–205. -/
theorem finalSideInterval_below_earlier_upper_of_comparison
    (old : AngularGeometry P) (new : AngularGeometry Q) (sign : Bool) (j : Fin m)
    (final : j.val + 1 = m) (u : ℝ)
    (earlier : (old.room sign j).start < u) (later : (new.room sign j).start < u)
    (edge : (new.room sign j).lower u < (old.room sign j).side u)
    (width : 2 * (new.room sign j).sideWidth u ≤ (old.room sign j).sideWidth u)
    (comparison : ∀ y, (old.room sign j).side u ≤ y →
      atHeight sign u y ∈ (old.room sign j).domain → atHeight sign u y ∈ (new.room sign j).domain →
      ((new.determination sign j).barrier j new.sideWeight new.sidePower (atHeight sign u y)).re ≤
        ((old.determination sign j).barrier j old.sideWeight old.sidePower (atHeight sign u y)).re)
    (small : old.error.value u ≤ 1 / 100) (error : old.error.value u + new.error.value u ≤ 2)
    (large : 11 ≤ P.referenceLog j u) (cosine : old.epsilon j / P.rate j u ≤ 1 / 2)
    (payment : 2 ≤ (Real.exp (P.referenceLog j u - 1) * P.rate j u / 8) * ((old.room sign j).sideWidth u / 2)) :
    (new.room sign j).side u + (new.room sign j).sideWidth u < (old.room sign j).upper u := by
  let B := old.room sign j
  let y := B.side u + B.sideWidth u / 2
  let D := Real.exp (P.referenceLog j u - 1) * P.rate j u / 8
  have pos := B.side_positive u earlier
  have order := B.ordered u earlier
  have above : B.side u ≤ y := by dsimp [y]; linarith
  have within : atHeight sign u y ∈ B.domain := by
    have h := (ec_atHeight_mem_band_iff B u (B.side u)).mp (ec_side_height_mem_band B earlier)
    exact (ec_atHeight_mem_band_iff B u y).mpr ⟨earlier, h.2.1.trans_le above, by dsimp [y]; linarith [order.2.2]⟩
  have drop := finalBarrierDrop_above_side old sign j final u y earlier small large cosine above within
  have difference : y - B.side u = B.sideWidth u / 2 := by dsimp [y]; ring
  have budget : old.error.value u + new.error.value u ≤ D * (y - B.side u) :=
    difference.symm ▸ error.trans payment
  have inward := finalSide_le_of_comparedBarrierDrop old new sign j u y D earlier later
    (edge.trans_le above) (comparison y above within) drop budget
  change (new.room sign j).side u + (new.room sign j).sideWidth u < B.upper u
  dsimp [y] at inward
  linarith [order.2.2]

#print axioms finalSideInterval_below_earlier_upper_of_comparison
end Hilbert16.CleanRoom.JointGrowth
