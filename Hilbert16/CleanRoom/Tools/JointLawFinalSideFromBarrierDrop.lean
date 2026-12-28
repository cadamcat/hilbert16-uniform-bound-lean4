import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideAtOldContour
/-! # The final side on a shared barrier segment -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FlagContours

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

/-- In the final band the side weight does not change the barrier.
At a tested height above the earlier side, its vertical drop pays the
two barrier approximation errors and places the later side below
that height.
Source: 02-flags.tex:581–630,659–697;
03-separation.tex:91–112,142–147,191–205. -/
theorem finalSide_le_of_comparedBarrierDrop
    (old : AngularGeometry P) (new : AngularGeometry Q) (sign : Bool) (j : Fin m)
    (u y D : ℝ)
    (earlier : (old.room sign j).start < u) (later : (new.room sign j).start < u)
    (edge : (new.room sign j).lower u < y)
    (comparison : atHeight sign u y ∈ (new.room sign j).domain →
      ((new.determination sign j).barrier j new.sideWeight new.sidePower (atHeight sign u y)).re ≤
        ((old.determination sign j).barrier j old.sideWeight old.sidePower (atHeight sign u y)).re)
    (drop : ((old.determination sign j).barrier j old.sideWeight old.sidePower (atHeight sign u y)).re ≤
      ((old.determination sign j).barrier j old.sideWeight old.sidePower
        (atHeight sign u ((old.room sign j).side u))).re - D * (y - (old.room sign j).side u))
    (paid : old.error.value u + new.error.value u ≤ D * (y - (old.room sign j).side u)) :
    (new.room sign j).side u ≤ y := by
  by_contra! beyond
  let z := atHeight sign u y
  let x := atHeight sign u ((old.room sign j).side u)
  have realPart : z.re = u := atHeight_re sign u y
  have oldPart : x.re = u := atHeight_re sign u _
  have inOld : x ∈ (old.room sign j).domain := by
    have ⟨low, middle, high⟩ := (old.room sign j).ordered u earlier
    have collar := (old.room sign j).collar_positive u earlier
    have width := (old.room sign j).side_positive u earlier
    change (old.room sign j).start < x.re ∧ (old.room sign j).lower x.re < signedHeight sign x ∧
      signedHeight sign x < (old.room sign j).upper x.re
    rw [oldPart, show signedHeight sign x = (old.room sign j).side u from signedHeight_atHeight sign u _]
    exact ⟨earlier, by linarith, by linarith⟩
  have inNew : z ∈ (new.room sign j).domain := by
    have upper := (new.room sign j).ordered u later
    have width := (new.room sign j).side_positive u later
    change (new.room sign j).start < z.re ∧ (new.room sign j).lower z.re < signedHeight sign z ∧
      signedHeight sign z < (new.room sign j).upper z.re
    rw [realPart, show signedHeight sign z = y from signedHeight_atHeight sign u _]
    exact ⟨later, edge, by linarith [upper.2.2]⟩
  have oldApprox := (Complex.abs_re_le_norm _).trans (old.side_approximation sign j x inOld)
  rw [Complex.sub_re, oldPart, old.side_equation sign j u earlier, zero_sub, abs_neg] at oldApprox
  have newApprox := (Complex.abs_re_le_norm _).trans (new.side_approximation sign j z inNew)
  rw [Complex.sub_re, realPart] at newApprox
  have positive : 0 < (new.sideDefining sign j z).re :=
    new.inward_positive sign j z inNew (by simpa only [z, signedHeight_atHeight, atHeight_re] using beyond)
  exact (not_le_of_gt positive) (by linarith only [(abs_le.mp oldApprox).2, (abs_le.mp newApprox).2, comparison inNew, drop, paid])

#print axioms finalSide_le_of_comparedBarrierDrop
end Hilbert16.CleanRoom.JointGrowth
