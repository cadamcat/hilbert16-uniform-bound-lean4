import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.JointLawSideClearanceAtEarlierSide
import Hilbert16.FlagContours.Slice
/-! # Raised side estimates on matched flag values -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Hilbert16.FlagContours

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

/-- At an earlier side read on the same marked logarithms, the increase
in the side weight pays the two barrier approximation errors.
Source: 02-flags.tex:581–630,659–697;
03-separation.tex:91–112,142–147,191–205. -/
theorem AngularGeometry.sideBarrier_nonpos_of_comparison
    (old : AngularGeometry P) (new : AngularGeometry Q) (sign : Bool) (j : Fin m) (u : ℝ)
    (past : (old.room sign j).start < u) :
    let z := atHeight sign u ((old.room sign j).side u)
    z ∈ (new.room sign j).domain →
    ((new.determination sign j).barrier j new.sideWeight new.sidePower z).re ≤
      ((old.determination sign j).barrier j old.sideWeight old.sidePower z).re -
        (new.sideWeight - old.sideWeight) * (∑ l ∈ Finset.univ.filter (j < ·), ((old.determination sign j).scale l z).re) →
    old.error.value u + new.error.value u ≤ (new.sideWeight - old.sideWeight) *
      (∑ l ∈ Finset.univ.filter (j < ·), ((old.determination sign j).scale l z).re) →
    (new.sideDefining sign j z).re ≤ 0 := by
  intro z inNew comparison paid
  have realPart : z.re = u := atHeight_re sign u ((old.room sign j).side u)
  have inOld : z ∈ (old.room sign j).domain := by
    have ⟨low, middle, high⟩ := (old.room sign j).ordered u past
    have collar := (old.room sign j).collar_positive u past
    have width := (old.room sign j).side_positive u past
    change (old.room sign j).start < z.re ∧ (old.room sign j).lower z.re < signedHeight sign z ∧
      signedHeight sign z < (old.room sign j).upper z.re
    rw [realPart, show signedHeight sign z = (old.room sign j).side u from signedHeight_atHeight sign u _]
    exact ⟨past, by linarith, by linarith⟩
  let oldBarrier := (old.determination sign j).barrier j old.sideWeight old.sidePower z
  let newBarrier := (new.determination sign j).barrier j new.sideWeight new.sidePower z
  have oldApprox := (Complex.abs_re_le_norm _).trans (old.side_approximation sign j z inOld)
  rw [Complex.sub_re, realPart, old.side_equation sign j u past, zero_sub, abs_neg] at oldApprox
  have newApprox := (Complex.abs_re_le_norm _).trans (new.side_approximation sign j z inNew)
  rw [Complex.sub_re, realPart] at newApprox
  change |(new.sideDefining sign j z).re - newBarrier.re| ≤ new.error.value u at newApprox
  change |oldBarrier.re| ≤ old.error.value u at oldApprox
  linarith only [(abs_le.mp oldApprox).2, (abs_le.mp newApprox).2, comparison, paid]

#print axioms AngularGeometry.sideBarrier_nonpos_of_comparison
end Hilbert16.Blueprint
