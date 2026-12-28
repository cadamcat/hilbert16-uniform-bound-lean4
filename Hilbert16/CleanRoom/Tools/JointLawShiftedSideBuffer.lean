import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideInwardBuffer
import Hilbert16.CleanRoom.Tools.JointLawSideBarrierAtPaidSide
import Hilbert16.FlagContours.Band
/-! # The polynomial buffer inside the shifted side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagContours
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A larger common constant leaves half the polynomial correction
available for the old side's real residue.
Source: 02-flags.tex:602–630,659–697; 03-separation.tex:43–54. -/
theorem shiftedSide_pays_buffer (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} {w power c : ℝ} (powerLower : 2 ≤ power) (powerUpper : power ≤ 4)
    (inside : z ∈ (G.room sign j).domain) (large : 11 ≤ P.referenceLog j z.re)
    (error : G.error.value z.re ≤ 1 / 100) (phase : |((G.determination sign j).logarithm j z).im| ≤ Real.pi / 2)
    (constant : 512 ≤ c) (nonnegative : 0 ≤ (shiftedSideBarrier G sign j w power z).re)
    (paid : G.error.value z.re ≤ P.scale j z.re / (c * Real.rpow (P.referenceLog j z.re) (power + 1))) :
    w * (∑ l ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale l z).re) +
      P.scale j z.re / (c * Real.rpow (P.referenceLog j z.re) (power + 1)) ≤
      ((G.determination sign j).scale j z).re := by
  let D := Real.rpow (P.referenceLog j z.re) (power + 1)
  have posD : 0 < D := Real.rpow_pos_of_pos (by linarith) _
  have marginBound := sideCorrection_pays_buffer G (c := c / 2) powerLower powerUpper
    inside large error phase (by linarith)
  have doubled : P.scale j z.re / (c / 2 * D) = 2 * (P.scale j z.re / (c * D)) := by
    field_simp [show c ≠ 0 by linarith, posD.ne']
  change P.scale j z.re / (c / 2 * D) ≤ (margin (G.determination sign j) j power z).re at marginBound
  rw [doubled] at marginBound
  have approx := (Complex.abs_re_le_norm _).trans (shiftedSideBarrier_approximation G sign j w power z inside.1)
  rw [Complex.sub_re] at approx
  have lowerBound : -G.error.value z.re ≤ ((G.determination sign j).barrier j w power z).re :=
    by linarith only [(abs_le.mp approx).2, nonnegative]
  rw [barrier_re] at lowerBound
  dsimp only [margin, D] at marginBound
  linarith only [lowerBound, paid, marginBound]

#print axioms shiftedSide_pays_buffer

end Hilbert16.CleanRoom.JointGrowth
