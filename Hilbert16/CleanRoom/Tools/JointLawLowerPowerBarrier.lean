import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.JointLawSidePowerComparison
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.SideDeriv
/-! # The side barrier at a smaller power and a larger weight -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagContours
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- On one determination the decrease in power and the increase in
weight both move the barrier inward. This also covers the final band,
where the sum of later scales is empty.
Source: 02-flags.tex:602–630; 03-separation.tex:43–54. -/
theorem barrierRe_le_of_decreased_power_and_raised_weight (G : BandDetermination P) (j : Fin m) (z : ℂ)
    {oldPower newPower oldWeight newWeight : ℝ} (low : 2 ≤ newPower)
    (power : newPower ≤ oldPower) (high : oldPower ≤ 4) (weight : oldWeight ≤ newWeight)
    (real : 10 ≤ (G.logarithm j z).re) (large : Real.exp 6 ≤ (G.logarithm j z).re)
    (phase : |(G.logarithm j z).im| ≤ Real.pi / 2)
    (positive : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·), (G.scale l z).re) :
    (G.barrier j newWeight newPower z).re ≤ (G.barrier j oldWeight oldPower z).re := by
  have margin := sideCorrection_antitone real large phase
    (show newPower ∈ Set.Icc (2 : ℝ) 4 from ⟨low, power.trans high⟩)
    (show oldPower ∈ Set.Icc (2 : ℝ) 4 from ⟨low.trans power, high⟩) power
  have coupled := mul_le_mul_of_nonneg_right weight positive
  simp only [barrier_re, BandDetermination.scale]
  change _ - newWeight * (∑ l ∈ Finset.univ.filter (j < ·), (G.scale l z).re) - _ ≤
    _ - oldWeight * (∑ l ∈ Finset.univ.filter (j < ·), (G.scale l z).re) - _
  linarith only [margin, coupled]

#print axioms barrierRe_le_of_decreased_power_and_raised_weight

end Hilbert16.CleanRoom.JointGrowth
