import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Tools.JointLawLowerPowerBarrier
import Hilbert16.FlagContours.Band
/-! # The smaller-power barrier on matched flag determinations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagContours
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

/-- Read both barriers at the chosen matched logarithm values. Lowering
the power preserves the full improvement from increasing the weight.
Source: 02-flags.tex:602–630; 03-separation.tex:43–54,142–147. -/
theorem matchedBarrier_re_le_of_lowerPower (old : AngularGeometry P) (new : AngularGeometry Q)
    (sign : Bool) (j : Fin m) (z : ℂ) (inside : z ∈ (old.room sign j).domain)
    (power : new.sidePower ≤ old.sidePower)
    (logs : ∀ l, (new.determination sign j).logarithm l z = (old.determination sign j).logarithm l z)
    (real : 10 ≤ ((old.determination sign j).logarithm j z).re)
    (large : Real.exp 6 ≤ ((old.determination sign j).logarithm j z).re)
    (phase : |((old.determination sign j).logarithm j z).im| ≤ Real.pi / 2) :
    ((new.determination sign j).barrier j new.sideWeight new.sidePower z).re ≤
      ((old.determination sign j).barrier j old.sideWeight old.sidePower z).re -
        (new.sideWeight - old.sideWeight) * (∑ l ∈ Finset.univ.filter (j < ·), ((old.determination sign j).scale l z).re) := by
  let L := old.determination sign j
  have positive : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·), (L.scale l z).re := by
    apply Finset.sum_nonneg
    intro l mem
    have order := (Finset.mem_filter.mp mem).2.le
    have log := old.reference_positive sign j l z.re inside.1
    exact (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)).trans
      (old.retained_buffer sign j l z order inside)
  have copy : (new.determination sign j).barrier j new.sideWeight new.sidePower z =
      L.barrier j new.sideWeight new.sidePower z := by
    simp only [BandDetermination.barrier, BandDetermination.scale, logs, L]
  rw [copy]
  calc
    _ ≤ (L.barrier j new.sideWeight old.sidePower z).re :=
      barrierRe_le_of_decreased_power_and_raised_weight L j z new.sidePower_lower power old.sidePower_upper
        le_rfl real large phase positive
    _ = _ := by
      simp only [barrier_re, L]
      ring

#print axioms matchedBarrier_re_le_of_lowerPower

end Hilbert16.CleanRoom.JointGrowth
