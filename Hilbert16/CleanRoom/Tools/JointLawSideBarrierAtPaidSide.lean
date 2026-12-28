import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagCalculus.TargetFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Tools.JointLawLowerPowerBarrier
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
/-! # The shifted side barrier at an already paid side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FlagContours
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Subtract the real residue at the earlier side. The subtraction is
constant on each vertical slice and has size at most the earlier error.
Source: 02-flags.tex:602–630; 03-separation.tex:43–54. -/
def shiftedSideBarrier (G : AngularGeometry P) (sign : Bool) (j : Fin m) (w K : ℝ) (z : ℂ) : ℂ :=
  let L := G.determination sign j
  L.barrier j w K z - ((L.barrier j G.sideWeight G.sidePower
    (atHeight sign z.re ((G.room sign j).side z.re))).re : ℂ)

theorem shiftedSideBarrier_approximation (G : AngularGeometry P) (sign : Bool) (j : Fin m) (w K : ℝ)
    (z : ℂ) (past : (G.room sign j).start < z.re) :
    ‖shiftedSideBarrier G sign j w K z - (G.determination sign j).barrier j w K z‖ ≤ G.error.value z.re := by
  let u := z.re
  let x := atHeight sign u ((G.room sign j).side u)
  have realPart : x.re = u := atHeight_re sign u _
  have approx := (Complex.abs_re_le_norm _).trans
    (G.side_approximation sign j x (ec_side_height_mem_band (G.room sign j) past))
  rw [Complex.sub_re, G.side_equation sign j u past, zero_sub, abs_neg, realPart] at approx
  simpa only [shiftedSideBarrier, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, x, u] using approx

theorem shiftedSideBarrier_nonpos_at_paidSide (G : AngularGeometry P) (sign : Bool) (j : Fin m) (w K u : ℝ)
    (past : (G.room sign j).start < u) (weight : G.sideWeight ≤ w) (low : 2 ≤ K) (power : K ≤ G.sidePower)
    (real : 10 ≤ ((G.determination sign j).logarithm j (atHeight sign u ((G.room sign j).side u))).re)
    (large : Real.exp 6 ≤ ((G.determination sign j).logarithm j (atHeight sign u ((G.room sign j).side u))).re)
    (phase : |((G.determination sign j).logarithm j (atHeight sign u ((G.room sign j).side u))).im| ≤ Real.pi / 2) :
    (shiftedSideBarrier G sign j w K (atHeight sign u ((G.room sign j).side u))).re ≤ 0 := by
  let z := atHeight sign u ((G.room sign j).side u)
  let L := G.determination sign j
  have hz : z ∈ (G.room sign j).domain := ec_side_height_mem_band (G.room sign j) past
  have positive : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·), (L.scale l z).re := by
    apply Finset.sum_nonneg
    intro l mem
    have order := (Finset.mem_filter.mp mem).2.le
    have log := G.reference_positive sign j l z.re hz.1
    have buffer := G.retained_buffer sign j l z order hz
    have nonnegative : 0 ≤ P.scale l z.re / (1 + P.referenceLog l z.re) ^ G.bufferPower := by
      apply div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    exact nonnegative.trans buffer
  have comparison := barrierRe_le_of_decreased_power_and_raised_weight L j z low power G.sidePower_upper
    weight real large phase positive
  simp only [shiftedSideBarrier, Complex.sub_re, Complex.ofReal_re, atHeight_re]
  exact sub_nonpos.mpr comparison

theorem shiftedSideBarrier_hasDerivAt (G : AngularGeometry P) (sign : Bool) (j : Fin m) (w K u t d : ℝ)
    (derivative : HasDerivAt (fun v => ((G.determination sign j).barrier j w K (atHeight sign u v)).re) d t) :
    HasDerivAt (fun v => (shiftedSideBarrier G sign j w K (atHeight sign u v)).re) d t := by
  simpa only [shiftedSideBarrier, Complex.sub_re, Complex.ofReal_re, atHeight_re] using
    derivative.sub_const (((G.determination sign j).barrier j G.sideWeight G.sidePower
      (atHeight sign u ((G.room sign j).side u))).re)

#print axioms shiftedSideBarrier_approximation
#print axioms shiftedSideBarrier_nonpos_at_paidSide
#print axioms shiftedSideBarrier_hasDerivAt

end Hilbert16.CleanRoom.JointGrowth
