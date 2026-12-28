import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # A flag shift from a band is the full shift times the earlier factor -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The shift from band `j` is the shift from `0` times the exponential of the coordinates before `j`.

Proof sketch: unfold `flagShiftFrom` (`OneRateLayers/FlagPresentation.lean:50`); split each summand of the exponent from `0`
as `(if j ≤ l then ν_l Z_l else 0) + (if l < j then ν_l Z_l else 0)` (`by split_ifs; omega`/`simp`), `Finset.sum_add_distrib`,
`neg_add`, `Complex.exp_add`, `Complex.exp_neg`, `mul_inv_cancel`. Source: `07-regular.tex:436–447`. -/
theorem flagShiftFrom_eq_mul_exp_below {C : RealFlagCoordinates F n b} (E : FlagChartExtension C) (j : ℕ)
    (ν : Space m) (x : ComplexSpace (n + k)) :
    flagShiftFrom E j ν x = flagShiftFrom E 0 ν x *
      Complex.exp (∑ l : Fin m, if l.val < j then (ν l : ℂ) * flagScales E x l else 0) := by
  have hsplit : ∀ l : Fin m,
      (if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) +
        (if l.val < j then (ν l : ℂ) * flagScales E x l else 0) =
      (ν l : ℂ) * flagScales E x l := by
    intro l
    by_cases h : j ≤ l.val
    · have h2 : ¬ l.val < j := not_lt.mpr h
      simp [h, h2]
    · have h2 : l.val < j := not_le.mp h
      simp [h, h2]
  have hzero : ∀ l : Fin m,
      (if 0 ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) = (ν l : ℂ) * flagScales E x l :=
    fun l => by simp
  have hsum : ∑ l : Fin m, ((if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) +
        (if l.val < j then (ν l : ℂ) * flagScales E x l else 0)) =
      ∑ l : Fin m, (ν l : ℂ) * flagScales E x l :=
    Finset.sum_congr rfl (fun l _ => hsplit l)
  rw [Finset.sum_add_distrib] at hsum
  unfold flagShiftFrom
  simp only [hzero]
  rw [← Complex.exp_add]
  congr 1
  linear_combination -hsum

end Hilbert16.AdditiveA
