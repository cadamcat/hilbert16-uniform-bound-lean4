import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRoom
import Hilbert16.CleanRoom.Calculus.ScheduledFringeWalk
import Hilbert16.Separation.GoodPhase
/-! # Real scales on a vertical segment

The real and imaginary displacements of a retained logarithm
control its real scale with the reference exponential as multiplier.
Source: `02-flags.tex:355–360,389–404`, `03-separation.tex:959–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

private theorem scaleRise {x y b : ℝ} (high : x ≤ b) :
    Real.exp x - Real.exp y ≤ Real.exp b * |x - y| := by
  have le := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - x)) (Real.exp_pos x).le
  rw [← Real.exp_add, show x + (y - x) = y by ring] at le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr high) (abs_nonneg _))
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (x - y)) (Real.exp_pos x).le]

theorem realScale_difference {x : ℂ} {f : ℝ} (high : x.re ≤ f + 1) :
    |(Complex.exp x).re - Real.exp f| ≤ Real.exp (f + 1) * (|x.re - f| + |x.im|) := by
  have change : |Real.exp x.re - Real.exp f| ≤ Real.exp (f + 1) * |x.re - f| := by
    refine abs_le.mpr ⟨?_, scaleRise high⟩
    rw [abs_sub_comm]
    linarith [scaleRise (y := x.re) (by linarith : f ≤ f + 1)]
  have angle : |Real.exp x.re * Real.cos x.im - Real.exp x.re| ≤ Real.exp (f + 1) * |x.im| := by
    rw [← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (Real.exp_le_exp.mpr high) ?_ (abs_nonneg _) (Real.exp_pos _).le
    simpa using Real.abs_cos_sub_cos_le x.im 0
  rw [Complex.exp_re, mul_add, add_comm]
  exact (abs_sub_le _ (Real.exp x.re) _).trans (add_le_add angle change)

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j q l : Fin m} {u v M D : ℝ}

theorem FringePhase.heightCost (h : FringePhase G s j q u M) (ctrl : G.constant ≤ D)
    (width : v ≤ (G.room s j).good u + 256 / P.rate j u ^ 2) :
    v ≤ (D + 1) / P.rate j u := by
  have bd := G.angular_width s j _ (good_height_mem_band _ (h.started j))
  have pos := ((G.room s j).collar_small _ (h.started j)).1
  have sign : |lateralSign s| = 1 := by cases s <;> simp [lateralSign]
  rw [atHeight_im, abs_mul, sign, one_mul, abs_of_pos pos, atHeight_re] at bd
  have large : 256 ≤ P.rate j u := by linarith [h.gap, h.speed, h.nonnegative]
  have r := h.positive j
  rw [add_div]
  refine width.trans (add_le_add (bd.trans (div_le_div_of_nonneg_right ctrl r.le)) ?_)
  rw [div_le_div_iff₀ (by positivity) r]
  nlinarith [mul_le_mul_of_nonneg_right large r.le]

#print axioms realScale_difference
#print axioms FringePhase.heightCost

end Hilbert16.CleanRoom.Route
