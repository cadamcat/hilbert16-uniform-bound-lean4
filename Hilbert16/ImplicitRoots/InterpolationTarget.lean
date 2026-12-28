import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationCorrectionDegrees
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationAnchor
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationFunctions
/-!
# Attaining the complex target

At `u + i h` the value bump is real and `tanh (c i h) = i tan (c h)`. Hence the
first even correction basis value is real and the first odd one is purely
imaginary, both of size at least `(c |h|)^degree`. Two real coefficient vectors
therefore correct the real and imaginary parts of the target error exactly.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Complex Set Filter Metric
open scoped Topology Real Nat
open Hilbert16.Blueprint

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

theorem abs_le_abs_tan {x : ℝ} (hx : |x| < π / 2) : |x| ≤ |Real.tan x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    exact (Real.le_tan h hx).trans (le_abs_self _)
  · rw [abs_of_neg h] at hx ⊢
    have := Real.le_tan (by linarith : 0 ≤ -x) hx
    rw [Real.tan_neg] at this
    exact this.trans (neg_le_abs _)

theorem bumpC_I_mul (c₀ h : ℝ) :
    bumpC c₀ (Complex.I * h) = ((1 + Real.tan (c₀ * h) ^ 2 : ℝ) : ℂ) := by
  have : (c₀ : ℂ) * (Complex.I * h) = ((c₀ * h : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [bumpC, this, Complex.tanh_mul_I, ← Complex.ofReal_tan]
  push_cast
  rw [mul_pow, Complex.I_sq]
  ring

theorem tanh_I_mul (c h : ℝ) :
    Complex.tanh ((c : ℂ) * (Complex.I * h)) = (Real.tan (c * h) : ℂ) * Complex.I := by
  have : (c : ℂ) * (Complex.I * h) = ((c * h : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.tanh_mul_I, ← Complex.ofReal_tan]

/-- The real value of the even correction basis at `u + i h`. -/
def evenDen (c c₀ h : ℝ) (r : ℕ) : ℝ :=
  (1 + Real.tan (c₀ * h) ^ 2) * Real.tan (c * h) ^ interpolationEven r * (-1) ^ ((r + 2) / 2)

/-- The imaginary value of the odd correction basis at `u + i h`. -/
def oddDen (c c₀ h : ℝ) (r : ℕ) : ℝ :=
  (1 + Real.tan (c₀ * h) ^ 2) * Real.tan (c * h) ^ interpolationOdd r * (-1) ^ ((r + 1) / 2)

theorem basisC_even_I (c c₀ h : ℝ) (r : ℕ) :
    basisC c c₀ (interpolationEven r) (Complex.I * h) = (evenDen c c₀ h r : ℂ) := by
  rw [basisC, bumpC_I_mul, tanh_I_mul, mul_pow, evenDen]
  simp only [interpolationEven]
  rw [pow_mul Complex.I, Complex.I_sq]
  push_cast
  ring

theorem basisC_odd_I (c c₀ h : ℝ) (r : ℕ) :
    basisC c c₀ (interpolationOdd r) (Complex.I * h) = (oddDen c c₀ h r : ℂ) * Complex.I := by
  rw [basisC, bumpC_I_mul, tanh_I_mul, mul_pow, oddDen]
  simp only [interpolationOdd]
  rw [pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq]
  push_cast
  ring

theorem abs_evenDen_ge {c c₀ h : ℝ} (hc : 0 < c) (r : ℕ) (hch : |c * h| < π / 2) :
    (c * |h|) ^ interpolationEven r ≤ |evenDen c c₀ h r| := by
  rw [evenDen, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have h1 : 1 ≤ |1 + Real.tan (c₀ * h) ^ 2| := by
    rw [abs_of_pos (by positivity)]; linarith [sq_nonneg (Real.tan (c₀ * h))]
  have h2 : c * |h| ≤ |Real.tan (c * h)| := by
    have := abs_le_abs_tan hch
    rwa [abs_mul, abs_of_pos hc] at this
  calc (c * |h|) ^ interpolationEven r ≤ |Real.tan (c * h)| ^ interpolationEven r :=
        pow_le_pow_left₀ (by positivity) h2 _
    _ ≤ |1 + Real.tan (c₀ * h) ^ 2| * |Real.tan (c * h)| ^ interpolationEven r :=
        le_mul_of_one_le_left (by positivity) h1

theorem abs_oddDen_ge {c c₀ h : ℝ} (hc : 0 < c) (r : ℕ) (hch : |c * h| < π / 2) :
    (c * |h|) ^ interpolationOdd r ≤ |oddDen c c₀ h r| := by
  rw [oddDen, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have h1 : 1 ≤ |1 + Real.tan (c₀ * h) ^ 2| := by
    rw [abs_of_pos (by positivity)]; linarith [sq_nonneg (Real.tan (c₀ * h))]
  have h2 : c * |h| ≤ |Real.tan (c * h)| := by
    have := abs_le_abs_tan hch
    rwa [abs_mul, abs_of_pos hc] at this
  calc (c * |h|) ^ interpolationOdd r ≤ |Real.tan (c * h)| ^ interpolationOdd r :=
        pow_le_pow_left₀ (by positivity) h2 _
    _ ≤ |1 + Real.tan (c₀ * h) ^ 2| * |Real.tan (c * h)| ^ interpolationOdd r :=
        le_mul_of_one_le_left (by positivity) h1

theorem interpolationPoint_sub (D : OrdinaryInterpolationDatum Q) :
    interpolationPoint D - D.anchor = Complex.I * D.height := by
  simp [interpolationPoint]

/-- The real correction vectors attaining a complex defect exactly. -/
def evenCorr (c c₀ h : ℝ) (r : ℕ) (Δ : ComplexSpace n) : Space n :=
  fun j => (Δ j).re / evenDen c c₀ h r

def oddCorr (c c₀ h : ℝ) (r : ℕ) (Δ : ComplexSpace n) : Space n :=
  fun j => (Δ j).im / oddDen c c₀ h r

theorem iFun_corrected_point (D : OrdinaryInterpolationDatum Q) {c c₀ : ℝ} (hc : 0 < c)
    (coeff : ℕ → Space n) (Δ : ComplexSpace n) (hch : |c * D.height| < π / 2)
    (hh : D.height ≠ 0) :
    iFun D c c₀ coeff (evenCorr c c₀ D.height Q.lowerOrder Δ)
        (oddCorr c c₀ D.height Q.lowerOrder Δ) (interpolationPoint D) =
      iFun D c c₀ coeff 0 0 (interpolationPoint D) + Δ := by
  have hpos : 0 < c * |D.height| := mul_pos hc (abs_pos.mpr hh)
  have he : evenDen c c₀ D.height Q.lowerOrder ≠ 0 := by
    have := abs_evenDen_ge (c₀ := c₀) hc Q.lowerOrder hch
    intro h0; rw [h0, abs_zero] at this
    exact absurd this (not_le.mpr (pow_pos hpos _))
  have ho : oddDen c c₀ D.height Q.lowerOrder ≠ 0 := by
    have := abs_oddDen_ge (c₀ := c₀) hc Q.lowerOrder hch
    intro h0; rw [h0, abs_zero] at this
    exact absurd this (not_le.mpr (pow_pos hpos _))
  funext j
  simp only [iFun, interpolationBasis_eq, interpolationPoint_sub, basisC_even_I, basisC_odd_I,
    evenCorr, oddCorr, Pi.add_apply, Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero]
  have h1 : (((Δ j).re / evenDen c c₀ D.height Q.lowerOrder : ℝ) : ℂ) *
      (evenDen c c₀ D.height Q.lowerOrder : ℂ) = ((Δ j).re : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ he]
  have h2 : (((Δ j).im / oddDen c c₀ D.height Q.lowerOrder : ℝ) : ℂ) *
      ((oddDen c c₀ D.height Q.lowerOrder : ℂ) * Complex.I) = ((Δ j).im : ℂ) * Complex.I := by
    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ ho]
  rw [h1, h2, add_assoc, Complex.re_add_im]

/-- Size of the corrections. -/
theorem norm_corr_le {c c₀ h : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (r E : ℕ) (hr : r + 2 < E)
    (hh : h ≠ 0) (hh1 : |h| ≤ 1) (hch : |c * h| < π / 2) {Δ : ComplexSpace n} {K : ℝ}
    (hΔ : ‖Δ‖ ≤ K * |h| ^ E) :
    ‖evenCorr c c₀ h r Δ‖ + ‖oddCorr c c₀ h r Δ‖ ≤ 2 * K / c ^ (r + 2) * |h| ^ (E - r - 2) := by
  have hK : 0 ≤ K := by
    have : 0 ≤ K * |h| ^ E := (norm_nonneg _).trans hΔ
    exact nonneg_of_mul_nonneg_left this (pow_pos (abs_pos.mpr hh) _)
  have habs : 0 < |h| := abs_pos.mpr hh
  obtain ⟨he1, he2, ho1, ho2⟩ := interpolation_correction_degrees r
  have key : ∀ (d : ℕ) (den : ℝ), r < d → d ≤ r + 2 → (c * |h|) ^ d ≤ |den| →
      ∀ x : ℝ, |x| ≤ ‖Δ‖ → |x / den| ≤ K / c ^ (r + 2) * |h| ^ (E - r - 2) := by
    intro d den hd1 hd2 hden x hx
    have hdpos : 0 < (c * |h|) ^ d := pow_pos (mul_pos hc habs) _
    rw [abs_div, div_le_iff₀ (hdpos.trans_le hden)]
    calc |x| ≤ K * |h| ^ E := hx.trans hΔ
      _ = K * |h| ^ (E - d) * |h| ^ d := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ K / c ^ (r + 2) * |h| ^ (E - r - 2) * (c * |h|) ^ d := by
          rw [mul_pow]
          have hcd : c ^ (r + 2) ≤ c ^ d := pow_le_pow_of_le_one hc.le hc1 hd2
          have hhd : |h| ^ (E - d) ≤ |h| ^ (E - r - 2) := pow_le_pow_of_le_one habs.le hh1 (by omega)
          have : K * |h| ^ (E - d) ≤ K / c ^ (r + 2) * |h| ^ (E - r - 2) * c ^ d := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc _)]
            calc K * |h| ^ (E - d) * c ^ (r + 2) ≤ K * |h| ^ (E - r - 2) * c ^ d := by
                  gcongr
              _ = _ := by ring
          calc K * |h| ^ (E - d) * |h| ^ d ≤ K / c ^ (r + 2) * |h| ^ (E - r - 2) * c ^ d * |h| ^ d :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ = _ := by ring
      _ ≤ K / c ^ (r + 2) * |h| ^ (E - r - 2) * |den| := by gcongr
  have hev : ‖evenCorr c c₀ h r Δ‖ ≤ K / c ^ (r + 2) * |h| ^ (E - r - 2) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact key _ _ he1 he2 (abs_evenDen_ge hc r hch) _
      ((Complex.abs_re_le_norm _).trans (norm_le_pi_norm Δ j))
  have hod : ‖oddCorr c c₀ h r Δ‖ ≤ K / c ^ (r + 2) * |h| ^ (E - r - 2) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact key _ _ ho1 ho2 (abs_oddDen_ge hc r hch) _
      ((Complex.abs_im_le_norm _).trans (norm_le_pi_norm Δ j))
  calc _ ≤ K / c ^ (r + 2) * |h| ^ (E - r - 2) + K / c ^ (r + 2) * |h| ^ (E - r - 2) :=
        add_le_add hev hod
    _ = _ := by ring

end Hilbert16.ImplicitRoots
