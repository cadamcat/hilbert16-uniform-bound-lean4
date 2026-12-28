import Mathlib.Analysis.Complex.Norm
import Hilbert16.Separation.CappedGap
/-!
Weighted quadratic errors for the parallel sum defining a capped free gap.
Relative perturbations retain the two convex weights of the actual inputs.
The same weights appear in the exact derivative and prevent an artificial
loss of the controlling child's rate in the wider angular tube.
Source: §2, lines 307–320 and 426–447; §3, lines 959–977.
-/

open Set

namespace Hilbert16.Separation

/-- The normalized parallel sum has an exact quadratic remainder in the
difference of its two relative input perturbations. -/
theorem cappedGap_relative_remainder_identity {𝕜 : Type*} [Field 𝕜]
    (θ a b : 𝕜) (hden : 1 + θ * a + (1 - θ) * b ≠ 0) :
    (1 + a) * (1 + b) / (1 + θ * a + (1 - θ) * b) - 1 -
      ((1 - θ) * a + θ * b) =
      -θ * (1 - θ) * (a - b) ^ 2 / (1 + θ * a + (1 - θ) * b) := by
  apply (eq_div_iff hden).mpr
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hden]
  ring

/-- A convex combination of two small relative input perturbations keeps
the normalized denominator quantitatively separated from zero. -/
theorem norm_cappedGap_relative_denominator_ge {θ ρ : ℝ} {a b : ℂ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) :
    1 - ρ ≤ ‖1 + (θ : ℂ) * a + (1 - (θ : ℂ)) * b‖ := by
  have hleft : ‖1 - (θ : ℂ)‖ = 1 - θ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
  have hperturb : ‖(θ : ℂ) * a + (1 - (θ : ℂ)) * b‖ ≤ ρ := by
    calc
      _ ≤ ‖(θ : ℂ) * a‖ + ‖(1 - (θ : ℂ)) * b‖ := norm_add_le _ _
      _ = θ * ‖a‖ + (1 - θ) * ‖b‖ := by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg hθ.1, hleft]
      _ ≤ θ * ρ + (1 - θ) * ρ := add_le_add
        (mul_le_mul_of_nonneg_left ha hθ.1)
        (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hθ.2))
      _ = ρ := by ring
  have htriangle := norm_sub_le (1 + ((θ : ℂ) * a + (1 - (θ : ℂ)) * b))
    ((θ : ℂ) * a + (1 - (θ : ℂ)) * b)
  simp only [add_sub_cancel_right, norm_one] at htriangle
  rw [add_assoc] at ⊢
  linarith only [htriangle, hperturb]

/-- The normalized quadratic error keeps both convex weights. The radius
may be any fixed number below one. -/
theorem norm_cappedGap_relative_remainder_le {θ ρ : ℝ} {a b : ℂ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hρ : ρ < 1) (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) :
    ‖(1 + a) * (1 + b) / (1 + (θ : ℂ) * a + (1 - (θ : ℂ)) * b) - 1 -
      ((1 - (θ : ℂ)) * a + (θ : ℂ) * b)‖ ≤
      (θ * (1 - θ) / (1 - ρ)) * ‖a - b‖ ^ 2 := by
  have hden := norm_cappedGap_relative_denominator_ge hθ ha hb
  have hpositive : 0 < 1 - ρ := sub_pos.mpr hρ
  have hne : 1 + (θ : ℂ) * a + (1 - (θ : ℂ)) * b ≠ 0 :=
    norm_pos_iff.mp (hpositive.trans_le hden)
  have hleft : ‖1 - (θ : ℂ)‖ = 1 - θ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
  rw [cappedGap_relative_remainder_identity _ _ _ hne, norm_div, norm_mul, norm_mul,
    norm_neg, Complex.norm_of_nonneg hθ.1, hleft, norm_pow]
  calc
    _ ≤ (θ * (1 - θ) * ‖a - b‖ ^ 2) / (1 - ρ) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)) (sq_nonneg _)) hpositive hden
    _ = _ := by ring

/-- Factoring the original positive input sum gives the normalized cap
with its actual weight x/(x+y), rather than a separate chosen weight. -/
theorem cappedGap_relative_inputs {𝕜 : Type*} [Field 𝕜]
    (x y a b : 𝕜) (hsum : x + y ≠ 0) :
    cappedGap (x * (1 + a)) (y * (1 + b)) =
      cappedGap x y * ((1 + a) * (1 + b) /
        (1 + (x / (x + y)) * a + (1 - x / (x + y)) * b)) := by
  have hfactor : x * (1 + a) + y * (1 + b) =
      (x + y) * (1 + (x / (x + y)) * a + (1 - x / (x + y)) * b) := by
    field_simp [hsum]
    ring
  unfold cappedGap
  rw [hfactor, div_mul_div_comm]
  congr 1
  ring

/-- The actual cap's complex remainder is proportional to its real value
and to both of its original input weights. -/
theorem norm_cappedGap_input_remainder_le {x y ρ : ℝ} {a b : ℂ}
    (hx : 0 < x) (hy : 0 < y) (hρ : ρ < 1) (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) :
    ‖cappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) - ((cappedGap x y : ℝ) : ℂ) -
      ((cappedGap x y : ℝ) : ℂ) *
        ((1 - ((x / (x + y) : ℝ) : ℂ)) * a + ((x / (x + y) : ℝ) : ℂ) * b)‖ ≤
      cappedGap x y * ((x / (x + y)) * (1 - x / (x + y)) / (1 - ρ)) * ‖a - b‖ ^ 2 := by
  have hsum : 0 < x + y := add_pos hx hy
  have hθ : x / (x + y) ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos hx hsum).le, (div_le_one hsum).mpr (by linarith only [hy])⟩
  have hsumComplex : (x : ℂ) + (y : ℂ) ≠ 0 := by exact_mod_cast hsum.ne'
  have hinputs := cappedGap_relative_inputs (x : ℂ) (y : ℂ) a b hsumComplex
  have hcast : cappedGap (x : ℂ) (y : ℂ) = ((cappedGap x y : ℝ) : ℂ) := by
    simp only [cappedGap, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add]
  have hidentity :
      cappedGap ((x : ℂ) * (1 + a)) ((y : ℂ) * (1 + b)) - ((cappedGap x y : ℝ) : ℂ) -
        ((cappedGap x y : ℝ) : ℂ) *
          ((1 - ((x / (x + y) : ℝ) : ℂ)) * a + ((x / (x + y) : ℝ) : ℂ) * b) =
      ((cappedGap x y : ℝ) : ℂ) *
        ((1 + a) * (1 + b) /
          (1 + ((x / (x + y) : ℝ) : ℂ) * a + (1 - ((x / (x + y) : ℝ) : ℂ)) * b) -
          1 - ((1 - ((x / (x + y) : ℝ) : ℂ)) * a + ((x / (x + y) : ℝ) : ℂ) * b)) := by
    rw [hinputs, hcast]
    push_cast
    ring
  rw [hidentity, norm_mul, Complex.norm_of_nonneg (cappedGap_pos hx hy).le]
  have hbound := mul_le_mul_of_nonneg_left (norm_cappedGap_relative_remainder_le hθ hρ ha hb)
    (cappedGap_pos hx hy).le
  simpa only [mul_assoc] using hbound

/-- The exact quotient derivative is the sum of the two weighted input
speeds. This form retains the small weight attached to the child rate. -/
theorem hasDerivAt_cappedGap_weighted {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {x y : 𝕜 → 𝕜} {u L : 𝕜}
    (hx : HasDerivAt x (x u) u) (hy : HasDerivAt y (L * y u) u)
    (hsum : x u + y u ≠ 0) :
    HasDerivAt (fun t => cappedGap (x t) (y t))
      (cappedGap (x u) (y u) * (1 - x u / (x u + y u)) +
        cappedGap (x u) (y u) * (x u / (x u + y u)) * L) u := by
  convert hasDerivAt_cappedGap hx hy hsum using 1
  field_simp
  ring

/-- Each nonnegative weighted speed is paid by the actual capped gap
derivative, without discarding its input weight. -/
theorem cappedGap_weighted_speeds_le_deriv {x y : ℝ → ℝ} {u L : ℝ}
    (hx : HasDerivAt x (x u) u) (hy : HasDerivAt y (L * y u) u)
    (hxpos : 0 < x u) (hypos : 0 < y u) (hL : 0 ≤ L) :
    cappedGap (x u) (y u) * (1 - x u / (x u + y u)) ≤
        deriv (fun t => cappedGap (x t) (y t)) u ∧
      cappedGap (x u) (y u) * (x u / (x u + y u)) * L ≤
        deriv (fun t => cappedGap (x t) (y t)) u := by
  have hsum := add_pos hxpos hypos
  have hθ : 0 ≤ x u / (x u + y u) := (div_pos hxpos hsum).le
  have hθone : x u / (x u + y u) ≤ 1 := (div_le_one hsum).mpr (by linarith only [hypos])
  have hcap := (cappedGap_pos hxpos hypos).le
  rw [(hasDerivAt_cappedGap_weighted hx hy hsum.ne').deriv]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hcap hθ) hL)
  · exact le_add_of_nonneg_left (mul_nonneg hcap (sub_nonneg.mpr hθone))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.cappedGap_relative_remainder_identity
#print axioms Hilbert16.Separation.norm_cappedGap_relative_denominator_ge
#print axioms Hilbert16.Separation.norm_cappedGap_relative_remainder_le
#print axioms Hilbert16.Separation.cappedGap_relative_inputs
#print axioms Hilbert16.Separation.norm_cappedGap_input_remainder_le
#print axioms Hilbert16.Separation.hasDerivAt_cappedGap_weighted
#print axioms Hilbert16.Separation.cappedGap_weighted_speeds_le_deriv
