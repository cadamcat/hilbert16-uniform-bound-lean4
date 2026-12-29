import Hilbert16.CleanRoom.Calculus.CorrectedStrips
/-! # Strip tests through a second point on the vertical line of a first

A correction with real coefficients which vanishes at a point off the real line and at its mirror image takes any given
value at a second point of the same vertical line: its factor there is real and nonzero when the two heights differ in
size, and the value over the factor fixes the two coefficients. It decays like a Gaussian about the real part, so strip
tests corrected by it stay strip tests, keep their value at the first point and take the given value at the second.
Source: `03-separation.tex:78–91`; `04-calculus.tex:695–786`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

/-- The correction with real coefficients `α`, `β` about the vertical line through `u`, zero at `u ± i h`. -/
def secondCorrection (u h α β : ℝ) (z : ℂ) : ℂ :=
  ((z - u) ^ 2 + (h : ℂ) ^ 2) * ((α : ℂ) + (β : ℂ) * (z - u)) * Complex.exp (-(z - u) ^ 2)

theorem differentiable_secondCorrection (u h α β : ℝ) : Differentiable ℂ (secondCorrection u h α β) := by
  unfold secondCorrection
  fun_prop

/-- The correction vanishes at the first point. -/
theorem secondCorrection_first (u h α β : ℝ) : secondCorrection u h α β (u + Complex.I * h) = 0 := by
  unfold secondCorrection
  have e : ((u : ℂ) + Complex.I * h - u) ^ 2 + (h : ℂ) ^ 2 = 0 := by
    have : (u : ℂ) + Complex.I * h - u = Complex.I * h := by ring
    rw [this, mul_pow, Complex.I_sq]
    ring
  rw [e, zero_mul, zero_mul]

/-- The real factor of the correction at a second point of the vertical line. -/
def secondFactor (h h' : ℝ) : ℝ := (h ^ 2 - h' ^ 2) * Real.exp (h' ^ 2)

/-- The correction at a second point of the vertical line. -/
theorem secondCorrection_second (u h h' α β : ℝ) :
    secondCorrection u h α β (u + Complex.I * h') = (secondFactor h h' : ℂ) * ((α : ℂ) + Complex.I * (β * h' : ℝ)) := by
  unfold secondCorrection secondFactor
  have e : (u : ℂ) + Complex.I * h' - u = Complex.I * h' := by ring
  have sq : (Complex.I * (h' : ℂ)) ^ 2 = -((h' ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [e, sq, neg_neg, ← Complex.ofReal_exp]
  push_cast
  ring

/-- The first coefficient which gives a value at the second point. -/
def secondAlpha (h h' : ℝ) (D : ℂ) : ℝ := (D / (secondFactor h h' : ℂ)).re

/-- The second coefficient which gives a value at the second point. -/
def secondBeta (h h' : ℝ) (D : ℂ) : ℝ := (D / (secondFactor h h' : ℂ)).im / h'

theorem secondFactor_ne_zero {h h' : ℝ} (heights : h ^ 2 ≠ h' ^ 2) : secondFactor h h' ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr heights) (Real.exp_pos _).ne'

/-- The coefficients give the value at the second point. -/
theorem secondCorrection_solve (u : ℝ) {h h' : ℝ} (heights : h ^ 2 ≠ h' ^ 2) (h'0 : h' ≠ 0) (D : ℂ) :
    secondCorrection u h (secondAlpha h h' D) (secondBeta h h' D) (u + Complex.I * h') = D := by
  rw [secondCorrection_second]
  have q0 : (secondFactor h h' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (secondFactor_ne_zero heights)
  have beta : secondBeta h h' D * h' = (D / (secondFactor h h' : ℂ)).im := by
    unfold secondBeta
    field_simp
  rw [beta]
  unfold secondAlpha
  rw [mul_comm Complex.I, Complex.re_add_im, mul_div_cancel₀ D q0]

variable {r : ℕ} {c : Space r} {κ : Type}

/-- The difference which the correction pays at the second point. -/
def secondDefect (O : StripTests r c κ) (u h' : κ → ℝ) (target : κ → ComplexSpace r) (a : κ) : ComplexSpace r :=
  target a - O.value a (u a + Complex.I * h' a)

/-! ### Coefficients from the derivatives on the vertical line -/

/-! ### Derivatives of strip tests near the real line -/

/-! ### Coefficients from the defect alone -/

/-- The factor is at least the difference of the squared heights in size. -/
theorem abs_sq_sub_le_abs_secondFactor (h h' : ℝ) : |h ^ 2 - h' ^ 2| ≤ |secondFactor h h'| := by
  unfold secondFactor
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (sq_nonneg h'))

/-- The first coefficient is at most the defect over the difference of the squared heights. -/
theorem abs_secondAlpha_le (h h' : ℝ) (D : ℂ) : |secondAlpha h h' D| ≤ ‖D‖ / |h ^ 2 - h' ^ 2| := by
  unfold secondAlpha
  rw [Complex.div_ofReal_re, abs_div]
  rcases eq_or_ne (h ^ 2 - h' ^ 2) 0 with z | z
  · have : secondFactor h h' = 0 := by unfold secondFactor; rw [z, zero_mul]
    rw [this, z]
    simp
  · exact div_le_div₀ (norm_nonneg _) (Complex.abs_re_le_norm _) (abs_pos.mpr z)
      (abs_sq_sub_le_abs_secondFactor h h')

/-- The second coefficient is at most the defect over the difference of the squared heights and the second height. -/
theorem abs_secondBeta_le (h h' : ℝ) (D : ℂ) :
    |secondBeta h h' D| ≤ ‖D‖ / (|h ^ 2 - h' ^ 2| * |h'|) := by
  unfold secondBeta
  rw [Complex.div_ofReal_im, abs_div, abs_div, div_div]
  rcases eq_or_ne ((h ^ 2 - h' ^ 2) * h') 0 with z | z
  · rcases mul_eq_zero.mp z with z | z
    · have : secondFactor h h' = 0 := by unfold secondFactor; rw [z, zero_mul]
      rw [this, z]
      simp
    · rw [z]
      simp
  · have pos : 0 < |h ^ 2 - h' ^ 2| * |h'| := by
      rw [← abs_mul]
      exact abs_pos.mpr z
    refine div_le_div₀ (norm_nonneg _) (Complex.abs_im_le_norm _) pos ?_
    exact mul_le_mul_of_nonneg_right (abs_sq_sub_le_abs_secondFactor h h') (abs_nonneg _)

/-! ### The defect at the second point from the Taylor comparisons -/

/-- A term of order at least `J + 1` of a Taylor continuation at height at most one. -/
theorem norm_taylorTerm_le {ref : ℝ → ℂ} {u v B : ℝ} {J h : ℕ} (hv : |v| ≤ 1) (hh : J + 1 ≤ h)
    (jet : ‖realJet h ref u‖ ≤ B) :
    ‖(Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h ref u‖ ≤ B * |v| ^ (J + 1) := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans jet
  rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast]
  have f1 : (1 : ℝ) ≤ h.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero h)
  have pw : |v| ^ h ≤ |v| ^ (J + 1) := pow_le_pow_of_le_one (abs_nonneg _) hv hh
  calc |v| ^ h / (h.factorial : ℝ) * ‖realJet h ref u‖ ≤ |v| ^ (J + 1) * B := by
        refine mul_le_mul ((div_le_self (by positivity) f1).trans pw) jet (norm_nonneg _) (by positivity)
    _ = B * |v| ^ (J + 1) := mul_comm _ _

/-- Two values within their Taylor errors of continuations of real jets which agree up to the order `J` differ by a
multiple of the height to the power `J + 1`. -/
theorem norm_sub_le_of_taylor {f g : ℂ} (refF refG : ℝ → ℂ) {u v B Cf Cg : ℝ} {J M : ℕ} (JM : J ≤ M)
    (hv : |v| ≤ 1) (Cf0 : 0 ≤ Cf) (Cg0 : 0 ≤ Cg)
    (same : ∀ e ≤ J, realJet e refG u = realJet e refF u) (jets : ∀ e ≤ M, ‖realJet e refF u‖ ≤ B)
    (hf : ‖f - realTaylor M refF u v‖ ≤ Cf * |v| ^ (M + 1))
    (hg : ‖g - realTaylor J refG u v‖ ≤ Cg * |v| ^ (J + 1)) :
    ‖f - g‖ ≤ (Cf + Cg + (M + 1) * B) * |v| ^ (J + 1) := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (jets 0 (Nat.zero_le _))
  have v0 : 0 ≤ |v| ^ (J + 1) := by positivity
  have split : realTaylor M refF u v = realTaylor J refG u v +
      ∑ h ∈ Finset.Ico (J + 1) (M + 1), (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h refF u := by
    unfold realTaylor
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : J + 1 ≤ M + 1)]
    congr 1
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [same h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))]
  have tail : ‖∑ h ∈ Finset.Ico (J + 1) (M + 1), (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h refF u‖ ≤
      (M + 1) * B * |v| ^ (J + 1) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun h hh => norm_taylorTerm_le hv (Finset.mem_Ico.mp hh).1
      (jets h (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hh).2))).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : ((M + 1 - (J + 1) : ℕ) : ℝ) ≤ M + 1 := by
      have : M + 1 - (J + 1) ≤ M + 1 := Nat.sub_le _ _
      exact_mod_cast this
    nlinarith [mul_nonneg B0 v0]
  have fM : Cf * |v| ^ (M + 1) ≤ Cf * |v| ^ (J + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) hv (by omega)) Cf0
  calc ‖f - g‖ = ‖(f - realTaylor M refF u v) + (realTaylor M refF u v - realTaylor J refG u v) -
        (g - realTaylor J refG u v)‖ := by congr 1; ring
    _ ≤ ‖f - realTaylor M refF u v‖ + ‖realTaylor M refF u v - realTaylor J refG u v‖ +
        ‖g - realTaylor J refG u v‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ Cf * |v| ^ (J + 1) + (M + 1) * B * |v| ^ (J + 1) + Cg * |v| ^ (J + 1) := by
        have middle : ‖realTaylor M refF u v - realTaylor J refG u v‖ ≤ (M + 1) * B * |v| ^ (J + 1) := by
          rw [split, add_sub_cancel_left]
          exact tail
        linarith [hf.trans fM]
    _ = (Cf + Cg + (M + 1) * B) * |v| ^ (J + 1) := by ring

/-! ### Sizes of the corrections -/

/-- With the second height apart from the first relative to its power `s`, both coefficients are at most twice the defect
over the separation and the power `s + 1` of the second height. -/
theorem secondCoefficients_le_of_apartPow {h h' c : ℝ} {s : ℕ} (c0 : 0 < c) (h'1 : |h'| ≤ 1) (h'0 : h' ≠ 0)
    (apart : c * |h'| ^ s ≤ |h ^ 2 - h' ^ 2|) (D : ℂ) :
    |secondAlpha h h' D| + |secondBeta h h' D| ≤ 2 * ‖D‖ / (c * |h'| ^ (s + 1)) := by
  have a0 : 0 < |h'| := abs_pos.mpr h'0
  have step : |h'| ^ (s + 1) ≤ |h'| ^ s := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) h'1
  have den : 0 < c * |h'| ^ (s + 1) := by positivity
  have α : |secondAlpha h h' D| ≤ ‖D‖ / (c * |h'| ^ (s + 1)) := by
    refine (abs_secondAlpha_le h h' D).trans ?_
    exact div_le_div_of_nonneg_left (norm_nonneg _) den
      ((mul_le_mul_of_nonneg_left step c0.le).trans apart)
  have β : |secondBeta h h' D| ≤ ‖D‖ / (c * |h'| ^ (s + 1)) := by
    refine (abs_secondBeta_le h h' D).trans ?_
    refine div_le_div_of_nonneg_left (norm_nonneg _) den ?_
    calc c * |h'| ^ (s + 1) = c * |h'| ^ s * |h'| := by rw [pow_succ]; ring
      _ ≤ |h ^ 2 - h' ^ 2| * |h'| := mul_le_mul_of_nonneg_right apart (abs_nonneg _)
  calc |secondAlpha h h' D| + |secondBeta h h' D| ≤ ‖D‖ / (c * |h'| ^ (s + 1)) + ‖D‖ / (c * |h'| ^ (s + 1)) :=
        add_le_add α β
    _ = 2 * ‖D‖ / (c * |h'| ^ (s + 1)) := by ring

/-- A defect of order the second height to the power `p + s + 1`, with the heights apart relative to the power `s`,
gives coefficients of order its power `p`. -/
theorem secondCoefficients_le_powOf {h h' c K : ℝ} {s p : ℕ} (c0 : 0 < c) (h'1 : |h'| ≤ 1) (h'0 : h' ≠ 0)
    (apart : c * |h'| ^ s ≤ |h ^ 2 - h' ^ 2|) {D : ℂ} (defect : ‖D‖ ≤ K * |h'| ^ (p + s + 1)) :
    |secondAlpha h h' D| + |secondBeta h h' D| ≤ 2 * K / c * |h'| ^ p := by
  have a0 : 0 < |h'| := abs_pos.mpr h'0
  refine (secondCoefficients_le_of_apartPow c0 h'1 h'0 apart D).trans ?_
  rw [div_le_iff₀ (by positivity)]
  calc 2 * ‖D‖ ≤ 2 * (K * |h'| ^ (p + s + 1)) := by linarith
    _ = 2 * K / c * |h'| ^ p * (c * |h'| ^ (s + 1)) := by
        field_simp
        rw [mul_assoc, ← pow_add, show p + (s + 1) = p + s + 1 by omega]

/-- The value of a strip test at a point of small height differs from a value within its Taylor error of a real
reference whose jets agree with the strip's up to the order `J` by a multiple of the height to the power `J + 1`. -/
theorem norm_sub_strip_le (O : StripTests r c κ) (a : κ) (j : Fin r) {f : ℂ} (refF : ℝ → ℂ) {u v B Bs Cf : ℝ}
    {J M : ℕ} (JM : J ≤ M) (hv : |v| ≤ 1) (near : |v| ≤ O.width / 4) (Cf0 : 0 ≤ Cf)
    (bounded : ∀ z ∈ interpolationStrip O.width, ‖O.value a z‖ ≤ Bs)
    (same : ∀ e ≤ J, realJet e (fun t => (O.reference a t j : ℂ)) u = realJet e refF u)
    (jets : ∀ e ≤ M, ‖realJet e refF u‖ ≤ B) (hf : ‖f - realTaylor M refF u v‖ ≤ Cf * |v| ^ (M + 1)) :
    ‖f - O.value a ((u : ℂ) + Complex.I * v) j‖ ≤
      (Cf + (J + 1).factorial * Bs / (O.width / 2) ^ (J + 1) + (M + 1) * B) * |v| ^ (J + 1) := by
  have w0 := O.width_positive
  have Bs0 : 0 ≤ Bs := (norm_nonneg _).trans (bounded 0 (by
    change |(0 : ℂ).im| < O.width
    simpa using w0))
  have hg := stripTests_verticalTaylor O a j J u near bounded 0 (Nat.zero_le _)
  simp only [realJet, Function.iterate_zero, id, Nat.sub_zero] at hg
  exact norm_sub_le_of_taylor refF (fun t => (O.reference a t j : ℂ)) JM hv Cf0 (by positivity) same jets hf hg

end Hilbert16.CleanRoom
