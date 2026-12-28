import Hilbert16.PackageProofs.RetainedContours.Construction.Exponential
/-! # Absorbing the free-jet Cauchy bound -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.PackageProofs.RetainedContours

/-- One reference floor absorbs the Cauchy factorial and rate powers at every
order in the finite jet list. Source `02-flags.tex:366–424`. -/
theorem initialFreeJetBudget_exists (B : ℝ) (cap : 1 ≤ B) (p N : ℕ) :
    ∃ floor : ℝ, ∀ {f rate c : ℝ} {s : ℕ}, floor ≤ f → 0 ≤ rate → 4 ≤ c → s ≤ N →
      rate ≤ B * f * (1 + Real.log f) ^ p →
      s.factorial * Real.exp (f + 2) * (32 * rate) ^ s ≤ Real.exp (c * f) := by
  obtain ⟨floor, poly⟩ := eventually_atTop.mp
    (eventually_poly_le_exp ((N.factorial : ℝ) * Real.exp 2 * (32 * B) ^ N) ((p + 1) * N))
  refine ⟨max 1 floor, ?_⟩
  intro f rate c s late nonnegative constant order rateBound
  have fOne : 1 ≤ f := (le_max_left _ _).trans late
  have fPositive : 0 < f := by linarith
  have baseOne : 1 ≤ 1 + f := by linarith
  have logNonnegative := Real.log_nonneg fOne
  have logLe := Real.log_le_sub_one_of_pos fPositive
  have powBound : (1 + Real.log f) ^ p ≤ (1 + f) ^ p :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have ratePoly : 32 * rate ≤ (32 * B) * (1 + f) ^ (p + 1) := calc
    _ ≤ 32 * (B * f * (1 + Real.log f) ^ p) := mul_le_mul_of_nonneg_left rateBound (by norm_num)
    _ ≤ 32 * (B * (1 + f) * (1 + f) ^ p) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul _ powBound (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = _ := by rw [pow_succ]; ring
  have rateBase : 1 ≤ (32 * B) * (1 + f) ^ (p + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ baseOne)
  have ratePowers : (32 * rate) ^ s ≤ (32 * B) ^ N * (1 + f) ^ ((p + 1) * N) := calc
    _ ≤ ((32 * B) * (1 + f) ^ (p + 1)) ^ s :=
      pow_le_pow_left₀ (by positivity) ratePoly _
    _ ≤ ((32 * B) * (1 + f) ^ (p + 1)) ^ N := pow_le_pow_right₀ rateBase order
    _ = _ := by rw [mul_pow, pow_mul]
  have factorial : (s.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le order
  have numerator := mul_le_mul factorial ratePowers (pow_nonneg (by positivity) _)
    (show (0 : ℝ) ≤ N.factorial by positivity)
  calc
    _ = Real.exp f * (Real.exp 2 * ((s.factorial : ℝ) * (32 * rate) ^ s)) := by
      rw [Real.exp_add]; ring
    _ ≤ Real.exp f * (Real.exp 2 * ((N.factorial : ℝ) *
        ((32 * B) ^ N * (1 + f) ^ ((p + 1) * N)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left numerator (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = Real.exp f * (((N.factorial : ℝ) * Real.exp 2 * (32 * B) ^ N) *
        (1 + f) ^ ((p + 1) * N)) := by ring
    _ ≤ Real.exp f * Real.exp f :=
      mul_le_mul_of_nonneg_left (poly f ((le_max_right _ _).trans late)) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [fPositive, constant])

#print axioms initialFreeJetBudget_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
