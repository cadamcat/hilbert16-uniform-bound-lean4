import Hilbert16.FlagPaths.EntireCap
import Hilbert16.FlagPaths.EntireCapDefs
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
/-! # Vertical cap jets when the cap child is polylogarithmically bounded -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.FlagPaths

/-- The entire cap jet bound has a polynomial factor in any positive
majorant for its child's real logarithm. The sector condition is needed
where the complex input is comparable to or larger than the cap value.
Source: `02-flags.tex:426–447,521–533`. -/
theorem initialCap_vertical_jets_of_majorant_exists {K : ℝ} (cap : 0 ≤ K)
    (N q : ℕ) :
    ∃ (C : ℝ) (power : ℕ), 0 ≤ C ∧
      ∀ {U : Set ℝ}, IsOpen U → ∀ {X G : ℝ → ℂ} {c : ℂ}, c ≠ 0 →
        VSm X U → VSm G U → ∀ {gap h : ℝ}, 1 ≤ h →
        (∀ w ∈ U, ∀ j, j ≤ N → ‖iteratedDeriv j X w‖ ≤ ‖X w‖) →
        VJ N (K * h ^ q) G U →
        (∀ w ∈ U, min ‖X w‖ ‖c * Complex.exp (G w)‖ ≤ 4 * gap) →
        (∀ w ∈ U, ‖c * Complex.exp (G w)‖ ≤ 2 * ‖X w‖ →
          ‖X w / (c * Complex.exp (G w))‖ / 2 ≤ (X w / (c * Complex.exp (G w))).re) →
        VJ N (C * gap * h ^ power)
          (fun w => c * Complex.exp (G w) * (1 - Complex.exp (-(X w / (c * Complex.exp (G w)))))) U := by
  let L := (N.factorial : ℝ) * 4 ^ N * (1 + K) ^ N
  let power := q * N
  let C := 4 * capCoreConst N * (1 + L) ^ N
  have LNonnegative : 0 ≤ L := by dsimp [L]; positivity
  have coreNonnegative := capCoreConst_nonneg N
  refine ⟨C, power * N, by dsimp [C]; positivity, ?_⟩
  intro U openU X G c cNonzero xSmooth gSmooth gap h hOne xJets gJets scale sector
  let M := K * h ^ q
  have hPower : 1 ≤ h ^ q := one_le_pow₀ hOne
  have MNonnegative : 0 ≤ M := mul_nonneg cap (zero_le_one.trans hPower)
  have growth : 1 + M ≤ (1 + K) * h ^ q := by
    rw [add_mul, one_mul]
    exact add_le_add hPower le_rfl
  have lambda : capLambda N M ≤ L * h ^ power := by
    unfold capLambda
    have bound := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [MNonnegative]) growth N)
      (by positivity : 0 ≤ (N.factorial : ℝ) * 4 ^ N)
    exact bound.trans_eq (by rw [mul_pow, ← pow_mul]; dsimp only [L, power]; ring)
  intro w hw r hr hrN
  have entire := entireCap_jets openU cNonzero xSmooth gSmooth hw MNonnegative
    (xJets w hw) (fun j hj hjN => gJets w hw j hj hjN) (sector w hw) r hr hrN
  let a := ‖X w‖ / ‖c * Complex.exp (G w)‖
  have aNonnegative : 0 ≤ a := by dsimp [a]; positivity
  have base : 1 ≤ 1 + min 1 a * capLambda N M := by
    have nonnegative := mul_nonneg (le_min zero_le_one aNonnegative) (zero_le_one.trans (capLambda_one_le N MNonnegative))
    linarith only [nonnegative]
  have baseBound : 1 + min 1 a * capLambda N M ≤ (1 + L) * h ^ power := by
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left 1 a)
      (zero_le_one.trans (capLambda_one_le N MNonnegative))
    have h₂ : 1 ≤ h ^ power := one_le_pow₀ hOne
    linarith only [h₁, h₂, lambda]
  have powered : (1 + min 1 a * capLambda N M) ^ r ≤ (1 + L) ^ N * h ^ (power * N) := by
    refine (pow_le_pow_right₀ base hrN).trans ?_
    have h₁ := pow_le_pow_left₀ (zero_le_one.trans base) baseBound N
    exact h₁.trans_eq (by rw [mul_pow, ← pow_mul])
  let amplitude := min ‖X w‖ ‖c * Complex.exp (G w)‖
  have amplitudeNonnegative : 0 ≤ amplitude := le_min (norm_nonneg _) (norm_nonneg _)
  have weightNonnegative : 0 ≤ (1 + L) ^ N * h ^ (power * N) :=
    mul_nonneg (pow_nonneg (by linarith only [LNonnegative]) _)
      (pow_nonneg (zero_le_one.trans hOne) _)
  refine entire.trans ?_
  calc
    _ ≤ capCoreConst N * amplitude * ((1 + L) ^ N * h ^ (power * N)) :=
      mul_le_mul_of_nonneg_left powered (mul_nonneg coreNonnegative amplitudeNonnegative)
    _ ≤ capCoreConst N * (4 * gap) * ((1 + L) ^ N * h ^ (power * N)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (scale w hw) coreNonnegative) weightNonnegative
    _ = C * gap * h ^ (power * N) := by dsimp only [C]; ring

/-- A polylogarithmic majorant for the child measures the cap jets in
the real gap's own scale. Source: `02-flags.tex:426–447,521–533`. -/
theorem initialLargeCap_vertical_jets_exists {K A : ℝ} (cap : 0 ≤ K) (AOne : 1 ≤ A)
    (N p q : ℕ) :
    ∃ (C : ℝ) (power : ℕ), 0 ≤ C ∧
      ∀ {U : Set ℝ}, IsOpen U → ∀ {X G : ℝ → ℂ} {c : ℂ}, c ≠ 0 →
        VSm X U → VSm G U → ∀ {gap f : ℝ}, 1 ≤ gap → 1 ≤ f → f ≤ A * plog p gap →
        (∀ w ∈ U, ∀ j, j ≤ N → ‖iteratedDeriv j X w‖ ≤ ‖X w‖) →
        VJ N (K * f * plog q f) G U →
        (∀ w ∈ U, min ‖X w‖ ‖c * Complex.exp (G w)‖ ≤ 4 * gap) →
        (∀ w ∈ U, ‖c * Complex.exp (G w)‖ ≤ 2 * ‖X w‖ →
          ‖X w / (c * Complex.exp (G w))‖ / 2 ≤ (X w / (c * Complex.exp (G w))).re) →
        VJ N (C * gap * plog power gap)
          (fun w => c * Complex.exp (G w) * (1 - Complex.exp (-(X w / (c * Complex.exp (G w)))))) U := by
  obtain ⟨C, power, nonnegative, bound⟩ := initialCap_vertical_jets_of_majorant_exists
    (K := K * (2 * A) ^ (q + 1)) (by positivity) N (q + 1)
  refine ⟨C, p * power, nonnegative, ?_⟩
  intro U openU X G c cNonzero xSmooth gSmooth gap f gapOne fOne fBound xJets gJets scale sector
  let h := plog p gap
  have hOne : 1 ≤ h := one_le_plog gapOne p
  have fBudget : 1 + f ≤ (2 * A) * h := by
    have threshold : 1 ≤ A * h := hOne.trans (le_mul_of_one_le_left (zero_le_one.trans hOne) AOne)
    linarith only [fBound, threshold]
  have budget : K * f * plog q f ≤ (K * (2 * A) ^ (q + 1)) * h ^ (q + 1) := by
    calc
      _ = K * (f * plog q f) := by ring
      _ ≤ K * (1 + f) ^ (q + 1) := mul_le_mul_of_nonneg_left (mul_plog_le fOne q) cap
      _ ≤ K * ((2 * A) * h) ^ (q + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [fOne]) fBudget _) cap
      _ = _ := by rw [mul_pow, mul_assoc]
  rw [plog_mul]
  exact bound openU cNonzero xSmooth gSmooth hOne xJets (gJets.mono budget) scale sector

#print axioms initialCap_vertical_jets_of_majorant_exists
#print axioms initialLargeCap_vertical_jets_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
