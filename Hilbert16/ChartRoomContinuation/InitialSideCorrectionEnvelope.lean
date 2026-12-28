import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.SmallJetWindows
/-! # Common bounds for local side corrections -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint

/-- Localize each correction about its selected column. The capped unit-window
supremum is one vanishing modulus for the resulting corrections over the
whole family. Source `04-calculus.tex:46–57,795–812`. -/
theorem initialSideCorrection_exists
    {ι : Type} (ω : VanishingModulus) (column amplitude : ι → ℝ)
    (amplitudeNonnegative : ∀ i, 0 ≤ amplitude i)
    (amplitudeSmall : ∀ i, amplitude i ≤ 1 / 100)
    (amplitudeBound : ∀ i, amplitude i ≤ ω.value (column i)) :
    ∃ correction : ι → ℝ → ℝ, (∀ i, Continuous (correction i)) ∧
      (∀ i, correction i (column i) = amplitude i) ∧
      ∀ i u, 0 ≤ correction i u ∧ correction i u ≤ 1 / 100 ∧
        correction i u ≤ (ω.windowSup 1 (1 / 100) (by norm_num)).value u := by
  let correction (i : ι) (u : ℝ) := amplitude i * max 0 (1 - |u - column i|)
  refine ⟨correction, ?_, ?_, ?_⟩
  · intro i
    exact continuous_const.mul (continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs))
  · intro i
    simp [correction]
  · intro i u
    have nonnegative : 0 ≤ correction i u :=
      mul_nonneg (amplitudeNonnegative i) (le_max_left _ _)
    have bound : correction i u ≤ amplitude i := by
      conv_rhs => rw [← mul_one (amplitude i)]
      exact mul_le_mul_of_nonneg_left
        (max_le (by norm_num) (by linarith only [abs_nonneg (u - column i)])) (amplitudeNonnegative i)
    refine ⟨nonnegative, bound.trans (amplitudeSmall i), ?_⟩
    by_cases inWindow : |u - column i| ≤ 1
    · exact bound.trans ((le_min (amplitudeBound i) (amplitudeSmall i)).trans
        (ω.le_windowSupValue inWindow))
    · have off : 1 - |u - column i| ≤ 0 := by linarith only [lt_of_not_ge inWindow]
      have zero : correction i u = 0 := by simp only [correction, max_eq_left off, mul_zero]
      rw [zero]
      exact (ω.windowSup 1 (1 / 100) (by norm_num)).nonnegative u

#print axioms initialSideCorrection_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
