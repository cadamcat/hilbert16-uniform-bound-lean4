import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.CoefficientBoundStep
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.MonomialBounds
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Local numerical bounds for all comparable coefficient jets -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem monoWeight_nonneg (μ : MixedMonomial) : 0 ≤ monoWeight μ := by
  unfold monoWeight
  positivity

/-- Numerical inequality of the derivative step (the factor `2 / (R / 2 ^ L)` of the Cauchy bound). -/
theorem jet_hk_numeric (Kp Λ R Bn Mw : ℝ) (L : ℕ) (hKp : 0 ≤ Kp) (hΛ : 0 ≤ Λ)
    (hR : 0 < R) (hBn : 0 ≤ Bn) (hMw : 0 ≤ Mw) :
    2 * (Kp * (Mw + (L : ℝ)) ^ L * Bn) / (R / 2 ^ L) * Λ ≤
      Kp * (2 ^ (L + 1) * Λ / R + Λ) * (Mw + ((L + 1 : ℕ) : ℝ)) ^ (L + 1) * Bn := by
  have hY0 : 0 ≤ Mw + (L : ℝ) := by positivity
  have hY : (Mw + (L : ℝ)) ^ L ≤ (Mw + ((L + 1 : ℕ) : ℝ)) ^ (L + 1) := by
    have hle : Mw + (L : ℝ) ≤ Mw + ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : (Mw + (L : ℝ)) ^ L ≤ (Mw + ((L + 1 : ℕ) : ℝ)) ^ L := pow_le_pow_left₀ hY0 hle L
    have hge : 1 ≤ Mw + ((L + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le L)
      linarith
    have h2 : (Mw + ((L + 1 : ℕ) : ℝ)) ^ L ≤ (Mw + ((L + 1 : ℕ) : ℝ)) ^ (L + 1) :=
      pow_le_pow_right₀ hge (Nat.le_succ L)
    exact h1.trans h2
  have hlhs : 2 * (Kp * (Mw + (L : ℝ)) ^ L * Bn) / (R / 2 ^ L) * Λ =
      (2 ^ (L + 1) * Λ / R) * Kp * (Mw + (L : ℝ)) ^ L * Bn := by
    field_simp
    ring
  rw [hlhs]
  have hc : 0 ≤ (2 ^ (L + 1) * Λ / R) * Kp * Bn := by positivity
  have hd : 0 ≤ Λ * Kp * Bn := by positivity
  have hZ : 0 ≤ (Mw + ((L + 1 : ℕ) : ℝ)) ^ (L + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hY hc, mul_nonneg hd hZ]

/-- Numerical inequality of the factor step. -/
theorem jet_factor_numeric (Kp Λ R Bn Mw : ℝ) (L : ℕ) (hKp : 0 ≤ Kp) (hΛ : 0 ≤ Λ)
    (hR : 0 < R) (hBn : 0 ≤ Bn) (hMw : 0 ≤ Mw) :
    (Mw + (L : ℝ)) * Λ * (Kp * (Mw + (L : ℝ)) ^ L * Bn) ≤
      Kp * (2 ^ (L + 1) * Λ / R + Λ) * (Mw + ((L + 1 : ℕ) : ℝ)) ^ (L + 1) * Bn := by
  have hY0 : 0 ≤ Mw + (L : ℝ) := by positivity
  have hle : Mw + (L : ℝ) ≤ Mw + ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hpow : (Mw + (L : ℝ)) ^ (L + 1) ≤ (Mw + ((L + 1 : ℕ) : ℝ)) ^ (L + 1) :=
    pow_le_pow_left₀ hY0 hle (L + 1)
  have hlhs : (Mw + (L : ℝ)) * Λ * (Kp * (Mw + (L : ℝ)) ^ L * Bn) =
      Λ * Kp * Bn * (Mw + (L : ℝ)) ^ (L + 1) := by
    ring
  rw [hlhs]
  have hd : 0 ≤ Λ * Kp * Bn := by positivity
  have hfac : 0 ≤ Kp * (2 ^ (L + 1) * Λ / R) * Bn := by positivity
  have hZ : 0 ≤ (Mw + ((L + 1 : ℕ) : ℝ)) ^ (L + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hpow hd, mul_nonneg hfac hZ]

theorem jet_coef_bound {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (R0 : MixedComplexRecipe S)
    (Ω Center : Set (MixedCoefficientPoint S × ℂ × ℂ)) (R Λ : ℝ) (hR : 0 < R) (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ j : Fin a, |(C.layout (Pi.single j 1)).1| + |(C.layout (Pi.single j 1)).2.1| +
      ‖(mixedDirection (C.layout (Pi.single j 1))).2‖ ≤ Λ)
    (hs0 : ∀ n, (R0.monomial n).slope = 0)
    (hball : ∀ z0 ∈ Center, Metric.ball z0 R ⊆ Ω)
    (Pc : ℕ → Prop)
    (hbase_an : ∀ n, Pc n → AnalyticOnNhd ℂ
      (fun w : MixedCoefficientPoint S × ℂ × ℂ => R0.coefficient n w.1 w.2.1 w.2.2) Ω)
    (Bb : ℕ → ℝ) (hbb : ∀ n, Pc n → ∀ w ∈ Ω, ‖R0.coefficient n w.1 w.2.1 w.2.2‖ ≤ Bb n) :
    ∀ L : ℕ, ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ word : List (Fin a), word.length = L → ∀ p : ℕ, Pc (p / 11 ^ L) →
      ∀ z0 ∈ Center,
      AnalyticOnNhd ℂ
        (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
          (MixedComplexRecipe.jet C word R0).coefficient p w.1 w.2.1 w.2.2)
        (Metric.ball z0 (R / 2 ^ L)) ∧
      ∀ w ∈ Metric.ball z0 (R / 2 ^ L),
        ‖(MixedComplexRecipe.jet C word R0).coefficient p w.1 w.2.1 w.2.2‖ ≤
          Kc * (monoWeight (R0.monomial (p / 11 ^ L)) + (L : ℝ)) ^ L * Bb (p / 11 ^ L) := by
  intro L
  induction L with
  | zero =>
    refine ⟨1, zero_le_one, fun word hword p hp z0 hz0 => ?_⟩
    have hw : word = [] := List.eq_nil_of_length_eq_zero hword
    subst hw
    have hsub := hball z0 hz0
    simp only [MixedComplexRecipe.jet, pow_zero, div_one, Nat.div_one, Nat.cast_zero, add_zero,
      one_mul]
    have hp' : Pc p := by simpa using hp
    exact ⟨(hbase_an p hp').mono hsub, fun w hw => hbb p hp' w (hsub hw)⟩
  | succ L ih =>
    obtain ⟨Kp, hKp0, hKp⟩ := ih
    refine ⟨Kp * (2 ^ (L + 1) * Λ / R + Λ),
      mul_nonneg hKp0 (add_nonneg (div_nonneg (mul_nonneg (by positivity) hΛ0) hR.le) hΛ0), ?_⟩
    intro word hword p hp z0 hz0
    cases word with
    | nil => simp at hword
    | cons j rest =>
      have hrest : rest.length = L := by simpa using hword
      have hJ : MixedComplexRecipe.jet C (j :: rest) R0 = MixedComplexRecipe.derivative
          (mixedDirection (C.layout (Pi.single j 1))) (C.layout (Pi.single j 1)).1
          (C.layout (Pi.single j 1)).2.1 (MixedComplexRecipe.jet C rest R0) := rfl
      rw [hJ]
      have hdiv : p / 11 / 11 ^ L = p / 11 ^ (L + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      obtain ⟨hanI, hbdI⟩ := hKp rest hrest (p / 11) (by rw [hdiv]; exact hp) z0 hz0
      rw [hdiv] at hbdI
      have hr : 0 < R / 2 ^ L := div_pos hR (by positivity)
      have hrad : R / 2 ^ (L + 1) = R / 2 ^ L / 2 := by rw [pow_succ, div_div]
      have hBn0 : 0 ≤ Bb (p / 11 ^ (L + 1)) :=
        le_trans (norm_nonneg _) (hbb _ hp z0 (hball z0 hz0 (Metric.mem_ball_self hR)))
      have hMw0 : 0 ≤ monoWeight (R0.monomial (p / 11 ^ (L + 1))) := monoWeight_nonneg _
      have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have hbase0 : 0 ≤ monoWeight (R0.monomial (p / 11 ^ (L + 1))) + (L : ℝ) := by linarith
      have hM0 : 0 ≤ Kp * (monoWeight (R0.monomial (p / 11 ^ (L + 1))) + (L : ℝ)) ^ L *
          Bb (p / 11 ^ (L + 1)) :=
        mul_nonneg (mul_nonneg hKp0 (pow_nonneg hbase0 _)) hBn0
      have hcoef : ∀ u ∈ Metric.ball z0 (R / 2 ^ L),
          (MixedComplexRecipe.derivative (mixedDirection (C.layout (Pi.single j 1)))
            (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1
            (MixedComplexRecipe.jet C rest R0)).coefficient p u.1 u.2.1 u.2.2 =
          if p % 11 = 0 then
            fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
                (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) w.1 w.2.1 w.2.2) u
              ((mixedDirection (C.layout (Pi.single j 1))).2, ((0 : ℂ), (0 : ℂ))) +
            (mixedDirection (C.layout (Pi.single j 1))).1.1 *
              fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
                (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) w.1 w.2.1 w.2.2) u
                ((0 : MixedCoefficientPoint S), ((1 : ℂ), (0 : ℂ))) +
            (mixedDirection (C.layout (Pi.single j 1))).1.2 *
              fderiv ℂ (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
                (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) w.1 w.2.1 w.2.2) u
                ((0 : MixedCoefficientPoint S), ((0 : ℂ), (1 : ℂ)))
          else mixedMonomialFactor ((MixedComplexRecipe.jet C rest R0).monomial (p / 11))
              (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1 (p % 11) *
              (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) u.1 u.2.1 u.2.2 := fun u hu =>
        derivative_coefficient (mixedDirection (C.layout (Pi.single j 1)))
          (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1
          (MixedComplexRecipe.jet C rest R0) p u ((hanI u hu).differentiableAt)
      have hV11 : ‖(mixedDirection (C.layout (Pi.single j 1))).1.1‖ =
          |(C.layout (Pi.single j 1)).1| := by
        show ‖(((C.layout (Pi.single j 1)).1 : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hV12 : ‖(mixedDirection (C.layout (Pi.single j 1))).1.2‖ =
          |(C.layout (Pi.single j 1)).2.1| := by
        show ‖(((C.layout (Pi.single j 1)).2.1 : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hΛj := hΛ j
      have hΛX : ‖(mixedDirection (C.layout (Pi.single j 1))).2‖ +
          ‖(mixedDirection (C.layout (Pi.single j 1))).1.1‖ +
          ‖(mixedDirection (C.layout (Pi.single j 1))).1.2‖ ≤ Λ := by
        rw [hV11, hV12]
        linarith
      by_cases hk : p % 11 = 0
      · have hG := jet_deriv_step
          (fun w : MixedCoefficientPoint S × ℂ × ℂ =>
            (MixedComplexRecipe.jet C rest R0).coefficient (p / 11) w.1 w.2.1 w.2.2)
          z0 (R / 2 ^ L) _ Λ hr hM0 hanI hbdI
          (mixedDirection (C.layout (Pi.single j 1))).2
          (mixedDirection (C.layout (Pi.single j 1))).1.1
          (mixedDirection (C.layout (Pi.single j 1))).1.2 hΛX
        refine ⟨?_, ?_⟩
        · refine (analyticOnNhd_congr Metric.isOpen_ball hG.1 fun u hu => ?_).mono
            (Metric.ball_subset_ball (by rw [hrad]; linarith))
          rw [hcoef u hu, if_pos hk]
        · intro w hw
          rw [hrad] at hw
          have hwr : w ∈ Metric.ball z0 (R / 2 ^ L) := Metric.ball_subset_ball (by linarith) hw
          rw [hcoef w hwr, if_pos hk]
          refine (hG.2 w hw).trans ?_
          exact le_trans (le_of_eq (by ring))
            (jet_hk_numeric Kp Λ R (Bb (p / 11 ^ (L + 1)))
              (monoWeight (R0.monomial (p / 11 ^ (L + 1)))) L hKp0 hΛ0 hR hBn0 hMw0)
      · refine ⟨?_, ?_⟩
        · refine (analyticOnNhd_congr Metric.isOpen_ball
            ((analyticOnNhd_const (v := mixedMonomialFactor
              ((MixedComplexRecipe.jet C rest R0).monomial (p / 11))
              (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1 (p % 11))).mul hanI)
            fun u hu => ?_).mono (Metric.ball_subset_ball (by rw [hrad]; linarith))
          rw [hcoef u hu, if_neg hk]
        · intro w hw
          rw [hrad] at hw
          have hwr : w ∈ Metric.ball z0 (R / 2 ^ L) := Metric.ball_subset_ball (by linarith) hw
          rw [hcoef w hwr, if_neg hk]
          have hs := jet_monomial_slope_zero C R0 hs0 rest (p / 11)
          have hfac := norm_mixedMonomialFactor_le
            ((MixedComplexRecipe.jet C rest R0).monomial (p / 11)) hs
            (C.layout (Pi.single j 1)).1 (C.layout (Pi.single j 1)).2.1 (p % 11)
          have hμ := (jet_monomial_weight C R0 rest (p / 11)).1
          rw [hrest, hdiv] at hμ
          have hvLW : |(C.layout (Pi.single j 1)).1| + |(C.layout (Pi.single j 1)).2.1| ≤ Λ := by
            have := norm_nonneg ((mixedDirection (C.layout (Pi.single j 1))).2)
            linarith
          have hfl := le_trans hfac (mul_le_mul hμ hvLW (add_nonneg (abs_nonneg _) (abs_nonneg _)) hbase0)
          have hGw := hbdI w hwr
          rw [norm_mul]
          refine le_trans (mul_le_mul hfl hGw (norm_nonneg _) (mul_nonneg hbase0 hΛ0)) ?_
          exact jet_factor_numeric Kp Λ R (Bb (p / 11 ^ (L + 1)))
            (monoWeight (R0.monomial (p / 11 ^ (L + 1)))) L hKp0 hΛ0 hR hBn0 hMw0

end Hilbert16.MixedLayers.MixedChargeExpansion
