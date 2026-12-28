import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.NearRootBase
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.L3Cell
/-!
# Diagonal profiles of the near-root band are small

On the band `|log(kT/U)| < ρ₀` with `k > 0`, the diagonal monomial
`χ_j k^{β_j} T^{a_j + β_j}` equals `X_j (kT/U)^{β_j}` with the annulus profile
`X_j = χ_j T^{a_j} U^{β_j}`, so it is at most `ε e^{B}` when `|β_j| ≤ B`.
Source: 10-terminal.tex:404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

private theorem rpow_le_exp_of_log_lt {r ρ₀ B β : ℝ} (hr : 0 < r) (hlog : |Real.log r| < ρ₀)
    (hρ₀ : ρ₀ ≤ 1) (hB : |β| ≤ B) :
    r ^ β ≤ Real.exp B := by
  have h3 : |Real.log r| ≤ 1 := hlog.le.trans hρ₀
  have h5 : Real.log r * β ≤ B := by
    calc Real.log r * β ≤ |Real.log r * β| := le_abs_self _
      _ = |Real.log r| * |β| := abs_mul _ _
      _ ≤ 1 * |β| := mul_le_mul_of_nonneg_right h3 (abs_nonneg β)
      _ = |β| := one_mul _
      _ ≤ B := hB
  rw [Real.rpow_def_of_pos hr β]
  exact Real.exp_le_exp.mpr h5

private theorem mul_rpow_bound {X Y ε B : ℝ} (hX : |X| < ε) (hY_pos : 0 < Y)
    (hY_le : Y ≤ Real.exp B) :
    |X * Y| < ε * Real.exp B := by
  rw [abs_mul, abs_of_pos hY_pos]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hY_le (abs_nonneg X))
    (mul_lt_mul_of_pos_right hX (Real.exp_pos B))

/- Proof sketch. Write `p`, `T = (P.coordinate x).1 > 0` (`P.positive_clock`),
`U = (P.coordinate x).2 > 0` (`N.positive_state`), `k = N.amplitude p > 0`
(`hx.2.1`), `r = swapRatio N x = k T / U` (`abs_of_pos`). With
`Real.rpow_add`, `Real.mul_rpow`, `Real.div_rpow`:
`nrCoef N j p * T ^ (a_j + β_j) = (χ_j * T ^ a_j * U ^ β_j) * r ^ β_j`, and the first
factor is `N.profiles.value p T U j`, of absolute value `< ε` by
`(N.bounds x hx.1).1 j`. Then `r ^ β_j = exp (β_j * log r) ≤ exp (|β_j| * |log r|)
≤ exp (B * ρ₀) ≤ exp B` (`Real.rpow_def_of_pos`, `hx.2.2`, `hρ₀`, `hB j`). If
`ε ≤ 0` the bound `|X_j| < ε` is impossible, so `0 < ε` may be assumed. -/
theorem nearRoot_profile_bound (N : AnnulusData P ε) {ρ₀ B : ℝ} (hρ₀ : ρ₀ ≤ 1)
    (hB : ∀ j, |(N.profiles.statePower j : ℝ)| ≤ B) :
    ∀ x ∈ P.region ∩ nearRootSet N ρ₀, ∀ j,
      |nrCoef N j (fun i => x (Fin.castAdd 2 i)) *
        Real.rpow (P.coordinate x).1 (nrRate N j : ℝ)| < ε * Real.exp B := by
  intro x hx j
  have hxP := hx.1
  have hxN := hx.2
  have hk_pos : 0 < N.amplitude (fun i => x (Fin.castAdd 2 i)) := hxN.1
  have hlog_r : |Real.log (swapRatio N x)| < ρ₀ := hxN.2
  have hτ_pos : 0 < (P.coordinate x).1 := P.positive_clock x hxP
  have hU_pos : 0 < (P.coordinate x).2 := N.positive_state x hxP
  have hr_pos : 0 < swapRatio N x := swapRatio_pos N x hxP
  have hr_eq : swapRatio N x = N.amplitude (fun i => x (Fin.castAdd 2 i)) * (P.coordinate x).1 / (P.coordinate x).2 := by
    unfold swapRatio
    rw [abs_of_pos hk_pos]
  have hUr : (P.coordinate x).2 * swapRatio N x =
      N.amplitude (fun i => x (Fin.castAdd 2 i)) * (P.coordinate x).1 := by
    rw [hr_eq, mul_div_cancel₀ _ hU_pos.ne']
  have hUr_pow : ((P.coordinate x).2 * swapRatio N x) ^ (N.profiles.statePower j : ℝ) =
      (P.coordinate x).2 ^ (N.profiles.statePower j : ℝ) *
        swapRatio N x ^ (N.profiles.statePower j : ℝ) :=
    Real.mul_rpow hU_pos.le hr_pos.le
  have hkτ_pow : (N.amplitude (fun i => x (Fin.castAdd 2 i)) * (P.coordinate x).1) ^
        (N.profiles.statePower j : ℝ) =
      (N.amplitude (fun i => x (Fin.castAdd 2 i))) ^ (N.profiles.statePower j : ℝ) *
        (P.coordinate x).1 ^ (N.profiles.statePower j : ℝ) :=
    Real.mul_rpow hk_pos.le hτ_pos.le
  have h_mid : (N.amplitude (fun i => x (Fin.castAdd 2 i))) ^ (N.profiles.statePower j : ℝ) *
        (P.coordinate x).1 ^ (N.profiles.statePower j : ℝ) =
      (P.coordinate x).2 ^ (N.profiles.statePower j : ℝ) *
        swapRatio N x ^ (N.profiles.statePower j : ℝ) := by
    rw [← hkτ_pow, ← hUr, hUr_pow]
  have h_rate : (nrRate N j : ℝ) =
      (N.profiles.clockPower j : ℝ) + (N.profiles.statePower j : ℝ) := by
    unfold nrRate
    exact Rat.cast_add _ _
  have h_rpow_add : (P.coordinate x).1 ^ (nrRate N j : ℝ) =
      (P.coordinate x).1 ^ (N.profiles.clockPower j : ℝ) *
        (P.coordinate x).1 ^ (N.profiles.statePower j : ℝ) := by
    rw [h_rate]
    exact Real.rpow_add hτ_pos _ _
  have h_eq : nrCoef N j (fun i => x (Fin.castAdd 2 i)) *
        (P.coordinate x).1 ^ (nrRate N j : ℝ) =
      N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 (P.coordinate x).2 j *
        swapRatio N x ^ (N.profiles.statePower j : ℝ) := by
    unfold nrCoef ScalarProfiles.value
    dsimp
    rw [h_rpow_add]
    calc (N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)) *
            (N.amplitude (fun i => x (Fin.castAdd 2 i))) ^ (N.profiles.statePower j : ℝ)) *
          ((P.coordinate x).1 ^ (N.profiles.clockPower j : ℝ) *
            (P.coordinate x).1 ^ (N.profiles.statePower j : ℝ))
      _ = (N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)) *
            (P.coordinate x).1 ^ (N.profiles.clockPower j : ℝ)) *
          ((N.amplitude (fun i => x (Fin.castAdd 2 i))) ^ (N.profiles.statePower j : ℝ) *
            (P.coordinate x).1 ^ (N.profiles.statePower j : ℝ)) := by ring
      _ = (N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)) *
            (P.coordinate x).1 ^ (N.profiles.clockPower j : ℝ)) *
          ((P.coordinate x).2 ^ (N.profiles.statePower j : ℝ) *
            swapRatio N x ^ (N.profiles.statePower j : ℝ)) := by rw [h_mid]
      _ = (N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)) *
            (P.coordinate x).1 ^ (N.profiles.clockPower j : ℝ) *
            (P.coordinate x).2 ^ (N.profiles.statePower j : ℝ)) *
          swapRatio N x ^ (N.profiles.statePower j : ℝ) := by ring
  change |nrCoef N j (fun i => x (Fin.castAdd 2 i)) *
    (P.coordinate x).1 ^ (nrRate N j : ℝ)| < ε * Real.exp B
  rw [h_eq]
  have hX : |N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 (P.coordinate x).2 j| < ε :=
    (N.bounds x hxP).1 j
  have hY_pos : 0 < swapRatio N x ^ (N.profiles.statePower j : ℝ) :=
    Real.rpow_pos_of_pos hr_pos _
  have hY_le : swapRatio N x ^ (N.profiles.statePower j : ℝ) ≤ Real.exp B :=
    rpow_le_exp_of_log_lt hr_pos hlog_r hρ₀ (hB j)
  exact mul_rpow_bound hX hY_pos hY_le

end Hilbert16.PowerAnnuli
