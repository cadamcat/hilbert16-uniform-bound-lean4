import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.NearRootBase
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.L3Schwarz
import Hilbert16.TerminalAnnuli.SwapData
/-!
# The annulus factor is near one at small profiles

At a realized ordinary block the factor is one at zero profiles and zero
state, so a Schwarz estimate in the profile directions bounds it near one.
Source: 09-subdivision.tex:233-254.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

private theorem factor_sub_center {k r : ℕ} (q : Space k) (V : ComplexSpace r) :
    Fin.append (Fin.append (complexify q) V) (fun _ : Fin 1 => (0 : ℂ)) -
      cellCenter (r := r) q =
      Fin.append (Fin.append (0 : ComplexSpace k) V) (fun _ : Fin 1 => (0 : ℂ)) := by
  ext l
  refine Fin.addCases (fun m => ?_) (fun m => ?_) l
  · refine Fin.addCases (fun n => ?_) (fun n => ?_) m
    · simp [cellCenter, complexify]
    · simp [cellCenter, complexify]
  · simp [cellCenter, complexify]

private theorem norm_factor_diff_le {k r : ℕ} (V : ComplexSpace r) :
    ‖Fin.append (Fin.append (0 : ComplexSpace k) V) (fun _ : Fin 1 => (0 : ℂ))‖ ≤ ‖V‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg V)).2 fun l => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) l
  · refine Fin.addCases (fun n => ?_) (fun n => ?_) m
    · simp
    · simpa using norm_le_pi_norm V n
  · simp

/- Proof sketch. Copy `near_center` (TerminalAnnuli/SwapData.lean): `w0 :=
cellCenter (N.factor.ordinary p)` (equal to the base point
`Fin.append (Fin.append (complexify ω) 0) 0`, see `cellCenter`), `v :=` the
argument minus `w0`, of norm `‖V‖`; `center_value_one N x hx` gives value one at
`w0`; `N.room x hx` puts `w0 + μ • v` in the domain for `‖μ‖ < R₁ := 2 r / ‖V‖`,
`r = N.factor.radius`; differences are bounded by `2 K`; `schwarz_line` at
`μ = 1` gives `‖F - 1‖ ≤ 2K / R₁ = K ‖V‖ / r`. The case `V = 0` is
`center_value_one`. -/
theorem factor_near_one (N : AnnulusData P ε) (x : Space (a + 2)) (hx : x ∈ P.region)
    (V : ComplexSpace N.profiles.count) (hV : ‖V‖ < N.factor.radius) :
    ‖N.factor.field.value (Fin.append (Fin.append
      (complexify (N.factor.ordinary (fun j => x (Fin.castAdd 2 j)))) V) (fun _ : Fin 1 => (0 : ℂ)))
      - 1‖ ≤ N.factor.field.bound * ‖V‖ / N.factor.radius := by
  set q := N.factor.ordinary (fun j => x (Fin.castAdd 2 j)) with hq
  set c := cellCenter (r := N.profiles.count) q with hc
  set w := Fin.append (Fin.append (complexify q) V) (fun _ : Fin 1 => (0 : ℂ)) with hw
  have h1 : N.factor.field.value c = 1 := center_value_one N x hx
  have hsub : ‖w - c‖ ≤ ‖V‖ := by
    rw [hw, hc, factor_sub_center]
    exact norm_factor_diff_le V
  by_cases hV0 : ‖V‖ = 0
  · have hV_zero : ‖w - c‖ = 0 := le_antisymm (hsub.trans (le_of_eq hV0)) (norm_nonneg _)
    have hwc : w = c := sub_eq_zero.mp (norm_eq_zero.mp hV_zero)
    rw [hwc, h1, sub_self, norm_zero, hV0, mul_zero, zero_div]
  · have hd : 0 < ‖V‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hV0)
    have hR := N.factor.radius_positive
    have hB := N.factor.field.bound_positive
    set R₁ := 2 * N.factor.radius / ‖V‖ with hR₁
    have hU : ∀ μ : ℂ, ‖μ‖ < R₁ → c + μ • (w - c) ∈ N.factor.field.domain := by
      intro μ hμ
      apply N.room x hx
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hμ' : ‖μ‖ * ‖V‖ < 2 * N.factor.radius := by
        rw [hR₁, lt_div_iff₀ hd] at hμ
        exact hμ
      calc ‖μ‖ * ‖w - c‖ ≤ ‖μ‖ * ‖V‖ := mul_le_mul_of_nonneg_left hsub (norm_nonneg μ)
        _ < 2 * N.factor.radius := hμ'
    have hb : ∀ μ : ℂ, ‖μ‖ < R₁ →
        ‖N.factor.field.value (c + μ • (w - c)) - N.factor.field.value c‖ ≤
          2 * N.factor.field.bound := by
      intro μ hμ
      have h2 := N.factor.field.bounded _ (hU μ hμ)
      have h3 := N.factor.field.bounded c (N.room x hx (mem_ball_self (by linarith)))
      calc ‖N.factor.field.value (c + μ • (w - c)) - N.factor.field.value c‖
          ≤ ‖N.factor.field.value (c + μ • (w - c))‖ + ‖N.factor.field.value c‖ :=
            norm_sub_le _ _
        _ ≤ 2 * N.factor.field.bound := by linarith
    have h1R : ‖(1 : ℂ)‖ < R₁ := by
      rw [norm_one, hR₁, lt_div_iff₀ hd]
      linarith
    have hs := schwarz_line N.factor.field.value N.factor.field.domain N.factor.field.analytic
      c (w - c) R₁ (2 * N.factor.field.bound) hU hb 1 h1R
    rw [one_smul, add_sub_cancel, norm_one, mul_one, h1] at hs
    have e : 2 * N.factor.field.bound / R₁ = N.factor.field.bound * ‖V‖ / N.factor.radius := by
      rw [hR₁]
      field_simp
    rw [e] at hs
    exact hs

end Hilbert16.PowerAnnuli
