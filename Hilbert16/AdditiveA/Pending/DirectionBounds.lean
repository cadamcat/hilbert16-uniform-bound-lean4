import Hilbert16.AdditiveA.NeighborDefs
/-! # Real parts of the diagonal coefficient along the comparison path -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `|Z.re|, |Z.im| ≤ ‖Z‖ ≤ 1/4` (`Complex.abs_re_le_abs`, `Complex.abs_im_le_abs`).
(1) `(σ (1 + Z) t).re = σ t (1 + Z.re)` for real `σ, t`; with `σ t ≤ 0` and
`1 + Z.re ≥ 3/4` this is `≤ (3/4) σ t = -(3/4) |t|` (`|σ t| = |t|`). (2) For `ι = ± i`,
`(σ (1 + Z) (ι - σ)).re = σ Re(ι (1 + Z)) - (1 + Z.re)` (`σ² = 1`) with
`|Re (ι (1 + Z))| = |Z.im| ≤ 1/4`, hence `≤ 1/4 - 3/4 < 0`. (3) Similarly
`(σ (1 + Z) (-σ - ι)).re = -(1 + Z.re) - σ Re (ι (1 + Z)) ≤ -3/4 + 1/4`. Unfold
`lateralApex`, split on `upper` and on `σ`, then `simp [Complex.mul_re, …]` and `linarith`
with the bounds on `Z.re`, `Z.im`. -/
/-- With `|Z| ≤ 1/4`, the diagonal coefficient `σ (1 + Z)` decays along real
directions `t` with `σ t ≤ 0`, and does not grow along the two detour directions. -/
theorem lateral_direction_bounds {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) {Z : ℂ} (hZ : ‖Z‖ ≤ 1 / 4)
    (upper : Bool) :
    (∀ t : ℝ, σ * t ≤ 0 → ((σ : ℂ) * (1 + Z) * (t : ℂ)).re ≤ -(3 / 4) * |t|) ∧
    ((σ : ℂ) * (1 + Z) * (lateralApex upper - (σ : ℂ))).re ≤ 0 ∧
    ((σ : ℂ) * (1 + Z) * (-(σ : ℂ) - lateralApex upper)).re ≤ 0 := by
  have hRe : |Z.re| ≤ 1 / 4 := (Complex.abs_re_le_norm Z).trans hZ
  have hIm : |Z.im| ≤ 1 / 4 := (Complex.abs_im_le_norm Z).trans hZ
  have hReLo : -(1 / 4 : ℝ) ≤ Z.re := (abs_le.mp hRe).1
  have hImLo : -(1 / 4 : ℝ) ≤ Z.im := (abs_le.mp hIm).1
  have hImHi : Z.im ≤ 1 / 4 := (abs_le.mp hIm).2
  have hFactor : 3 / 4 ≤ 1 + Z.re := by linarith
  have hmul (t : ℝ) :
      (((σ : ℂ) * (1 + Z)) * (t : ℂ)).re = σ * (1 + Z.re) * t := by
    simp [Complex.mul_re]
  constructor
  · intro t ht
    rw [hmul]
    rcases hσ with hσ | hσ
    · rw [hσ] at ht ⊢
      have ht0 : 0 ≤ t := by linarith
      have hm := mul_le_mul_of_nonneg_right hFactor ht0
      calc
        (-1) * (1 + Z.re) * t = -((1 + Z.re) * t) := by ring
        _ ≤ -(3 / 4 * t) := by linarith
        _ = -(3 / 4) * |t| := by rw [abs_of_nonneg ht0]; ring
    · rw [hσ] at ht ⊢
      have ht0 : t ≤ 0 := by linarith
      have hm := mul_le_mul_of_nonpos_right hFactor ht0
      calc
        1 * (1 + Z.re) * t = (1 + Z.re) * t := by ring
        _ ≤ 3 / 4 * t := hm
        _ = -(3 / 4) * |t| := by rw [abs_of_nonpos ht0]; ring
  constructor
  · rcases hσ with hσ | hσ
    · subst σ
      cases upper <;> simp [lateralApex, Complex.mul_re] <;> linarith
    · subst σ
      cases upper <;> simp [lateralApex, Complex.mul_re] <;> linarith
  · rcases hσ with hσ | hσ
    · subst σ
      cases upper <;> simp [lateralApex, Complex.mul_re] <;> linarith
    · subst σ
      cases upper <;> simp [lateralApex, Complex.mul_re] <;> linarith

end Hilbert16.AdditiveA
