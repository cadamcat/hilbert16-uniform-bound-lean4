import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockActual
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.BoxKernels.PowerNozero.LongSubarc
import Hilbert16.BoxKernels.PowerNozero.MainPath
import Hilbert16.BoxKernels.PowerNozero.SpecCover
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# Estimates for the nozero box catalog

On a long passage the power clock at both ends is at most twice its
increment, so the coefficient monomial is small at both ends; trimming a
clock length multiplies a decaying monomial by the exponential of minus its
rate times the trim. With these, the trimmed one-rate arguments of a long
actual passage lie in a library room.
Source: 10-terminal.tex:179-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ); linarith

/-- Two positive values with ratio `exp u`, `|u| ≥ 1`, are at most twice their
difference. -/
theorem le_two_abs_sub_of_ratio {x y u : ℝ} (hx : 0 < x) (hxy : y = x * Real.exp u)
    (hu : 1 ≤ |u|) : x ≤ 2 * |y - x| ∧ y ≤ 2 * |y - x| := by
  rcases le_or_gt 0 u with h0 | h0
  · have hu1 : 1 ≤ u := by rwa [abs_of_nonneg h0] at hu
    have he : 2 ≤ Real.exp u := le_trans two_le_exp_one (Real.exp_le_exp.mpr hu1)
    have hy : 2 * x ≤ y := by rw [hxy]; nlinarith
    rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · have hu1 : u ≤ -1 := by rw [abs_of_neg h0] at hu; linarith
    have he : Real.exp u ≤ 1 / 2 := by
      have h1 : Real.exp u ≤ Real.exp (-1) := Real.exp_le_exp.mpr hu1
      have h2 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have h3 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; simpa using two_le_exp_one
      linarith
    have hypos : 0 < y := by rw [hxy]; exact mul_pos hx (Real.exp_pos u)
    have hy : 2 * y ≤ x := by rw [hxy]; nlinarith
    rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith

/-- A decaying monomial after a trim. -/
theorem mono_trim_left {c ρ σ Δ τ : ℝ} (hτ : 0 < τ) (hσ : σ * σ = 1) (hneg : σ * ρ < 0) :
    |c * Real.rpow (Real.exp (Real.log τ + σ * Δ)) ρ| =
      |c * Real.rpow τ ρ| * Real.exp (-(|ρ| * Δ)) := by
  have hσabs : |σ| = 1 := by
    have h1 : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
    nlinarith [abs_nonneg σ]
  have hρ : |ρ| = -(σ * ρ) := by
    have h1 : |ρ| = |σ * ρ| := by rw [abs_mul, hσabs, one_mul]
    rw [h1, abs_of_neg hneg]
  rw [Real.rpow_eq_pow, Real.rpow_eq_pow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    Real.rpow_def_of_pos hτ]
  simp only [abs_mul, Real.abs_exp]
  rw [mul_assoc, ← Real.exp_add, hρ]
  congr 2
  ring

theorem mono_trim_right {c ρ σ Δ τ : ℝ} (hτ : 0 < τ) (hσ : σ * σ = 1) (hpos : ¬ σ * ρ < 0) :
    |c * Real.rpow (Real.exp (Real.log τ - σ * Δ)) ρ| =
      |c * Real.rpow τ ρ| * Real.exp (-(|ρ| * Δ)) := by
  have hσabs : |σ| = 1 := by
    have h1 : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
    nlinarith [abs_nonneg σ]
  have hρ : |ρ| = σ * ρ := by
    have h1 : |ρ| = |σ * ρ| := by rw [abs_mul, hσabs, one_mul]
    rw [h1, abs_of_nonneg (not_lt.mp hpos)]
  rw [Real.rpow_eq_pow, Real.rpow_eq_pow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    Real.rpow_def_of_pos hτ]
  simp only [abs_mul, Real.abs_exp]
  rw [mul_assoc, ← Real.exp_add, hρ]
  congr 2
  ring

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (N : TerminalBoxForm P ε)

/-- Membership of a main point in a layer room from its five admission
conditions. -/
theorem mainPoint_mem_domain (L : BoxLayerData N.profiles.count N.factor.ordinaryCount)
    (M : LayerRoom L.spec) (D σ : ℝ) (p : Space a) (τ₁ z₁ τ₂ : ℝ)
    (hrate : M.thr < σ * (Real.log τ₂ - Real.log τ₁) / D)
    (hl : ‖leftAmp N σ p τ₁‖ < M.amp) (hr : ‖rightAmp N σ p τ₂‖ < M.amp)
    (hz : |z₁ - L.stateCenter| < M.inRad) (hp : ‖N.factor.ordinary p - L.parameterCenter‖ < M.pSlack) :
    mainPoint N L D σ p τ₁ z₁ τ₂ ∈ M.domain := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show M.thr < layerRate _ _ _ _
    erw [mainPoint_rate]; exact hrate
  · show ‖layerLeft _ _ _ _‖ < M.amp
    erw [mainPoint_left]; exact hl
  · show ‖layerRight _ _ _ _‖ < M.amp
    erw [mainPoint_right]; exact hr
  · show |layerInput _ _ _ _ - L.spec.base.stateCenter| < M.inRad
    erw [mainPoint_input]; exact hz
  · show ‖layerParam _ _ _ _ - L.spec.base.parameterCenter‖ < M.pSlack
    erw [mainPoint_param]; exact hp

#print axioms le_two_abs_sub_of_ratio
#print axioms mono_trim_left
#print axioms mainPoint_mem_domain

end Hilbert16.BoxKernels
