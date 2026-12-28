import Hilbert16.AdditiveA.Pending.ConjugateGronwall
/-! # Transport along a curve with bounded logarithmic speed -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set

/- Proof sketch. Apply `norm_le_of_deriv_sub_mul_le` on `[0, 1]` to `g θ = f (γ θ)` with
derivative `f' (γ θ) * γ' θ` (`HasDerivAt.comp`), `M θ = μ (γ θ)` with derivative
`m θ = μ' (γ θ) * γ' θ`, and `K = C κ`: `‖g' - m g‖ = ‖f' (γ θ) - μ' (γ θ) f (γ θ)‖ ‖γ' θ‖ ≤
C / ‖γ θ‖ ‖g θ‖ κ ‖γ θ‖ = C κ ‖g θ‖` (`γ θ ≠ 0`). -/
/-- Transport of a function whose derivative differs from `μ' f` by at most
`C / |ζ| · |f|` along a curve `γ` on `[0, 1]` with `|γ'| ≤ κ |γ|`. -/
theorem curve_transport {f f' μ μ' : ℂ → ℂ} {γ γ' : ℝ → ℂ} {C κ : ℝ} (hC : 0 ≤ C)
    (hκ0 : 0 ≤ κ) (hγ : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' θ) θ)
    (hγ0 : ∀ θ ∈ Icc (0 : ℝ) 1, γ θ ≠ 0) (hκ : ∀ θ ∈ Icc (0 : ℝ) 1, ‖γ' θ‖ ≤ κ * ‖γ θ‖)
    (hf : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' (γ θ)) (γ θ))
    (hμ : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt μ (μ' (γ θ)) (γ θ))
    (hle : ∀ θ ∈ Icc (0 : ℝ) 1, ‖f' (γ θ) - μ' (γ θ) * f (γ θ)‖ ≤ C / ‖γ θ‖ * ‖f (γ θ)‖) :
    ‖f (γ 1)‖ ≤ ‖f (γ 0)‖ * Real.exp ((μ (γ 1) - μ (γ 0)).re + C * κ) ∧
      ‖f (γ 0)‖ ≤ ‖f (γ 1)‖ * Real.exp (-(μ (γ 1) - μ (γ 0)).re + C * κ) := by
  have hnorm_pos : ∀ θ ∈ Icc (0 : ℝ) 1, 0 < ‖γ θ‖ := by
    intro θ hθ
    exact norm_pos_iff.mpr (hγ0 θ hθ)
  have hfcomp : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => f (γ t)) (f' (γ θ) * γ' θ) θ := by
    intro θ hθ
    convert (hf θ hθ).comp θ (hγ θ hθ) using 1
    rfl
  have hμcomp : ∀ θ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => μ (γ t)) (μ' (γ θ) * γ' θ) θ := by
    intro θ hθ
    convert (hμ θ hθ).comp θ (hγ θ hθ) using 1
    rfl
  have hres : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖f' (γ θ) * γ' θ - (μ' (γ θ) * γ' θ) * f (γ θ)‖ ≤
        (C * κ) * ‖f (γ θ)‖ := by
    intro θ hθ
    have hfactor :
        (f' (γ θ) - μ' (γ θ) * f (γ θ)) * γ' θ =
          f' (γ θ) * γ' θ - (μ' (γ θ) * γ' θ) * f (γ θ) := by ring
    calc
      ‖f' (γ θ) * γ' θ - (μ' (γ θ) * γ' θ) * f (γ θ)‖
          = ‖(f' (γ θ) - μ' (γ θ) * f (γ θ)) * γ' θ‖ := by rw [← hfactor]
      _ = ‖f' (γ θ) - μ' (γ θ) * f (γ θ)‖ * ‖γ' θ‖ := norm_mul _ _
      _ ≤ (C / ‖γ θ‖ * ‖f (γ θ)‖) * (κ * ‖γ θ‖) :=
        mul_le_mul (hle θ hθ) (hκ θ hθ) (norm_nonneg _) (by positivity)
      _ = (C * κ) * ‖f (γ θ)‖ := by
        have hq : ‖γ θ‖ ≠ 0 := (hnorm_pos θ hθ).ne'
        field_simp [hq]
  have htransport := norm_le_of_deriv_sub_mul_le
      (a := (0 : ℝ)) (b := 1) (K := C * κ)
      (f := fun θ : ℝ => f (γ θ))
      (F := fun θ : ℝ => f' (γ θ) * γ' θ)
      (M := fun θ : ℝ => μ (γ θ))
      (m := fun θ : ℝ => μ' (γ θ) * γ' θ)
      (by norm_num) (mul_nonneg hC hκ0) hfcomp hμcomp hres
  simpa using htransport

end Hilbert16.AdditiveA
