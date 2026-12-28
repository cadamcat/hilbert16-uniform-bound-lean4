import Hilbert16.Blueprint.Controls
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# The transverse coefficient of a linearized root branch does not vanish
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives

private theorem argOrdC_setStateC {k r : ℕ} (w : ComplexSpace (k + r + 1)) (ζ : ℂ) :
    argOrdC (setStateC w ζ) = argOrdC w := by
  funext i
  simp only [argOrdC, setStateC]
  rw [Function.update_of_ne]
  exact (Fin.castSucc_lt_last _).ne

private theorem argProfC_setStateC {k r : ℕ} (w : ComplexSpace (k + r + 1)) (ζ : ℂ) :
    argProfC (setStateC w ζ) = argProfC w := by
  funext i
  simp only [argProfC, setStateC]
  rw [Function.update_of_ne]
  exact (Fin.castSucc_lt_last _).ne

/-
Proof sketch:
`0 < ρ₂` from `L.root_near w hw`. Suppose `b := stateDeriv g (setStateC w (L.root w)) = 0`.
Let `ζ := L.root w + ρ₂/2` and `w' := setStateC w ζ`. Then `w' ∈ baseBoxC ω₀ ρ₁` and
`L.root w' = L.root w` (`root_read`; `argOrdC`/`argProfC` do not see the last slot),
`‖w' last - L.root w'‖ = ρ₂/2 < ρ₂`, and `setStateC w' (L.root w') = setStateC w (L.root w)`
(`Function.update_idem`). `L.lin_eq w'` gives `stateDeriv L.lin w' * g w' = b * L.lin w' = 0`,
and `L.lin_regular w'` gives `g (setStateC w ζ) = 0`. Since `‖ζ - ζ₀‖ < 3ρ₂/2 < 4ρ₂`,
`L.root_unique w hw ζ` forces `ζ = L.root w`, contradicting `ρ₂/2 ≠ 0`.
-/
/-- The transverse coefficient `b = ∂_z g(ω, X, c)` does not vanish on the base box. -/
theorem ZeroLinearization.stateDeriv_root_ne {k r : ℕ} {g : ComplexSpace (k + r + 1) → ℂ}
    {rt : Fin r → ℚ} {ω₀ : ComplexSpace k} {ζ₀ : ℂ} {ρ₁ ρ₂ M₁ C₁ : ℝ}
    (L : ZeroLinearization g rt ω₀ ζ₀ ρ₁ ρ₂ M₁ C₁) {w : ComplexSpace (k + r + 1)}
    (hw : w ∈ baseBoxC ω₀ ρ₁) :
    stateDeriv g (setStateC w (L.root w)) ≠ 0 := by
  have hρ₂ : 0 < ρ₂ := lt_of_le_of_lt (norm_nonneg _) (L.root_near w hw)
  intro hb
  let ζ : ℂ := L.root w + (ρ₂ / 2 : ℝ)
  let w' : ComplexSpace (k + r + 1) := setStateC w ζ
  have hbase : w' ∈ baseBoxC ω₀ ρ₁ := by
    change ‖argOrdC w' - ω₀‖ < ρ₁ ∧ ‖argProfC w'‖ < ρ₁
    change ‖argOrdC w - ω₀‖ < ρ₁ ∧ ‖argProfC w‖ < ρ₁ at hw
    have ho : argOrdC w' = argOrdC w := by
      dsimp [w']
      exact argOrdC_setStateC w ζ
    have hp : argProfC w' = argProfC w := by
      dsimp [w']
      exact argProfC_setStateC w ζ
    rw [ho, hp]
    exact hw
  have hroot : L.root w' = L.root w :=
    L.root_read w' w (by simpa only [w'] using argOrdC_setStateC w ζ)
      (by simpa only [w'] using argProfC_setStateC w ζ)
  have hstate : w' (Fin.last (k + r)) = ζ := by
    simp [w', setStateC]
  have hhalf : 0 < ρ₂ / 2 := by linarith
  have hdistRoot : ‖ζ - L.root w‖ = ρ₂ / 2 := by
    rw [show ζ - L.root w = (ρ₂ / 2 : ℝ) by
      dsimp [ζ]
      push_cast
      ring]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hhalf]
  have hdist : ‖w' (Fin.last (k + r)) - L.root w'‖ < ρ₂ := by
    rw [hstate, hroot, hdistRoot]
    linarith
  have hnear : ‖ζ - ζ₀‖ < 4 * ρ₂ := by
    calc
      ‖ζ - ζ₀‖ = ‖(ζ - L.root w) + (L.root w - ζ₀)‖ := by congr 1 <;> abel
      _ ≤ ‖ζ - L.root w‖ + ‖L.root w - ζ₀‖ := norm_add_le _ _
      _ < 4 * ρ₂ := by rw [hdistRoot]; linarith [L.root_near w hw]
  have hset : setStateC w' (L.root w') = setStateC w (L.root w) := by
    rw [hroot]
    funext i
    by_cases hi : i = Fin.last (k + r)
    · subst i
      simp [w', setStateC]
    · simp [w', setStateC, hi]
  have hlin := L.lin_eq w' hbase hdist
  rw [hset, hb] at hlin
  have hregular := L.lin_regular w' hbase hdist
  have hlinzero : stateDeriv L.lin w' * g w' = 0 := by simpa using hlin
  have hzero : g w' = 0 := (mul_eq_zero.mp hlinzero).resolve_left hregular
  have hrootUnique := L.root_unique w hw ζ hnear (by simpa [w'] using hzero)
  have hζneq : ζ ≠ L.root w := by
    intro heq
    have hq : ((ρ₂ / 2 : ℝ) : ℂ) = 0 := by
      have h := congrArg (fun z : ℂ => z - L.root w) heq
      simpa [ζ, add_sub_cancel_left] using h
    have : ρ₂ / 2 = 0 := by exact_mod_cast hq
    linarith
  exact hζneq hrootUnique

end Hilbert16.BoxKernels
