import Hilbert16.AdditivePrimitives.Holomorphy
import Hilbert16.AdditivePrimitives.ResonanceInverse
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
/-!
# Diagonal straightening by circle averages

On an open set invariant under a diagonal circle action with integer
weights, an analytic function splits as its orbit average plus the Euler
derivative of an analytic primitive: `f = b + E H` with `E b = 0`. Both
pieces are analytic on the same set, the average stays as close to one as
`f`, and the primitive is bounded by `π` times the bound of `f`. All bounds
depend only on the bounds of `f` on the invariant set.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real

variable {m : ℕ} {U : Set (ComplexSpace m)} {W : Fin m → ℤ}

/-- The orbit average (resonant part). -/
def straightAvg (W : Fin m → ℤ) (f : ComplexSpace m → ℂ) : ComplexSpace m → ℂ :=
  torusIntegral W (projKernel 0) f

/-- The orbit primitive. -/
def straightPrim (W : Fin m → ℤ) (f : ComplexSpace m → ℂ) : ComplexSpace m → ℂ :=
  torusIntegral W (invKernel 1 0) f

theorem torusIntegral_projKernel_zero_one (x : ComplexSpace m) :
    torusIntegral W (projKernel 0) (fun _ => (1 : ℂ)) x = 1 := by
  simp [torusIntegral, projKernel, circleChar]

/-- Diagonal straightening by circle averages. -/
theorem torus_straighten (hU : IsOpen U) (hinv : TorusInvariant W U)
    {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U) {Mf ε' : ℝ}
    (hdev : ∀ y ∈ U, ‖f y - 1‖ ≤ ε') (hMf : ∀ y ∈ U, ‖f y‖ ≤ Mf) :
    AnalyticOnNhd ℂ (straightAvg W f) U ∧ AnalyticOnNhd ℂ (straightPrim W f) U ∧
      (∀ x ∈ U, f x = straightAvg W f x + torusEuler W (straightPrim W f) x) ∧
      (∀ x ∈ U, torusEuler W (straightAvg W f) x = 0) ∧
      (∀ x ∈ U, ‖straightAvg W f x - 1‖ ≤ ε') ∧
      (∀ x ∈ U, ‖straightPrim W f x‖ ≤ π * Mf) := by
  refine ⟨analyticOnNhd_torusIntegral hU hinv (continuous_projKernel 0) hf,
    analyticOnNhd_torusIntegral hU hinv (continuous_invKernel 1 0) hf, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h := torusEuler_inv hU hinv 1 0 hf hx
    simp only [Nat.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at h
    unfold straightAvg straightPrim
    rw [h]
    ring
  · intro x hx
    have h := torusEuler_proj hU hinv 0 hf hx
    unfold straightAvg
    simpa using h
  · intro x hx
    have hsub := torusIntegral_sub hinv (continuous_projKernel 0) hf.continuousOn
      (continuousOn_const (c := (1 : ℂ))) hx
    have h1 : straightAvg W f x - 1 =
        torusIntegral W (projKernel 0) (fun y => f y - 1) x := by
      rw [hsub, torusIntegral_projKernel_zero_one]; rfl
    rw [h1]
    have := norm_torusIntegral_le (W := W) hinv (κ := projKernel 0) (Kκ := 1)
      (fun θ _ => norm_projKernel_le 0 θ) (f := fun y => f y - 1) hdev hx
    simpa using this
  · intro x hx
    have := norm_torusIntegral_le (W := W) hinv (κ := invKernel 1 0) (Kκ := π * ((1 : ℕ) : ℝ))
      (fun θ hθ => norm_invKernel_le 1 0 hθ) hMf hx
    unfold straightPrim
    simpa using this

#print axioms torus_straighten

end Hilbert16.TerminalAnnuli
