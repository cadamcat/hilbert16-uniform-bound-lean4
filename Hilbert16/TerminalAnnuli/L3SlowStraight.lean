import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3Straighten
/-!
# Straightening the reciprocal slow factor

The circle action rotating the slow coordinates with integer weights and
fixing the ordinary block preserves every ball centered at a point with zero
slow part. On the uniform ball around a normalized center the reciprocal
slow factor is therefore its orbit average plus the Euler derivative of an
analytic primitive, with explicit bounds.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real

/-- Weights: zero on the ordinary block, the given integers on the slow block. -/
def slowWeights {k s : ℕ} (Ws : Fin s → ℤ) : Fin (k + s) → ℤ :=
  Fin.append (fun _ : Fin k => (0 : ℤ)) Ws

theorem torusInvariant_slow_ball {k s : ℕ} (Ws : Fin s → ℤ) (w0 : ComplexSpace (k + s))
    (hw0 : ∀ i : Fin s, w0 (Fin.natAdd k i) = 0) (δ : ℝ) :
    TorusInvariant (slowWeights Ws) (ball w0 δ) := by
  intro θ x hx
  rw [mem_ball, dist_eq_norm] at hx ⊢
  have hδ : 0 < δ := lt_of_le_of_lt (norm_nonneg _) hx
  have hc := (pi_norm_lt_iff hδ).mp hx
  refine (pi_norm_lt_iff hδ).mpr fun i => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · have h1 := hc (Fin.castAdd s l)
    simp only [Pi.sub_apply, torusAct, slowWeights, Fin.append_left, circleChar, Int.cast_zero,
      mul_zero, zero_mul, Complex.exp_zero, one_mul] at h1 ⊢
    exact h1
  · have h1 := hc (Fin.natAdd k l)
    simp only [Pi.sub_apply, hw0, sub_zero] at h1 ⊢
    simp only [torusAct, norm_mul, norm_circleChar, one_mul]
    exact h1

/-- Straightening of the reciprocal slow factor on the uniform ball. -/
theorem slow_straightening {k r : ℕ} (F : BoundedAnalyticField (k + r + 1)) (S0 : Finset (Fin r))
    (c : ComplexSpace (k + r + 1)) (ρ : ℝ) (hρ : 0 < ρ)
    (hroom : ball c (2 * ρ) ⊆ F.domain) (w0 : ComplexSpace (k + S0.card))
    (hw0 : dist (slowArgs S0 w0) c ≤ ρ) (hnorm : slowFactor F S0 w0 = 1)
    (hw0s : ∀ i : Fin S0.card, w0 (Fin.natAdd k i) = 0) (Ws : Fin S0.card → ℤ) :
    let U := ball w0 (min (ρ / 2) (ρ / (32 * F.bound)))
    let f := fun w => (slowFactor F S0 w)⁻¹
    TorusInvariant (slowWeights Ws) U ∧
      AnalyticOnNhd ℂ (straightAvg (slowWeights Ws) f) U ∧
      AnalyticOnNhd ℂ (straightPrim (slowWeights Ws) f) U ∧
      (∀ x ∈ U, f x = straightAvg (slowWeights Ws) f x +
        torusEuler (slowWeights Ws) (straightPrim (slowWeights Ws) f) x) ∧
      (∀ x ∈ U, torusEuler (slowWeights Ws) (straightAvg (slowWeights Ws) f) x = 0) ∧
      (∀ x ∈ U, ‖straightAvg (slowWeights Ws) f x - 1‖ ≤ 1 / 3) ∧
      (∀ x ∈ U, ‖straightPrim (slowWeights Ws) f x‖ ≤ π * (4 / 3)) := by
  intro U f
  have hinv := torusInvariant_slow_ball (k := k) Ws w0 hw0s (min (ρ / 2) (ρ / (32 * F.bound)))
  obtain ⟨han, hb⟩ := inv_slowFactor_facts F S0 c ρ hρ hroom w0 hw0 hnorm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := torus_straighten isOpen_ball hinv han
    (fun y hy => (hb y hy).1) (fun y hy => (hb y hy).2)
  exact ⟨hinv, h1, h2, h3, h4, h5, h6⟩

#print axioms torusInvariant_slow_ball
#print axioms slow_straightening

end Hilbert16.TerminalAnnuli
