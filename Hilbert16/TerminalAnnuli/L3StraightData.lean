import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.ComplexLipschitz
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L3Real
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3Straighten
/-!
# The straightened state shift of a real-symmetric factor

For a real-symmetric bounded factor normalized at a real center, the
reciprocal slow factor is real-symmetric, so its orbit average `b` and orbit
primitive `H` are real-symmetric. The state shift `h = D H / b` is analytic
on the uniform ball, real-symmetric, bounded by `2 π D`, and Lipschitz on the
half ball with a constant depending only on `D` and the radius.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real ComplexConjugate

section

variable {k r : ℕ} (F : BoundedAnalyticField (k + r + 1)) (S0 : Finset (Fin r))

theorem slowEmbed_conjV (Xs : ComplexSpace S0.card) :
    slowEmbed S0 (conjV Xs) = conjV (slowEmbed S0 Xs) := by
  funext j; by_cases hj : j ∈ S0 <;> simp [slowEmbed, conjV, hj]

theorem slowArgs_conjV (w : ComplexSpace (k + S0.card)) :
    slowArgs S0 (conjV w) = conjV (slowArgs S0 w) := by
  have h : (fun i => conjV w (Fin.natAdd k i)) = conjV (fun i => w (Fin.natAdd k i)) := rfl
  unfold slowArgs
  rw [h, slowEmbed_conjV]
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [conjV]
  · simp [conjV]

/-- The uniform radius of the straightening ball. -/
def straightRadius (ρ : ℝ) : ℝ := min (ρ / 2) (ρ / (32 * F.bound))

/-- The state shift. -/
def stateShift (D : ℕ) (Ws : Fin S0.card → ℤ) (w : ComplexSpace (k + S0.card)) : ℂ :=
  (D : ℂ) * straightPrim (slowWeights Ws) (fun w => (slowFactor F S0 w)⁻¹) w /
    straightAvg (slowWeights Ws) (fun w => (slowFactor F S0 w)⁻¹) w

/-- Straightened state shift: analyticity, symmetry, bounds and Lipschitz
constant on the uniform ball. -/
theorem stateShift_facts (c : ComplexSpace (k + r + 1)) (ρ : ℝ) (hρ : 0 < ρ)
    (hroom : ball c (2 * ρ) ⊆ F.domain)
    (hsym : ∀ z ∈ F.domain, conjV z ∈ F.domain → F.value (conjV z) = conj (F.value z))
    (w0 : ComplexSpace (k + S0.card)) (hw0r : conjV w0 = w0)
    (hw0 : dist (slowArgs S0 w0) c ≤ ρ) (hnorm : slowFactor F S0 w0 = 1)
    (hw0s : ∀ i : Fin S0.card, w0 (Fin.natAdd k i) = 0) (D : ℕ) (Ws : Fin S0.card → ℤ) :
    let U := ball w0 (straightRadius F ρ)
    let f := fun w => (slowFactor F S0 w)⁻¹
    AnalyticOnNhd ℂ (stateShift F S0 D Ws) U ∧
      (∀ x ∈ U, f x = straightAvg (slowWeights Ws) f x +
        torusEuler (slowWeights Ws) (straightPrim (slowWeights Ws) f) x) ∧
      (∀ x ∈ U, torusEuler (slowWeights Ws) (straightAvg (slowWeights Ws) f) x = 0) ∧
      (∀ x ∈ U, ‖straightAvg (slowWeights Ws) f x - 1‖ ≤ 1 / 3) ∧
      (∀ x ∈ U, straightAvg (slowWeights Ws) f (conjV x) =
        conj (straightAvg (slowWeights Ws) f x)) ∧
      (∀ x ∈ U, stateShift F S0 D Ws (conjV x) = conj (stateShift F S0 D Ws x)) ∧
      (∀ x ∈ U, ‖stateShift F S0 D Ws x‖ ≤ 2 * π * D) ∧
      (∀ x ∈ closedBall w0 (straightRadius F ρ / 2), ∀ y ∈ closedBall w0 (straightRadius F ρ / 2),
        ‖stateShift F S0 D Ws x - stateShift F S0 D Ws y‖ ≤
          (4 * (2 * π * D) / straightRadius F ρ) * ‖x - y‖) := by
  intro U f
  obtain ⟨hinv, hbA, hHA, hdec, hEb, hb1, hHb⟩ :=
    slow_straightening F S0 c ρ hρ hroom w0 hw0 hnorm hw0s Ws
  have hδ : 0 < straightRadius F ρ := lt_min (by linarith) (div_pos hρ (by
    have := F.bound_positive; positivity))
  have hUsym : ∀ x ∈ U, conjV x ∈ U := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have hw0i : ∀ i, conj (w0 i) = w0 i := fun i => congrFun hw0r i
    have : conjV x - w0 = conjV (x - w0) := by
      funext i; simp [conjV, hw0i]
    rw [this, norm_conjV]; exact hx
  obtain ⟨_, hfb⟩ := inv_slowFactor_facts F S0 c ρ hρ hroom w0 hw0 hnorm
  have hdomU : ∀ x ∈ U, slowArgs S0 x ∈ F.domain := fun x hx =>
    (slowFactor_near_one F S0 c ρ hρ hroom w0 hw0 hnorm x
      (by rwa [mem_ball, dist_eq_norm] at hx)).1
  have hfsym : ∀ y ∈ U, f (conjV y) = conj (f y) := by
    intro y hy
    show (slowFactor F S0 (conjV y))⁻¹ = conj ((slowFactor F S0 y)⁻¹)
    unfold slowFactor
    rw [slowArgs_conjV, hsym _ (hdomU y hy) (by rw [← slowArgs_conjV]; exact hdomU _ (hUsym y hy)),
      map_inv₀]
  have hbsym : ∀ x ∈ U, straightAvg (slowWeights Ws) f (conjV x) =
      conj (straightAvg (slowWeights Ws) f x) := fun x hx =>
    straightAvg_conj U hinv hfsym x hx
  have hHsym : ∀ x ∈ U, straightPrim (slowWeights Ws) f (conjV x) =
      conj (straightPrim (slowWeights Ws) f x) := fun x hx =>
    straightPrim_conj U hinv hfsym x hx
  have hbne : ∀ x ∈ U, (2 : ℝ) / 3 ≤ ‖straightAvg (slowWeights Ws) f x‖ := by
    intro x hx
    have h := hb1 x hx
    have := norm_sub_norm_le (1 : ℂ) (straightAvg (slowWeights Ws) f x)
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hb0 : ∀ x ∈ U, straightAvg (slowWeights Ws) f x ≠ 0 := by
    intro x hx h
    have := hbne x hx; rw [h, norm_zero] at this; linarith
  have hshiftA : AnalyticOnNhd ℂ (stateShift F S0 D Ws) U := fun x hx =>
    (analyticAt_const.mul (hHA x hx)).div (hbA x hx) (hb0 x hx)
  have hshiftB : ∀ x ∈ U, ‖stateShift F S0 D Ws x‖ ≤ 2 * π * D := by
    intro x hx
    have hbn := hbne x hx
    have hbpos : 0 < ‖straightAvg (slowWeights Ws) f x‖ := by linarith
    unfold stateShift
    rw [norm_div, norm_mul, Complex.norm_natCast, div_le_iff₀ hbpos]
    calc (D : ℝ) * ‖straightPrim (slowWeights Ws) f x‖ ≤ D * (π * (4 / 3)) :=
          mul_le_mul_of_nonneg_left (hHb x hx) (Nat.cast_nonneg _)
      _ = 2 * π * D * (2 / 3) := by ring
      _ ≤ 2 * π * D * ‖straightAvg (slowWeights Ws) f x‖ :=
          mul_le_mul_of_nonneg_left hbn (by positivity)
  refine ⟨hshiftA, hdec, hEb, hb1, hbsym, ?_, hshiftB, ?_⟩
  · intro x hx
    unfold stateShift
    rw [hbsym x hx, hHsym x hx, map_div₀, map_mul, map_natCast]
  · intro x hx y hy
    exact lipschitz_of_bounded_ball hδ (fun z hz => (hshiftA z hz).differentiableAt.differentiableWithinAt)
      hshiftB hx hy

end

#print axioms stateShift_facts

end Hilbert16.TerminalAnnuli
