import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.SubJetBounds
/-! # Product errors with separate substitution and cutoff rates -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {q : ℕ}

/-- A bounded function and its bounded approximation error bound the
approximant itself along the same sublists. -/
theorem subJetBound_approximant {f g : ComplexSpace q → ℂ} {U : Set (ComplexSpace q)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : ComplexSpace q} (hx : x ∈ U)
    {w : List (ComplexDerivativeSlot q)} {A D : ℝ}
    (ha : SubJetBound f x w A) (he : SubJetBound (fun y => f y - g y) x w D) :
    SubJetBound g x w (A + D) := by
  have hh := subJetBound_sub hU hf (hf.sub hg) hx ha he
  have heq : (fun y => f y - (f y - g y)) = g := by funext y; ring
  rwa [heq] at hh

/-- Multiplication and a further finite cutoff preserve two distinct error
rates. No exponent loss is incurred when the opposite factors are bounded. -/
theorem subJetBound_product_cutoff_twoRates
    {f g a b c : ComplexSpace q → ℂ} {U : Set (ComplexSpace q)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hb : ContDiffOn ℝ (⊤ : ℕ∞) b U) (hc : ContDiffOn ℝ (⊤ : ℕ∞) c U)
    {x : ComplexSpace q} (hx : x ∈ U) {w : List (ComplexDerivativeSlot q)}
    {A B D1 D2 E1 E2 K T S u : ℝ}
    (hgb : SubJetBound g x w B) (haa : SubJetBound a x w A)
    (hfa : SubJetBound (fun y => f y - a y) x w
      (D1 * Real.exp (-T * u) + D2 * Real.exp (-S * u)))
    (hgb' : SubJetBound (fun y => g y - b y) x w
      (E1 * Real.exp (-T * u) + E2 * Real.exp (-S * u)))
    (hab : SubJetBound (fun y => a y * b y - c y) x w (K * Real.exp (-S * u))) :
    SubJetBound (fun y => f y * g y - c y) x w
      (((2 : ℝ) ^ w.length * (D1 * B + A * E1)) * Real.exp (-T * u) +
        ((2 : ℝ) ^ w.length * (D2 * B + A * E2) + K) * Real.exp (-S * u)) := by
  have hprod := subJetBound_product_error hU hf hg ha hb hx hgb haa hfa hgb'
  have hsum := subJetBound_add hU ((hf.mul hg).sub (ha.mul hb))
    ((ha.mul hb).sub hc) hx hprod hab
  have heq : (fun y => f y * g y - a y * b y + (a y * b y - c y)) =
      fun y => f y * g y - c y := by funext y; ring
  rw [heq] at hsum
  exact hsum.mono (le_of_eq (by ring))

end Hilbert16.ExponentialMonomial
