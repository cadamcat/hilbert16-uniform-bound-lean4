import Hilbert16.CleanRoom.Calculus.JetTargetStrips
import Hilbert16.CleanRoom.Calculus.HigherJetCorrection
/-! # Strip tests through targets with a prescribed vertical jet of any order

A strip test through a complex target follows, along the vertical line through the target, the Taylor polynomial of
its real reference. Vertical derivatives up to an order `K` which are close to those of the Taylor polynomial are
reached by adding the higher jet correction at the height of the target. It keeps the target, the low real jets and
the slowness of the tests, and moves the values by little.
Source: `04-calculus.tex:46–57,695–786`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology ContDiff

variable {r : ℕ}

/-- The power of the height lost by a higher jet correction. -/
def higherPower (keep K : ℕ) : ℕ := (keep + K + 3) * (K + 1)

/-- The Taylor order of the real jets used for a vertical jet of order `K`. -/
def higherOrder (keep K : ℕ) : ℕ := higherPower keep K + K

/-- The higher jet corrections of a family at the heights of its points, with prescribed vertical jets which are of
high order in the height. Source: `04-calculus.tex:729–786`. -/
def higherCorrections {κ : Type} (L K : ℕ) (point : κ → ℂ) (δ : κ → Fin r → ℕ → ℂ) (G : ℝ) (G0 : 0 ≤ G)
    (nonreal : ∀ a, (point a).im ≠ 0) (low : ∀ a, |(point a).im| ≤ 1)
    (small : ∀ a j k, k ≤ K → ‖δ a j k‖ ≤ G * |(point a).im| ^ (higherPower L K + 1)) : StripCorrections r κ where
  value a z j := higherCorrection L K (point a).re (point a).im (higherCoeff L K (point a).re (point a).im (δ a j)) z
  entire a j := differentiable_higherCorrection _ _ _ _ _
  real a z j := higherCorrection_star _ _ _ _ _ z
  centre a := (point a).re
  size a := higherConstant L K * G * |(point a).im|
  size_nonneg a := by
    have := higherConstant_nonneg L K
    positivity
  bound := higherConstant L K * G
  size_le a := by
    have := low a
    have : 0 ≤ higherConstant L K * G := mul_nonneg (higherConstant_nonneg L K) G0
    nlinarith
  decay a j z hz := by
    set v := (point a).im
    have v0 : 0 < |v| := abs_pos.mpr (nonreal a)
    have v1 : |v| ≤ 1 := low a
    have D0 : 0 ≤ G * |v| ^ (higherPower L K + 1) := by positivity
    have h := norm_higherCorrection_coeff_le L K (point a).re v0 v1 (δ a j) D0 (fun k hk => small a j k hk) hz
    have ratio : G * |v| ^ (higherPower L K + 1) / |v| ^ ((L + K + 3) * (K + 1)) = G * |v| := by
      unfold higherPower
      rw [pow_succ]
      field_simp
    rw [ratio] at h
    refine h.trans (le_of_eq ?_)
    ring

end Hilbert16.CleanRoom
