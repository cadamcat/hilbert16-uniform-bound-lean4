import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.ResidualCurveJet
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ImplicitSymbols.Jets
/-! # Independent directional estimates on a vertical graph curve -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.ImplicitSymbols

/-- The independent jet bounds of an actual local sheet or the
difference of two sheets give the corresponding vertical derivative
bound. Each input derivative costs the power of its own order, so the
ordinary and free path estimates enter only through the total order.
Source: 04-calculus.tex:101–109,407–452,856–887,943–972. -/
theorem graphVerticalJetNorm_le {d a : ℕ} {f : ComplexSpace d → ℂ} {input : ℝ → ComplexSpace d}
    {U : Set ℝ} {V : Set (ComplexSpace d)} (openU : IsOpen U) (openV : IsOpen V)
    (map : MapsTo input U V) (outer : ContDiffOn ℝ (⊤ : ℕ∞) f V) (inner : ContDiffOn ℝ (⊤ : ℕ∞) input U)
    {t : ℝ} (ht : t ∈ U) {M D : ℝ} (M0 : 0 ≤ M)
    (words : ∀ w : List (ComplexDerivativeSlot d), w.length ≤ a →
      ‖complexIndependentJet w f (input t)‖ ≤ M)
    (curve : ∀ r, 1 ≤ r → r ≤ a → ‖residualCurveJet r input t‖ ≤ D ^ r) :
    ‖realJet a (f ∘ input) t‖ ≤ (a.factorial : ℝ) * ((max 1 (2 * d) : ℝ) ^ a * M) * D ^ a := by
  let width : ℝ := max 1 (2 * d)
  have width1 : 1 ≤ width := le_max_left _ _
  have outerGrowth r (hr : r ≤ a) : ‖iteratedFDerivWithin ℝ r f V (input t)‖ ≤ width ^ a * M := by
    rw [iteratedFDerivWithin_of_isOpen r openV (map ht)]
    have peak := iteratedFDeriv_of_directional_scalar f r M openV (map ht) outer
      (fun w hw => words w (hw.symm ▸ hr))
    refine peak.trans (mul_le_mul_of_nonneg_right ?_ M0)
    exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) r).trans (pow_le_pow_right₀ width1 hr)
  have innerGrowth r (positive : 1 ≤ r) (hr : r ≤ a) :
      ‖iteratedFDerivWithin ℝ r input U t‖ ≤ D ^ r := by
    rw [iteratedFDerivWithin_of_isOpen r openU ht, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simpa only [residualCurveJet, ← iteratedDeriv_eq_iterate] using curve r positive hr
  have pay := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := f) (f := input) (n := a)
    (N := (⊤ : ℕ∞)) outer inner (by simp) openV.uniqueDiffOn openU.uniqueDiffOn map ht outerGrowth innerGrowth
  rw [iteratedFDerivWithin_of_isOpen a openU ht, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at pay
  simpa only [realJet, ← iteratedDeriv_eq_iterate, width] using pay

#print axioms graphVerticalJetNorm_le

end Hilbert16.CleanRoom
