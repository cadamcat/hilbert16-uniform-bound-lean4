import Mathlib.Order.Filter.AtTopBot.Finset
import Hilbert16.PackageProofs.TerminalCauchyWindows.CauchyContinuity
import Hilbert16.PackageProofs.TerminalCauchyWindows.CauchyDecay
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Envelope
/-!
# Uniform control of a family of terminal Cauchy sources

A fixed backstep from escaping anchors bounds all left columns below.
The common strip envelope then gives integrability, a common source bound,
continuous Cauchy corrections, a common correction norm bound, and decay on
each fixed domain. These estimates use only the actual measurable sources.
Source: 03-separation.tex:337–377,1128–1147.
-/

namespace Hilbert16.PackageProofs.TerminalCauchyWindows

open Set Filter MeasureTheory Hilbert16.Separation
open scoped Topology

/-- Left columns in fixed backsteps of escaping anchors have a common lower bound.
Source: 03-separation.tex:1128–1147. -/
theorem lower_bound_of_backstep (anchor left : ℕ → ℝ) (backstep : ℝ)
    (hanchor : Tendsto anchor atTop atTop)
    (hleft : ∀ q, anchor q - backstep ≤ left q) :
    ∃ L : ℝ, ∀ q, L ≤ left q := by
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (hanchor.eventually (eventually_ge_atTop (0 : ℝ)))
  have hne : (Finset.range (Q + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos Q)⟩
  refine ⟨min ((Finset.range (Q + 1)).inf' hne left) (-backstep), fun q => ?_⟩
  by_cases hq : q ≤ Q
  · refine (min_le_left _ _).trans (Finset.inf'_le (f := left) ?_)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hq)
  · refine (min_le_right _ _).trans ?_
    have hnonneg : 0 ≤ anchor q := hQ q (Nat.le_of_lt (not_le.mp hq))
    linarith [hleft q]

/-- A common strip envelope with left starts bounded below controls all actual
sources and their continuous Cauchy corrections, uniformly in the family member.
The fixed-domain decay restricts only the real part of the evaluation point.
Source: 03-separation.tex:337–377,1128–1147. -/
theorem uniform_strip_source_control {ι : Type} (source : ι → ℂ → ℂ)
    (left : ι → ℝ) (lo hi M L : ℝ) (hwidth : lo ≤ hi) (hM : 0 < M)
    (hleft : ∀ q, L ≤ left q)
    (hmeas : ∀ q, AEStronglyMeasurable (source q) volume)
    (henv : ∀ q, ∀ᵐ z, ‖source q z‖ ≤ M * stripSourceEnvelope lo hi (left q) z) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ q,
      Integrable (source q) ∧
      (∀ᵐ z, ‖source q z‖ ≤ B) ∧
      Continuous (fun z => (Complex.I / 2) * areaCauchyTransform (source q) z) ∧
      (∀ z, ‖(Complex.I / 2) * areaCauchyTransform (source q) z‖ ≤
        K * Real.exp (-left q)) ∧
      Tendsto (fun z => (Complex.I / 2) * areaCauchyTransform (source q) z)
        (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨C, hC, hCauchy⟩ := exists_areaCauchyTransform_strip_bound
  have hfactor : 0 < 1 + (hi - lo) := by linarith
  refine ⟨M * Real.exp (-L), C * (1 + (hi - lo)) * M,
    mul_pos hM (Real.exp_pos _), mul_pos (mul_pos hC hfactor) hM, ?_⟩
  intro q
  obtain ⟨hint, hnorm⟩ := hCauchy lo hi (left q) M (source q)
    hwidth hM.le (hmeas q) (henv q)
  have hglobal : ∀ᵐ z, ‖source q z‖ ≤ M * Real.exp (-L) := by
    filter_upwards [henv q] with z hz
    calc
      ‖source q z‖ ≤ M * stripSourceEnvelope lo hi (left q) z := hz
      _ ≤ M * Real.exp (-left q) :=
        mul_le_mul_of_nonneg_left (stripSourceEnvelope_le lo hi (left q) z) hM.le
      _ ≤ M * Real.exp (-L) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (hleft q))) hM.le
  refine ⟨hint, hglobal, ?_, ?_, ?_⟩
  · exact continuous_const.mul
      (continuous_areaCauchyTransform hint (mul_pos hM (Real.exp_pos _)).le hglobal)
  · intro z
    calc
      _ ≤ ‖areaCauchyTransform (source q) z‖ := by
        rw [norm_mul]
        apply mul_le_of_le_one_left (norm_nonneg _)
        norm_num [norm_div]
      _ ≤ _ := (hnorm z).2
  · simpa only [mul_zero] using
      (tendsto_areaCauchyTransform_of_strip_envelope hwidth hM.le (hmeas q) (henv q)).const_mul
        (Complex.I / 2)

end Hilbert16.PackageProofs.TerminalCauchyWindows

#print axioms Hilbert16.PackageProofs.TerminalCauchyWindows.lower_bound_of_backstep
#print axioms Hilbert16.PackageProofs.TerminalCauchyWindows.uniform_strip_source_control
