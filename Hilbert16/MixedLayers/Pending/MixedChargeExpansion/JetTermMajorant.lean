import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.BaseCoefficientMajorant
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.JetCoefficientBound
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.JetMonomialShape
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.MonomialBounds
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.NormalMajorant
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.Numbering
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.PhysicalTermBound
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.RecipeShape
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.TerminalRecipe
/-! # A numerical summable majorant for differentiated charge summands -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

def jetIndexDecay (ν : ℝ) (A m q : ℕ) : ℝ :=
  (3 + |ν| + (A : ℝ) + (m : ℝ) + (q : ℝ)) ^ m * (1 / 4 : ℝ) ^ q

theorem jetIndexDecay_nonneg (ν : ℝ) (A m q : ℕ) : 0 ≤ jetIndexDecay ν A m q := by
  unfold jetIndexDecay
  positivity

theorem summable_jetIndexDecay (ν : ℝ) (A m : ℕ) : Summable (jetIndexDecay ν A m) :=
  summable_shift_poly m _ (by positivity)

theorem indexCoefficientBound_le {S : MixedSpec} (c₀ ν D ρ V : ℝ) (A : ℕ)
    (hD : 0 ≤ D) (hρ : 0 < ρ) (hV : 0 ≤ V) (i : MixedComparableIndex S c₀) :
    indexCoefficientBound c₀ ν A D ρ V i ≤
      max D V / ρ ^ (mixedComparableMonomial c₀ i).inversePower 0 := by
  classical
  cases i with
  | none => simpa [indexCoefficientBound, mixedComparableMonomial] using le_max_right D V
  | some i =>
    rcases i with ⟨t,a,q⟩
    dsimp [indexCoefficientBound, mixedComparableMonomial]
    split_ifs
    · exact div_le_div_of_nonneg_right (le_max_left D V) (by positivity)
    · positivity

/-- The polynomial coefficient loss of a word is absorbed by the geometric
inverse-clock decay, with finite multiplicity from the derivative numbering. -/
theorem jet_term_bound_by_numbering {S : MixedSpec} {d : ℕ} {K : ScalarKernel d}
    (C : MixedCertificate K S) (c₀ ν : ℝ) (word : List (Fin d))
    (A : ℕ) (D ρ V Kc Rb : ℝ) (hD : 0 ≤ D) (hρ : 0 < ρ) (hV : 0 ≤ V)
    (hKc : 0 ≤ Kc) (hRb : 1 ≤ Rb)
    (Wb : ℕ → ℝ) (hWb : ∀ n, 0 ≤ Wb n)
    (hWi : ∀ i : MixedComparableIndex S c₀,
      Wb (mixedComparableNumbering S c₀ i) =
        optMajorant (fun t : mixedTreeChargeSet S c₀ => (t : ℝ) = ν)
          (jetIndexDecay ν A word.length) A i)
    (p : ℕ) (z : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hL : ‖z.1.1‖ ≤ Rb) (hW : ‖z.1.2‖ ≤ Rb) (hi : ‖z.1.1⁻¹‖ ≤ ρ / 4)
    (hc : ((mixedComparableComplexRecipe S c₀).monomial (p / 11 ^ word.length)).rate 0 +
      c₀ * ((mixedComparableComplexRecipe S c₀).monomial (p / 11 ^ word.length)).rate 1 = ν →
      ‖(MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)).coefficient p z.2 z.1.1 z.1.2‖ ≤
        Kc * (monoWeight ((mixedComparableComplexRecipe S c₀).monomial (p / 11 ^ word.length)) +
          (word.length : ℝ)) ^ word.length *
            baseCoefficientBound (S := S) c₀ ν A D ρ V (p / 11 ^ word.length)) :
    ‖chargeTerm (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν z p‖ ≤
      (Kc * max D V * Real.exp ((|ν| + 1) * Rb) * Rb ^ A * max 1 (ρ / 4) ^ word.length) *
        Wb (p / 11 ^ word.length) := by
  classical
  let R0 := mixedComparableComplexRecipe S c₀
  let J := MixedComplexRecipe.jet C word R0
  let n := p / 11 ^ word.length
  have hRb0 : 0 ≤ Rb := by linarith
  have hDV : 0 ≤ max D V := le_trans hD (le_max_left D V)
  have hconst : 0 ≤ Kc * max D V * Real.exp ((|ν| + 1) * Rb) * Rb ^ A *
      max 1 (ρ / 4) ^ word.length := by positivity
  rw [chargeTerm_eq_physical (jet_recipe_translation C c₀ word) (jet_recipe_simple C c₀ word)]
  change ‖if (J.monomial p).rate 0 + c₀ * (J.monomial p).rate 1 = ν then physicalTerm J p z else 0‖ ≤ _
  by_cases hcharge : (J.monomial p).rate 0 + c₀ * (J.monomial p).rate 1 = ν
  · rw [if_pos hcharge]
    have horig : (R0.monomial n).rate 0 + c₀ * (R0.monomial n).rate 1 = ν := by
      simpa only [J, jet_monomial_rate] using hcharge
    have hcoef := hc horig
    by_cases hn : ∃ i, mixedComparableNumbering S c₀ i = n
    · obtain ⟨i,hni⟩ := hn
      have hmon : R0.monomial n = mixedComparableMonomial c₀ i := by
        rw [← hni, monomial_numbering]
      have hb : baseCoefficientBound (S := S) c₀ ν A D ρ V n =
          indexCoefficientBound c₀ ν A D ρ V i := by rw [← hni, baseCoefficientBound_numbering]
      change ‖J.coefficient p z.2 z.1.1 z.1.2‖ ≤
        Kc * (monoWeight (R0.monomial n) + (word.length : ℝ)) ^ word.length *
          baseCoefficientBound (S := S) c₀ ν A D ρ V n at hcoef
      rw [hmon, hb] at hcoef
      rw [hmon] at horig
      by_cases hA : (mixedComparableMonomial c₀ i).clockPower 0 ≤ A
      · let q := (mixedComparableMonomial c₀ i).inversePower 0
        have hpoly : monoWeight (mixedComparableMonomial c₀ i) + (word.length : ℝ) ≤
            3 + |ν| + (A : ℝ) + (word.length : ℝ) + (q : ℝ) := by
          have := monoWeight_comparable_base c₀ ν A i horig hA
          dsimp [q]
          linarith
        have hB : ‖J.coefficient p z.2 z.1.1 z.1.2‖ ≤
            Kc * (3 + |ν| + (A : ℝ) + (word.length : ℝ) + (q : ℝ)) ^ word.length *
              (max D V / ρ ^ q) :=
          hcoef.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (by have := monoWeight_nonneg (mixedComparableMonomial c₀ i); positivity) hpoly _) hKc)
            (indexCoefficientBound_le c₀ ν D ρ V A hD hρ hV i)
            (by cases i with
                | none => exact hV
                | some i => rcases i with ⟨t,a,q⟩; dsimp [indexCoefficientBound]; split_ifs <;> positivity)
            (by positivity))
        have hrate : (J.monomial p).rate = (mixedComparableMonomial c₀ i).rate := by
          change ((MixedComplexRecipe.jet C word R0).monomial p).rate = _
          rw [jet_monomial_rate, hmon]
        have he : ‖Complex.exp (-((J.monomial p).rate 0 : ℂ) * z.1.1) *
            Complex.exp (-((J.monomial p).rate 1 : ℂ) * z.1.2)‖ ≤ Real.exp ((|ν| + 1) * Rb) := by
          rw [hrate]
          exact base_monomial_exp_bound c₀ ν i _ _ hRb0 hL hW horig
        have hs := jet_monomial_clock_inverse C R0 word p
        change (J.monomial p).clockPower 0 ≤ (R0.monomial n).clockPower 0 ∧
          (R0.monomial n).inversePower 0 ≤ (J.monomial p).inversePower 0 ∧
          (J.monomial p).inversePower 0 ≤ (R0.monomial n).inversePower 0 + word.length at hs
        rw [hmon] at hs
        have hwval : Wb n = jetIndexDecay ν A word.length q := by
          rw [← hni, hWi]
          cases i with
          | none => rfl
          | some i =>
            rcases i with ⟨t,a,j⟩
            have ht : (t : ℝ) = ν := by simpa [mixedComparableMonomial] using horig
            have ha : a ≤ A := by simpa [mixedComparableMonomial] using hA
            simp [optMajorant, ht, ha, q, mixedComparableMonomial]
        have hbound := physicalTerm_bound J p z _ _ Rb (ρ / 4) (by positivity) (by positivity)
          hRb hB he hL hi A q word.length (hs.1.trans hA) hs.2.1 hs.2.2
        refine hbound.trans_eq ?_
        rw [hwval]
        dsimp [jetIndexDecay]
        rw [div_pow, div_pow]
        field_simp
        ring
      · have hzero : indexCoefficientBound c₀ ν A D ρ V i = 0 := by
          cases i with
          | none => simp [mixedComparableMonomial] at hA
          | some i => rcases i with ⟨t,a,q⟩; simp_all [indexCoefficientBound, mixedComparableMonomial]
        rw [hzero, mul_zero] at hcoef
        have hc0 : J.coefficient p z.2 z.1.1 z.1.2 = 0 := norm_eq_zero.mp (hcoef.antisymm (norm_nonneg _))
        simp only [physicalTerm, hc0, zero_mul, norm_zero]
        exact mul_nonneg hconst (hWb n)
    · have hb0 : baseCoefficientBound (S := S) c₀ ν A D ρ V n = 0 := by simp [baseCoefficientBound, hn]
      change ‖J.coefficient p z.2 z.1.1 z.1.2‖ ≤
        Kc * (monoWeight (R0.monomial n) + (word.length : ℝ)) ^ word.length *
          baseCoefficientBound (S := S) c₀ ν A D ρ V n at hcoef
      rw [hb0, mul_zero] at hcoef
      have hc0 : J.coefficient p z.2 z.1.1 z.1.2 = 0 := norm_eq_zero.mp (hcoef.antisymm (norm_nonneg _))
      simp only [physicalTerm, hc0, zero_mul, norm_zero]
      exact mul_nonneg hconst (hWb n)
  · rw [if_neg hcharge, norm_zero]
    exact mul_nonneg hconst (hWb n)

end Hilbert16.MixedLayers.MixedChargeExpansion
