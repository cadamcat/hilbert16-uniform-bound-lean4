import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.LowCharges
import Hilbert16.MixedLayers.Rooms
/-! # The free solution above a positive charge cutoff -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem free_tail_bound {S : MixedSpec} (G : MixedTreeCoefficients S)
    (c₀ N ε : ℝ) (hN : 0 < N) (hε : 0 < ε) (L W : ℂ)
    (hre : 0 ≤ L.re) (hH : ‖W - (c₀ : ℂ) * L‖ ≤ ε * L.re)
    (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)) :
    ‖if (if S.damped then c₀ else 0) < N then 0 else mixedFreeOutput S W x‖ ≤
      (‖(S.stateCenter : ℂ)‖ + 2 * (mixedTreeSize G).inputRadius) *
        Real.exp (-((N - ε) * L.re)) := by
  have hC : 0 ≤ ‖(S.stateCenter : ℂ)‖ + 2 * (mixedTreeSize G).inputRadius := by
    have := (mixedTreeSize G).input_positive
    positivity
  cases hd : S.damped with
  | false => simp only [hd, Bool.false_eq_true, ↓reduceIte, hN, norm_zero]; positivity
  | true =>
    simp only [hd, ↓reduceIte]
    split_ifs with hcut
    · simpa only [norm_zero] using mul_nonneg hC (Real.exp_pos _).le
    · have hcn : N ≤ c₀ := not_lt.mp hcut
      have hRe : |W.re - c₀ * L.re| ≤ ‖W - (c₀ : ℂ) * L‖ := by
        simpa using Complex.abs_re_le_norm (W - (c₀ : ℂ) * L)
      have hW : (N - ε) * L.re ≤ W.re := by
        have := (abs_le.mp (hRe.trans hH)).1
        nlinarith
      have hxnorm : ‖x.2.2.1‖ ≤ ‖(S.stateCenter : ℂ)‖ + 2 * (mixedTreeSize G).inputRadius := by
        calc ‖x.2.2.1‖ ≤ ‖x.2.2.1 - (S.stateCenter : ℂ)‖ + ‖(S.stateCenter : ℂ)‖ :=
            norm_le_norm_sub_add _ _
          _ ≤ _ := by linarith [hx.2.2.1]
      rw [mixedFreeOutput, hd]
      simp only [↓reduceIte, norm_mul, Complex.norm_exp, Complex.neg_re]
      calc Real.exp (-W.re) * ‖x.2.2.1‖ ≤
          Real.exp (-W.re) * (‖(S.stateCenter : ℂ)‖ + 2 * (mixedTreeSize G).inputRadius) :=
          mul_le_mul_of_nonneg_left hxnorm (Real.exp_pos _).le
        _ ≤ _ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC

end Hilbert16.MixedLayers.MixedChargeExpansion
