import Hilbert16.MixedLayers.Pending.MixedSepExpansion.HighRemainder
/-! # A normal majorant for each grouped high-contour term -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem highTreeTerm_norm_le {S : MixedSpec} (G : MixedTreeCoefficients S)
    (T : OrderedMixedTree S) (c₀ N ε M : ℝ) (hM : 0 ≤ M)
    (p : ℂ × ℂ) (x : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius))
    (hb : ‖exponentialConvolution (List.ofFn (mixedExactCosts T.cost p.1 p.2)) p.1 -
        lowTreeContour T c₀ N p‖ ≤
      M * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
        (T.eventCount.factorial : ℝ)) * Real.exp (-((N - ε) * p.1.re))) :
    ‖highTreeTerm T c₀ N p x‖ ≤
      (M * mixedContourBase (mixedRoomData S)) *
        (G.majorant T / (T.eventCount.factorial : ℝ)) * Real.exp (-((N - ε) * p.1.re)) := by
  rw [highTreeTerm, norm_mul]
  calc
    _ ≤ ‖T.weight x‖ * (M * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
        (T.eventCount.factorial : ℝ)) * Real.exp (-((N - ε) * p.1.re))) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = M * (‖T.weight x‖ * (mixedContourBase (mixedRoomData S) ^ (T.eventCount + 1) /
        (T.eventCount.factorial : ℝ))) * Real.exp (-((N - ε) * p.1.re)) := by ring
    _ ≤ M * (mixedContourBase (mixedRoomData S) *
        (G.majorant T / (T.eventCount.factorial : ℝ))) * Real.exp (-((N - ε) * p.1.re)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (weight_mul_contour_le G T x hx) hM) (Real.exp_pos _).le
    _ = _ := by ring

end Hilbert16.MixedLayers.MixedSepExpansion
