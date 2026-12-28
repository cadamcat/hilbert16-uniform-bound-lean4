import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The rooms lie in the wide rooms. Source: `08-mixed.tex:664–675,1138–1183`. -/
theorem smallPresRoom_sub_wide {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ε r ν : ℝ) (s : Bool) (p : ℤ) : smallPresRoom G g Y ε r ν s p ⊆ smallPresWideRoom G g Y ε r ν s p := by
  intro y hy
  rcases hy with ⟨hdom, hcoeff, hslots, hnum, hden, hstage, hratio⟩
  change fastCoefficientPoint Y y.2 ∈ mixedCoefficientBox S
    (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S)))
    (2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S)))
    (2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S))) at hcoeff
  simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hcoeff
  rcases hcoeff with ⟨ha, hi, hv, hp⟩
  have hfrac : 0 < 2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S)) :=
    lt_of_le_of_lt (norm_nonneg _) ha
  have hdenpos128 : 0 < (128 : ℝ) * mixedContourBase (mixedRoomData S) :=
    (div_pos_iff_of_pos_left (mul_pos (by norm_num) G.amplitude_positive)).mp hfrac
  have hbase_pos : 0 < mixedContourBase (mixedRoomData S) := by nlinarith [hdenpos128]
  have hdenpos : 0 < (64 : ℝ) * mixedContourBase (mixedRoomData S) :=
    mul_pos (by norm_num) hbase_pos
  have hdenle : (64 : ℝ) * mixedContourBase (mixedRoomData S) ≤
      128 * mixedContourBase (mixedRoomData S) := by nlinarith [hbase_pos]
  have hdiv (x : ℝ) (hx : 0 ≤ x) :
      x / (128 * mixedContourBase (mixedRoomData S)) ≤
        x / (64 * mixedContourBase (mixedRoomData S)) :=
    div_le_div_of_nonneg_left hx hdenpos hdenle
  have hcoeff' : fastCoefficientPoint Y y.2 ∈
      mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) := by
    change fastCoefficientPoint Y y.2 ∈ mixedCoefficientBox S
      (2 * G.amplitude / (64 * mixedContourBase (mixedRoomData S)))
      (2 * G.inputRadius / (64 * mixedContourBase (mixedRoomData S)))
      (2 * G.parameterRadius / (64 * mixedContourBase (mixedRoomData S)))
    simp only [mixedCoefficientBox, Set.mem_setOf_eq]
    refine ⟨lt_of_lt_of_le ha ?_, lt_of_lt_of_le hi ?_,
      lt_of_lt_of_le hv ?_, lt_of_lt_of_le hp ?_⟩
    · exact hdiv (2 * G.amplitude) (mul_nonneg (by norm_num) G.amplitude_positive.le)
    · exact hdiv (2 * G.amplitude) (mul_nonneg (by norm_num) G.amplitude_positive.le)
    · exact hdiv (2 * G.inputRadius) (mul_nonneg (by norm_num) G.input_positive.le)
    · exact hdiv (2 * G.parameterRadius) (mul_nonneg (by norm_num) G.parameter_positive.le)
  have hslots' : ∀ t, ‖y.1 t‖ < 2 * r := by
    by_cases hr : 0 ≤ r
    · intro t
      exact lt_of_lt_of_le (hslots t) (by nlinarith)
    · have hr' : r < 0 := lt_of_not_ge hr
      have h := hslots (fastPoleRatio g E).inverseSlot
      have hn : 0 ≤ ‖y.1 (fastPoleRatio g E).inverseSlot‖ := norm_nonneg _
      linarith
  exact ⟨hdom, hcoeff', hslots', hnum, hden, hstage, hratio⟩

end Hilbert16.MixedLayers
