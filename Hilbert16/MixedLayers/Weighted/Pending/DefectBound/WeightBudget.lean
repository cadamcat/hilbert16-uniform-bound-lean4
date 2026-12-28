import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.BinLog
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.WeightJets
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.WeightMotion
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Weight jets as a fixed power of the scale budget -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- On a ball with radius a fixed inverse power of the scale budget, the bin
logarithm is holomorphic and has oscillation at most one. -/
theorem weight_radius (X : MixedWeightedChart word A) (j : Fin m)
    (hbin : j.val < X.binLimit) :
    ∃ Cpt ε : ℝ, 1 ≤ Cpt ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ (x : ComplexSpace (n + k)) (W : ℝ), 1 ≤ W →
        complexOrdinaryPart x ∈ Metric.ball (complexify b) X.radius →
        (∀ l : Fin m, j ≤ l → ‖flagScales X.baseExtension x l‖ ≤ W) →
        let r := ε / (Cpt * W) ^ (m + 1)
        0 < r ∧ r ≤ 1 ∧ ∃ g : ComplexSpace (n + k) → ℂ,
          AnalyticOnNhd ℂ g (Metric.ball x r) ∧
          (∀ y ∈ Metric.ball x r, binModulus X.extension X.binNode y = Real.exp (g y).re) ∧
          ∀ y ∈ Metric.ball x r, ‖g y - g x‖ ≤ 1 := by
  obtain ⟨Cw, ε, hCw, hε, hε1, hosc⟩ := weightLog_oscillation X j hbin
  obtain ⟨Cm, hCm, hmotion⟩ := X.point_motion
  let Cpt := max Cw Cm
  have hCpt : 1 ≤ Cpt := hCw.trans (le_max_left _ _)
  refine ⟨Cpt, ε, hCpt, hε, hε1, ?_⟩
  intro x W hW hx hscale
  let r := ε / (Cpt * W) ^ (m + 1)
  have hden : 1 ≤ (Cpt * W) ^ (m + 1) :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hCpt hW)
  have hr : 0 < r := div_pos hε (by positivity)
  have hr1 : r ≤ 1 := (div_le_self hε.le hden).trans hε1
  have hrw : r ≤ ε / (Cw * W) ^ (m + 1) := by
    apply div_le_div_of_nonneg_left hε.le (by positivity)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_left Cw Cm) (by linarith)) _
  have hrm : r ≤ ε / (Cm * W) ^ (m + 1) := by
    apply div_le_div_of_nonneg_left hε.le (by positivity)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right Cw Cm) (by linarith)) _
  let g : ComplexSpace (n + k) → ℂ := fun y =>
    (∑ l : Fin m, (F.coefficient X.binNode l : ℂ) * flagScales X.baseExtension y l) +
      X.baseExtension.background (complexOrdinaryPart y) X.binNode
  have hdist (y : ComplexSpace (n + k)) (hy : y ∈ Metric.ball x r) : ‖y - x‖ < r :=
    by simpa only [Metric.mem_ball, dist_eq_norm] using hy
  refine ⟨hr, hr1, g, ?_, ?_, ?_⟩
  · apply (analyticOnNhd_weightLog X).mono
    intro y hy
    have hmove := hmotion j W ε hW hε hε1 x y hx
      (by simpa [MixedWeightedChart.extension, FlagChartExtension.restrict, flagScales] using hscale)
      ((hdist y hy).trans_le hrm)
    exact hmove.1.1.1.1
  · intro y hy
    exact binModulus_eq_exp X y
  · intro y hy
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (hosc x W hW hx hscale y ((hdist y hy).trans_le hrw)).trans hlog2

/-- Every weight jet up to a fixed order costs one fixed power of `W`, with
all constants chosen before the bin and evaluation point. -/
theorem weight_budget (X : MixedWeightedChart word A) (j : Fin m)
    (hbin : j.val < X.binLimit) (J : ℕ) :
    ∃ Cpt ε Cw : ℝ, 1 ≤ Cpt ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ Cw ∧
      ∀ (x : ComplexSpace (n + k)) (W : ℝ), 1 ≤ W →
        complexOrdinaryPart x ∈ Metric.ball (complexify b) X.radius →
        (∀ l : Fin m, j ≤ l → ‖flagScales X.baseExtension x l‖ ≤ W) →
        ∀ p : ℤ, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ J →
          ‖complexIndependentJet v (fun y => (X.weight p y : ℂ)) x‖ ≤
            Cw * (Cpt * W) ^ ((m + 1) * J) / ε ^ J := by
  obtain ⟨Cpt, ε, hCpt, hε, hε1, hradius⟩ := weight_radius X j hbin
  obtain ⟨Cw, hCw, hweights⟩ := uniformWeightJetBound X J
  refine ⟨Cpt, ε, Cw, hCpt, hε, hε1, hCw, ?_⟩
  intro x W hW hx hscale p v hv
  obtain ⟨hr, hr1, g, hga, hmod, hosc⟩ := hradius x W hW hx hscale
  have hbound := hweights v hv p x (ε / (Cpt * W) ^ (m + 1)) g hr hr1 hga hmod hosc
  convert hbound using 1
  rw [div_pow, div_div_eq_mul_div, ← pow_mul]

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
