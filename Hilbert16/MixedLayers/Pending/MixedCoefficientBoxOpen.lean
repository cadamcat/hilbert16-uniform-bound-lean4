import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:1009–1022,1094–1118,1130–1135,1377–1400`.

Unfold the four strict norm inequalities. Every coordinate projection and subtraction of the fixed state/parameter center is continuous; intersect the four open inverse images. No positivity of radii is required for openness.
Constants: arbitrary real radii; no choice-dependent library room constant. -/
theorem isOpen_mixedCoefficientBox (S : MixedSpec) (rE rv reta : ℝ) : IsOpen (mixedCoefficientBox S rE rv reta) := by
  have hleft : IsOpen {x : MixedCoefficientPoint S | ‖x.1‖ < rE} := by
    rw [show {x : MixedCoefficientPoint S | ‖x.1‖ < rE} =
        (fun x : MixedCoefficientPoint S => x.1) ⁻¹'
          Metric.ball (0 : ComplexSpace S.left.count) rE by
      ext x
      simp [Metric.mem_ball, dist_eq_norm]]
    exact Metric.isOpen_ball.preimage continuous_fst
  have hright : IsOpen {x : MixedCoefficientPoint S | ‖x.2.1‖ < rE} := by
    rw [show {x : MixedCoefficientPoint S | ‖x.2.1‖ < rE} =
        (fun x : MixedCoefficientPoint S => x.2.1) ⁻¹'
          Metric.ball (0 : ComplexSpace S.right.count) rE by
      ext x
      simp [Metric.mem_ball, dist_eq_norm]]
    exact Metric.isOpen_ball.preimage (continuous_fst.comp continuous_snd)
  have hstate : IsOpen
      {x : MixedCoefficientPoint S | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < rv} := by
    rw [show {x : MixedCoefficientPoint S |
        ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < rv} =
        (fun x : MixedCoefficientPoint S => x.2.2.1) ⁻¹'
          Metric.ball (S.stateCenter : ℂ) rv by
      ext x
      simp [Metric.mem_ball, dist_eq_norm]]
    exact Metric.isOpen_ball.preimage
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hparameter : IsOpen
      {x : MixedCoefficientPoint S |
        ‖x.2.2.2 - complexify S.parameterCenter‖ < reta} := by
    rw [show {x : MixedCoefficientPoint S |
        ‖x.2.2.2 - complexify S.parameterCenter‖ < reta} =
        (fun x : MixedCoefficientPoint S => x.2.2.2) ⁻¹'
          Metric.ball (complexify S.parameterCenter) reta by
      ext x
      simp [Metric.mem_ball, dist_eq_norm]]
    exact Metric.isOpen_ball.preimage
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  unfold mixedCoefficientBox
  simpa only [Set.setOf_and] using hleft.inter (hright.inter (hstate.inter hparameter))

end Hilbert16.MixedLayers
