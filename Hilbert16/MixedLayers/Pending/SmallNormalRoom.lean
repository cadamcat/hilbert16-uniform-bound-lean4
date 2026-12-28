import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallNormalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:306–325,737–753,1426–1491`.

Unfold the coefficient box. Each strict norm condition is the preimage of an open interval under a continuous projection/norm/translation. The finite intersection is open. All three doubled radii divided by lamRoom are smaller than their quadrupled G radii because lamRoom>=64 and the radii are positive. Constants: same independent ordinary parameters and centers; no new radius choices. -/
theorem mixedSmall_coefficientRoom_spec {S : MixedSpec} (G : MixedTreeCoefficients S)
    (lamRoom : ℝ) (hlam : 64 ≤ lamRoom) :
    IsOpen (mixedSmallCoefficientRoom G lamRoom) ∧ mixedSmallCoefficientRoom G lamRoom ⊆
      mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius) := by
  constructor
  · have hopen₁ : IsOpen {x : MixedCoefficientPoint S | ‖x.1‖ < 2 * G.amplitude / lamRoom} :=
      isOpen_lt
        (show Continuous (fun x : MixedCoefficientPoint S => ‖x.1‖) from by fun_prop)
        continuous_const
    have hopen₂ : IsOpen {x : MixedCoefficientPoint S | ‖x.2.1‖ < 2 * G.amplitude / lamRoom} :=
      isOpen_lt
        (show Continuous (fun x : MixedCoefficientPoint S => ‖x.2.1‖) from by fun_prop)
        continuous_const
    have hopen₃ : IsOpen {x : MixedCoefficientPoint S |
        ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < 2 * G.inputRadius / lamRoom} :=
      isOpen_lt
        (show Continuous (fun x : MixedCoefficientPoint S =>
          ‖x.2.2.1 - (S.stateCenter : ℂ)‖) from by fun_prop)
        continuous_const
    have hopen₄ : IsOpen {x : MixedCoefficientPoint S |
        ‖x.2.2.2 - complexify S.parameterCenter‖ < 2 * G.parameterRadius / lamRoom} :=
      isOpen_lt
        (show Continuous (fun x : MixedCoefficientPoint S =>
          ‖x.2.2.2 - complexify S.parameterCenter‖) from by fun_prop)
        continuous_const
    simpa only [mixedSmallCoefficientRoom, mixedCoefficientBox, Set.setOf_and] using
      hopen₁.inter (hopen₂.inter (hopen₃.inter hopen₄))
  · intro x hx
    have hlam_pos : 0 < lamRoom := by linarith
    have hscale : 2 / lamRoom ≤ 4 := by
      rw [div_le_iff₀ hlam_pos]
      nlinarith
    have hamp : 2 * G.amplitude / lamRoom ≤ 4 * G.amplitude := by
      calc
        2 * G.amplitude / lamRoom = (2 / lamRoom) * G.amplitude := by ring
        _ ≤ 4 * G.amplitude := mul_le_mul_of_nonneg_right hscale G.amplitude_positive.le
    have hin : 2 * G.inputRadius / lamRoom ≤ 4 * G.inputRadius := by
      calc
        2 * G.inputRadius / lamRoom = (2 / lamRoom) * G.inputRadius := by ring
        _ ≤ 4 * G.inputRadius := mul_le_mul_of_nonneg_right hscale G.input_positive.le
    have hparameter : 2 * G.parameterRadius / lamRoom ≤ 4 * G.parameterRadius := by
      calc
        2 * G.parameterRadius / lamRoom = (2 / lamRoom) * G.parameterRadius := by ring
        _ ≤ 4 * G.parameterRadius := mul_le_mul_of_nonneg_right hscale G.parameter_positive.le
    simp only [mixedSmallCoefficientRoom, mixedCoefficientBox, Set.mem_setOf_eq] at hx ⊢
    exact ⟨lt_of_lt_of_le hx.1 hamp, lt_of_lt_of_le hx.2.1 hamp,
      lt_of_lt_of_le hx.2.2.1 hin, lt_of_lt_of_le hx.2.2.2 hparameter⟩

end Hilbert16.MixedLayers
