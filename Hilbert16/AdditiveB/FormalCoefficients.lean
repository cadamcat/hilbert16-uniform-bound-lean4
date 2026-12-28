import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.AdditiveB.FormalLateral
import Hilbert16.AdditiveB.FormalNeighbor
import Hilbert16.AdditiveB.FormalParts
import Hilbert16.AdditiveB.FormalSeries
import Hilbert16.AdditiveB.Pending.ResidualActualTails
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Formal Gevrey slow series of the residual coefficients

Every actual residual coefficient, after any ordinary state derivative,
has a formal series in `1/w` whose coefficients are analytic in independent
profile, state and ordinary arguments on fixed smaller polydisks, with
Gevrey bounds; whole fixed-side tails have weighted absolute coefficient
majorants on one fixed fast radius. The optimal truncations approximate the
actual coefficients with Gevrey remainders on padded interiors, with the
radial weights of positive profiles, and neighbouring anchors differ by
exponentially small amounts. All rooms are fixed before every request.
The formal part depends on the field alone; the actual tails, the lateral
errors and the anchor comparisons are the three comparisons with the given
transformation. Source: `06-additive.tex:285–316,416–726`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The formal residual coefficients exist on rooms that are one fixed fraction of the
rooms of the transformation, the fraction depending only on the room data.
Source: `06-additive.tex:11–15,285–316,410–430,416–726`. -/
theorem exists_residual_formal_coefficients :
    ∃ c : AdditiveBRoomData → ℝ, (∀ D, 0 < c D ∧ c D ≤ 1 / 16) ∧
      ∀ {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S),
        ∃ F : AdditiveBFormalCoefficients T,
          F.profileRadius = c (additiveBRoomData S) * T.profileRadius ∧
          F.ordinaryRadius = c (additiveBRoomData S) * min T.parameterRadius T.stateRadius ∧
          F.fastRadius = c (additiveBRoomData S) * T.fastRadius := by
  obtain ⟨cF, hcF, hF⟩ := exists_residual_formal_series
  obtain ⟨cL, hcL, hL⟩ := residual_lateral_estimates
  obtain ⟨cN, hcN, hN⟩ := residual_neighbor_comparisons
  have hpos : ∀ D, 0 < min (min (cF D) (cL D)) (min (cN D) (1 / 16)) := fun D =>
    lt_min (lt_min (hcF D).1 (hcL D)) (lt_min (hcN D) (by norm_num))
  refine ⟨fun D => min (min (cF D) (cL D)) (min (cN D) (1 / 16)),
    fun D => ⟨hpos D, (min_le_right _ _).trans (min_le_right _ _)⟩, fun {S} T => ?_⟩
  set D := additiveBRoomData S with hD
  set c := min (min (cF D) (cL D)) (min (cN D) (1 / 16)) with hcdef
  have hc0 : 0 < c := hpos D
  have hcF' : c ≤ cF D := (min_le_left _ _).trans (min_le_left _ _)
  have hcL' : c ≤ cL D := (min_le_left _ _).trans (min_le_right _ _)
  have hcN' : c ≤ cN D := (min_le_right _ _).trans (min_le_left _ _)
  have hc16 : c ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hTp := T.profileRadius_positive
  have hTp' := T.profileRadius_small
  have hTa := T.parameterRadius_positive
  have hTa' := T.parameterRadius_small
  have hTs := T.stateRadius_positive
  have hTs' := T.stateRadius_small
  have hTf := T.fastRadius_positive
  have hTf' := T.fastRadius_small
  have hSs := S.stateRadius_positive
  set m := min T.parameterRadius T.stateRadius with hmdef
  have hm0 : 0 < m := lt_min hTa hTs
  have hmS : m ≤ min S.parameterRadius S.stateRadius :=
    min_le_min hTa'.le (by linarith)
  have hmT : m ≤ T.parameterRadius := min_le_left _ _
  have hPT : T.profileRadius ≤ min 1 S.profileRadius := by
    have h1 := min_le_left S.profileRadius (1 / 4)
    have h2 := min_le_right S.profileRadius (1 / 4)
    exact le_min (by linarith) (by linarith)
  have hcF0 : 0 ≤ cF D := (hcF D).1.le
  obtain ⟨F, hFρ, hFo, hFf, hFc⟩ := hF S (c * T.profileRadius) (c * m) (c * T.fastRadius)
    (mul_pos hc0 hTp) (mul_le_mul hcF' hPT hTp.le hcF0) (mul_pos hc0 hm0)
    (mul_le_mul hcF' hmS hm0.le hcF0) (mul_pos hc0 hTf)
    (mul_le_mul hcF' (by linarith) hTf.le hcF0)
  have h8ρ : 8 * F.profileRadius < T.profileRadius := by rw [hFρ]; nlinarith
  have h8o : 8 * F.ordinaryRadius < m := by rw [hFo]; nlinarith
  have h2f : 2 * F.fastRadius < T.fastRadius := by rw [hFf]; nlinarith
  have htails := residual_actual_tails T F.profileRadius_positive h8ρ
    F.ordinaryRadius_positive h8o F.fastRadius_positive h2f
  have hlat : ResidualLateralEstimates T F.coefficient F.profileRadius F.ordinaryRadius
      F.fastRadius := by
    rw [hFc]
    exact hL T _ _ _ F.profileRadius_positive
      (by rw [hFρ]; exact mul_le_mul_of_nonneg_right hcL' hTp.le) F.ordinaryRadius_positive
      (by rw [hFo]; exact mul_le_mul_of_nonneg_right hcL' hm0.le) F.fastRadius_positive
      (by rw [hFf]; exact mul_le_mul_of_nonneg_right hcL' hTf.le)
  have hneigh := hN T _ _ _ F.profileRadius_positive
    (by rw [hFρ]; exact mul_le_mul_of_nonneg_right hcN' hTp.le) F.ordinaryRadius_positive
    (by rw [hFo]; exact mul_le_mul_of_nonneg_right hcN' hm0.le) F.fastRadius_positive
    (by rw [hFf]; exact mul_le_mul_of_nonneg_right hcN' hTf.le)
  exact ⟨residualFormalCoefficientsOfParts T F h8ρ h8o h2f htails hlat hneigh, hFρ, hFo, hFf⟩

end Hilbert16.AdditiveB
