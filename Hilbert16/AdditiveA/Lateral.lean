import Hilbert16.AdditiveA.LateralFiber
import Hilbert16.AdditiveA.LateralGraph
import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveA.Pending.LateralFieldRoom
import Hilbert16.AdditiveA.Pending.LateralInverse
import Hilbert16.AdditiveA.Pending.LateralProfileRoom
import Hilbert16.AdditiveA.Pending.StandardGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The lateral linearization of the damped additive equation

The standard lateral geometry (aperture `1/16`), the profile room `κ min 1 ρ`, half the
parameter room and one eighth of the state room, with `κ` the smallest of the
graph and fiber fractions and of a fixed fraction of the profile growth bound,
carry the graph, the fiber change and its inverse.
Source: `06-additive.tex:11–15,191–245,285–294,351–364,410–430`;
`10-terminal.tex:76–80`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

end Hilbert16.AdditiveA

namespace Hilbert16.Blueprint.Packages

open Elimination Hilbert16.AdditiveA

/-- The lateral graph, fiber change and inverse on rooms that are fixed
fractions of the model's boxes. Source: `06-additive.tex:11–15,191–245,
285–294,351–364,410–430`; `10-terminal.tex:76–80`. -/
theorem additive_a_lateral_linearization_proof :
    ∃ κ : AdditiveARoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ S : AdditiveASpec,
      ∃ L : AdditiveALateralLinearization S,
        κ (additiveARoomData S) * min 1 S.profileRadius ≤ L.profileRadius ∧
        κ (additiveARoomData S) * S.stateRadius ≤ L.stateRadius ∧
        κ (additiveARoomData S) * S.parameterRadius ≤ L.parameterRadius ∧
        κ (additiveARoomData S) ≤ L.geometry.tilt := by
  obtain ⟨cg, hcg, hgraph⟩ := exists_lateral_graph
  obtain ⟨cf, hcf, hfiber⟩ := exists_lateral_fiber
  let κ : AdditiveARoomData → ℝ := fun D =>
    min (min (cg D) (cf D)) (1 / (16 * lateralProfileGrowth D.slow))
  have hgrowth : ∀ D : AdditiveARoomData, 1 ≤ lateralProfileGrowth D.slow :=
    fun D => one_le_lateralProfileGrowth D.slow
  have hκ : ∀ D, 0 < κ D := fun D =>
    lt_min (lt_min (hcg D) (hcf D)) (by have := hgrowth D; positivity)
  refine ⟨κ, hκ, fun S => ?_⟩
  set D := additiveARoomData S with hD
  have hDslow : D.slow = S.slow := rfl
  have hgS : 1 ≤ lateralProfileGrowth S.slow := one_le_lateralProfileGrowth S.slow
  have hm : 0 < min 1 S.profileRadius := lt_min one_pos S.profileRadius_positive
  have hκ16 : κ D ≤ 1 / (16 * lateralProfileGrowth S.slow) := min_le_right _ _
  have hκsmall : κ D ≤ 1 / 16 := by
    refine hκ16.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set ρ := κ D * min 1 S.profileRadius with hρ
  have hρpos : 0 < ρ := mul_pos (hκ D) hm
  have hρg : ρ ≤ cg D * min 1 S.profileRadius :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hm.le
  have hρf : ρ ≤ cf D * min 1 S.profileRadius :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hm.le
  have hρgrowth : ρ * lateralProfileGrowth S.slow ≤ min 1 S.profileRadius / 16 := by
    have h := mul_le_mul_of_nonneg_right hκ16 (le_of_lt hm)
    have h2 := mul_le_mul_of_nonneg_right h (zero_le_one.trans hgS)
    calc ρ * lateralProfileGrowth S.slow
        ≤ 1 / (16 * lateralProfileGrowth S.slow) * min 1 S.profileRadius *
            lateralProfileGrowth S.slow := h2
      _ = min 1 S.profileRadius / 16 := by field_simp
  have hmin_lt : min 1 S.profileRadius / 16 < min S.profileRadius (1 / 4) := by
    rcases le_total 1 S.profileRadius with h | h
    · rw [min_eq_left h]
      exact lt_min (by linarith) (by norm_num)
    · rw [min_eq_right h]
      exact lt_min (by linarith [S.profileRadius_positive]) (by linarith)
  have hρroom : ρ * lateralProfileGrowth S.slow < min S.profileRadius (1 / 4) :=
    lt_of_le_of_lt hρgrowth hmin_lt
  have hρsmall : ρ < min S.profileRadius (1 / 4) :=
    lt_of_le_of_lt (le_mul_of_one_le_right hρpos.le hgS) hρroom
  obtain ⟨G, hGθ, hG⟩ := exists_standard_lateral_geometry 2 (by norm_num)
  set η := S.parameterRadius / 2 with hη
  have hηpos : 0 < η := half_pos S.parameterRadius_positive
  have hηsmall : η < S.parameterRadius := half_lt_self S.parameterRadius_positive
  set r := S.stateRadius / 8 with hr
  have hrpos : 0 < r := by have := S.stateRadius_positive; positivity
  have hrsmall : r < S.stateRadius / 4 := by have := S.stateRadius_positive; linarith
  have hroom : LateralProfileRoom S G ρ η := lateral_profile_room S G hG ρ η hρpos hρroom
  have hfield : LateralFieldRoom S G ρ η := lateral_field_room S G ρ η hηsmall hroom
  obtain ⟨Γ⟩ := hgraph S G ρ η hG hρpos hρg hηpos hηsmall
  obtain ⟨Φ⟩ := hfiber S G ρ η hG hρpos hρf hηpos hηsmall Γ
  obtain ⟨Ψ⟩ := exists_lateral_inverse S G ρ η r hrpos Γ Φ
  refine ⟨lateralLinearizationOfParts S G ρ η r hρpos hρsmall hηpos hηsmall hrpos hrsmall
    hroom hfield Γ Φ Ψ, le_refl _, ?_, ?_, ?_⟩
  · change κ D * S.stateRadius ≤ S.stateRadius / 8
    have := S.stateRadius_positive
    nlinarith
  · change κ D * S.parameterRadius ≤ S.parameterRadius / 2
    have := S.parameterRadius_positive
    nlinarith
  · change κ D ≤ G.tilt
    rw [hG.2.2.1]
    exact hκsmall

#print axioms additive_a_lateral_linearization_proof

end Hilbert16.Blueprint.Packages
