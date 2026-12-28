import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.CompactRealFieldRooms
import Hilbert16.ScalarSubdivision.ScalarFactorPullback
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Finite actual scalar factors retaining the state variable -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def stateDependentFactor {a n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (ordinary : Space a → Space n) (center : ComplexSpace (n + r + 1))
    (radius : ℝ) (hradius : 0 < radius)
    (hroom : Metric.ball center (2 * radius) ⊆ E.domain) : ScalarFactor a r where
  ordinaryCount := n
  ordinary := ordinary
  center := center
  radius := radius
  radius_positive := hradius
  field := E
  larger_room := hroom

theorem stateDependentFactor_value {a n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (ordinary : Space a → Space n) (center : ComplexSpace (n + r + 1))
    (radius : ℝ) (hradius : 0 < radius)
    (hroom : Metric.ball center (2 * radius) ⊆ E.domain)
    (p : Space a) (X : Space r) (z : ℝ) :
    (stateDependentFactor E ordinary center radius hradius hroom).value p X z =
      stateFieldValue E (ordinary p) X z := rfl

/-- Compact ordinary and state arguments give finite terminal kernels
with uniform spare complex room. The kernels precede both the physical
ordinary-parameter map and the final profile tolerance.
Source: 09-subdivision.tex:384–401. -/
theorem exists_stateScalarFactorKernels {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    {S : Set (Space n)} {T : Set ℝ} (hS : IsCompact S) (hT : IsCompact T)
    (hSD : ∀ y ∈ S, ∀ z ∈ T, complexify (stateProfileArguments y (0 : Space r) z) ∈ E.domain)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ count : ℕ, ∃ kernels : Fin count → ScalarFactor n r,
      (∀ k, ∃ center : ComplexSpace (n + r + 1), ∃ radius : ℝ, ∃ hradius : 0 < radius,
        ∃ hroom : Metric.ball center (2 * radius) ⊆ E.domain,
          kernels k = stateDependentFactor E id center radius hradius hroom) ∧
      (∀ k y X z, (kernels k).value y X z = stateFieldValue E y X z) ∧
      ∀ y ∈ S, ∀ z ∈ T, ∀ X : Space r, ‖X‖ < δ →
        (∀ j, |X j| < ε) ∧ ∃ k,
          complexify ((kernels k).arguments y X z) ∈ Metric.ball (kernels k).center (kernels k).radius := by
  let K := (fun q : Space n × ℝ => stateProfileArguments q.1 (0 : Space r) q.2) '' (S ×ˢ T)
  have hK : IsCompact K := (hS.prod hT).image (zeroStateProfileArguments_continuous n r)
  have hKD : ∀ x ∈ K, complexify x ∈ E.domain := by
    rintro _ ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
    exact hSD y hy z hz
  obtain ⟨ρ, hρ, count, center, hroom, hcover⟩ := compact_real_field_room_cover E hK hKD
  let kernels : Fin count → ScalarFactor n r := fun k =>
    stateDependentFactor E id (complexify (center k)) ρ hρ (hroom k).2
  refine ⟨min (ρ / 2) ε, lt_min (half_pos hρ) hε, min_le_right _ _, count, kernels,
    (fun k => ⟨_, ρ, hρ, (hroom k).2, rfl⟩), (fun _ _ _ _ => rfl), ?_⟩
  intro y hy z hz X hX
  refine ⟨fun j => ?_, ?_⟩
  · have hj : |X j| ≤ ‖X‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm X j
    exact hj.trans_lt (hX.trans_le (min_le_right _ _))
  · obtain ⟨k, hk⟩ := hcover _ ⟨(y, z), ⟨hy, hz⟩, rfl⟩
    refine ⟨k, ?_⟩
    change dist (complexify (stateProfileArguments y X z)) (complexify (center k)) < ρ
    have hpert := stateProfileArguments_profile_distance y X z
    have hXρ := hX.trans_le (min_le_left (ρ / 2) ε)
    exact (dist_triangle _ (complexify (stateProfileArguments y (0 : Space r) z)) _).trans_lt
      (by linarith)

#print axioms stateDependentFactor
#print axioms stateDependentFactor_value
#print axioms exists_stateScalarFactorKernels

end Hilbert16.ScalarSubdivision
