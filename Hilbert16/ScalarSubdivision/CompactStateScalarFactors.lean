import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.CompactRealFieldRooms
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StateScalarFactors
/-! # Finite scalar factor rooms for compact ordinary-state families -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- Compact paired ordinary-state data give finitely many actual scalar
factors with uniform spare complex room. Source: 09-subdivision.tex:384–401. -/
theorem exists_compactStateScalarFactorKernels {n r : ℕ}
    (E : BoundedAnalyticField (n + r + 1))
    {K : Set (Space n × ℝ)} (hK : IsCompact K)
    (hKD : ∀ q ∈ K, complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ count : ℕ, ∃ kernels : Fin count → ScalarFactor n r,
      (∀ k, ∃ center : ComplexSpace (n + r + 1), ∃ radius : ℝ, ∃ hradius : 0 < radius,
        ∃ hroom : Metric.ball center (2 * radius) ⊆ E.domain,
          kernels k = stateDependentFactor E id center radius hradius hroom) ∧
      (∀ k y X z, (kernels k).value y X z = stateFieldValue E y X z) ∧
      ∀ q ∈ K, ∀ X : Space r, ‖X‖ < δ →
        (∀ j, |X j| < ε) ∧ ∃ k,
          complexify ((kernels k).arguments q.1 X q.2) ∈
            Metric.ball (kernels k).center (kernels k).radius := by
  let J : Space n × ℝ → Space (n + r + 1) :=
    fun q => stateProfileArguments q.1 (0 : Space r) q.2
  have hJK : IsCompact (J '' K) := hK.image (zeroStateProfileArguments_continuous n r)
  have hJD : ∀ x ∈ J '' K, complexify x ∈ E.domain := by
    rintro _ ⟨q, hq, rfl⟩
    exact hKD q hq
  obtain ⟨ρ, hρ, count, center, hroom, hcover⟩ := compact_real_field_room_cover E hJK hJD
  let kernels : Fin count → ScalarFactor n r := fun k =>
    stateDependentFactor E id (complexify (center k)) ρ hρ (hroom k).2
  refine ⟨min (ρ / 2) ε, lt_min (half_pos hρ) hε, min_le_right _ _, count, kernels,
    (fun k => ⟨_, ρ, hρ, (hroom k).2, rfl⟩), (fun _ _ _ _ => rfl), ?_⟩
  intro q hq X hX
  refine ⟨fun j => ?_, ?_⟩
  · have hj : |X j| ≤ ‖X‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm X j
    exact hj.trans_lt (hX.trans_le (min_le_right _ _))
  · obtain ⟨k, hk⟩ := hcover _ ⟨q, hq, rfl⟩
    refine ⟨k, ?_⟩
    change dist (complexify (stateProfileArguments q.1 X q.2)) (complexify (center k)) < ρ
    have hpert := stateProfileArguments_profile_distance q.1 X q.2
    have hXρ := hX.trans_le (min_le_left (ρ / 2) ε)
    exact (dist_triangle _ (complexify (J q)) _).trans_lt (by linarith)

#print axioms exists_compactStateScalarFactorKernels

end Hilbert16.ScalarSubdivision
