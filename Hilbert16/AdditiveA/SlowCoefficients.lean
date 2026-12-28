import Hilbert16.AdditiveA.FormalParts
import Hilbert16.AdditiveA.FormalSeries
import Hilbert16.AdditiveA.NeighborComparison
import Hilbert16.AdditiveA.Pending.InfiniteOfFormal
import Hilbert16.AdditiveA.Pending.RadialOfFormal
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Slow coefficients of the actual additive graph and fiber functions

The formal slow series is taken on rooms that are one fixed fraction of the
lateral rooms; the actual lateral entries have weighted Gevrey errors against
it and exponentially close neighboring anchors. Their radial restrictions and
canonical infinite-anchor jets then form the slow coefficient library.
Source: `06-additive.tex:11–15,285–316,410–430,416–726`.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Elimination Hilbert16.AdditiveA

/-- The slow coefficient library of a lateral linearization, on formal rooms
that are a fixed fraction of the lateral rooms.
Source: `06-additive.tex:11–15,285–316,410–430,416–726`. -/
theorem additive_a_slow_coefficients_proof :
    ∃ κ : AdditiveARoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveASpec}
      (L : AdditiveALateralLinearization S), ∃ A : AdditiveASlowCoefficientLibrary L,
        κ (additiveARoomData S) * L.profileRadius ≤ A.formal.profileRadius ∧
        κ (additiveARoomData S) * L.stateRadius ≤ A.formal.fiberRadius ∧
        κ (additiveARoomData S) * L.parameterRadius ≤ A.formal.parameterRadius := by
  obtain ⟨c₁, hc₁, hseries⟩ := exists_formal_series_estimates
  obtain ⟨c₂, hc₂, hneighbor⟩ := neighbor_comparisons
  let κ : AdditiveARoomData → ℝ := fun D => min (min (c₁ D) (c₂ D)) (1 / 16)
  have hκ : ∀ D, 0 < κ D := fun D => lt_min (lt_min (hc₁ D) (hc₂ D)) (by norm_num)
  refine ⟨κ, hκ, fun {S} L => ?_⟩
  set D := additiveARoomData S with hD
  have hk0 := hκ D
  have hk1 : κ D ≤ c₁ D := (min_le_left _ _).trans (min_le_left _ _)
  have hk2 : κ D ≤ c₂ D := (min_le_left _ _).trans (min_le_right _ _)
  have hk3 : κ D ≤ 1 / 16 := min_le_right _ _
  have hLρ := L.profileRadius_positive
  have hLη := L.parameterRadius_positive
  have hLr := L.stateRadius_positive
  obtain ⟨F, hFρ, hFη, hFr, hlat⟩ := hseries L (κ D * L.profileRadius)
    (κ D * L.parameterRadius) (κ D * L.stateRadius) (mul_pos hk0 hLρ)
    (mul_le_mul_of_nonneg_right hk1 hLρ.le) (mul_pos hk0 hLη)
    (mul_le_mul_of_nonneg_right hk1 hLη.le) (mul_pos hk0 hLr)
    (mul_le_mul_of_nonneg_right hk1 hLr.le)
  have hnb := hneighbor L F (by rw [hFρ]; exact mul_le_mul_of_nonneg_right hk2 hLρ.le)
    (by rw [hFη]; exact mul_le_mul_of_nonneg_right hk2 hLη.le)
    (by rw [hFr]; exact mul_le_mul_of_nonneg_right hk2 hLr.le)
  have h8ρ : 8 * F.profileRadius < L.profileRadius := by rw [hFρ]; nlinarith
  have h8η : 8 * F.parameterRadius < L.parameterRadius := by rw [hFη]; nlinarith
  have h2r : F.fiberRadius < L.stateRadius / 2 := by rw [hFr]; nlinarith
  let Fc := formalCoefficientsOfParts L F h8ρ h8η h2r hlat hnb
  have hR := fun (length : ℕ) (entries : Fin length → AdditiveASlowEntry)
      (degree : Fin length → ℚ) (B : FormalSlowPrimitives (Fc.series entries degree))
      (D : ℕ) (upper : Bool) => exists_radial_of_formal Fc length entries degree B D upper
  choose C hCθ hCρ hCη hCc using hR
  refine ⟨{
    formal := Fc
    radial := C
    threshold_identity := hCθ
    profile_identity := hCρ
    parameter_identity := hCη
    coefficient_identity := hCc
    infinite := fun length entries degree B D upper =>
      Classical.choice (exists_infinite_of_formal Fc entries degree B D upper
        (C length entries degree B D upper) (hCθ length entries degree B D upper)
        (by rw [hCρ length entries degree B D upper]; exact min_le_left _ _)
        (by rw [hCη length entries degree B D upper]; exact min_le_left _ _)
        (hCc length entries degree B D upper)) }, ?_, ?_, ?_⟩
  · exact le_of_eq hFρ.symm
  · exact le_of_eq hFr.symm
  · exact le_of_eq hFη.symm

#print axioms additive_a_slow_coefficients_proof

end Hilbert16.Blueprint.Packages
