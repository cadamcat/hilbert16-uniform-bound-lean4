import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.ScalarFactorPullback
import Hilbert16.ScalarSubdivision.ScalarFactorRooms
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # Uniform scalar factor kernels before parameter maps are selected -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- One finite family and one tolerance work for every later ordinary
parameter map into the compact family. In particular a later contact
baseline cannot affect the choice of tolerance or analytic rooms.
Source: 09-subdivision.tex:138–146,243–261. -/
theorem exists_profileScalarFactorKernels {n r : ℕ} (E : BoundedAnalyticField (n + r))
    (s : Fin r → ℝ) {S : Set (Space n)} (hS : IsCompact S)
    (hSD : ∀ y ∈ S, complexify (Fin.append y (0 : Space r)) ∈ E.domain)
    (hzero : ∀ y, fieldProfileValue E y 0 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ q : ℕ, ∃ kernels : Fin q → ScalarFactor n r,
      (∀ k, ∃ center : ComplexSpace (n + r), ∃ radius : ℝ, ∃ hradius : 0 < radius,
        ∃ hroom : Metric.ball center (2 * radius) ⊆ E.domain,
          kernels k = stateIndependentFactor E id center radius hradius hroom) ∧
      (∀ k y X z, (kernels k).value y X z = fieldProfileValue E y X) ∧
      (∀ k y, (kernels k).value y 0 0 = 1) ∧
      ∀ (a : ℕ) (ordinary : Space a → Space n) p, ordinary p ∈ S →
        ∀ X : Space r, ‖X‖ < δ →
          (∀ j, |X j| < ε) ∧
          (∃ k, complexify ((parameterPullbackFactor (kernels k) ordinary).arguments p X 0) ∈
            Metric.ball (kernels k).center (kernels k).radius) ∧
          ∀ k, |(parameterPullbackFactor (kernels k) ordinary).value p X 0 - 1| +
            |∑ j, s j * X j *
              fderiv ℝ (fun Y => (parameterPullbackFactor (kernels k) ordinary).value p Y 0)
                X (Pi.single j 1)| < ε := by
  obtain ⟨δ, hδ, hδε, q, kernels, hexplicit, hv, hn, hsmall⟩ :=
    exists_profileScalarFactors_explicit E id s hS hSD hzero hε
  exact ⟨δ, hδ, hδε, q, kernels, hexplicit, hv, hn,
    fun _ ordinary p hp X hX => hsmall (ordinary p) hp X hX⟩

#print axioms exists_profileScalarFactorKernels

end Hilbert16.ScalarSubdivision
