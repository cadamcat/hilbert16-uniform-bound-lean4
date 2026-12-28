import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactRationalField
import Hilbert16.ScalarSubdivision.ProfileFactorKernels
import Hilbert16.ScalarSubdivision.ProfileNormalization
import Hilbert16.ScalarSubdivision.RationalCorrectionFormula
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RealProfileNormalization
import Hilbert16.ScalarSubdivision.ScalarFactorPullback
import Hilbert16.ScalarSubdivision.SplitAnalyticField
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # Fixed normalized rational contact kernels on compact baseline families -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- Kernels for the complete rational contact field are chosen on the
whole compact baseline family, before individual baseline maps or bins.
They retain the nonzero normalization amplitude and the weighted
profile derivative bound. Source: 09-subdivision.tex:130–146,243–261. -/
theorem exists_contactScalarKernels {s n N q : ℕ} {U : Fin s → Space n → ℝ}
    (V : RealComplexStrongUnits U) (C : RationalCorrectionData s N q)
    (denominator oldClock : Fin s) (power : ℝ)
    (r : Fin (n + (q + q)) → ℝ) (a : Fin (N + q) → ℝ)
    (weights : Fin (1 + (N + q)) → ℝ)
    {S : Set (Space (n + (q + q)))} (hS : IsCompact S)
    (hY : ∀ y ∈ S, complexify (fun k => y (Fin.castAdd (q + q) k)) ∈ V.domain)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (normalization : Space (n + (q + q)) → ℝ) (δ : ℝ),
      0 < δ ∧ δ ≤ ε ∧ ∃ count : ℕ,
      ∃ kernels : Fin count → ScalarFactor (n + (q + q)) (1 + (N + q)),
        (∀ k, ∃ B : BoundedAnalyticField ((n + (q + q)) + (1 + (N + q))),
          ∃ center, ∃ radius : ℝ, ∃ hradius : 0 < radius,
          ∃ hroom : Metric.ball center (2 * radius) ⊆ B.domain,
            kernels k = stateIndependentFactor B id center radius hradius hroom) ∧
        (∀ y ∈ S, normalization y ≠ 0) ∧
        (∀ k y, (kernels k).value y 0 0 = 1) ∧
        (∀ k y X z, (kernels k).value y X z = (kernels k).value y X 0) ∧
        (∀ k y, y ∈ S → ∀ X,
          (contactRationalPrefactorFunction V C denominator oldClock power r a
            (complexify (Fin.append y X))).re = normalization y * (kernels k).value y X 0) ∧
        ∀ y ∈ S, ∀ X : Space (1 + (N + q)), ‖X‖ < δ →
          (∀ j, |X j| < ε) ∧
          (∃ k, complexify ((kernels k).arguments y X 0) ∈
            Metric.ball (kernels k).center (kernels k).radius) ∧
          ∀ k, |(kernels k).value y X 0 - 1| +
            |∑ j, weights j * X j *
              fderiv ℝ (fun Y => (kernels k).value y Y 0) X (Pi.single j 1)| < ε := by
  obtain ⟨F, G, hF, hG, hbase⟩ :=
    exists_contactRationalFields V C denominator oldClock power r a hS hY
  obtain ⟨δ, hδ, hδε, count, kernels, hexplicit, hv, hn, hsmall⟩ :=
    exists_profileScalarFactorKernels G weights hS
      (fun y hy => (hbase y hy).2.2) (normalizedField_zero F G hG) hε
  refine ⟨fun y => fieldProfileValue F y 0, δ, hδ, hδε, count, kernels,
    ?_, ?_, hn, ?_, ?_, fun y hy X hX => hsmall _ id y hy X hX⟩
  · intro k
    obtain ⟨center, radius, hradius, hroom, hk⟩ := hexplicit k
    exact ⟨G, center, radius, hradius, hroom, hk⟩
  · intro y hy
    exact zeroProfile_realValue_nonzero F y (hbase y hy).1 (hbase y hy).2.1
  · intro k y X z
    exact (hv k y X z).trans (hv k y X 0).symm
  · intro k y hy X
    change _ = fieldProfileValue F y 0 * _
    rw [← hF]
    exact (normalizedField_factorization_at_baseline F G hG y X
      (hbase y hy).1 (hbase y hy).2.1).trans
        (congrArg (fun z => fieldProfileValue F y 0 * z) (hv k y X 0).symm)

#print axioms exists_contactScalarKernels

end Hilbert16.ScalarSubdivision
