import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoefficientContactBaselines
import Hilbert16.ScalarSubdivision.CoefficientContactFields
import Hilbert16.ScalarSubdivision.CoefficientContactKernels
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactProfileSmallness
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # Uniform coefficient contact factors before the choice of bins -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

/-- A common contact width, mixed tolerance and finite factor family are
fixed before the baseline function or physical subpiece is chosen.
Source: 09-subdivision.tex:130–146,243–261,467–477. -/
theorem exists_preparedCoefficientContactFactors (R : ScaledRationalScalarData P M q)
    (hV : GloballySubanalytic V) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) (E : RealComplexStrongUnits Q.unit)
    (r : Fin (M + 1)) (power : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η μ : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < μ ∧
      ∃ normalization : Space Q.argumentCount → ℝ,
      ∃ count : ℕ, ∃ kernels : Fin count → ScalarFactor Q.argumentCount
        (1 + (preparedCoefficientMixedProfiles R Q r).count),
        (∀ k, ∃ B : BoundedAnalyticField
          (Q.argumentCount + (1 + (preparedCoefficientMixedProfiles R Q r).count)),
          ∃ center, ∃ radius : ℝ, ∃ hradius : 0 < radius,
          ∃ hroom : Metric.ball center (2 * radius) ⊆ B.domain,
            kernels k = stateIndependentFactor B id center radius hradius hroom) ∧
        (∀ k B, (kernels k).value B 0 0 = 1) ∧
        (∀ k B X z, (kernels k).value B X z = (kernels k).value B X 0) ∧
        ∀ (baseline : Space a → ℝ) x, x ∈ preparedClockRegion P V →
          let p := fun l => x (Fin.castAdd 2 l)
          let τ := ((preparedClockPiece P hV hopen Q).coordinate x).1
          let θ := τ - baseline p
          let u := (P.coordinate x).2
          let X := (preparedCoefficientContactProfiles R Q r baseline).value p θ u
          let B := preparedCoefficientContactBaseline R Q baseline p
          0 < baseline p → baseline p < τ → θ / baseline p < η →
            normalization B ≠ 0 ∧
            (∀ k, (coefficientContactFunction E (scaledCoefficientCorrectionData M q r) power
              (fun l => (Q.argumentExponent l : ℝ))
              (fun l => ((preparedCoefficientMixedProfiles R Q r).clockPower l : ℝ))
              (complexify (preparedCoefficientContactInput R Q r baseline p θ u))).re =
                normalization B * (kernels k).value B X 0) ∧
            ((∀ l, |(preparedCoefficientMixedProfiles R Q r).value p τ u l| < μ) →
              (∀ l, |X l| < ε) ∧
              (∃ k, complexify ((kernels k).arguments B X 0) ∈
                Metric.ball (kernels k).center (kernels k).radius) ∧
              ∀ k, |(kernels k).value B X 0 - 1| +
                |∑ l, ((preparedCoefficientContactProfiles R Q r baseline).statePower l : ℝ) * X l *
                  fderiv ℝ (fun Y => (kernels k).value B Y 0) X (Pi.single l 1)| < ε) := by
  obtain ⟨S, hS, hSD, η₀, hη₀, hη₀half, hmem⟩ :=
    E.toComplexStrongUnits.exists_coefficientContactBaselines (fun l => (Q.argumentExponent l : ℝ))
  let X₀ := preparedCoefficientContactProfiles R Q r (fun _ => 1)
  obtain ⟨normalization, δ, hδ, _, count, kernels, hexplicit, hnonzero, hn, hp, hv, hb⟩ :=
    exists_coefficientContactKernels E (scaledCoefficientCorrectionData M q r) power
      (fun l => (Q.argumentExponent l : ℝ))
      (fun l => ((preparedCoefficientMixedProfiles R Q r).clockPower l : ℝ))
      (fun l => (X₀.statePower l : ℝ)) hS hSD hε
  obtain ⟨μ, hμ, hsmall⟩ := contactProfiles_uniform_small (preparedCoefficientMixedProfiles R Q r) hδ
  refine ⟨min η₀ δ, μ, lt_min hη₀ hδ, (min_le_left _ _).trans hη₀half, hμ,
    normalization, count, kernels, hexplicit, hn, hp, fun baseline x hx ht hlt hy => ?_⟩
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let τ := ((preparedClockPiece P hV hopen Q).coordinate x).1
  let θ := τ - baseline p
  let u := (P.coordinate x).2
  have hθ : 0 < θ := sub_pos.mpr hlt
  have hsum : baseline p + θ = τ := by dsimp only [θ]; ring
  have hB : preparedCoefficientContactBaseline R Q baseline p ∈ S := by
    apply hmem (fun k => Q.argumentCoefficient k p) (baseline p) θ ht hθ
      (hy.trans_le (min_le_left _ _))
    rw [hsum]
    exact preparedClockPiece_bounded_arguments P hV hopen Q x hx
  have hyone : θ / baseline p ≤ 1 :=
    ((hy.trans_le (min_le_left _ _)).trans_le hη₀half).le.trans (by norm_num)
  refine ⟨hnonzero _ hB, fun k => hv k _ hB _, fun hX => ?_⟩
  have hnorm := hsmall baseline (preparedCoefficientMixedProfiles_state_ne R Q r) p θ ht hθ hyone
    (hy.trans_le (min_le_right _ _)) u (by simpa only [hsum] using hX)
  exact hb _ hB _ hnorm

#print axioms exists_preparedCoefficientContactFactors

end Hilbert16.ScalarSubdivision
