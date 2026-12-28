import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.StateContactFirstJetRooms
import Hilbert16.RegularSubdivision.Box.StateTerminalRooms
import Hilbert16.RegularSubdivision.RegularRooms
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactBins
import Hilbert16.ScalarSubdivision.ContactComplexPowers
import Hilbert16.ScalarSubdivision.ContactPowerBounds
import Hilbert16.ScalarSubdivision.PairedStateFirstJets
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedRationalJetRegularity
import Hilbert16.ScalarSubdivision.PreparedScaledContactInput
import Hilbert16.ScalarSubdivision.PreparedScaledMonomialBounds
import Hilbert16.ScalarSubdivision.PreparedScaledPureFields
import Hilbert16.ScalarSubdivision.PreparedScaledPureJets
import Hilbert16.ScalarSubdivision.PreparedScaledPureState
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SmallTimeArguments
import Hilbert16.ScalarSubdivision.StateContactArguments
import Hilbert16.ScalarSubdivision.StateContactBaselineRooms
import Hilbert16.ScalarSubdivision.StateContactFields
import Hilbert16.ScalarSubdivision.StateFieldDerivatives
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Terminal argument rooms for complete normalized contact fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The full actual normalized first-jet bound gives finite nozero or
simple-root contact rooms. Their baseline regularity is fixed before
any final relative bin width. Source: 09-subdivision.tex:138–146,384–401. -/
theorem preparedScaledContact_firstJet_rooms_reg {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀)
    {c : ℝ} (hc : 0 < c)
    (hsum : ∀ x ∈ preparedClockRegion P C,
      c ≤ |R.rationalValue x| + |R.rationalStateDerivative x|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : BoundedAnalyticField ((Q.argumentCount + ((M + 1) + (q + 1))) + 1 + 1),
      G.value = preparedScaledContactFunction R Q E ∧
      ∃ count : ℕ, ∃ rooms : Fin count → StateTerminalRoom_reg G ε,
        ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η ≤ ε ∧
          ∀ x ∈ preparedClockRegion P C, ∀ t θ : ℝ, 0 < t → 0 < θ →
            ((preparedClockPiece P hC hopen Q).coordinate x).1 = t + θ → θ / t < η →
            ∃ k, complexify (stateContactArguments
              (fun j => scaledPreparedMonomials R Q j (fun k => x (Fin.castAdd 2 k)) *
                Real.rpow t (scaledPreparedPowers R Q j : ℝ))
              (θ / t) (P.coordinate x).2) ∈ Metric.ball (rooms k).center (rooms k).radius := by
  let n := Q.argumentCount + ((M + 1) + (q + 1))
  let r := fun j => (scaledPreparedPowers R Q j : ℝ)
  let S := closure (preparedScaledPureState R hC hopen Q '' preparedClockRegion P C)
  obtain ⟨hS, F, hF, _, hSF⟩ := preparedScaledPure_bounded_field R hC hopen Q E
    hB hb hs hK₀ hregular hactual
  have hjet := preparedScaledPure_firstJet_closure R hC hopen Q E F hF hSF hc hsum
  have hc' : 0 < c / E.scaleClockQuotient.bound :=
    div_pos hc (zero_lt_one.trans_le E.scaleClockQuotient.bound_one)
  obtain ⟨L, hL, hbound⟩ := scaledPreparedMonomials_bounded R hC hopen Q hB hb
  obtain ⟨H, hH, hpower⟩ := contact_baseline_coefficients_bound r
  have hHL : 0 ≤ H * L := mul_nonneg (zero_le_one.trans hH) (zero_le_one.trans hL)
  obtain ⟨K, _hK, G, hG, _hKG, _hjet, count, rooms, η, hη, hηhalf, hηε, hbase⟩ :=
    exists_stateContactFirstJetRooms_reg F (preparedScaledPower R Q : ℝ) r hS hSF hc' hjet hHL hε
  refine ⟨G, ?_, count, rooms, η, hη, hηhalf, hηε,
    fun x hx t θ ht hθ htime hrelative => ?_⟩
  · rw [hG]
    funext z
    simp only [stateContactLeadingFunction, preparedScaledContactFunction, hF, r]
  · let p : Space a := fun k => x (Fin.castAdd 2 k)
    let b : Space n := fun j => scaledPreparedMonomials R Q j p * Real.rpow t (r j)
    have hy : θ / t ≤ 1 := (hrelative.trans_le hηhalf).le.trans (by norm_num)
    have hbnorm : ‖b‖ ≤ H * L := by
      apply (pi_norm_le_iff_of_nonneg hHL).mpr
      intro j
      rw [Real.norm_eq_abs]
      have hactualbound : |scaledPreparedMonomials R Q j p * Real.rpow (t + θ) (r j)| ≤ L := by
        have hp : 0 < Real.rpow (t + θ) (r j) := Real.rpow_pos_of_pos (add_pos ht hθ) _
        rw [abs_mul, abs_of_pos hp, ← htime]
        exact hbound j x hx
      exact (hpower j (scaledPreparedMonomials R Q j p) t θ ht hθ hy).trans
        (mul_le_mul_of_nonneg_left hactualbound (zero_le_one.trans hH))
    apply (hbase b hbnorm (P.coordinate x).2 (θ / t) (div_pos hθ ht).le hrelative ?_).2
    have heq : preparedScaledPureState R hC hopen Q x =
        ((fun j => b j * Real.rpow (1 + θ / t) (r j)), (P.coordinate x).2) := by
      apply Prod.ext
      · funext j
        change scaledPreparedMonomials R Q j p *
          Real.rpow ((preparedClockPiece P hC hopen Q).coordinate x).1 (r j) = _
        rw [htime, contact_clock_factorization ht]
        simp only [Real.rpow_eq_pow]
        rw [Real.mul_rpow ht.le (by positivity)]
        dsimp only [b]
        simp only [Real.rpow_eq_pow]
        ring
      · rfl
    rw [← heq]
    exact subset_closure ⟨x, hx, rfl⟩

#print axioms preparedScaledContact_firstJet_rooms_reg

end Hilbert16.ScalarSubdivision
