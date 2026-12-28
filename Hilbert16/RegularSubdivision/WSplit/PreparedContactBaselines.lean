import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.ConjugatePoleMultisets
import Hilbert16.RegularSubdivision.WSplit.DirectionalContactSubdivision
import Hilbert16.RegularSubdivision.WSplit.PhysicalRealPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedAllSmallProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedContactInput
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleDirections
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleExtraction
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedRatioProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedRationalCorrection
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactBaselineFamily
import Hilbert16.ScalarSubdivision.ContactBins
import Hilbert16.ScalarSubdivision.ContactPowerBounds
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedContactBaselines
import Hilbert16.ScalarSubdivision.PreparedContactInput
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.SmallTimeArguments
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Uniform admissibility of actual prepared contact baselines -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- Every later sufficiently narrow contact bin has its entire ordinary
tuple in one compact admissible family. The family and width are chosen
before the baseline function. Source: 09-subdivision.tex:130–146. -/
theorem PreparedPoleBand_w.exists_contactBaselineFamily (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (V : ComplexStrongUnits (E.preparation.prepared c.val).unit) :
    ∃ S : Set (Space ((E.preparation.prepared c.val).argumentCount +
      (F.degree j.val + F.degree j.val))), IsCompact S ∧
      (∀ B ∈ S, complexify (fun k => B (Fin.castAdd (F.degree j.val + F.degree j.val) k)) ∈
        V.domain) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
        ∀ (baseline : Space a → ℝ) x,
          x ∈ preparedClockRegion P (E.preparation.cell c.val) →
          let p := fun k => x (Fin.castAdd 2 k)
          let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
            (E.preparation.prepared c.val)).coordinate x).1
          0 < baseline p → baseline p < τ → (τ - baseline p) / baseline p < η →
            E.contactBaselineData c.val baseline p ∈ S := by
  obtain ⟨K₀, hK₀, hbound⟩ := E.contactArguments_bound P
  obtain ⟨K, hK, hb⟩ :=
    contact_baseline_coefficients_bound (fun k => (E.contactPower c.val k : ℝ))
  have hM : 0 ≤ K * K₀ := mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hK₀)
  obtain ⟨S, hS, hSD, η, hη, hηhalf, hmem⟩ :=
    V.exists_full_contact_baseline_family (F.degree j.val)
      (fun k => (E.contactPower c.val k : ℝ)) hM
  refine ⟨S, hS, hSD, η, hη, hηhalf, fun baseline x hx ht hlt hyη => ?_⟩
  let p : Space a := fun k => x (Fin.castAdd 2 k)
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  let τ := (T.coordinate x).1
  let θ := τ - baseline p
  have hθ : 0 < θ := sub_pos.mpr hlt
  have hy : 0 ≤ θ / baseline p := (div_pos hθ ht).le
  have hyone : θ / baseline p ≤ 1 := (hyη.trans_le hηhalf).le.trans (by norm_num)
  have hsum : baseline p + θ = τ := by dsimp only [θ]; ring
  have hnorm : ‖E.contactBaselineData c.val baseline p‖ ≤ K * K₀ := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro k
    have h := hb k (E.contactCoefficient c.val k p) (baseline p) θ ht hθ hyone
    rw [hsum] at h
    have hold := hbound c k x hx
    have hpow : 0 < Real.rpow τ (E.contactPower c.val k : ℝ) :=
      Real.rpow_pos_of_pos (T.positive_clock x hx) _
    have hold' : |E.contactCoefficient c.val k p * Real.rpow τ (E.contactPower c.val k : ℝ)| ≤ K₀ := by
      simpa only [timeArgumentWeight, abs_mul, abs_of_pos hpow] using hold
    simpa only [PreparedPoleBand_w.contactBaselineData, Real.norm_eq_abs] using
      h.trans (mul_le_mul_of_nonneg_left hold' (zero_le_one.trans hK))
  apply hmem _ hnorm (θ / baseline p) hy hyη
  have hclock : baseline p * (1 + θ / baseline p) = τ :=
    (contact_clock_factorization ht).symm.trans hsum
  have heq : (fun k => E.contactBaselineData c.val baseline p
        (Fin.castAdd (F.degree j.val + F.degree j.val) k) *
      Real.rpow (1 + θ / baseline p)
        (E.contactPower c.val (Fin.castAdd (F.degree j.val + F.degree j.val) k) : ℝ)) =
      (fun k => (E.preparation.prepared c.val).argumentCoefficient k p *
        Real.rpow τ ((E.preparation.prepared c.val).argumentExponent k : ℝ)) := by
    ext k
    simp only [PreparedPoleBand_w.contactBaselineData, PreparedPoleBand_w.contactCoefficient,
      PreparedPoleBand_w.contactPower, Fin.append_left, Real.rpow_eq_pow]
    rw [mul_assoc, ← Real.mul_rpow ht.le (by positivity), hclock]
  rw [heq]
  exact preparedClockPiece_bounded_arguments P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val) x hx

#print axioms PreparedPoleBand_w.exists_contactBaselineFamily

end Hilbert16.ScalarSubdivision
