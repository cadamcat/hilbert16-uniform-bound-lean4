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
import Hilbert16.RegularSubdivision.WSplit.PreparedContactBaselines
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
import Hilbert16.ScalarSubdivision.ContactProfileSmallness
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.ContactRationalField
import Hilbert16.ScalarSubdivision.ContactScalarKernels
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
import Hilbert16.ScalarSubdivision.PreparedContactBaselines
import Hilbert16.ScalarSubdivision.PreparedContactFactors
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RationalCorrectionFormula
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StateIndependentFactor
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Uniform normalized contact factors for actual prepared tuples -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : PolyFamily_w (a + 1)} {F : RegularPolynomialFactorizations_w g}
    {j : OpenPoleBand_w F} {i : Fin (poleBandCenterCount_w F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The factors, contact width and old mixed tolerance precede every
individual baseline function. At every actual prepared point they give
the exact normalized field and its complete smallness estimates.
Source: 09-subdivision.tex:130–146,243–261. -/
theorem PreparedPoleBand_w.exists_contactFactors (E : PreparedPoleBand_w f F j i earlier)
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (r : Fin (max f.totalDegree g.totalDegree + 1)) (large : Fin (F.degree j.val) → Bool)
    (V : RealComplexStrongUnits (E.preparation.prepared c.val).unit)
    (C : RationalCorrectionData (poleBandDataCount_w f F j m) (Finset.univ.erase r).card (F.degree j.val))
    (denominator oldClock : Fin (poleBandDataCount_w f F j m)) (power : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η μ : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < μ ∧
      ∃ normalization : Space ((E.preparation.prepared c.val).argumentCount +
        (F.degree j.val + F.degree j.val)) → ℝ,
      ∃ count : ℕ, ∃ kernels : Fin count → ScalarFactor
        ((E.preparation.prepared c.val).argumentCount + (F.degree j.val + F.degree j.val))
        (1 + (E.mixedProfiles c.val r large).count),
        (∀ k, ∃ B : BoundedAnalyticField
          (((E.preparation.prepared c.val).argumentCount + (F.degree j.val + F.degree j.val)) +
            (1 + (E.mixedProfiles c.val r large).count)),
          ∃ center, ∃ radius : ℝ, ∃ hradius : 0 < radius,
          ∃ hroom : Metric.ball center (2 * radius) ⊆ B.domain,
            kernels k = stateIndependentFactor B id center radius hradius hroom) ∧
        (∀ k B, (kernels k).value B 0 0 = 1) ∧
        (∀ k B X z, (kernels k).value B X z = (kernels k).value B X 0) ∧
        ∀ (baseline : Space a → ℝ) x,
          x ∈ preparedClockRegion P (E.preparation.cell c.val) →
          let p := fun l => x (Fin.castAdd 2 l)
          let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
            (E.preparation.prepared c.val)).coordinate x).1
          let θ := τ - baseline p
          let u := (P.coordinate x).2
          let X := (E.contactProfiles c.val r large baseline).value p θ u
          let B := E.contactBaselineData c.val baseline p
          0 < baseline p → baseline p < τ → θ / baseline p < η →
            normalization B ≠ 0 ∧
            (∀ k, (contactRationalPrefactorFunction V C denominator oldClock power
              (fun l => (E.contactPower c.val l : ℝ))
              (fun l => ((E.mixedProfiles c.val r large).clockPower l : ℝ))
              (complexify (E.contactInput c.val r large baseline p θ u))).re =
                normalization B * (kernels k).value B X 0) ∧
            ((∀ l, |(E.mixedProfiles c.val r large).value p τ u l| < μ) →
              (∀ l, |X l| < ε) ∧
              (∃ k, complexify ((kernels k).arguments B X 0) ∈
                Metric.ball (kernels k).center (kernels k).radius) ∧
              ∀ k, |(kernels k).value B X 0 - 1| +
                |∑ l, ((E.contactProfiles c.val r large baseline).statePower l : ℝ) * X l *
                  fderiv ℝ (fun Y => (kernels k).value B Y 0) X (Pi.single l 1)| < ε) := by
  obtain ⟨S, hS, hSD, η₀, hη₀, hη₀half, hmem⟩ :=
    E.exists_contactBaselineFamily P c V.toComplexStrongUnits
  let X₀ := E.contactProfiles c.val r large (fun _ => 1)
  obtain ⟨normalization, δ, hδ, _, count, kernels, hexplicit, hnonzero, hn, hp, hv, hb⟩ :=
    exists_contactScalarKernels V C denominator oldClock power
      (fun l => (E.contactPower c.val l : ℝ))
      (fun l => ((E.mixedProfiles c.val r large).clockPower l : ℝ))
      (fun l => (X₀.statePower l : ℝ)) hS hSD hε
  obtain ⟨μ, hμ, hsmall⟩ := contactProfiles_uniform_small (E.mixedProfiles c.val r large) hδ
  refine ⟨min η₀ δ, μ, lt_min hη₀ hδ, (min_le_left _ _).trans hη₀half, hμ,
    normalization, count, kernels, hexplicit, hn, hp, fun baseline x hx ht hlt hy => ?_⟩
  let p : Space a := fun l => x (Fin.castAdd 2 l)
  let τ := ((preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)).coordinate x).1
  let θ := τ - baseline p
  let u := (P.coordinate x).2
  have hB : E.contactBaselineData c.val baseline p ∈ S :=
    hmem baseline x hx ht hlt (hy.trans_le (min_le_left _ _))
  have hθ : 0 < θ := sub_pos.mpr hlt
  have hyone : θ / baseline p ≤ 1 :=
    ((hy.trans_le (min_le_left _ _)).trans_le hη₀half).le.trans (by norm_num)
  refine ⟨hnonzero _ hB, fun k => hv k _ hB _, fun hX => ?_⟩
  have hsum : baseline p + θ = τ := by dsimp only [θ]; ring
  have hnorm := hsmall baseline (E.mixedProfiles_state_ne c.val r large) p θ ht hθ hyone
    (hy.trans_le (min_le_right _ _)) u (by simpa only [hsum] using hX)
  exact hb _ hB _ hnorm

#print axioms PreparedPoleBand_w.exists_contactFactors

end Hilbert16.ScalarSubdivision
