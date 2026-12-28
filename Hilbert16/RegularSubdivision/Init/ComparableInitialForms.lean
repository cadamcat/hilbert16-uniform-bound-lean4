import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.Init.FarContactSubdivision
import Hilbert16.RegularSubdivision.Init.Tags
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparablePoleFreeBins
import Hilbert16.ScalarSubdivision.ComparableRationalPolynomials
import Hilbert16.ScalarSubdivision.ComparableStateCharts
import Hilbert16.ScalarSubdivision.ComparableUniformBoxForms
import Hilbert16.ScalarSubdivision.ComparableZeroSubdivision
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedRadiusCuts
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalJetFormulaGoal
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ScaledPoleGeometry
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
/-! # Complete comparable subdivisions into zero fields or uniform boxes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (DefAnn)

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

theorem PreparedPoleBand.comparable_bin_initialForms_init
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    (E : PreparedPoleBand f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement F j i k (clockBasePoint P x)‖)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (hrat : ∀ x ∈ (E.comparableScaledPiece P c hH hpos r).region,
      let S := E.comparableScaledPiece P c hH hpos r
      S.scalar (fun l => x (Fin.castAdd 2 l)) (S.coordinate x) =
        (E.comparableNumerator c.val r (clockBasePoint S x)).eval (S.coordinate x).2 /
          (E.comparableDenominator c.val r (clockBasePoint S x)).eval (S.coordinate x).2)
    (center δ : ℝ) (hδpos : 0 < δ) (hδ : δ < (2 * H)⁻¹ / 8) :
    ∃ D : ScalarPieceSubdivision (centeredStateBinPiece (E.comparableScaledPiece P c hH hpos r) center δ),
      ∀ k, (∀ x ∈ (D.piece k).region,
        (D.piece k).scalar (fun l => x (Fin.castAdd 2 l)) ((D.piece k).coordinate x) = 0) ∨
        ∃ B : UniformBoxForm (D.piece k), B.Certified := by
  obtain ⟨D, hD⟩ := E.comparable_zero_or_nonzero_subdivision P c hH hpos r center δ hrat
  refine ⟨D, fun k => ?_⟩
  obtain ⟨hcoord, hscalar, hz | hN⟩ := hD k
  · exact Or.inl hz
  · exact Or.inr (E.comparable_uniformBoxForm hformula hupper P c hH hpos hsep r hrat
      center δ hδpos hδ (D.piece k) (D.subset k) hcoord hscalar hN)

/-- Every comparable radius cut has a finite physical subdivision into
zero fields or actual uniform rational-jet boxes. The finite centered
bins and the coefficient degeneracies are all retained.
Source: 09-subdivision.tex:271–289,313–340. -/
theorem PreparedPoleBand.comparable_initialForms_init
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    (E : PreparedPoleBand f F j i earlier) (P : ScalarIdentityPiece A)
    (c : OpenStratifiedClockCell E.preparation) {H : ℝ} (hH : 0 < H)
    (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement F j i k (clockBasePoint P x)‖)
    (r : RadiusIndex (F.degree j.val) (max f.totalDegree g.totalDegree))
    (hrat : ∀ x ∈ (E.comparableScaledPiece P c hH hpos r).region,
      let S := E.comparableScaledPiece P c hH hpos r
      S.scalar (fun l => x (Fin.castAdd 2 l)) (S.coordinate x) =
        (E.comparableNumerator c.val r (clockBasePoint S x)).eval (S.coordinate x).2 /
          (E.comparableDenominator c.val r (clockBasePoint S x)).eval (S.coordinate x).2) :
    ∃ D : ScalarPieceSubdivision (comparableRadiusPiece _ (E.physicalRadiusFamily P c) H
      (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r)),
      ∀ k, (∀ x ∈ (D.piece k).region,
        (D.piece k).scalar (fun l => x (Fin.castAdd 2 l)) ((D.piece k).coordinate x) = 0) ∨
        ∃ B : UniformBoxForm (D.piece k), B.Certified := by
  obtain ⟨δ, hδpos, hδ, D, hD⟩ := E.comparable_poleFree_bins P c hH hpos hsep r
  apply D.exists_refine_property_init (fun Q => (∀ x ∈ Q.region,
    Q.scalar (fun l => x (Fin.castAdd 2 l)) (Q.coordinate x) = 0) ∨ ∃ B : UniformBoxForm Q, B.Certified)
  intro k
  obtain ⟨center, hcenter, _⟩ := hD k
  rw [hcenter]
  exact E.comparable_bin_initialForms_init hformula hupper P c hH hpos hsep r hrat center δ hδpos hδ

#print axioms PreparedPoleBand.comparable_bin_initialForms_init
#print axioms PreparedPoleBand.comparable_initialForms_init

end Hilbert16.ScalarSubdivision
