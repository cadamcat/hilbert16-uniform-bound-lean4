import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.Init.ComparableInitialForms
import Hilbert16.RegularSubdivision.Init.FarContactSubdivision
import Hilbert16.RegularSubdivision.Init.FarInitialForms
import Hilbert16.RegularSubdivision.Init.Tags
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparableRationalIdentity
import Hilbert16.ScalarSubdivision.ComparableRationalPolynomials
import Hilbert16.ScalarSubdivision.ComparableStateCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PolePrefactorData
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRadii
import Hilbert16.ScalarSubdivision.PreparedRadiusCuts
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RationalJetFormulaGoal
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Initial scalar forms on every prepared clock chart -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (DefAnn)

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- One finite physical refinement of each prepared clock chart supplies
zero fields, uniform comparable boxes or normalized far annuli.
Source: 09-subdivision.tex:148–340. -/
theorem PreparedPoleBand.prepared_initialForms_init
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    (E : PreparedPoleBand f F j i (poleBandRetainedData F j i earlier))
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial g (clockBasePoint P x))
            ((regularPoleBandCenters F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
              (P.coordinate x).2)
    (hden : ∀ x ∈ P.region,
      (translatedPolynomial (fiberPolynomial g (clockBasePoint P x))
        ((regularPoleBandCenters F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
          (P.coordinate x).2 ≠ 0)
    (hsep : ∀ x ∈ P.region, ∀ k, (P.coordinate x).2 ≤
      ‖((P.coordinate x).2 : ℂ) - poleBandDisplacement F j i k (clockBasePoint P x)‖)
    {ε : ℝ} (hε : 0 < ε) (c : OpenStratifiedClockCell E.preparation) :
    ∃ D : ScalarPieceSubdivision (preparedClockPiece P (E.preparation.definableCell c.val)
      c.property (E.preparation.prepared c.val)),
      ∀ k, (∀ x ∈ (D.piece k).region,
        (D.piece k).scalar (fun l => x (Fin.castAdd 2 l)) ((D.piece k).coordinate x) = 0) ∨
        (∃ B : UniformBoxForm (D.piece k), B.Certified) ∨ Hilbert16.RegularSubdivision.TagAnn (D.piece k) ε (E.cellPieces P) E.linearExponents := by
  classical
  let V (t : OpenStratifiedClockCell E.preparation) :
      RealComplexStrongUnits (E.preparation.prepared t.val).unit :=
    Classical.choice (PreparedFamily.realComplexStrongUnits (E.preparation.prepared t.val))
  obtain ⟨H, hH, hfar⟩ := E.far_zero_or_annulus_subdivision_init G P hpos hscalar V hε
  have hHpos : 0 < H := zero_lt_one.trans hH
  apply (E.radiusSubdivision P c hHpos hpos).exists_refine_property_init (fun Q =>
    (∀ x ∈ Q.region, Q.scalar (fun l => x (Fin.castAdd 2 l)) (Q.coordinate x) = 0) ∨
      (∃ B : UniformBoxForm Q, B.Certified) ∨ Hilbert16.RegularSubdivision.TagAnn Q ε (E.cellPieces P) E.linearExponents)
  intro k
  rcases E.radiusSubdivision_cases P c hHpos hpos k with ⟨b, hb⟩ | ⟨s, hs⟩
  · rw [hb]
    obtain ⟨D, hD⟩ := hfar c b
    exact ⟨D, fun k => (hD k).imp id Or.inr⟩
  · rw [hs]
    let r := (radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree)).symm s
    have heq : radiusEnumeration (F.degree j.val) (max f.totalDegree g.totalDegree) r = s :=
      Equiv.apply_symm_apply _ _
    rw [← heq]
    have hrat := E.comparableScaledPiece_scalar_rational P hscalar hden c hHpos hpos r
    obtain ⟨D, hD⟩ := E.comparable_initialForms_init hformula hupper P c hHpos hpos hsep r hrat
    exact ⟨D, fun k => (hD k).imp id Or.inl⟩

#print axioms PreparedPoleBand.prepared_initialForms_init

end Hilbert16.ScalarSubdivision
