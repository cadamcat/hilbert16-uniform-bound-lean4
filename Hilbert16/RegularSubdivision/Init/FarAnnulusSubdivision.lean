import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.Init.ContactAnnulusSubdivision
import Hilbert16.RegularSubdivision.Init.FarContactSubdivision
import Hilbert16.RegularSubdivision.Init.Tags
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.ContactWidth
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DirectionalContactSubdivision
import Hilbert16.ScalarSubdivision.FarProfileSubdivision
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PolePrefactorData
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedContactInput
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PureTimeContact
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ResonanceMargins
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Complete normalized annulus subdivisions on prepared far pieces -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (DefAnn)

open Set Hilbert16.Blueprint

variable {d a m : ℕ} {A : PolynomialFieldFamily d a}
    {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ} {F : RegularPolynomialFactorizations g}
    {j : OpenPoleBand F} {i : Fin (poleBandCenterCount F j) × Bool}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- A single final far factor works for all finite prepared alternatives.
Every active-numerator far piece has an actual finite subdivision into
normalized annuli, including all required contact-clock changes.
Source: 09-subdivision.tex:115–146,233–269. -/
theorem PreparedPoleBand.far_annulus_subdivision_init
    (E : PreparedPoleBand f F j i (poleBandRetainedData F j i earlier))
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val))
    (P : ScalarIdentityPiece A) (hpos : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (hscalar : ∀ x ∈ P.region,
      P.scalar (fun l => x (Fin.castAdd 2 l)) (P.coordinate x) =
        (poleBandNumerator f F j i (clockBasePoint P x)).eval (P.coordinate x).2 /
          (translatedPolynomial (fiberPolynomial g (clockBasePoint P x))
            ((regularPoleBandCenters F j).center i.1 (clockBasePoint P x)) (stateSign i.2)).eval
              (P.coordinate x).2)
    (V : ∀ c : OpenStratifiedClockCell E.preparation,
      RealComplexStrongUnits (E.preparation.prepared c.val).unit)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 1 < H ∧ ∀ (c : OpenStratifiedClockCell E.preparation)
      (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool),
      (∃ r, ∀ v ∈ E.preparation.cell c.val, poleBandCoefficients f F j i r v ≠ 0) →
      ∃ D : ScalarPieceSubdivision (farRadiusPiece _ (E.physicalRadiusFamily P c) H b),
        ∀ k, Hilbert16.RegularSubdivision.TagAnn (D.piece k) ε (E.cellPieces P) E.linearExponents := by
  classical
  let I := OpenStratifiedClockCell E.preparation ×
    Fin (max f.totalDegree g.totalDegree + 1) ×
      (Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool)
  letI : Fintype (OpenStratifiedClockCell E.preparation) := Fintype.ofFinite _
  letI : Fintype I := inferInstanceAs (Fintype (_ × _ × _))
  choose K η μ hK hη hηhalf hμ hworks using
    (fun v : I => E.contact_far_subdivision_init G P hpos hscalar v.1 v.2.1 v.2.2 (V v.1) hε)
  obtain ⟨upper, hupper⟩ := (Set.finite_range K).bddAbove
  obtain ⟨η₀, hη₀, hηle⟩ := finite_positive_floor η hη
  obtain ⟨μ₀, hμ₀, hμle⟩ := finite_positive_floor μ hμ
  obtain ⟨H, hHupper, hH, hcover⟩ :=
    E.far_annulus_or_contact_subdivision_above_init G P hpos hscalar V upper hε hη₀ hμ₀
  refine ⟨H, hH, fun c b hactive => ?_⟩
  obtain ⟨D, hD⟩ := hcover c b hactive
  apply D.exists_refine_property_init (fun Q => Hilbert16.RegularSubdivision.TagAnn Q ε (E.cellPieces P) E.linearExponents)
  intro k
  rcases hD k with hannulus | hcontact
  · exact ⟨identityPieceSubdivision (D.piece k), fun _ => hannulus⟩
  · obtain ⟨l, s, r, _, hs, hc, hscalar', hsub, hinherit⟩ := hcontact
    let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
      (E.preparation.prepared c.val)
    let baseline := fun p => s * contactScale (E.contactCoefficient c.val l p)
      (E.contactPower c.val l : ℝ)
    have hb := contactBaseline_definable (E.contactCoefficient_definable c.val l)
      (E.contactPower c.val l) s
    let v : I := (c, r, b)
    have hKH : K v < H := (hupper (Set.mem_range_self v)).trans_lt hHupper
    apply hworks v H hKH baseline hb (D.piece k)
    · exact hc.trans (contactClockPiece_coordinate_width T hb η₀ (η v))
    · exact hscalar'.trans (contactClockPiece_scalar_width T hb η₀ (η v))
    · exact fun x hx => contactClockPiece_region_mono T hb hη₀ (hηle v) (hsub hx)
    · exact D.subset k
    · exact fun x hx => (hinherit x hx).1
    · intro x hx z
      dsimp only [PreparedPoleBand.mixedProfiles, appendScalarProfiles] at z ⊢
      refine Fin.addCases (fun z => ?_) (fun z => ?_) z
      · simp only [ScalarProfiles.value, Fin.append_left]
        have h := ((hinherit x hx).2.2 z).trans_le (hμle v)
        exact h
      · simp only [ScalarProfiles.value, Fin.append_right]
        have h := ((hinherit x hx).2.1 z).trans_le (hμle v)
        exact h

#print axioms PreparedPoleBand.far_annulus_subdivision_init

end Hilbert16.ScalarSubdivision
