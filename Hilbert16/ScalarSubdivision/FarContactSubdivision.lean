import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DirectionalContactSubdivision
import Hilbert16.ScalarSubdivision.FarProfileSubdivision
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalNumeratorCuts
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PolePrefactorData
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PreparedAllSmallProfiles
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedNumerators
import Hilbert16.ScalarSubdivision.PreparedPoleExtraction
import Hilbert16.ScalarSubdivision.PreparedRadiusCuts
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.RadiusCutSubdivision
import Hilbert16.ScalarSubdivision.RadiusFamily
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.SmallTimeArguments
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
import Hilbert16.ScalarSubdivision.UniformAllSmallFar
/-! # Complete far subdivisions into normalized annuli and contact charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem ScalarPieceSubdivision.exists_refine_property {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P) (property : ScalarIdentityPiece A → Prop)
    (hchildren : ∀ k, ∃ E : ScalarPieceSubdivision (D.piece k), ∀ l, property (E.piece l)) :
    ∃ R : ScalarPieceSubdivision P, ∀ k, property (R.piece k) := by
  classical
  choose E hE using hchildren
  obtain ⟨R, hR⟩ := D.exists_compose E
  refine ⟨R, fun k => ?_⟩
  obtain ⟨j, l, hk⟩ := hR k
  rw [hk]
  exact hE j l

variable {m : ℕ} {f g : MvPolynomial (Fin (a + 1 + 1)) ℝ}
    {F : RegularPolynomialFactorizations g} {j : OpenPoleBand F}
    {i : Fin (poleBandCenterCount F j) × Bool} {earlier : Fin m → Space (a + 1) → ℝ}

def PreparedPoleBand.IsFarContactChild
    (E : PreparedPoleBand f F j i (poleBandRetainedData F j i earlier))
    (P : ScalarIdentityPiece A) (c : OpenStratifiedClockCell E.preparation)
    (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
      (max f.totalDegree g.totalDegree))) → Bool) (η μ : ℝ) (Q : ScalarIdentityPiece A) : Prop :=
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  ∃ l s r, E.contactPower c.val l ≠ 0 ∧ 0 < s ∧
    let C := pureTimeContactPiece T (E.contactCoefficient_definable c.val l)
      (E.contactPower c.val l) s η
    Q.coordinate = C.coordinate ∧ Q.scalar = C.scalar ∧ Q.region ⊆ C.region ∧
      ∀ x ∈ Q.region,
        poleBandCoefficients f F j i r (clockBasePoint P x) ≠ 0 ∧ E.FarProfilesSmall P c b r μ x

/-- Every nonzero prepared far piece has a finite physical subdivision
into actual normalized annuli and actual contact charts. The contact
children retain any prescribed old mixed-profile tolerance.
Source: 09-subdivision.tex:115–146,233–269. -/
theorem PreparedPoleBand.far_annulus_or_contact_subdivision_above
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
    (lower : ℝ)
    {ε η μ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hμ : 0 < μ) :
    ∃ H : ℝ, lower < H ∧ 1 < H ∧ ∀ (c : OpenStratifiedClockCell E.preparation)
      (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool),
      (∃ r, ∀ v ∈ E.preparation.cell c.val, poleBandCoefficients f F j i r v ≠ 0) →
      ∃ D : ScalarPieceSubdivision (farRadiusPiece _ (E.physicalRadiusFamily P c) H b),
        ∀ k, Nonempty (AnnulusForm (D.piece k) ε) ∨ E.IsFarContactChild P c b η μ (D.piece k) := by
  classical
  obtain ⟨K, δ, hK, hδ, _, hannulus⟩ := E.uniform_allSmall_far_subdivision G P hpos hscalar V hε
  obtain ⟨H, κ, hKH, hH, hκ, hnumerators⟩ :=
    E.far_profile_subdivision_above P hpos (max K lower) (lt_min hδ hμ)
  refine ⟨H, (le_max_right _ _).trans_lt hKH, hH, fun c b hactive => ?_⟩
  let T := preparedClockPiece P (E.preparation.definableCell c.val) c.property
    (E.preparation.prepared c.val)
  obtain ⟨N, hN⟩ := hnumerators c b hactive
  obtain ⟨Dtime, htime⟩ := directionalContactSubdivision E P c hδ hη
  let property (Q : ScalarIdentityPiece A) :=
    Nonempty (AnnulusForm Q ε) ∨ E.IsFarContactChild P c b η μ Q
  apply N.exists_refine_property property
  intro k
  obtain ⟨r, hNr, hmixed⟩ := hN k
  have hlead (x : Space (a + 2)) (hx : x ∈ (N.piece k).region) :
      poleBandCoefficients f F j i r (clockBasePoint P x) ≠ 0 := by
    rw [hNr] at hx
    exact (dominantNumeratorPiece_ratios _ (E.farNumeratorFamily P c H b) κ r x hx).1
  obtain ⟨R, hR⟩ := Dtime.exists_restrict (N.piece k) (fun _ hx => (N.subset k hx).1)
  apply R.exists_refine_property property
  intro l
  obtain ⟨v, hv⟩ := hR l
  have hmem (x : Space (a + 2)) (hx : x ∈ (R.piece l).region) :
      x ∈ (N.piece k).region ∧ x ∈ (Dtime.piece v).region := by
    rw [hv] at hx
    exact hx
  rcases htime v with ⟨hc, hs, ht⟩ | ⟨z, s, hz, hs, heq⟩
  · have hcoord : (R.piece l).coordinate = T.coordinate := by rw [hv]; exact hc
    have hscalar' : (R.piece l).scalar = T.scalar := by rw [hv]; exact hs
    have hchild : E.IsAllSmallFarChild P c r b H δ (R.piece l) := by
      refine ⟨hcoord, hscalar', fun x hx => N.subset k (hmem x hx).1,
        fun x hx => hlead x (hmem x hx).1, fun x hx => ?_⟩
      rw [hcoord]
      apply E.allSmallProfiles_small c.val r _ _ _ _ hδ
      · intro z hz
        have h := ht x (hmem x hx).2 z hz
        have hp : 0 < Real.rpow (T.coordinate x).1 (E.contactPower c.val z : ℝ) :=
          Real.rpow_pos_of_pos (T.positive_clock x (Dtime.subset v (hmem x hx).2)) _
        simpa only [timeArgumentWeight, abs_mul, abs_of_pos hp] using h
      · intro z
        exact ((hmixed x (hmem x hx).1).2 z).trans_le (min_le_left δ μ)
      · intro z
        exact ((hmixed x (hmem x hx).1).1 z).trans_le (min_le_left δ μ)
    obtain ⟨D, hD⟩ := hannulus c H ((le_max_left _ _).trans_lt hKH) r b (R.piece l) hchild
    exact ⟨D, fun v => Or.inl (hD v)⟩
  · refine ⟨identityPieceSubdivision (R.piece l), fun _ => Or.inr ?_⟩
    refine ⟨z, s, r, hz, hs, ?_, ?_, ?_, ?_⟩
    · rw [hv, heq]; rfl
    · rw [hv, heq]; rfl
    · intro x hx
      have h := (hmem x hx).2
      rwa [heq] at h
    · intro x hx
      refine ⟨hlead x (hmem x hx).1, ?_⟩
      constructor
      · intro z
        exact ((hmixed x (hmem x hx).1).1 z).trans_le (min_le_right δ μ)
      · intro z
        exact ((hmixed x (hmem x hx).1).2 z).trans_le (min_le_right δ μ)

theorem PreparedPoleBand.far_annulus_or_contact_subdivision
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
    {ε η μ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hμ : 0 < μ) :
    ∃ H : ℝ, 1 < H ∧ ∀ (c : OpenStratifiedClockCell E.preparation)
      (b : Fin (Fintype.card (RadiusIndex (F.degree j.val)
        (max f.totalDegree g.totalDegree))) → Bool),
      (∃ r, ∀ v ∈ E.preparation.cell c.val, poleBandCoefficients f F j i r v ≠ 0) →
      ∃ D : ScalarPieceSubdivision (farRadiusPiece _ (E.physicalRadiusFamily P c) H b),
        ∀ k, Nonempty (AnnulusForm (D.piece k) ε) ∨ E.IsFarContactChild P c b η μ (D.piece k) := by
  obtain ⟨H, _, hH, hD⟩ :=
    E.far_annulus_or_contact_subdivision_above G P hpos hscalar V 0 hε hη hμ
  exact ⟨H, hH, hD⟩

#print axioms ScalarPieceSubdivision.exists_refine_property
#print axioms PreparedPoleBand.far_annulus_or_contact_subdivision_above
#print axioms PreparedPoleBand.far_annulus_or_contact_subdivision

end Hilbert16.ScalarSubdivision
