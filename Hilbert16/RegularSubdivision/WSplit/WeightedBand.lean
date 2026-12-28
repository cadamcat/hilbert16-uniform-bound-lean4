import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.Covers.Regular
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.Covers.RootStateRoom
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.AnnulusRoomSubdivision
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.Init.ComparableInitialForms
import Hilbert16.RegularSubdivision.Init.ContactAnnulusSubdivision
import Hilbert16.RegularSubdivision.Init.FarAnnulusSubdivision
import Hilbert16.RegularSubdivision.Init.FarContactSubdivision
import Hilbert16.RegularSubdivision.Init.FarInitialForms
import Hilbert16.RegularSubdivision.Init.InitialScalarCover
import Hilbert16.RegularSubdivision.Init.PreparedInitialForms
import Hilbert16.RegularSubdivision.Init.Tags
import Hilbert16.RegularSubdivision.Pending.AnnulusRegionChoice
import Hilbert16.RegularSubdivision.Pending.RootBoxChoice
import Hilbert16.RegularSubdivision.RegularRoomSubdivision
import Hilbert16.RegularSubdivision.WSplit.AllSmallScalarFactors
import Hilbert16.RegularSubdivision.WSplit.ComparableAnalyticActual
import Hilbert16.RegularSubdivision.WSplit.ComparableAnalyticExtensions
import Hilbert16.RegularSubdivision.WSplit.ComparableCoefficientDefinability
import Hilbert16.RegularSubdivision.WSplit.ComparableCoefficientNormalization
import Hilbert16.RegularSubdivision.WSplit.ComparableCompactParameters
import Hilbert16.RegularSubdivision.WSplit.ComparableMeetingData
import Hilbert16.RegularSubdivision.WSplit.ComparableNormalizedRationalData
import Hilbert16.RegularSubdivision.WSplit.ComparablePoleFreeBins
import Hilbert16.RegularSubdivision.WSplit.ComparableRationalIdentity
import Hilbert16.RegularSubdivision.WSplit.ComparableRationalPolynomials
import Hilbert16.RegularSubdivision.WSplit.ComparableStateCharts
import Hilbert16.RegularSubdivision.WSplit.ComparableUniformBoxForms
import Hilbert16.RegularSubdivision.WSplit.ComparableZeroSubdivision
import Hilbert16.RegularSubdivision.WSplit.ConjugatePoleMultisets
import Hilbert16.RegularSubdivision.WSplit.ContactClockScalar
import Hilbert16.RegularSubdivision.WSplit.ContactProfileRegularity
import Hilbert16.RegularSubdivision.WSplit.DirectionalContactSubdivision
import Hilbert16.RegularSubdivision.WSplit.FarLeadingFactors
import Hilbert16.RegularSubdivision.WSplit.FarPreparedScalar
import Hilbert16.RegularSubdivision.WSplit.FarProfileBounds
import Hilbert16.RegularSubdivision.WSplit.FarProfileSubdivision
import Hilbert16.RegularSubdivision.WSplit.FarRationalCorrection
import Hilbert16.RegularSubdivision.WSplit.Init.AllSmallFarSubdivision
import Hilbert16.RegularSubdivision.WSplit.Init.ClockSmallFactors
import Hilbert16.RegularSubdivision.WSplit.Init.FarContactSubdivision
import Hilbert16.RegularSubdivision.WSplit.Init.Tags
import Hilbert16.RegularSubdivision.WSplit.Init.UniformAllSmallFar
import Hilbert16.RegularSubdivision.WSplit.NormalizedComparableDenominator
import Hilbert16.RegularSubdivision.WSplit.PhysicalRealPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PoleBandData
import Hilbert16.RegularSubdivision.WSplit.PolePrefactorData
import Hilbert16.RegularSubdivision.WSplit.PoleSubdivision
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.PreparedAllSmallProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedAllSmallRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedContactBaselines
import Hilbert16.RegularSubdivision.WSplit.PreparedContactFactors
import Hilbert16.RegularSubdivision.WSplit.PreparedContactInput
import Hilbert16.RegularSubdivision.WSplit.PreparedContactScalar
import Hilbert16.RegularSubdivision.WSplit.PreparedEarlierData
import Hilbert16.RegularSubdivision.WSplit.PreparedFarEstimates
import Hilbert16.RegularSubdivision.WSplit.PreparedNumerators
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleDirections
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleExtraction
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleFactors
import Hilbert16.RegularSubdivision.WSplit.PreparedPoleRadii
import Hilbert16.RegularSubdivision.WSplit.PreparedPrefactorData
import Hilbert16.RegularSubdivision.WSplit.PreparedProfileBounds
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusCuts
import Hilbert16.RegularSubdivision.WSplit.PreparedRadiusRegularity
import Hilbert16.RegularSubdivision.WSplit.PreparedRatioProfiles
import Hilbert16.RegularSubdivision.WSplit.PreparedRationalCorrection
import Hilbert16.RegularSubdivision.WSplit.PreparedRationalScalar
import Hilbert16.RegularSubdivision.WSplit.RationalPoleFactors
import Hilbert16.RegularSubdivision.WSplit.RegularClockBands
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.RegularSubdivision.WSplit.ScaledPoleGeometry
import Hilbert16.RegularSubdivision.WSplit.StratifiedPoleBands
import Hilbert16.RegularSubdivision.WSplit.TranslatedCoefficients
import Hilbert16.RegularSubdivision.WSplit.TranslatedPoleProducts
import Hilbert16.RegularSubdivision.WSplit.WeightedBandPipeline
import Hilbert16.RegularSubdivision.WSplit.ZeroNumerator
import Hilbert16.ResonantRedo.LinearAnnulusChoice
import Hilbert16.ResonantRedo.RegularRedo
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComparableUniformBoxForms
import Hilbert16.ScalarSubdivision.ComparableZeroSubdivision
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ContactClockScalar
import Hilbert16.ScalarSubdivision.ContactProfileRegularity
import Hilbert16.ScalarSubdivision.ContactWidth
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.FarPreparedScalar
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PhysicalPoleRational
import Hilbert16.ScalarSubdivision.PhysicalRationalIdentity
import Hilbert16.ScalarSubdivision.PhysicalScalarData
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedContactFactors
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ResonantWeighting
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.ShiftedDenominators
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.TerminalBoxRestriction
import Hilbert16.ScalarSubdivision.TerminalPieceRestriction
import Hilbert16.ScalarSubdivision.ZeroNumerator
/-! # Weighted subdivisions of prepared pole-band pieces

The rational weighting `U = u / τ^α` of a prepared pole-band piece changes
only the base coefficients of its rational scalar field. The weighted field is
prepared on the unrestricted weighted piece before any tolerance; its pole
split and box induction give, at every small tolerance, constant-state pieces,
regular boxes and regular annuli. Linear zero-time annuli have exponents in a
list fixed first and amplitude at most four times the weighted state
derivative; where the weighted field vanishes the piece is an exact linear
annulus without generators in the unweighted chart. Every weighted subpiece
inherits these subdivisions by restriction.
Source: 09-subdivision.tex:597–650.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision
open Hilbert16.RegularSubdivision (RegBox RegAnn exists_regular_box_of_stateRegular
  regular_annulus_of_regionDefinable)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A subdivision whose pieces are replaced by pieces with the same regions. -/
def ScalarPieceSubdivision.replace {P : ScalarIdentityPiece A} (D : ScalarPieceSubdivision P)
    (Q : Fin D.count → ScalarIdentityPiece A) (hQ : ∀ k, (Q k).region = (D.piece k).region) :
    ScalarPieceSubdivision P where
  count := D.count
  piece := Q
  subset k := (hQ k).symm ▸ D.subset k
  dense p z hz := by
    have h := D.dense p hz
    simp only [← hQ] at h
    exact h

/-- The weighted field of one prepared pole-band piece, prepared on the
unrestricted weighted piece, subdivides at every small tolerance into weighted
child forms with exponent list and tolerance ceiling fixed first.
Source: 09-subdivision.tex:600–650. -/
theorem preparedBandPiece_weightedPiece_subdivisions {W : ScalarIdentityPiece A}
    (hW : PreparedBandPiece W) (hWat : W.HasLiteralChartAtlas) {α : ℚ} :
    ∃ (L : Finset (ℚ × ℚ)) (η₀ : ℝ), 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ D : ScalarPieceSubdivision (weightedScalarPiece W α), ∀ k,
        WeightedChildForm (weightedScalarPiece W α) (D.piece k) L η |(α : ℝ)| := by
  classical
  obtain ⟨L, η₀, hη₀, hη₀2, hD⟩ := weightedBand_regularPieces hW hWat α
  refine ⟨L, η₀, hη₀, hη₀2, fun η hη hηle => ?_⟩
  obtain ⟨D, hDk⟩ := hD η hη hηle
  have hη1 : η < 1 := by linarith
  have hpiece : ∀ k, ∃ Q' : ScalarIdentityPiece A, Q'.region = (D.piece k).region ∧
      WeightedChildForm (weightedScalarPiece W α) Q' L η |(α : ℝ)| := by
    intro k
    obtain ⟨hat, hDk'⟩ := hDk k
    rcases hDk' with hz | ⟨B, hB⟩ | ⟨N, ho, hc, hlin⟩ | ⟨N, ho, hc, hs, ht, hexp, hamp⟩
    · exact ⟨D.piece k, rfl, Or.inl ⟨hz, hat.to_hasLiteralStateAtlas⟩⟩
    · obtain ⟨B', hB'⟩ := exists_regular_box_of_stateRegular B hB
      exact ⟨D.piece k, rfl, Or.inr (Or.inl ⟨B', hB', hat⟩)⟩
    · obtain ⟨N', hN', hs', ht'⟩ := regular_annulus_of_regionDefinable hη1 N ho hc
      refine ⟨D.piece k, rfl, Or.inr (Or.inr (Or.inl ⟨N', hN', hat, fun h1 h2 => ?_⟩))⟩
      exact absurd (ht' ▸ h2) (hlin (hs' ▸ h1))
    · obtain ⟨N', hN', hs', ht', hexp', hamp'⟩ := exists_regular_linearAnnulus hη1 N ho hc
      refine ⟨D.piece k, rfl, Or.inr (Or.inr (Or.inl ⟨N', hN', hat,
        fun _ _ => ⟨?_, fun x hx => ?_⟩⟩))⟩
      · intro j
        exact Finset.mem_coe.mp (hexp' (↑L) (fun j => Finset.mem_coe.mpr (hexp j)) j)
      · rw [hamp' x hx]
        exact hamp x hx
  choose Q hQ hform using hpiece
  exact ⟨ScalarPieceSubdivision.replace D Q hQ, hform⟩

/-- A regular terminal box restricts to a subpiece in the same chart. -/
theorem TerminalBoxForm.Regular.restrictTo' {P Q : ScalarIdentityPiece A} {ε : ℝ}
    {N : TerminalBoxForm P ε} (hN : N.Regular) (hsub : Q.region ⊆ P.region)
    (hcoord : Q.coordinate = P.coordinate) (hscalar : Q.scalar = P.scalar) :
    (TerminalBoxForm.restrictTo N hsub hcoord hscalar).Regular := by
  obtain ⟨ho, hc, halt⟩ := hN
  refine ⟨ho, hc, ?_⟩
  dsimp only [TerminalBoxForm.restrictTo, TerminalBoxForm.RootStateRoom, ScalarRootProfileRoom]
  dsimp only [TerminalBoxForm.RootStateRoom, ScalarRootProfileRoom] at halt
  rcases halt with ⟨c, hc0, hlow⟩ | ⟨root, c, hc0, hroot, hprof, hroom, hdef⟩
  · exact Or.inl ⟨c, hc0, fun x hx => by simpa only [hcoord] using hlow x (hsub hx)⟩
  · refine Or.inr ⟨root, c, hc0, fun x hx => ?_, ?_, fun x hx => ?_, hdef⟩
    · rw [hcoord]
      exact hroot x (hsub hx)
    · obtain ⟨r, hr, hR⟩ := hprof
      exact ⟨r, hr, fun x hx => by simpa only [hcoord] using hR x (hsub hx)⟩
    · simpa only [hcoord] using hroom x (hsub hx)

/-- Weighted child forms restrict to subpieces of the weighted piece with the
same chart and scalar. Source: 09-subdivision.tex:640–650. -/
theorem weightedChildForm_restrict {W W' Q : ScalarIdentityPiece A} {L : Finset (ℚ × ℚ)}
    {η Bz : ℝ} (h : WeightedChildForm W Q L η Bz)
    (hcoordW : ∀ x ∈ W'.region, W'.coordinate x = W.coordinate x)
    (hscalarW : ∀ p τ U, 0 < τ → W'.scalar p (τ, U) = W.scalar p (τ, U)) :
    WeightedChildForm W' (intersectScalarPiece Q W') L η Bz := by
  have hsub : (intersectScalarPiece Q W').region ⊆ Q.region := fun _ hx => hx.2
  have hc : (intersectScalarPiece Q W').coordinate = Q.coordinate := rfl
  have hs : (intersectScalarPiece Q W').scalar = Q.scalar := rfl
  rcases h with ⟨hz, hatlas⟩ | ⟨N, hN, hat⟩ | ⟨N, hN, hat, hlin⟩ |
      ⟨N, hN, hat, hs1, ht0, hnone, hamp⟩
  · exact Or.inl ⟨fun x hx => hz x hx.2,
      hatlas.mono hsub (fun x _ => by rw [hc])⟩
  · exact Or.inr (Or.inl ⟨TerminalBoxForm.restrictTo N hsub hc hs,
      TerminalBoxForm.Regular.restrictTo' hN hsub hc hs, hat.mono hsub (fun _ _ => rfl)⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨AnnulusForm.restrictTo N hsub hc hs, hN,
      hat.mono hsub (fun _ _ => rfl), fun hs' ht' => ?_⟩))
    obtain ⟨hexp, hbound⟩ := hlin hs' ht'
    refine ⟨hexp, fun x hx => ?_⟩
    have hxW' : x ∈ W'.region := hx.1
    have hτ : 0 < (W'.coordinate x).1 := W'.positive_clock x hxW'
    have hfun : (fun U => W'.scalar (fun i => x (Fin.castAdd 2 i)) ((W'.coordinate x).1, U)) =
        fun U => W.scalar (fun i => x (Fin.castAdd 2 i)) ((W.coordinate x).1, U) := by
      funext U
      rw [hscalarW _ _ _ hτ, hcoordW x hxW']
    rw [hfun, hcoordW x hxW']
    exact hbound x hx.2
  · exact Or.inr (Or.inr (Or.inr ⟨AnnulusForm.restrictTo N hsub hc hs, hN,
      hat.mono hsub (fun _ _ => rfl), hs1, ht0, hnone, fun x hx => hamp x hx.2⟩))

/-- A prepared pole-band piece admits weighted subdivisions fixed before the
tolerance for every rational weight. Source: 09-subdivision.tex:600–650. -/
theorem preparedBandPiece_parentWeightedSubdivisions {W : ScalarIdentityPiece A}
    (hW : PreparedBandPiece W) (hWat : W.HasLiteralChartAtlas) : ParentWeightedSubdivisions W := by
  intro α _
  obtain ⟨L, η₀, hη₀, hη₀2, hD⟩ := preparedBandPiece_weightedPiece_subdivisions hW hWat (α := α)
  refine ⟨L, η₀, hη₀, hη₀2, fun W' hsub hcoord hscalar _ η hη hηle => ?_⟩
  obtain ⟨D, hDk⟩ := hD η hη hηle
  obtain ⟨E, hE⟩ := D.exists_restrict W' hsub
  refine ⟨E, fun k => ?_⟩
  obtain ⟨l, hl⟩ := hE k
  rw [hl]
  refine weightedChildForm_restrict (hDk l) (fun x hx => ?_) (fun p τ U hτ => ?_)
  · rw [hcoord x hx, weightedScalarPiece_coordinate]
  · rw [hscalar p τ U hτ, weightedScalarPiece_scalar W α p hτ U]

end Hilbert16.ResonantRedo
