import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Atlas.Basic
import Hilbert16.RegularSubdivision.Atlas.BoxStep
import Hilbert16.RegularSubdivision.Atlas.PoleSplitW
import Hilbert16.RegularSubdivision.Box.AnnulusRoomSubdivision
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.Init.ComparableInitialForms
import Hilbert16.RegularSubdivision.Init.ContactAnnulusSubdivision
import Hilbert16.RegularSubdivision.Init.FarAnnulusSubdivision
import Hilbert16.RegularSubdivision.Init.FarContactSubdivision
import Hilbert16.RegularSubdivision.Init.FarInitialForms
import Hilbert16.RegularSubdivision.Init.InitialScalarCover
import Hilbert16.RegularSubdivision.Init.PreparedInitialForms
import Hilbert16.RegularSubdivision.Init.Tags
import Hilbert16.RegularSubdivision.TaggedCover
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
import Hilbert16.RegularSubdivision.WSplit.Pending.AnnulusScalarDeriv
import Hilbert16.RegularSubdivision.WSplit.Pending.PreparedClockDeriv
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
import Hilbert16.RegularSubdivision.WSplit.WeightedBandFamilies
import Hilbert16.RegularSubdivision.WSplit.ZeroNumerator
import Hilbert16.ResonantRedo.AnnulusTolerance
import Hilbert16.ScalarSubdivision.BoxRecursion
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
import Hilbert16.ScalarSubdivision.FarContactSubdivision
import Hilbert16.ScalarSubdivision.FarPreparedScalar
import Hilbert16.ScalarSubdivision.FiberInteriors
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestPoleBounds
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedRationalBounds
import Hilbert16.ScalarSubdivision.PhysicalPoleRational
import Hilbert16.ScalarSubdivision.PhysicalRationalIdentity
import Hilbert16.ScalarSubdivision.PhysicalScalarData
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PoleGeometry
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PoleSubdivisionData
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedContactFactors
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RationalJetFormula
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ResonantWeighting
import Hilbert16.ScalarSubdivision.ShiftedDenominators
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.ZeroNumerator
/-! # The pole split and box induction of a weighted pole-band piece

The weighted piece `W_α` of a prepared pole-band piece `W` keeps the state
center of `W` and scales its state by `τ^α`. Its scalar field is an exact
quotient of two polynomial families in the weighted state with definable base
coefficients; the scaled poles keep their analytic graphs and their fixed
half-planes, and the nearest-center inequality of `W` is scale invariant.
With these data the band-level pole split applies to `W_α` directly, and the
box induction finishes its certified boxes.
Source: 09-subdivision.tex:148–340,600–650.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision
open Hilbert16.RegularSubdivision (RegBox RegAnn TagAnn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The weighted rational field of one prepared pole-band piece is prepared on
the unrestricted weighted piece before any tolerance: its pole split and its box
induction give, at every small tolerance, constant-state pieces, terminal boxes
with state rooms, annuli with definable data and no linear zero-time branch, and
linear zero-time annuli with exponents in a list fixed first and amplitude at
most four times the weighted state derivative (the Euler multiplier of a
prepared clock is at most one). Source: 09-subdivision.tex:600–650. -/
theorem weightedBand_regularPieces {W : ScalarIdentityPiece A} (hW : PreparedBandPiece W)
    (hWat : W.HasLiteralChartAtlas) (α : ℚ) :
    ∃ (L : Finset (ℚ × ℚ)) (η₀ : ℝ), 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ D : ScalarPieceSubdivision (weightedScalarPiece W α), ∀ k,
        (D.piece k).HasLiteralChartAtlas ∧ ((∀ x ∈ (D.piece k).region, (D.piece k).scalar (fun i => x (Fin.castAdd 2 i))
          ((D.piece k).coordinate x) = 0) ∨
        RegBox (D.piece k) η ∨ RegAnn (D.piece k) η ∨
        ∃ N : AnnulusForm (D.piece k) η,
          (∀ i, Preparation.GloballySubanalyticOn (D.piece k).region
            (fun x => N.factor.ordinary (fun j => x (Fin.castAdd 2 j)) i)) ∧
          (∀ j, Preparation.GloballySubanalyticOn (D.piece k).region
            (fun x => N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)))) ∧
          N.statePower = 1 ∧ N.clockPower = 0 ∧
          (∀ j, (N.profiles.clockPower j, N.profiles.statePower j) ∈ L) ∧
          ∀ x ∈ (D.piece k).region,
            |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤
              4 * |deriv (fun U => (weightedScalarPiece W α).scalar (fun i => x (Fin.castAdd 2 i))
                (((weightedScalarPiece W α).coordinate x).1, U))
                  ((weightedScalarPiece W α).coordinate x).2|) := by
  classical
  obtain ⟨Dt⟩ := exists_weightedBandData hW α
  let WA := weightedScalarPiece W α
  let E := (preparedPoleBandWithPrefactors_w Dt.f Dt.F Dt.j Dt.i (fun k : Fin 0 => Fin.elim0 k)
    (fun k => Fin.elim0 k)).some
  have hLfin : E.linearExponents.Finite := E.linearExponents_finite
  refine ⟨hLfin.toFinset, 1 / 2, by norm_num, le_rfl, fun η hη hηle => ?_⟩
  have hWAat : WA.HasLiteralChartAtlas := weightedScalarPiece_atlas W α hWat
  let prop : ScalarIdentityPiece A → Prop := fun Q => Q.HasLiteralChartAtlas ∧ ((∀ x ∈ Q.region, Q.scalar (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x) = 0) ∨
      RegBox Q η ∨ RegAnn Q η ∨
      ∃ N : AnnulusForm Q η,
        (∀ i, Preparation.GloballySubanalyticOn Q.region
          (fun x => N.factor.ordinary (fun j => x (Fin.castAdd 2 j)) i)) ∧
        (∀ j, Preparation.GloballySubanalyticOn Q.region
          (fun x => N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)))) ∧
        N.statePower = 1 ∧ N.clockPower = 0 ∧
        (∀ j, (N.profiles.clockPower j, N.profiles.statePower j) ∈ hLfin.toFinset) ∧
        ∀ x ∈ Q.region,
          |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤
            4 * |deriv (fun U => WA.scalar (fun i => x (Fin.castAdd 2 i))
              ((WA.coordinate x).1, U)) (WA.coordinate x).2|)
  apply (stratifiedClockSubdivision WA E.preparation Dt.hbase).exists_refine_property prop
  intro k
  obtain ⟨c, hc⟩ := stratifiedClockSubdivision_piece WA E.preparation Dt.hbase k
  rw [hc]
  obtain ⟨D, hD⟩ := E.prepared_initialForms_init_atlas rational_jet_formula
    normalized_rational_upper_bound Dt.G WA Dt.hpos Dt.hscalar Dt.hden Dt.hsep hη c
    (preparedClockPiece_atlas WA _ _ _ hWAat)
  apply D.exists_refine_property prop
  intro l
  obtain ⟨hlat, hDl⟩ := hD l
  rcases hDl with hz | ⟨B, hB⟩ | ⟨N, ho, hco, htag⟩
  · exact ⟨identityPieceSubdivision _, fun _ => ⟨hlat, Or.inl hz⟩⟩
  · obtain ⟨s, hs⟩ := Hilbert16.ScalarSubdivision.exists_initial_scalarBoxState_reg _ B hB
    rw [← hs]
    obtain ⟨D', hD'⟩ := Hilbert16.ScalarSubdivision.exists_terminalSubdivision_reg_atlas s η hη
      (hs ▸ hlat)
    refine ⟨D', fun m => ?_⟩
    obtain ⟨hmat, hz | hb | hr⟩ := hD' m
    · exact ⟨hmat, Or.inl hz⟩
    · exact ⟨hmat, Or.inr (Or.inl hb)⟩
    · exact ⟨hmat, Or.inr (Or.inr (Or.inl hr))⟩
  · refine ⟨identityPieceSubdivision _, fun _ => ⟨hlat, ?_⟩⟩
    by_cases hst : N.statePower = 1 ∧ N.clockPower = 0
    · obtain ⟨hexp, -, Q, hQ, hsubQ, hcQ, hsQ⟩ := htag hst.1 hst.2
      refine Or.inr (Or.inr (Or.inr ⟨N, ho, hco, hst.1, hst.2,
        fun j => (Set.Finite.mem_toFinset hLfin).mpr (hexp j), fun x hx => ?_⟩))
      obtain ⟨c', rfl⟩ := hQ
      have hxQ := hsubQ hx
      obtain ⟨hstate, hder⟩ := preparedClockPiece_state_deriv_le WA _ _ _ hxQ
      have hd := annulus_scalar_deriv_eq N hx
      set Dw := |deriv (fun U => WA.scalar (fun i => x (Fin.castAdd 2 i))
        ((WA.coordinate x).1, U)) (WA.coordinate x).2| with hDw
      have h1 : |deriv (fun u => (D.piece l).scalar (fun i => x (Fin.castAdd 2 i))
          (((D.piece l).coordinate x).1, u)) ((D.piece l).coordinate x).2| ≤ Dw := by
        rw [hsQ, hcQ]
        exact hder
      have h2 : (fun u => N.amplitude (fun i => x (Fin.castAdd 2 i)) *
          Real.rpow ((D.piece l).coordinate x).1 (N.clockPower : ℝ) * u ^ N.statePower *
            N.factor.value (fun i => x (Fin.castAdd 2 i))
              (N.profiles.value (fun i => x (Fin.castAdd 2 i)) ((D.piece l).coordinate x).1 u) 0) =
          fun u => N.amplitude (fun i => x (Fin.castAdd 2 i)) * u *
            N.factor.value (fun i => x (Fin.castAdd 2 i))
              (N.profiles.value (fun i => x (Fin.castAdd 2 i)) ((D.piece l).coordinate x).1 u) 0 := by
        funext u
        simp only [hst.1, hst.2, Rat.cast_zero, zpow_one, Real.rpow_eq_pow, Real.rpow_zero, mul_one]
      rw [h2] at hd
      have hbound := linearAnnulus_amplitude_from_derivative N (by linarith) hx (δ := Dw / 2)
        (by
          change |deriv (fun u => N.amplitude (fun i => x (Fin.castAdd 2 i)) * u *
            N.factor.value (fun i => x (Fin.castAdd 2 i))
              (N.profiles.value (fun i => x (Fin.castAdd 2 i)) ((D.piece l).coordinate x).1 u) 0)
                ((D.piece l).coordinate x).2| ≤ 2 * (Dw / 2)
          rw [← hd]
          linarith)
      have hDw0 : 0 ≤ Dw := abs_nonneg _
      linarith
    · exact Or.inr (Or.inr (Or.inl ⟨N, ho, hco, fun hs ht => hst ⟨hs, ht⟩⟩))

end Hilbert16.ResonantRedo
